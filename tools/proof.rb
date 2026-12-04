# frozen_string_literal: true

# Proves with Z3 that the 32-bit int functions of lib/int32.rb (add32,
# mul32, fixed_mul, fixed_div, the unsigned ones, ...) are C's arithmetic
# and never leave the 32-bit range on the way, for every input:
#
#   ruby tools/proof.rb [name...]              the proofs
#   ruby tools/proof.rb --evaluate [name...]   the models against the Ruby code
#
# (needs z3 on the PATH; Z3_TIMEOUT=seconds per query, 600 by default)
#
# Each function is written out below line by line as SMT-LIB terms. For every
# input in [INT_MIN, INT_MAX] meeting the function's precondition, Z3 is asked
# for a case where an intermediate value of the path taken leaves the 32-bit
# range (where the runtime would stop), or the result differs from C's,
# written out on wide integers (the exact value cut to 32 bits, read signed
# or unsigned). "unsat" (no such case) is the proof; "unknown" or a timeout is
# not. Each proof also checks that its premises alone are satisfiable ("sat"),
# so that it does not hold for nothing.
#
# Two encodings. Functions without products or quotients of two variables are
# bit vectors (64 bits, or the least width that holds every value, set per
# problem). The others are integers (QF_LIA), each product or quotient of two
# variables a value of its own, with the facts the proof uses about them
# (distributive laws, bounds, floor division) proved as separate lemmas
# (QF_NIA): Z3's bit-vector solving of products and quotients takes hours,
# this takes seconds (it is a hand-made form of the linearization nonlinear
# solvers use). A call to another function of the list is replaced by what
# that function is proved to return, with its inputs checked to be in range.
#
# The SMT terms follow the Ruby lines they model; a change to lib/int32.rb must
# be made here too. --evaluate checks that they still do: Z3 computes each
# model's result on edge and random inputs, and it must be what the Ruby
# function returns (spec/int32_spec.rb compares the Ruby
# functions with C's semantics on concrete values).
module Int32Proof
  module_function

  W = 64

  # A 64-bit literal of the integer n (two's complement).
  def lit(n) = format('#x%016x', n % (2**W))

  PRELUDE = <<~SMT
    (set-logic QF_BV)
    (define-fun MIN () (_ BitVec 64) #{lit(-2**31)})
    (define-fun MAX () (_ BitVec 64) #{lit((2**31) - 1)})
    (define-fun ZERO () (_ BitVec 64) #{lit(0)})
    (define-fun ONE () (_ BitVec 64) #{lit(1)})
    ; in the 32-bit range
    (define-fun inr ((x (_ BitVec 64))) Bool (and (bvsle MIN x) (bvsle x MAX)))
    ; C's cut to 32 bits, read signed
    (define-fun wrap ((x (_ BitVec 64))) (_ BitVec 64) ((_ sign_extend 32) ((_ extract 31 0) x)))
    ; the same 32 bits read unsigned
    (define-fun uns ((x (_ BitVec 64))) (_ BitVec 64) ((_ zero_extend 32) ((_ extract 31 0) x)))
    ; Ruby's Integer#/ (rounding down) and Integer#% (sign of the divisor)
    (define-fun rdiv ((a (_ BitVec 64)) (b (_ BitVec 64))) (_ BitVec 64)
      (let ((q (bvsdiv a b)) (r (bvsrem a b)))
        (ite (and (not (= r ZERO)) (not (= (bvslt r ZERO) (bvslt b ZERO)))) (bvsub q ONE) q)))
    (define-fun rmod ((a (_ BitVec 64)) (b (_ BitVec 64))) (_ BitVec 64) (bvsmod a b))
    ; C's abs (abs(INT_MIN) = INT_MIN) and division (toward zero)
    (define-fun cabs ((v (_ BitVec 64))) (_ BitVec 64) (ite (= v MIN) MIN (ite (bvslt v ZERO) (bvneg v) v)))
  SMT

  # A proof obligation: inputs, their precondition, the steps (name, term,
  # path condition) and the claim. Every step's value must be in range when its
  # path condition holds; the claim must hold.
  class Problem
    attr_reader :name, :lines, :inputs

    # The term builders of Int32Proof (lit, add32, ...) inside a problem.
    def method_missing(name, *args) = Int32Proof.respond_to?(name) ? Int32Proof.public_send(name, *args) : super
    def respond_to_missing?(name, include_private = false) = Int32Proof.respond_to?(name) || super

    def initialize(name)
      @name = name
      @lines = []
      @safe = []
      @pre = []
    end

    # The width of the bit vectors the problem is solved at (64 written, cut
    # down by retarget): a solver's divider or multiplier grows with it, so
    # each problem takes the least width that holds every value it computes
    # exactly (all of them are checked to be in the 32-bit range on the path,
    # or are the low 32 bits of a product or shift, which any width >= 32 keeps).
    def width(bits = nil)
      @width = bits if bits
      @width || 64
    end

    def kind = :bv

    def input(*names)
      (@inputs ||= []).concat(names)
      names.each { |n| @lines << "(declare-const #{n} (_ BitVec 64))" << "(assert (inr #{n}))" }
    end

    def pre(term) = @pre << term

    # A value Ruby computes (its result must be in range on the path).
    def step(name, term, path = 'true')
      @lines << "(declare-const #{name} (_ BitVec 64))" << "(assert (= #{name} #{term}))"
      @safe << "(=> #{path} (inr #{name}))"
      name
    end

    # A value that only names a term (no range check: a comparison, a path).
    def let(name, term, sort = '(_ BitVec 64)')
      @lines << "(declare-const #{name} #{sort})" << "(assert (= #{name} #{term}))"
      name
    end

    # An input of a call to another proved function must be in range.
    def needs(term, path = 'true') = @safe << "(=> #{path} #{term})"

    def claim(term)
      @claim = term
      self
    end

    def smt
      "(push)\n#{body}\n(assert (not (and #{@safe.join(' ')} #{@claim})))\n(check-sat)\n(pop)\n"
    end

    # The inputs and steps alone, which must have a solution (else the proof
    # above would hold for nothing).
    def vacuity_smt = "(push)\n#{body}\n(check-sat)\n(pop)\n"

    def body = (@lines + @pre.map { |t| "(assert #{t})" }).join("\n")
  end

  def problem(name, &) = Problem.new(name).tap { |p| p.instance_eval(&) }

  # A proof on integers (QF_LIA) for the functions that multiply: Z3's
  # bit-vector solving of products takes hours, so each product of two
  # variables is a value of its own, and the facts the proof needs about the
  # products (the distributive law that splits a b, the bounds of each product
  # from the bounds of its factors) are lemmas proved on their own (QF_NIA).
  # & 0xffff and >> 16 of a are written as a = 65536 h + l with 0 <= l <= 65535
  # (which defines both, h being the floor of a / 65536).
  class IntProblem
    attr_reader :name, :decls, :claim, :lemmas

    def initialize(name, decls:, claim:, lemmas:, inputs: %i[a b], exact: SPLIT_EXACT)
      @name = name
      @inputs = inputs
      @exact = exact
      @decls = decls
      @claim = claim
      @lemmas = lemmas
    end

    def kind = :int
    attr_reader :inputs
    
    # The products' definitions, for a counterexample only (with them, Z3 picks
    # values that can happen; the proof itself holds for any product values
    # within the lemmas, which is stronger).
    def exact = @exact
    def width = nil
    def smt = "(push)\n#{decls}\n(assert (not #{claim}))\n(check-sat)\n(pop)\n"
    def vacuity_smt = "(push)\n#{decls}\n(check-sat)\n(pop)\n"
  end

  INT_PRELUDE = <<~SMT
    (set-option :produce-models true)
    (define-fun MIN () Int (- 2147483648))
    (define-fun MAX () Int 2147483647)
    (define-fun inr ((v Int)) Bool (and (<= MIN v) (<= v MAX)))
    ; C's cut to 32 bits, read signed
    (define-fun wrap ((v Int)) Int (- (mod (+ v 2147483648) 4294967296) 2147483648))
    ; the same 32 bits read unsigned, and |v|
    (define-fun uns ((v Int)) Int (mod v 4294967296))
    (define-fun iabs ((v Int)) Int (ite (< v 0) (- v) v))
    ; SMT-LIB's div and mod are Euclidean (the remainder is never negative): for a positive divisor
    ; they are Ruby's / and % (rounding down); every div and mod here has a positive divisor.
  SMT

  # The 64-bit problem text at another width: the sorts, the extensions and
  # every literal (which must fit the width as a signed number, or as the
  # unsigned 0xffffffff mask).
  def retarget(text, bits)
    return text if bits == 64

    text.gsub('(_ BitVec 64)', "(_ BitVec #{bits})")
        .gsub('(_ sign_extend 32)', "(_ sign_extend #{bits - 32})")
        .gsub('(_ zero_extend 32)', "(_ zero_extend #{bits - 32})")
        .gsub(/#x(\h{16})/) do
          value = Regexp.last_match(1).to_i(16)
          value -= 2**64 if value >= 2**63
          raise "#{value} does not fit #{bits} bits" unless value >= -(2**(bits - 1)) && value < 2**(bits - 1)

          "#b#{(value % (2**bits)).to_s(2).rjust(bits, '0')}"
        end
  end

  # The calls of a function to the proved ones, as terms.
  def add32(x, y) = "(wrap (bvadd #{x} #{y}))"
  def shl32(x, n) = "(wrap (bvshl #{x} #{n}))"
  def mul32(x, y) = "(wrap (bvmul #{x} #{y}))"
  def sub32(x, y) = "(wrap (bvsub #{x} #{y}))"
  def neg32(x) = "(wrap (bvneg #{x}))"
  def u32_lt(x, y) = "(bvult (uns #{x}) (uns #{y}))"
  def u32_ge(x, y) = "(bvuge (uns #{x}) (uns #{y}))"
  def u32_le(x, y) = "(bvule (uns #{x}) (uns #{y}))"
  def u32_shr(x, n) = "(wrap (bvlshr (uns #{x}) #{n}))"
  def u32_div(x, y) = "(wrap (bvudiv (uns #{x}) (uns #{y})))"

  PROBLEMS = []

  # add32: if b >= 0 then (a > MAX - b ? a + MIN + b + MIN : a + b)
  #        else          (a < MIN - b ? a - MIN + b - MIN : a + b)
  PROBLEMS << problem('add32') do
    input :a, :b
    pos = let :pos, '(bvsge b ZERO)', 'Bool'
    lim = step :lim, '(bvsub MAX b)', pos                              # INT_MAX - b
    over = let :over, "(and #{pos} (bvsgt a lim))", 'Bool'
    o1 = step :o1, '(bvadd a MIN)', over                               # a + INT_MIN
    o2 = step :o2, "(bvadd #{o1} b)", over                             # .. + b
    o3 = step :o3, "(bvadd #{o2} MIN)", over                           # .. + INT_MIN
    lim2 = step :lim2, '(bvsub MIN b)', "(not #{pos})"                 # INT_MIN - b
    under = let :under, "(and (not #{pos}) (bvslt a lim2))", 'Bool'
    u1 = step :u1, '(bvsub a MIN)', under                              # a - INT_MIN
    u2 = step :u2, "(bvadd #{u1} b)", under                            # .. + b
    u3 = step :u3, "(bvsub #{u2} MIN)", under                          # .. - INT_MIN
    plain = step :plain, '(bvadd a b)', "(and (not #{over}) (not #{under}))" # a + b
    result = let :result, "(ite #{over} #{o3} (ite #{under} #{u3} #{plain}))"
    claim "(= #{result} (wrap (bvadd a b)))"
  end

  # sub32: b == INT_MIN ? add32(a, INT_MIN) : add32(a, 0 - b)
  PROBLEMS << problem('sub32') do
    input :a, :b
    m = let :m, '(= b MIN)', 'Bool'
    nb = step :nb, '(bvsub ZERO b)', "(not #{m})"                      # 0 - b
    needs "(inr #{nb})", "(not #{m})"
    result = let :result, "(ite #{m} #{add32('a', 'MIN')} #{add32('a', nb)})"
    claim "(= #{result} (wrap (bvsub a b)))"
  end

  # neg32: a == INT_MIN ? INT_MIN : 0 - a
  PROBLEMS << problem('neg32') do
    input :a
    m = let :m, '(= a MIN)', 'Bool'
    n = step :n, '(bvsub ZERO a)', "(not #{m})"
    result = let :result, "(ite #{m} MIN #{n})"
    claim "(= #{result} (wrap (bvneg a)))"
  end

  # shl32 (0 <= n <= 31): return a if n.zero?; low = a & (MAX >> (n - 1));
  # top = 1 << (31 - n); low >= top ? (low - top - top) << n : low << n
  PROBLEMS << problem('shl32') do
    input :a, :n
    pre '(and (bvsle ZERO n) (bvsle n #x000000000000001f))'
    z = let :z, '(= n ZERO)', 'Bool'
    nm1 = step :nm1, '(bvsub n ONE)', "(not #{z})"                     # n - 1
    mask = step :mask, "(bvashr MAX #{nm1})", "(not #{z})"             # INT_MAX >> (n - 1)
    low = step :low, "(bvand a #{mask})", "(not #{z})"
    s = step :s, "(bvsub #{lit(31)} n)", "(not #{z})"                  # 31 - n
    top = step :top, "(bvshl ONE #{s})", "(not #{z})"                  # 1 << (31 - n)
    big = let :big, "(and (not #{z}) (bvsge #{low} #{top}))", 'Bool'
    d1 = step :d1, "(bvsub #{low} #{top})", big
    d2 = step :d2, "(bvsub #{d1} #{top})", big
    r1 = step :r1, "(bvshl #{d2} n)", big
    r2 = step :r2, "(bvshl #{low} n)", "(and (not #{z}) (not #{big}))"
    result = let :result, "(ite #{z} a (ite #{big} #{r1} #{r2}))"
    claim "(= #{result} (wrap (bvshl a n)))"
  end

  # The split of a and b used by mul32 and fixed_mul, and the products, as
  # integers: al = a & 0xffff, ah = a >> 16 (and b alike), blh = bl >> 8,
  # bll = bl & 0xff; x = al * blh, y = al * bll, p1 = ah * bl, p2 = al * bh,
  # hh = ah * bh and ab = a * b are values of their own.
  SPLIT_DECLS = <<~SMT
    (declare-const a Int) (declare-const b Int)
    (assert (inr a)) (assert (inr b))
    (declare-const al Int) (declare-const ah Int) (declare-const bl Int) (declare-const bh Int)
    (assert (= a (+ (* 65536 ah) al))) (assert (and (<= 0 al) (<= al 65535)))
    (assert (= b (+ (* 65536 bh) bl))) (assert (and (<= 0 bl) (<= bl 65535)))
    (declare-const blh Int) (declare-const bll Int)
    (assert (= bl (+ (* 256 blh) bll))) (assert (and (<= 0 bll) (<= bll 255)))
    (declare-const x Int) (declare-const y Int) (declare-const p1 Int) (declare-const p2 Int)
    (declare-const hh Int) (declare-const ab Int)
    ; lemma split: a b = ah bh 2^32 + (ah bl + al bh) 2^16 + al blh 2^8 + al bll
    (assert (= ab (+ (* 4294967296 hh) (* 65536 (+ p1 p2)) (* 256 x) y)))
    ; lemma bounds: the products' ranges from their factors' ranges
    (assert (and (<= 0 x) (<= x 16711425)))
    (assert (and (<= 0 y) (<= y 16711425)))
    (assert (and (<= (- 2147450880) p1) (<= p1 2147385345)))
    (assert (and (<= (- 2147450880) p2) (<= p2 2147385345)))
    (assert (and (<= (- 1073709056) hh) (<= hh 1073741824)))
  SMT

SPLIT_EXACT = '(assert (= x (* al blh))) (assert (= y (* al bll))) (assert (= p1 (* ah bl))) ' \
              '(assert (= p2 (* al bh))) (assert (= hh (* ah bh))) (assert (= ab (* a b)))'

  # The lemmas SPLIT_DECLS takes (on integers with multiplication, QF_NIA),
  # with a = ah 2^16 + al and b = bh 2^16 + blh 2^8 + bll.
  SPLIT_LEMMAS = [
    <<~SMT,
      ; split: the distributive law
      (declare-const ah Int) (declare-const al Int) (declare-const bh Int) (declare-const blh Int) (declare-const bll Int)
      (assert (not (= (* (+ (* 65536 ah) al) (+ (* 65536 bh) (* 256 blh) bll))
                      (+ (* 4294967296 (* ah bh)) (* 65536 (+ (* ah (+ (* 256 blh) bll)) (* al bh)))
                         (* 256 (* al blh)) (* al bll)))))
      (check-sat)
    SMT
    <<~SMT
      ; bounds: 0 <= al <= 65535, 0 <= blh, bll <= 255, -2^15 <= ah, bh <= 2^15 - 1
      (declare-const ah Int) (declare-const al Int) (declare-const bh Int) (declare-const blh Int) (declare-const bll Int)
      (assert (and (<= 0 al) (<= al 65535) (<= 0 blh) (<= blh 255) (<= 0 bll) (<= bll 255)
                   (<= (- 32768) ah) (<= ah 32767) (<= (- 32768) bh) (<= bh 32767)))
      (define-fun bl () Int (+ (* 256 blh) bll))
      (assert (not (and (<= 0 (* al blh)) (<= (* al blh) 16711425)
                        (<= 0 (* al bll)) (<= (* al bll) 16711425)
                        (<= (- 2147450880) (* ah bl)) (<= (* ah bl) 2147385345)
                        (<= (- 2147450880) (* al bh)) (<= (* al bh) 2147385345)
                        (<= (- 1073709056) (* ah bh)) (<= (* ah bh) 1073741824))))
      (check-sat)
    SMT
  ].freeze

  # mul32: al = a & 0xffff; bl = b & 0xffff; ah = a >> 16; bh = b >> 16;
  # x = al * (bl >> 8); y = al * (bl & 0xff);
  # add32(shl32(add32(ah * bl, al * bh), 16), add32(shl32(x, 8), y))
  # (add32 is wrap of the sum, shl32(v, n) wrap of v 2^n, both proved above,
  # their inputs checked in range)
  PROBLEMS << IntProblem.new(
    'mul32',
    decls: <<~SMT,
      #{SPLIT_DECLS}
      (define-fun mid () Int (wrap (+ p1 p2)))
      (define-fun hi () Int (wrap (* 65536 mid)))
      (define-fun xs () Int (wrap (* 256 x)))
      (define-fun lo () Int (wrap (+ xs y)))
      (define-fun result () Int (wrap (+ hi lo)))
    SMT
    claim: '(and (inr al) (inr bl) (inr ah) (inr bh) (inr blh) (inr bll) (inr x) (inr y) (inr p1) (inr p2) ' \
           '(= result (wrap ab)))',
    lemmas: SPLIT_LEMMAS
  )

  # fixed_mul: al, bl, ah, bh, x, y as mul32;
  # low = (x >> 8) + ((((x & 0xff) << 8) + y) >> 16);
  # add32(add32(shl32(ah * bh, 16), add32(ah * bl, al * bh)), low)
  # against C: the product shifted right by 16 (rounding down), cut to 32 bits
  PROBLEMS << IntProblem.new(
    'fixed_mul',
    decls: <<~SMT,
      #{SPLIT_DECLS}
      ; x1 = x >> 8, x0 = x & 0xff
      (declare-const x1 Int) (declare-const x0 Int)
      (assert (= x (+ (* 256 x1) x0))) (assert (and (<= 0 x0) (<= x0 255)))
      (define-fun x0s () Int (* 256 x0))
      (define-fun t () Int (+ x0s y))
      ; t16 = t >> 16
      (declare-const t16 Int) (declare-const tl Int)
      (assert (= t (+ (* 65536 t16) tl))) (assert (and (<= 0 tl) (<= tl 65535)))
      (define-fun low () Int (+ x1 t16))
      (define-fun s1 () Int (wrap (* 65536 hh)))
      (define-fun s2 () Int (wrap (+ p1 p2)))
      (define-fun s3 () Int (wrap (+ s1 s2)))
      (define-fun result () Int (wrap (+ s3 low)))
    SMT
    claim: '(and (inr al) (inr bl) (inr ah) (inr bh) (inr blh) (inr bll) (inr x) (inr y) (inr x1) (inr x0) ' \
           '(inr x0s) (inr t) (inr t16) (inr low) (inr hh) (inr p1) (inr p2) (= result (wrap (div ab 65536))))',
    lemmas: SPLIT_LEMMAS
  )

  # bxor: (a | b) - (a & b), against C's a ^ b
  PROBLEMS << problem('bxor') do
    input :a, :b
    o = step :o, '(bvor a b)'
    n = step :n, '(bvand a b)'
    result = step :result, "(bvsub #{o} #{n})"
    claim "(= #{result} (bvxor a b))"
  end

  # bnot: -1 - a, against C's ~a
  PROBLEMS << problem('bnot') do
    input :a
    result = step :result, '(bvsub (bvneg ONE) a)'
    claim '(= result (bvnot a))'
  end

  # c_abs: value.negative? && value != INT_MIN ? 0 - value : value
  PROBLEMS << problem('c_abs') do
    input :v
    neg = let :neg, '(and (bvslt v ZERO) (not (= v MIN)))', 'Bool'
    n = step :n, '(bvsub ZERO v)', neg
    result = let :result, "(ite #{neg} #{n} v)"
    claim "(= #{result} (cabs v))"
  end

  # c_div: q = num / den; q += 1 if (num % den) != 0 && (num ^ den).negative?
  PROBLEMS << problem('c_div') do
    width 34
    input :num, :den
    pre '(not (= den ZERO))'
    pre '(not (and (= num MIN) (= den (bvneg ONE))))'
    q = step :q, '(rdiv num den)'
    r = step :r, '(rmod num den)'
    x = step :x, '(bvxor num den)'
    up = let :up, "(and (not (= #{r} ZERO)) (bvslt #{x} ZERO))", 'Bool'
    q1 = step :q1, "(bvadd #{q} ONE)", up
    result = let :result, "(ite #{up} #{q1} #{q})"
    claim "(= #{result} (bvsdiv num den))"
  end

  # The four unsigned comparisons: (a ^ INT_MIN) <op> (b ^ INT_MIN)
  PROBLEMS << problem('u32_compare') do
    input :a, :b
    fa = step :fa, '(bvxor a MIN)'
    fb = step :fb, '(bvxor b MIN)'
    claim "(and (= (bvslt #{fa} #{fb}) #{u32_lt('a', 'b')}) (= (bvsle #{fa} #{fb}) #{u32_le('a', 'b')}) " \
          "(= (bvsgt #{fa} #{fb}) (bvugt (uns a) (uns b))) (= (bvsge #{fa} #{fb}) #{u32_ge('a', 'b')}))"
  end

  # u32_shr (0 <= n <= 31): n.zero? ? a : (a >> n) & (INT_MAX >> (n - 1))
  PROBLEMS << problem('u32_shr') do
    input :a, :n
    pre '(and (bvsle ZERO n) (bvsle n #x000000000000001f))'
    z = let :z, '(= n ZERO)', 'Bool'
    s = step :s, '(bvashr a n)', "(not #{z})"
    nm1 = step :nm1, '(bvsub n ONE)', "(not #{z})"
    mask = step :mask, "(bvashr MAX #{nm1})", "(not #{z})"
    r = step :r, "(bvand #{s} #{mask})", "(not #{z})"
    result = let :result, "(ite #{z} a #{r})"
    claim "(= #{result} (wrap (bvlshr (uns a) n)))"
  end

  # u32_to_s: the numbers it prints. a >= 0: a itself. Otherwise
  # q = u32_div(a, 10) and the digit sub32(a, mul32(q, 10)): q is printed by
  # Integer#to_s, so it must be non-negative, the digit in 0..9, and
  # q 10 + digit the unsigned value of a.
  PROBLEMS << problem('u32_to_s') do
    width 34
    input :a
    pre '(bvslt a ZERO)'
    q = let :q, u32_div('a', lit(10))
    d = let :d, sub32('a', mul32(q, lit(10)))
    claim "(and (bvsge #{q} ZERO) (bvsle ZERO #{d}) (bvsle #{d} #{lit(9)}) " \
          "(= (bvadd (bvmul #{q} #{lit(10)}) #{d}) (uns a)))"
  end

# c_mod: num - (den * c_div(num, den)). Its value is C's remainder by definition;
  # the proof is that den * c_div stays in range (|den c_div| <= |num|).
  PROBLEMS << IntProblem.new(
    'c_mod',
    inputs: %i[num den],
    exact: '(assert (= M (div an ad))) (assert (= PM (* M ad)))',
    decls: <<~'SMT',
      ; c_mod: num - (den * c_div(num, den)), c_div being C's division (proved):
      ; with an = |num|, ad = |den|, M = an / ad (rounding down) and PM = M ad,
      ; c_div is -M when the signs differ, else M, and den * c_div is -PM when num < 0, else PM.
      (declare-const num Int) (declare-const den Int)
      (assert (inr num)) (assert (inr den)) (assert (not (= den 0))) (assert (not (and (= num MIN) (= den (- 1)))))
      (define-fun an () Int (iabs num))
      (define-fun ad () Int (iabs den))
      (declare-const M Int) (declare-const PM Int)
      ; lemma floor: 0 <= M, PM <= an < PM + ad (PM = M ad)
      (assert (<= 0 M)) (assert (<= PM an)) (assert (< an (+ PM ad))) (assert (<= 0 PM))
      (define-fun q () Int (ite (not (= (< num 0) (< den 0))) (- M) M))
      ; lemma sign: den * q = (num < 0 ? -PM : PM)
      (define-fun p () Int (ite (< num 0) (- PM) PM))
      (define-fun result () Int (- num p))
    SMT
    claim: <<~'SMT',
      (and (inr p) (inr result) (< (iabs result) ad) (or (= result 0) (= (< result 0) (< num 0))))
    SMT
    lemmas: [
      <<~'SMT',
        ; floor: for an >= 0, ad >= 1, M = an div ad: M >= 0 and M ad <= an < M ad + ad
        (declare-const an Int) (declare-const ad Int)
        (assert (>= an 0)) (assert (>= ad 1))
        (assert (not (and (>= (div an ad) 0) (<= 0 (* (div an ad) ad)) (<= (* (div an ad) ad) an) (< an (+ (* (div an ad) ad) ad)))))
        (check-sat)
      SMT
      <<~'SMT',
        ; sign: den = +-ad, q = +-M by the signs: den q = (num < 0 ? -(M ad) : M ad)
        (declare-const num Int) (declare-const den Int) (declare-const M Int)
        (assert (not (= den 0)))
        (define-fun ad () Int (ite (< den 0) (- den) den))
        (define-fun q () Int (ite (not (= (< num 0) (< den 0))) (- M) M))
        (assert (not (= (* den q) (ite (< num 0) (- (* M ad)) (* M ad)))))
        (check-sat)
      SMT
    ]
  )

# u32_div (b != 0): return u32_lt?(a, b) ? 0 : 1 if b.negative?; return a / b unless a.negative?;
  # q = shl32(u32_shr(a, 1) / b, 1); u32_ge?(sub32(a, mul32(q, b)), b) ? q + 1 : q
  PROBLEMS << IntProblem.new(
    'u32_div',
    inputs: %i[a b],
    exact: '(assert (= F (div a b))) (assert (= PF (* F b))) (assert (= hq (div h b))) (assert (= Ph (* hq b))) (assert (= QB (* q b))) (assert (= KB (* k b)))',
    decls: <<~'SMT',
      ; u32_div (b != 0), with A = uns(a), B = uns(b) the C unsigned values.
      (declare-const a Int) (declare-const b Int)
      (assert (inr a)) (assert (inr b)) (assert (not (= b 0)))
      (define-fun A () Int (uns a))
      (define-fun B () Int (uns b))
      ; b < 0 (B >= 2^31): u32_lt?(a, b) ? 0 : 1
      (define-fun big () Int (ite (< A B) 0 1))
      ; a >= 0 (and b > 0): a / b, rounding down: F with 0 <= F, PF <= a < PF + b (lemma floor, PF = F b)
      (declare-const F Int) (declare-const PF Int)
      (assert (=> (and (> b 0) (>= a 0)) (and (<= 0 F) (<= F PF) (<= 0 PF) (<= PF a) (< a (+ PF b)))))
      ; a < 0 (and b > 0): h = u32_shr(a, 1) = A / 2; hq = h / b: 0 <= hq, Ph <= h < Ph + b (lemma floor, Ph = hq b)
      (define-fun h () Int (div A 2))
      (declare-const hq Int) (declare-const Ph Int)
      (assert (=> (and (> b 0) (< a 0)) (and (<= 0 hq) (<= hq Ph) (<= 0 Ph) (<= Ph h) (< h (+ Ph b)))))
      ; q = shl32(hq, 1) = wrap(2 hq) = 2 hq - 2^32 k
      (define-fun q () Int (wrap (* 2 hq)))
      (define-fun k () Int (ite (>= (* 2 hq) 2147483648) 1 0))
      ; mul32(q, b) = wrap(q b), q b = 2 (hq b) - 2^32 (k b) (lemma distribution): QB = q b, KB = k b
      (declare-const QB Int) (declare-const KB Int)
      (assert (= QB (- (* 2 Ph) (* 4294967296 KB))))
      (define-fun m () Int (wrap QB))
      (define-fun r () Int (wrap (- a m)))
      (define-fun ge () Bool (>= (uns r) B))
      (define-fun q1 () Int (+ q 1))
      (define-fun wide () Int (ite ge q1 q))
      (define-fun result () Int (ite (< b 0) big (ite (>= a 0) F wide)))
      ; the result is the unsigned quotient: R = uns(result), R B <= A < R B + B, R B written out per branch
      (define-fun RB () Int (ite (< b 0) (ite (= big 1) B 0) (ite (>= a 0) PF (+ (* 2 Ph) (ite ge B 0)))))
      (define-fun R () Int (uns result))
      (define-fun Rexp () Int (ite (< b 0) big (ite (>= a 0) F (+ (* 2 hq) (ite ge 1 0)))))
    SMT
    claim: <<~'SMT',
      (and
        (=> (and (> b 0) (>= a 0)) (inr F))
        (=> (and (> b 0) (< a 0)) (and (inr hq) (inr q1)))
        (= R Rexp) (<= RB A) (< A (+ RB B)))
    SMT
    lemmas: [
      <<~'SMT',
        ; floor: for n >= 0, d >= 1, f = n div d: f >= 0, f d <= n < f d + d (Ruby's / on non-negative numbers)
        (declare-const n Int) (declare-const d Int)
        (assert (>= n 0)) (assert (>= d 1))
        (assert (not (and (>= (div n d) 0) (<= (div n d) (* (div n d) d)) (<= (* (div n d) d) n) (< n (+ (* (div n d) d) d)))))
        (check-sat)
      SMT
      <<~'SMT',
        ; distribution: q = 2 hq - 2^32 k gives q b = 2 (hq b) - 2^32 (k b)
        (declare-const hq Int) (declare-const k Int) (declare-const b Int)
        (assert (not (= (* (- (* 2 hq) (* 4294967296 k)) b) (- (* 2 (* hq b)) (* 4294967296 (* k b))))))
        (check-sat)
      SMT
    ]
  )

# slope_div: return SLOPERANGE if u32_lt?(den, 512); ans = u32_div(shl32(num, 3), u32_shr(den, 8));
  # u32_le?(ans, SLOPERANGE) ? ans : SLOPERANGE (u32_div's quotient by u32_div's proof and its floor lemma)
  PROBLEMS << IntProblem.new(
    'slope_div',
    inputs: %i[num den],
    exact: '(assert (= F (div (uns n3) d8))) (assert (= PF (* F d8)))',
    decls: <<~'SMT',
      ; slope_div: return SLOPERANGE if u32_lt?(den, 512);
      ; ans = u32_div(shl32(num, 3), u32_shr(den, 8)); u32_le?(ans, SLOPERANGE) ? ans : SLOPERANGE
      (declare-const num Int) (declare-const den Int)
      (assert (inr num)) (assert (inr den))
      (define-fun small () Bool (< (uns den) 512))
      (define-fun n3 () Int (wrap (* 8 num)))             ; shl32(num, 3)
      (define-fun d8 () Int (div (uns den) 256))          ; u32_shr(den, 8)
      ; u32_div(n3, d8) (proved): the unsigned quotient F, F d8 <= uns(n3) < F d8 + d8 (PF = F d8)
      (declare-const F Int) (declare-const PF Int)
      (assert (=> (not small) (and (<= 0 F) (<= F PF) (<= PF (uns n3)) (< (uns n3) (+ PF d8)))))
      (define-fun ans () Int (wrap F))
      (define-fun result () Int (ite small 2048 (ite (<= (uns ans) 2048) ans 2048)))
      ; C: num, den unsigned; den < 512 ? 2048 : min((num << 3) / (den >> 8), 2048), the shift cut to 32 bits.
      ; ((uns num) * 8) mod 2^32 is uns(n3), and den >> 8 is d8: the same division, so its quotient is F.
      (define-fun cnum () Int (mod (* 8 (uns num)) 4294967296))
      (define-fun ref () Int (ite small 2048 (ite (<= F 2048) F 2048)))
    SMT
    claim: <<~'SMT',
      (and (=> (not small) (and (>= d8 1) (inr d8) (= cnum (uns n3)) (< F 4294967296))) (= result ref))
    SMT
    lemmas: [
      <<~'SMT',
        ; floor: for n >= 0, d >= 1, f = n div d: f >= 0, f d <= n < f d + d (Ruby's / on non-negative numbers)
        (declare-const n Int) (declare-const d Int)
        (assert (>= n 0)) (assert (>= d 1))
        (assert (not (and (>= (div n d) 0) (<= (div n d) (* (div n d) d)) (<= (* (div n d) d) n) (< n (+ (* (div n d) d) d)))))
        (check-sat)
      SMT

    ]
  )

# fixed_div: if (c_abs(a) >> 14) >= c_abs(b): (a ^ b).negative? ? INT_MIN : INT_MAX
  # elsif a > -0x8000 && a < 0x8000: c_div(a << 16, b) else fixed_div_wide(a, b)
  # (excluding INT_MIN / 0, which raises ZeroDivisionError)
  PROBLEMS << IntProblem.new(
    'fixed_div',
    inputs: %i[a b],
    exact: '(assert (=> (not (= b 0)) (= TT (ite (not (= (< a16 0) (< b 0))) (- (div (iabs a16) (iabs b))) (div (iabs a16) (iabs b))))))',
    decls: <<~'SMT',
      ; fixed_div: if (c_abs(a) >> 14) >= c_abs(b): (a ^ b).negative? ? INT_MIN : INT_MAX
      ; elsif a > -0x8000 && a < 0x8000: c_div(a << 16, b) else fixed_div_wide(a, b)
      (declare-const a Int) (declare-const b Int)
      (assert (inr a)) (assert (inr b)) (assert (not (and (= a MIN) (= b 0))))
      (define-fun cabs ((v Int)) Int (ite (= v MIN) MIN (iabs v)))    ; c_abs (proved)
      (define-fun ca14 () Int (div (cabs a) 16384))                  ; >> 14
      (define-fun sat () Bool (>= ca14 (cabs b)))
      (define-fun differ () Bool (not (= (< a 0) (< b 0))))         ; (a ^ b).negative? (lemma xor)
      (define-fun narrow () Bool (and (not sat) (> a (- 32768)) (< a 32768)))
      (define-fun wide () Bool (and (not sat) (not narrow)))
      (define-fun a16 () Int (* 65536 a))
      ; TT: C's (a 2^16) / b toward zero (c_div proved to give it in the narrow way, fixed_div_wide its cut
      ; to 32 bits in the wide way), with |TT| <= |a 2^16| (lemma trunc bound)
      (declare-const TT Int)
      (assert (=> (not (= b 0)) (<= (iabs TT) (iabs a16))))
      (define-fun result () Int (ite sat (ite differ MIN MAX) (ite narrow TT (wrap TT))))
      (define-fun ref () Int (ite sat (ite differ MIN MAX) (wrap TT)))
    SMT
    claim: <<~'SMT',
      (and
        (=> (not sat) (not (= b 0)))
        (=> narrow (and (inr a16) (not (and (= a16 MIN) (= b (- 1)))) (inr TT)))
        (=> wide (not (= b MIN)))
        (= result ref))
    SMT
    lemmas: [
      <<~'SMT',
        ; trunc bound: for b != 0, t = C's x / b (toward zero) = +-(|x| div |b|): |t| <= |x|
        (declare-const x Int) (declare-const b Int)
        (assert (not (= b 0)))
        (define-fun m () Int (div (ite (< x 0) (- x) x) (ite (< b 0) (- b) b)))
        (define-fun t () Int (ite (not (= (< x 0) (< b 0))) (- m) m))
        (assert (not (<= (ite (< t 0) (- t) t) (ite (< x 0) (- x) x))))
        (check-sat)
      SMT
      <<~'SMT',
        ; xor: the sign of a ^ b is set exactly when the signs of a and b differ
        (declare-const a (_ BitVec 32)) (declare-const b (_ BitVec 32))
        (assert (not (= (bvslt (bvxor a b) #x00000000) (not (= (bvslt a #x00000000) (bvslt b #x00000000))))))
        (check-sat)
      SMT
    ]
  )

# fixed_div_wide (b != 0, b != INT_MIN): ua = a.negative? ? neg32(a) : a;
# ub = b.negative? ? 0 - b : b; if ua == INT_MIN: q = INT_MAX / ub,
# r = (INT_MAX % ub) + 1, and if r == ub: q = add32(q, 1), r = 0; else
# q = ua / ub, r = ua % ub. q = shl32(q, 16); for bit 15 down to 0:
# r = shl32(r, 1); if u32_ge?(r, ub): r = sub32(r, ub), q |= 1 << bit.
# a.negative? == b.negative? ? q : neg32(q)
#
# In parts (one problem with the 16 steps unrolled takes over 5 minutes):
# the head (the problem itself) gives Q ub + r0 = |a| with 0 <= r0 < ub, q0
# = wrap(Q), and q16 = shl32(q0, 16) with its low 16 bits clear. A step
# lemma, for each bit k, takes 0 <= r < ub and q in range with bits k and
# below clear, and gives 2 r = (ge ? ub : 0) + r' with 0 <= r' < ub and q' =
# q + (ge ? 2^k : 0) in range with bits below k clear: each step's
# conclusions are the next step's premises, and the head's are the first's.
# The end, from those conclusions (written with b_k in {0, 1} for ge and GU_k
# for b_k ub): size, the quotient Qt = Q 2^16 + sum b_k 2^k has Qt ub <=
# |a| 2^16 < Qt ub + ub (so it is |a| 2^16 / ub rounded down); value, q is
# wrap(Qt); sign, the result is wrap(+-Qt), C's (a 2^16) / b toward zero cut
# to 32 bits.
# The links (lemmas too): size bounds QtUB = 65536 QUB + sum 2^k GU_k, and
# QtUB is Qt ub: by distribution, Qt ub = 65536 (Q ub) + sum 2^k (b_k ub);
# by the bit product, b_k ub is (b_k = 1 ? ub : 0), the step lemmas' GU_k;
# by the head product, Q ub is the head's QUB (P1 = F1 ub, P2 = F2 ub). So
# Qt is |a| 2^16 / ub rounded down, and sign's wrap(+-Qt) is C's quotient.
# value takes q |= 1 << bit as q + 2^bit: the or lemma shows they are equal
# while bits bit and below of q are clear, which the step lemmas carry.
PROBLEMS << IntProblem.new(
  'fixed_div_wide',
  inputs: %i[a b],
  exact: '(assert (=> m (and (= F1 (div MAX ub)) (= P1 (* F1 ub))))) (assert (=> (not m) (and (= F2 (div ua ub)) (= P2 (* F2 ub)))))',
  decls: <<~'SMT',
      (declare-const a Int) (declare-const b Int)
      (assert (inr a)) (assert (inr b)) (assert (not (= b 0))) (assert (not (= b MIN)))
      (define-fun UA () Int (iabs a))
      (define-fun ua () Int (ite (< a 0) (ite (= a MIN) MIN (- a)) a))     ; a.negative? ? neg32(a) : a
      (define-fun ub () Int (ite (< b 0) (- b) b))                          ; b.negative? ? 0 - b : b
      (define-fun m () Bool (= ua MIN))
      ; m: q = INT_MAX / ub (F1; P1 = F1 ub), r = (INT_MAX % ub) + 1 (INT_MAX % ub = INT_MAX - P1)
      (declare-const F1 Int) (declare-const P1 Int)
      (assert (=> m (and (<= 0 F1) (<= F1 P1) (<= P1 MAX) (< MAX (+ P1 ub)))))
      (define-fun mr0 () Int (- MAX P1))
      (define-fun mr () Int (+ mr0 1))
      (define-fun eq () Bool (and m (= mr ub)))                             ; then q = add32(q, 1), r = 0
      ; otherwise: q = ua / ub (F2; P2 = F2 ub), r = ua % ub = ua - P2
      (declare-const F2 Int) (declare-const P2 Int)
      (assert (=> (not m) (and (<= 0 F2) (<= F2 P2) (<= P2 ua) (< ua (+ P2 ub)))))
      (define-fun q0 () Int (ite m (ite eq (wrap (+ F1 1)) F1) F2))
      (define-fun r0 () Int (ite m (ite eq 0 mr) (- ua P2)))
      (define-fun Q () Int (ite m (ite eq (+ F1 1) F1) F2))
      (define-fun QUB () Int (ite m (ite eq (+ P1 ub) P1) P2))
      (define-fun q16 () Int (wrap (* 65536 q0)))                           ; shl32(q, 16)
    SMT
  claim: '(and (inr ub) (=> m (and (inr F1) (inr mr0) (inr mr))) (=> (not m) (and (inr F2) (inr (- ua P2)))) (= (+ QUB r0) UA) (<= 0 r0) (< r0 ub) (= q0 (wrap Q)) (inr q16) (= (mod q16 65536) 0))',
  lemmas: [
    <<~'SMT',
        ; floor: for n >= 0, d >= 1, f = n div d: f >= 0, f d <= n < f d + d (Ruby's / on non-negative numbers)
        (declare-const n Int) (declare-const d Int)
        (assert (>= n 0)) (assert (>= d 1))
        (assert (not (and (>= (div n d) 0) (<= (div n d) (* (div n d) d)) (<= (* (div n d) d) n) (< n (+ (* (div n d) d) d)))))
        (check-sat)
      SMT
    <<~'SMT',
        ; step 0 of the long division (bit 0)
        (declare-const r Int) (declare-const ub Int) (declare-const q Int)
        (assert (and (<= 1 ub) (<= ub MAX)))                 ; |b| for b not INT_MIN, not 0
        (assert (and (<= 0 r) (< r ub)))                     ; the remainder so far
        (assert (inr q)) (assert (= (mod q 2) 0))  ; bits k and below of q are clear
        (define-fun s () Int (wrap (* 2 r)))                 ; shl32(r, 1)
        (define-fun ge () Bool (>= (uns s) ub))              ; u32_ge?(r, ub)
        (define-fun r2 () Int (ite ge (wrap (- s ub)) s))    ; sub32(r, ub)
        (define-fun q2 () Int (ite ge (+ q 1) q))      ; q | (1 << k): bit k is clear, so | is +
        (assert (not (and (inr r) (inr ub)
          (= (* 2 r) (+ (ite ge ub 0) r2)) (<= 0 r2) (< r2 ub)
          (inr q2) (= (mod q2 1) 0))))
        (check-sat)
      SMT
      <<~'SMT',
        ; step 1 of the long division (bit 1)
        (declare-const r Int) (declare-const ub Int) (declare-const q Int)
        (assert (and (<= 1 ub) (<= ub MAX)))                 ; |b| for b not INT_MIN, not 0
        (assert (and (<= 0 r) (< r ub)))                     ; the remainder so far
        (assert (inr q)) (assert (= (mod q 4) 0))  ; bits k and below of q are clear
        (define-fun s () Int (wrap (* 2 r)))                 ; shl32(r, 1)
        (define-fun ge () Bool (>= (uns s) ub))              ; u32_ge?(r, ub)
        (define-fun r2 () Int (ite ge (wrap (- s ub)) s))    ; sub32(r, ub)
        (define-fun q2 () Int (ite ge (+ q 2) q))      ; q | (1 << k): bit k is clear, so | is +
        (assert (not (and (inr r) (inr ub)
          (= (* 2 r) (+ (ite ge ub 0) r2)) (<= 0 r2) (< r2 ub)
          (inr q2) (= (mod q2 2) 0))))
        (check-sat)
      SMT
      <<~'SMT',
        ; step 2 of the long division (bit 2)
        (declare-const r Int) (declare-const ub Int) (declare-const q Int)
        (assert (and (<= 1 ub) (<= ub MAX)))                 ; |b| for b not INT_MIN, not 0
        (assert (and (<= 0 r) (< r ub)))                     ; the remainder so far
        (assert (inr q)) (assert (= (mod q 8) 0))  ; bits k and below of q are clear
        (define-fun s () Int (wrap (* 2 r)))                 ; shl32(r, 1)
        (define-fun ge () Bool (>= (uns s) ub))              ; u32_ge?(r, ub)
        (define-fun r2 () Int (ite ge (wrap (- s ub)) s))    ; sub32(r, ub)
        (define-fun q2 () Int (ite ge (+ q 4) q))      ; q | (1 << k): bit k is clear, so | is +
        (assert (not (and (inr r) (inr ub)
          (= (* 2 r) (+ (ite ge ub 0) r2)) (<= 0 r2) (< r2 ub)
          (inr q2) (= (mod q2 4) 0))))
        (check-sat)
      SMT
      <<~'SMT',
        ; step 3 of the long division (bit 3)
        (declare-const r Int) (declare-const ub Int) (declare-const q Int)
        (assert (and (<= 1 ub) (<= ub MAX)))                 ; |b| for b not INT_MIN, not 0
        (assert (and (<= 0 r) (< r ub)))                     ; the remainder so far
        (assert (inr q)) (assert (= (mod q 16) 0))  ; bits k and below of q are clear
        (define-fun s () Int (wrap (* 2 r)))                 ; shl32(r, 1)
        (define-fun ge () Bool (>= (uns s) ub))              ; u32_ge?(r, ub)
        (define-fun r2 () Int (ite ge (wrap (- s ub)) s))    ; sub32(r, ub)
        (define-fun q2 () Int (ite ge (+ q 8) q))      ; q | (1 << k): bit k is clear, so | is +
        (assert (not (and (inr r) (inr ub)
          (= (* 2 r) (+ (ite ge ub 0) r2)) (<= 0 r2) (< r2 ub)
          (inr q2) (= (mod q2 8) 0))))
        (check-sat)
      SMT
      <<~'SMT',
        ; step 4 of the long division (bit 4)
        (declare-const r Int) (declare-const ub Int) (declare-const q Int)
        (assert (and (<= 1 ub) (<= ub MAX)))                 ; |b| for b not INT_MIN, not 0
        (assert (and (<= 0 r) (< r ub)))                     ; the remainder so far
        (assert (inr q)) (assert (= (mod q 32) 0))  ; bits k and below of q are clear
        (define-fun s () Int (wrap (* 2 r)))                 ; shl32(r, 1)
        (define-fun ge () Bool (>= (uns s) ub))              ; u32_ge?(r, ub)
        (define-fun r2 () Int (ite ge (wrap (- s ub)) s))    ; sub32(r, ub)
        (define-fun q2 () Int (ite ge (+ q 16) q))      ; q | (1 << k): bit k is clear, so | is +
        (assert (not (and (inr r) (inr ub)
          (= (* 2 r) (+ (ite ge ub 0) r2)) (<= 0 r2) (< r2 ub)
          (inr q2) (= (mod q2 16) 0))))
        (check-sat)
      SMT
      <<~'SMT',
        ; step 5 of the long division (bit 5)
        (declare-const r Int) (declare-const ub Int) (declare-const q Int)
        (assert (and (<= 1 ub) (<= ub MAX)))                 ; |b| for b not INT_MIN, not 0
        (assert (and (<= 0 r) (< r ub)))                     ; the remainder so far
        (assert (inr q)) (assert (= (mod q 64) 0))  ; bits k and below of q are clear
        (define-fun s () Int (wrap (* 2 r)))                 ; shl32(r, 1)
        (define-fun ge () Bool (>= (uns s) ub))              ; u32_ge?(r, ub)
        (define-fun r2 () Int (ite ge (wrap (- s ub)) s))    ; sub32(r, ub)
        (define-fun q2 () Int (ite ge (+ q 32) q))      ; q | (1 << k): bit k is clear, so | is +
        (assert (not (and (inr r) (inr ub)
          (= (* 2 r) (+ (ite ge ub 0) r2)) (<= 0 r2) (< r2 ub)
          (inr q2) (= (mod q2 32) 0))))
        (check-sat)
      SMT
      <<~'SMT',
        ; step 6 of the long division (bit 6)
        (declare-const r Int) (declare-const ub Int) (declare-const q Int)
        (assert (and (<= 1 ub) (<= ub MAX)))                 ; |b| for b not INT_MIN, not 0
        (assert (and (<= 0 r) (< r ub)))                     ; the remainder so far
        (assert (inr q)) (assert (= (mod q 128) 0))  ; bits k and below of q are clear
        (define-fun s () Int (wrap (* 2 r)))                 ; shl32(r, 1)
        (define-fun ge () Bool (>= (uns s) ub))              ; u32_ge?(r, ub)
        (define-fun r2 () Int (ite ge (wrap (- s ub)) s))    ; sub32(r, ub)
        (define-fun q2 () Int (ite ge (+ q 64) q))      ; q | (1 << k): bit k is clear, so | is +
        (assert (not (and (inr r) (inr ub)
          (= (* 2 r) (+ (ite ge ub 0) r2)) (<= 0 r2) (< r2 ub)
          (inr q2) (= (mod q2 64) 0))))
        (check-sat)
      SMT
      <<~'SMT',
        ; step 7 of the long division (bit 7)
        (declare-const r Int) (declare-const ub Int) (declare-const q Int)
        (assert (and (<= 1 ub) (<= ub MAX)))                 ; |b| for b not INT_MIN, not 0
        (assert (and (<= 0 r) (< r ub)))                     ; the remainder so far
        (assert (inr q)) (assert (= (mod q 256) 0))  ; bits k and below of q are clear
        (define-fun s () Int (wrap (* 2 r)))                 ; shl32(r, 1)
        (define-fun ge () Bool (>= (uns s) ub))              ; u32_ge?(r, ub)
        (define-fun r2 () Int (ite ge (wrap (- s ub)) s))    ; sub32(r, ub)
        (define-fun q2 () Int (ite ge (+ q 128) q))      ; q | (1 << k): bit k is clear, so | is +
        (assert (not (and (inr r) (inr ub)
          (= (* 2 r) (+ (ite ge ub 0) r2)) (<= 0 r2) (< r2 ub)
          (inr q2) (= (mod q2 128) 0))))
        (check-sat)
      SMT
      <<~'SMT',
        ; step 8 of the long division (bit 8)
        (declare-const r Int) (declare-const ub Int) (declare-const q Int)
        (assert (and (<= 1 ub) (<= ub MAX)))                 ; |b| for b not INT_MIN, not 0
        (assert (and (<= 0 r) (< r ub)))                     ; the remainder so far
        (assert (inr q)) (assert (= (mod q 512) 0))  ; bits k and below of q are clear
        (define-fun s () Int (wrap (* 2 r)))                 ; shl32(r, 1)
        (define-fun ge () Bool (>= (uns s) ub))              ; u32_ge?(r, ub)
        (define-fun r2 () Int (ite ge (wrap (- s ub)) s))    ; sub32(r, ub)
        (define-fun q2 () Int (ite ge (+ q 256) q))      ; q | (1 << k): bit k is clear, so | is +
        (assert (not (and (inr r) (inr ub)
          (= (* 2 r) (+ (ite ge ub 0) r2)) (<= 0 r2) (< r2 ub)
          (inr q2) (= (mod q2 256) 0))))
        (check-sat)
      SMT
      <<~'SMT',
        ; step 9 of the long division (bit 9)
        (declare-const r Int) (declare-const ub Int) (declare-const q Int)
        (assert (and (<= 1 ub) (<= ub MAX)))                 ; |b| for b not INT_MIN, not 0
        (assert (and (<= 0 r) (< r ub)))                     ; the remainder so far
        (assert (inr q)) (assert (= (mod q 1024) 0))  ; bits k and below of q are clear
        (define-fun s () Int (wrap (* 2 r)))                 ; shl32(r, 1)
        (define-fun ge () Bool (>= (uns s) ub))              ; u32_ge?(r, ub)
        (define-fun r2 () Int (ite ge (wrap (- s ub)) s))    ; sub32(r, ub)
        (define-fun q2 () Int (ite ge (+ q 512) q))      ; q | (1 << k): bit k is clear, so | is +
        (assert (not (and (inr r) (inr ub)
          (= (* 2 r) (+ (ite ge ub 0) r2)) (<= 0 r2) (< r2 ub)
          (inr q2) (= (mod q2 512) 0))))
        (check-sat)
      SMT
      <<~'SMT',
        ; step 10 of the long division (bit 10)
        (declare-const r Int) (declare-const ub Int) (declare-const q Int)
        (assert (and (<= 1 ub) (<= ub MAX)))                 ; |b| for b not INT_MIN, not 0
        (assert (and (<= 0 r) (< r ub)))                     ; the remainder so far
        (assert (inr q)) (assert (= (mod q 2048) 0))  ; bits k and below of q are clear
        (define-fun s () Int (wrap (* 2 r)))                 ; shl32(r, 1)
        (define-fun ge () Bool (>= (uns s) ub))              ; u32_ge?(r, ub)
        (define-fun r2 () Int (ite ge (wrap (- s ub)) s))    ; sub32(r, ub)
        (define-fun q2 () Int (ite ge (+ q 1024) q))      ; q | (1 << k): bit k is clear, so | is +
        (assert (not (and (inr r) (inr ub)
          (= (* 2 r) (+ (ite ge ub 0) r2)) (<= 0 r2) (< r2 ub)
          (inr q2) (= (mod q2 1024) 0))))
        (check-sat)
      SMT
      <<~'SMT',
        ; step 11 of the long division (bit 11)
        (declare-const r Int) (declare-const ub Int) (declare-const q Int)
        (assert (and (<= 1 ub) (<= ub MAX)))                 ; |b| for b not INT_MIN, not 0
        (assert (and (<= 0 r) (< r ub)))                     ; the remainder so far
        (assert (inr q)) (assert (= (mod q 4096) 0))  ; bits k and below of q are clear
        (define-fun s () Int (wrap (* 2 r)))                 ; shl32(r, 1)
        (define-fun ge () Bool (>= (uns s) ub))              ; u32_ge?(r, ub)
        (define-fun r2 () Int (ite ge (wrap (- s ub)) s))    ; sub32(r, ub)
        (define-fun q2 () Int (ite ge (+ q 2048) q))      ; q | (1 << k): bit k is clear, so | is +
        (assert (not (and (inr r) (inr ub)
          (= (* 2 r) (+ (ite ge ub 0) r2)) (<= 0 r2) (< r2 ub)
          (inr q2) (= (mod q2 2048) 0))))
        (check-sat)
      SMT
      <<~'SMT',
        ; step 12 of the long division (bit 12)
        (declare-const r Int) (declare-const ub Int) (declare-const q Int)
        (assert (and (<= 1 ub) (<= ub MAX)))                 ; |b| for b not INT_MIN, not 0
        (assert (and (<= 0 r) (< r ub)))                     ; the remainder so far
        (assert (inr q)) (assert (= (mod q 8192) 0))  ; bits k and below of q are clear
        (define-fun s () Int (wrap (* 2 r)))                 ; shl32(r, 1)
        (define-fun ge () Bool (>= (uns s) ub))              ; u32_ge?(r, ub)
        (define-fun r2 () Int (ite ge (wrap (- s ub)) s))    ; sub32(r, ub)
        (define-fun q2 () Int (ite ge (+ q 4096) q))      ; q | (1 << k): bit k is clear, so | is +
        (assert (not (and (inr r) (inr ub)
          (= (* 2 r) (+ (ite ge ub 0) r2)) (<= 0 r2) (< r2 ub)
          (inr q2) (= (mod q2 4096) 0))))
        (check-sat)
      SMT
      <<~'SMT',
        ; step 13 of the long division (bit 13)
        (declare-const r Int) (declare-const ub Int) (declare-const q Int)
        (assert (and (<= 1 ub) (<= ub MAX)))                 ; |b| for b not INT_MIN, not 0
        (assert (and (<= 0 r) (< r ub)))                     ; the remainder so far
        (assert (inr q)) (assert (= (mod q 16384) 0))  ; bits k and below of q are clear
        (define-fun s () Int (wrap (* 2 r)))                 ; shl32(r, 1)
        (define-fun ge () Bool (>= (uns s) ub))              ; u32_ge?(r, ub)
        (define-fun r2 () Int (ite ge (wrap (- s ub)) s))    ; sub32(r, ub)
        (define-fun q2 () Int (ite ge (+ q 8192) q))      ; q | (1 << k): bit k is clear, so | is +
        (assert (not (and (inr r) (inr ub)
          (= (* 2 r) (+ (ite ge ub 0) r2)) (<= 0 r2) (< r2 ub)
          (inr q2) (= (mod q2 8192) 0))))
        (check-sat)
      SMT
      <<~'SMT',
        ; step 14 of the long division (bit 14)
        (declare-const r Int) (declare-const ub Int) (declare-const q Int)
        (assert (and (<= 1 ub) (<= ub MAX)))                 ; |b| for b not INT_MIN, not 0
        (assert (and (<= 0 r) (< r ub)))                     ; the remainder so far
        (assert (inr q)) (assert (= (mod q 32768) 0))  ; bits k and below of q are clear
        (define-fun s () Int (wrap (* 2 r)))                 ; shl32(r, 1)
        (define-fun ge () Bool (>= (uns s) ub))              ; u32_ge?(r, ub)
        (define-fun r2 () Int (ite ge (wrap (- s ub)) s))    ; sub32(r, ub)
        (define-fun q2 () Int (ite ge (+ q 16384) q))      ; q | (1 << k): bit k is clear, so | is +
        (assert (not (and (inr r) (inr ub)
          (= (* 2 r) (+ (ite ge ub 0) r2)) (<= 0 r2) (< r2 ub)
          (inr q2) (= (mod q2 16384) 0))))
        (check-sat)
      SMT
      <<~'SMT',
        ; step 15 of the long division (bit 15)
        (declare-const r Int) (declare-const ub Int) (declare-const q Int)
        (assert (and (<= 1 ub) (<= ub MAX)))                 ; |b| for b not INT_MIN, not 0
        (assert (and (<= 0 r) (< r ub)))                     ; the remainder so far
        (assert (inr q)) (assert (= (mod q 65536) 0))  ; bits k and below of q are clear
        (define-fun s () Int (wrap (* 2 r)))                 ; shl32(r, 1)
        (define-fun ge () Bool (>= (uns s) ub))              ; u32_ge?(r, ub)
        (define-fun r2 () Int (ite ge (wrap (- s ub)) s))    ; sub32(r, ub)
        (define-fun q2 () Int (ite ge (+ q 32768) q))      ; q | (1 << k): bit k is clear, so | is +
        (assert (not (and (inr r) (inr ub)
          (= (* 2 r) (+ (ite ge ub 0) r2)) (<= 0 r2) (< r2 ub)
          (inr q2) (= (mod q2 32768) 0))))
        (check-sat)
      SMT
      <<~'SMT',
        ; the end: size
        (declare-const a Int) (declare-const b Int)
        (assert (inr a)) (assert (inr b)) (assert (not (= b 0))) (assert (not (= b MIN)))
        (define-fun UA () Int (iabs a))
        (define-fun ua () Int (ite (< a 0) (ite (= a MIN) MIN (- a)) a))     ; a.negative? ? neg32(a) : a
        (define-fun ub () Int (ite (< b 0) (- b) b))                          ; b.negative? ? 0 - b : b
        (define-fun m () Bool (= ua MIN))
        ; m: q = INT_MAX / ub (F1; P1 = F1 ub), r = (INT_MAX % ub) + 1 (INT_MAX % ub = INT_MAX - P1)
        (declare-const F1 Int) (declare-const P1 Int)
        (assert (=> m (and (<= 0 F1) (<= F1 P1) (<= P1 MAX) (< MAX (+ P1 ub)))))
        (define-fun mr0 () Int (- MAX P1))
        (define-fun mr () Int (+ mr0 1))
        (define-fun eq () Bool (and m (= mr ub)))                             ; then q = add32(q, 1), r = 0
        ; otherwise: q = ua / ub (F2; P2 = F2 ub), r = ua % ub = ua - P2
        (declare-const F2 Int) (declare-const P2 Int)
        (assert (=> (not m) (and (<= 0 F2) (<= F2 P2) (<= P2 ua) (< ua (+ P2 ub)))))
        (define-fun q0 () Int (ite m (ite eq (wrap (+ F1 1)) F1) F2))
        (define-fun r0 () Int (ite m (ite eq 0 mr) (- ua P2)))
        (define-fun Q () Int (ite m (ite eq (+ F1 1) F1) F2))
        (define-fun QUB () Int (ite m (ite eq (+ P1 ub) P1) P2))
        (define-fun q16 () Int (wrap (* 65536 q0)))                           ; shl32(q, 16)
        (assert (and (inr ub) (= (+ QUB r0) UA) (<= 0 r0) (< r0 ub) (= q0 (wrap Q)) (inr q16) (= (mod q16 65536) 0)))   ; head
        (declare-const b15 Int) (declare-const GU15 Int) (declare-const rb15 Int)
        (assert (and (<= 0 b15) (<= b15 1)))
        (assert (and (= (* 2 r0) (+ GU15 rb15)) (<= 0 rb15) (< rb15 ub)))   ; step 15
        (declare-const b14 Int) (declare-const GU14 Int) (declare-const rb14 Int)
        (assert (and (<= 0 b14) (<= b14 1)))
        (assert (and (= (* 2 rb15) (+ GU14 rb14)) (<= 0 rb14) (< rb14 ub)))   ; step 14
        (declare-const b13 Int) (declare-const GU13 Int) (declare-const rb13 Int)
        (assert (and (<= 0 b13) (<= b13 1)))
        (assert (and (= (* 2 rb14) (+ GU13 rb13)) (<= 0 rb13) (< rb13 ub)))   ; step 13
        (declare-const b12 Int) (declare-const GU12 Int) (declare-const rb12 Int)
        (assert (and (<= 0 b12) (<= b12 1)))
        (assert (and (= (* 2 rb13) (+ GU12 rb12)) (<= 0 rb12) (< rb12 ub)))   ; step 12
        (declare-const b11 Int) (declare-const GU11 Int) (declare-const rb11 Int)
        (assert (and (<= 0 b11) (<= b11 1)))
        (assert (and (= (* 2 rb12) (+ GU11 rb11)) (<= 0 rb11) (< rb11 ub)))   ; step 11
        (declare-const b10 Int) (declare-const GU10 Int) (declare-const rb10 Int)
        (assert (and (<= 0 b10) (<= b10 1)))
        (assert (and (= (* 2 rb11) (+ GU10 rb10)) (<= 0 rb10) (< rb10 ub)))   ; step 10
        (declare-const b9 Int) (declare-const GU9 Int) (declare-const rb9 Int)
        (assert (and (<= 0 b9) (<= b9 1)))
        (assert (and (= (* 2 rb10) (+ GU9 rb9)) (<= 0 rb9) (< rb9 ub)))   ; step 9
        (declare-const b8 Int) (declare-const GU8 Int) (declare-const rb8 Int)
        (assert (and (<= 0 b8) (<= b8 1)))
        (assert (and (= (* 2 rb9) (+ GU8 rb8)) (<= 0 rb8) (< rb8 ub)))   ; step 8
        (declare-const b7 Int) (declare-const GU7 Int) (declare-const rb7 Int)
        (assert (and (<= 0 b7) (<= b7 1)))
        (assert (and (= (* 2 rb8) (+ GU7 rb7)) (<= 0 rb7) (< rb7 ub)))   ; step 7
        (declare-const b6 Int) (declare-const GU6 Int) (declare-const rb6 Int)
        (assert (and (<= 0 b6) (<= b6 1)))
        (assert (and (= (* 2 rb7) (+ GU6 rb6)) (<= 0 rb6) (< rb6 ub)))   ; step 6
        (declare-const b5 Int) (declare-const GU5 Int) (declare-const rb5 Int)
        (assert (and (<= 0 b5) (<= b5 1)))
        (assert (and (= (* 2 rb6) (+ GU5 rb5)) (<= 0 rb5) (< rb5 ub)))   ; step 5
        (declare-const b4 Int) (declare-const GU4 Int) (declare-const rb4 Int)
        (assert (and (<= 0 b4) (<= b4 1)))
        (assert (and (= (* 2 rb5) (+ GU4 rb4)) (<= 0 rb4) (< rb4 ub)))   ; step 4
        (declare-const b3 Int) (declare-const GU3 Int) (declare-const rb3 Int)
        (assert (and (<= 0 b3) (<= b3 1)))
        (assert (and (= (* 2 rb4) (+ GU3 rb3)) (<= 0 rb3) (< rb3 ub)))   ; step 3
        (declare-const b2 Int) (declare-const GU2 Int) (declare-const rb2 Int)
        (assert (and (<= 0 b2) (<= b2 1)))
        (assert (and (= (* 2 rb3) (+ GU2 rb2)) (<= 0 rb2) (< rb2 ub)))   ; step 2
        (declare-const b1 Int) (declare-const GU1 Int) (declare-const rb1 Int)
        (assert (and (<= 0 b1) (<= b1 1)))
        (assert (and (= (* 2 rb2) (+ GU1 rb1)) (<= 0 rb1) (< rb1 ub)))   ; step 1
        (declare-const b0 Int) (declare-const GU0 Int) (declare-const rb0 Int)
        (assert (and (<= 0 b0) (<= b0 1)))
        (assert (and (= (* 2 rb1) (+ GU0 rb0)) (<= 0 rb0) (< rb0 ub)))   ; step 0
        (define-fun L () Int (+ (* 1 b0) (* 2 b1) (* 4 b2) (* 8 b3) (* 16 b4) (* 32 b5) (* 64 b6) (* 128 b7) (* 256 b8) (* 512 b9) (* 1024 b10) (* 2048 b11) (* 4096 b12) (* 8192 b13) (* 16384 b14) (* 32768 b15)))
        (define-fun Qt () Int (+ (* 65536 Q) L))
        (define-fun QtUB () Int (+ (* 65536 QUB) (* 1 GU0) (* 2 GU1) (* 4 GU2) (* 8 GU3) (* 16 GU4) (* 32 GU5) (* 64 GU6) (* 128 GU7) (* 256 GU8) (* 512 GU9) (* 1024 GU10) (* 2048 GU11) (* 4096 GU12) (* 8192 GU13) (* 16384 GU14) (* 32768 GU15)))
        (declare-const qb0 Int)
        (assert (not (and (<= QtUB (* 65536 UA)) (< (* 65536 UA) (+ QtUB ub)))))
        (check-sat)
      SMT
      <<~'SMT',
        ; the end: value
        (declare-const a Int) (declare-const b Int)
        (assert (inr a)) (assert (inr b)) (assert (not (= b 0))) (assert (not (= b MIN)))
        (define-fun UA () Int (iabs a))
        (define-fun ua () Int (ite (< a 0) (ite (= a MIN) MIN (- a)) a))     ; a.negative? ? neg32(a) : a
        (define-fun ub () Int (ite (< b 0) (- b) b))                          ; b.negative? ? 0 - b : b
        (define-fun m () Bool (= ua MIN))
        ; m: q = INT_MAX / ub (F1; P1 = F1 ub), r = (INT_MAX % ub) + 1 (INT_MAX % ub = INT_MAX - P1)
        (declare-const F1 Int) (declare-const P1 Int)
        (assert (=> m (and (<= 0 F1) (<= F1 P1) (<= P1 MAX) (< MAX (+ P1 ub)))))
        (define-fun mr0 () Int (- MAX P1))
        (define-fun mr () Int (+ mr0 1))
        (define-fun eq () Bool (and m (= mr ub)))                             ; then q = add32(q, 1), r = 0
        ; otherwise: q = ua / ub (F2; P2 = F2 ub), r = ua % ub = ua - P2
        (declare-const F2 Int) (declare-const P2 Int)
        (assert (=> (not m) (and (<= 0 F2) (<= F2 P2) (<= P2 ua) (< ua (+ P2 ub)))))
        (define-fun q0 () Int (ite m (ite eq (wrap (+ F1 1)) F1) F2))
        (define-fun r0 () Int (ite m (ite eq 0 mr) (- ua P2)))
        (define-fun Q () Int (ite m (ite eq (+ F1 1) F1) F2))
        (define-fun QUB () Int (ite m (ite eq (+ P1 ub) P1) P2))
        (define-fun q16 () Int (wrap (* 65536 q0)))                           ; shl32(q, 16)
        (assert (and (inr ub) (= (+ QUB r0) UA) (<= 0 r0) (< r0 ub) (= q0 (wrap Q)) (inr q16) (= (mod q16 65536) 0)))   ; head
        (declare-const b15 Int) (declare-const GU15 Int) (declare-const rb15 Int)
        (assert (and (<= 0 b15) (<= b15 1)))
        (declare-const b14 Int) (declare-const GU14 Int) (declare-const rb14 Int)
        (assert (and (<= 0 b14) (<= b14 1)))
        (declare-const b13 Int) (declare-const GU13 Int) (declare-const rb13 Int)
        (assert (and (<= 0 b13) (<= b13 1)))
        (declare-const b12 Int) (declare-const GU12 Int) (declare-const rb12 Int)
        (assert (and (<= 0 b12) (<= b12 1)))
        (declare-const b11 Int) (declare-const GU11 Int) (declare-const rb11 Int)
        (assert (and (<= 0 b11) (<= b11 1)))
        (declare-const b10 Int) (declare-const GU10 Int) (declare-const rb10 Int)
        (assert (and (<= 0 b10) (<= b10 1)))
        (declare-const b9 Int) (declare-const GU9 Int) (declare-const rb9 Int)
        (assert (and (<= 0 b9) (<= b9 1)))
        (declare-const b8 Int) (declare-const GU8 Int) (declare-const rb8 Int)
        (assert (and (<= 0 b8) (<= b8 1)))
        (declare-const b7 Int) (declare-const GU7 Int) (declare-const rb7 Int)
        (assert (and (<= 0 b7) (<= b7 1)))
        (declare-const b6 Int) (declare-const GU6 Int) (declare-const rb6 Int)
        (assert (and (<= 0 b6) (<= b6 1)))
        (declare-const b5 Int) (declare-const GU5 Int) (declare-const rb5 Int)
        (assert (and (<= 0 b5) (<= b5 1)))
        (declare-const b4 Int) (declare-const GU4 Int) (declare-const rb4 Int)
        (assert (and (<= 0 b4) (<= b4 1)))
        (declare-const b3 Int) (declare-const GU3 Int) (declare-const rb3 Int)
        (assert (and (<= 0 b3) (<= b3 1)))
        (declare-const b2 Int) (declare-const GU2 Int) (declare-const rb2 Int)
        (assert (and (<= 0 b2) (<= b2 1)))
        (declare-const b1 Int) (declare-const GU1 Int) (declare-const rb1 Int)
        (assert (and (<= 0 b1) (<= b1 1)))
        (declare-const b0 Int) (declare-const GU0 Int) (declare-const rb0 Int)
        (assert (and (<= 0 b0) (<= b0 1)))
        (define-fun L () Int (+ (* 1 b0) (* 2 b1) (* 4 b2) (* 8 b3) (* 16 b4) (* 32 b5) (* 64 b6) (* 128 b7) (* 256 b8) (* 512 b9) (* 1024 b10) (* 2048 b11) (* 4096 b12) (* 8192 b13) (* 16384 b14) (* 32768 b15)))
        (define-fun Qt () Int (+ (* 65536 Q) L))
        (define-fun QtUB () Int (+ (* 65536 QUB) (* 1 GU0) (* 2 GU1) (* 4 GU2) (* 8 GU3) (* 16 GU4) (* 32 GU5) (* 64 GU6) (* 128 GU7) (* 256 GU8) (* 512 GU9) (* 1024 GU10) (* 2048 GU11) (* 4096 GU12) (* 8192 GU13) (* 16384 GU14) (* 32768 GU15)))
        (declare-const qb0 Int)
        (assert (= qb0 (+ q16 L)))   ; the steps add b_k 2^k to q16
        (assert (not (= qb0 (wrap Qt))))
        (check-sat)
      SMT
      <<~'SMT',
        ; the end: sign
        (declare-const a Int) (declare-const b Int)
        (assert (inr a)) (assert (inr b)) (assert (not (= b 0))) (assert (not (= b MIN)))
        (define-fun UA () Int (iabs a))
        (define-fun ua () Int (ite (< a 0) (ite (= a MIN) MIN (- a)) a))     ; a.negative? ? neg32(a) : a
        (define-fun ub () Int (ite (< b 0) (- b) b))                          ; b.negative? ? 0 - b : b
        (define-fun m () Bool (= ua MIN))
        ; m: q = INT_MAX / ub (F1; P1 = F1 ub), r = (INT_MAX % ub) + 1 (INT_MAX % ub = INT_MAX - P1)
        (declare-const F1 Int) (declare-const P1 Int)
        (assert (=> m (and (<= 0 F1) (<= F1 P1) (<= P1 MAX) (< MAX (+ P1 ub)))))
        (define-fun mr0 () Int (- MAX P1))
        (define-fun mr () Int (+ mr0 1))
        (define-fun eq () Bool (and m (= mr ub)))                             ; then q = add32(q, 1), r = 0
        ; otherwise: q = ua / ub (F2; P2 = F2 ub), r = ua % ub = ua - P2
        (declare-const F2 Int) (declare-const P2 Int)
        (assert (=> (not m) (and (<= 0 F2) (<= F2 P2) (<= P2 ua) (< ua (+ P2 ub)))))
        (define-fun q0 () Int (ite m (ite eq (wrap (+ F1 1)) F1) F2))
        (define-fun r0 () Int (ite m (ite eq 0 mr) (- ua P2)))
        (define-fun Q () Int (ite m (ite eq (+ F1 1) F1) F2))
        (define-fun QUB () Int (ite m (ite eq (+ P1 ub) P1) P2))
        (define-fun q16 () Int (wrap (* 65536 q0)))                           ; shl32(q, 16)
        (assert (and (inr ub) (= (+ QUB r0) UA) (<= 0 r0) (< r0 ub) (= q0 (wrap Q)) (inr q16) (= (mod q16 65536) 0)))   ; head
        (declare-const b15 Int) (declare-const GU15 Int) (declare-const rb15 Int)
        (assert (and (<= 0 b15) (<= b15 1)))
        (declare-const b14 Int) (declare-const GU14 Int) (declare-const rb14 Int)
        (assert (and (<= 0 b14) (<= b14 1)))
        (declare-const b13 Int) (declare-const GU13 Int) (declare-const rb13 Int)
        (assert (and (<= 0 b13) (<= b13 1)))
        (declare-const b12 Int) (declare-const GU12 Int) (declare-const rb12 Int)
        (assert (and (<= 0 b12) (<= b12 1)))
        (declare-const b11 Int) (declare-const GU11 Int) (declare-const rb11 Int)
        (assert (and (<= 0 b11) (<= b11 1)))
        (declare-const b10 Int) (declare-const GU10 Int) (declare-const rb10 Int)
        (assert (and (<= 0 b10) (<= b10 1)))
        (declare-const b9 Int) (declare-const GU9 Int) (declare-const rb9 Int)
        (assert (and (<= 0 b9) (<= b9 1)))
        (declare-const b8 Int) (declare-const GU8 Int) (declare-const rb8 Int)
        (assert (and (<= 0 b8) (<= b8 1)))
        (declare-const b7 Int) (declare-const GU7 Int) (declare-const rb7 Int)
        (assert (and (<= 0 b7) (<= b7 1)))
        (declare-const b6 Int) (declare-const GU6 Int) (declare-const rb6 Int)
        (assert (and (<= 0 b6) (<= b6 1)))
        (declare-const b5 Int) (declare-const GU5 Int) (declare-const rb5 Int)
        (assert (and (<= 0 b5) (<= b5 1)))
        (declare-const b4 Int) (declare-const GU4 Int) (declare-const rb4 Int)
        (assert (and (<= 0 b4) (<= b4 1)))
        (declare-const b3 Int) (declare-const GU3 Int) (declare-const rb3 Int)
        (assert (and (<= 0 b3) (<= b3 1)))
        (declare-const b2 Int) (declare-const GU2 Int) (declare-const rb2 Int)
        (assert (and (<= 0 b2) (<= b2 1)))
        (declare-const b1 Int) (declare-const GU1 Int) (declare-const rb1 Int)
        (assert (and (<= 0 b1) (<= b1 1)))
        (declare-const b0 Int) (declare-const GU0 Int) (declare-const rb0 Int)
        (assert (and (<= 0 b0) (<= b0 1)))
        (define-fun L () Int (+ (* 1 b0) (* 2 b1) (* 4 b2) (* 8 b3) (* 16 b4) (* 32 b5) (* 64 b6) (* 128 b7) (* 256 b8) (* 512 b9) (* 1024 b10) (* 2048 b11) (* 4096 b12) (* 8192 b13) (* 16384 b14) (* 32768 b15)))
        (define-fun Qt () Int (+ (* 65536 Q) L))
        (define-fun QtUB () Int (+ (* 65536 QUB) (* 1 GU0) (* 2 GU1) (* 4 GU2) (* 8 GU3) (* 16 GU4) (* 32 GU5) (* 64 GU6) (* 128 GU7) (* 256 GU8) (* 512 GU9) (* 1024 GU10) (* 2048 GU11) (* 4096 GU12) (* 8192 GU13) (* 16384 GU14) (* 32768 GU15)))
        (declare-const qb0 Int)
        (assert (= qb0 (wrap Qt)))   ; by the value part
        (define-fun result () Int (ite (= (< a 0) (< b 0)) qb0 (ite (= qb0 MIN) MIN (- qb0))))   ; same signs ? q : neg32(q)
        (assert (not (= result (wrap (ite (= (< a 0) (< b 0)) Qt (- Qt))))))
        (check-sat)
      SMT
    <<~'SMT',
      ; or: q | 2^k is q + 2^k when bits k and below of q are clear (k = 0..15), on 32 bits
      (declare-const q (_ BitVec 32))
      (assert (not (and (=> (= (bvand q #x00000001) #x00000000) (= (bvor q #x00000001) (bvadd q #x00000001))) (=> (= (bvand q #x00000003) #x00000000) (= (bvor q #x00000002) (bvadd q #x00000002))) (=> (= (bvand q #x00000007) #x00000000) (= (bvor q #x00000004) (bvadd q #x00000004))) (=> (= (bvand q #x0000000f) #x00000000) (= (bvor q #x00000008) (bvadd q #x00000008))) (=> (= (bvand q #x0000001f) #x00000000) (= (bvor q #x00000010) (bvadd q #x00000010))) (=> (= (bvand q #x0000003f) #x00000000) (= (bvor q #x00000020) (bvadd q #x00000020))) (=> (= (bvand q #x0000007f) #x00000000) (= (bvor q #x00000040) (bvadd q #x00000040))) (=> (= (bvand q #x000000ff) #x00000000) (= (bvor q #x00000080) (bvadd q #x00000080))) (=> (= (bvand q #x000001ff) #x00000000) (= (bvor q #x00000100) (bvadd q #x00000100))) (=> (= (bvand q #x000003ff) #x00000000) (= (bvor q #x00000200) (bvadd q #x00000200))) (=> (= (bvand q #x000007ff) #x00000000) (= (bvor q #x00000400) (bvadd q #x00000400))) (=> (= (bvand q #x00000fff) #x00000000) (= (bvor q #x00000800) (bvadd q #x00000800))) (=> (= (bvand q #x00001fff) #x00000000) (= (bvor q #x00001000) (bvadd q #x00001000))) (=> (= (bvand q #x00003fff) #x00000000) (= (bvor q #x00002000) (bvadd q #x00002000))) (=> (= (bvand q #x00007fff) #x00000000) (= (bvor q #x00004000) (bvadd q #x00004000))) (=> (= (bvand q #x0000ffff) #x00000000) (= (bvor q #x00008000) (bvadd q #x00008000))))))
      (check-sat)
    SMT
    <<~'SMT',
      ; link: distribution, Qt ub = 65536 (Q ub) + sum 2^k (b_k ub)
      (declare-const Q Int)(declare-const ub Int)
      (declare-const b0 Int)
      (declare-const b1 Int)
      (declare-const b2 Int)
      (declare-const b3 Int)
      (declare-const b4 Int)
      (declare-const b5 Int)
      (declare-const b6 Int)
      (declare-const b7 Int)
      (declare-const b8 Int)
      (declare-const b9 Int)
      (declare-const b10 Int)
      (declare-const b11 Int)
      (declare-const b12 Int)
      (declare-const b13 Int)
      (declare-const b14 Int)
      (declare-const b15 Int)
      (assert (not (= (* (+ (* 65536 Q) (* 1 b0) (* 2 b1) (* 4 b2) (* 8 b3) (* 16 b4) (* 32 b5) (* 64 b6) (* 128 b7) (* 256 b8) (* 512 b9) (* 1024 b10) (* 2048 b11) (* 4096 b12) (* 8192 b13) (* 16384 b14) (* 32768 b15) ) ub) (+ (* 65536 (* Q ub)) (* 1 (* b0 ub)) (* 2 (* b1 ub)) (* 4 (* b2 ub)) (* 8 (* b3 ub)) (* 16 (* b4 ub)) (* 32 (* b5 ub)) (* 64 (* b6 ub)) (* 128 (* b7 ub)) (* 256 (* b8 ub)) (* 512 (* b9 ub)) (* 1024 (* b10 ub)) (* 2048 (* b11 ub)) (* 4096 (* b12 ub)) (* 8192 (* b13 ub)) (* 16384 (* b14 ub)) (* 32768 (* b15 ub)) ))))(check-sat)
    SMT
    <<~'SMT',
      ; bit product: for b in {0, 1}, b ub is (b = 1 ? ub : 0)
      (declare-const b Int) (declare-const ub Int)
      (assert (and (<= 0 b) (<= b 1)))
      (assert (not (= (* b ub) (ite (= b 1) ub 0))))
      (check-sat)
    SMT
    <<~'SMT',
      ; head product: with P1 = F1 ub and P2 = F2 ub, the head's QUB is Q ub
      (declare-const ub Int) (declare-const m Bool) (declare-const eq Bool)
      (declare-const F1 Int) (declare-const F2 Int) (declare-const P1 Int) (declare-const P2 Int)
      (assert (= P1 (* F1 ub))) (assert (= P2 (* F2 ub)))
      (define-fun Q () Int (ite m (ite eq (+ F1 1) F1) F2))
      (define-fun QUB () Int (ite m (ite eq (+ P1 ub) P1) P2))
      (assert (not (= QUB (* Q ub))))
      (check-sat)
    SMT
  ]
)

  def z3(text)
    IO.popen(['z3', '-smt2', "-T:#{ENV.fetch('Z3_TIMEOUT', '600')}", '-in'], 'r+') do |io|
      io.write(text)
      io.close_write
      io.read
    end.strip
  end

  # The problem as Z3 reads it: the prelude and the problem, at its width.
  def text(prob, smt)
    prob.kind == :int ? INT_PRELUDE + smt : retarget(PRELUDE + smt, prob.width)
  end

  # The inputs of a case that breaks the proof, as signed decimal numbers.
  def counterexample(prob)
    names = prob.inputs.join(' ')
    exact = prob.kind == :int ? "#{prob.exact}\n" : ''
    out = z3(text(prob, prob.smt.sub("(check-sat)\n(pop)", "#{exact}(check-sat)\n(get-value (#{names}))\n(pop)")))
    out.scan(/\((\w+) (#b[01]+|#x\h+|\(- \d+\)|\d+)\)/).map do |name, value|
      number = case value
               when /\A#b/ then value[2..].to_i(2) - (value[2] == '1' ? 2**(value.size - 2) : 0)
               when /\A#x/ then value[2..].to_i(16) - (value[2].to_i(16) >= 8 ? 2**((value.size - 2) * 4) : 0)
               when /\A\(- / then -value[/\d+/].to_i
               else value.to_i
               end
      "#{name} = #{number}"
    end.join(', ')
  end
  
  # --evaluate: checks the models above against the Ruby functions of lib/int32.rb
  # (what the proofs cannot see: whether a model is the code). For edge and
  # random inputs, Z3 computes the model's result (with the products' exact
  # definitions for the integer problems) and it must be what the Ruby
  # function returns. fixed_div_wide, proved in parts, is evaluated on its
  # transcription with the 16 steps unrolled (too slow for a proof, quick on
  # numbers): FIXED_DIV_WIDE_MODEL.
  FIXED_DIV_WIDE_MODEL = <<~'SMT'
    ; fixed_div_wide (b != 0, b != INT_MIN)
    (declare-const a Int) (declare-const b Int)
    (assert (inr a)) (assert (inr b)) (assert (not (= b 0))) (assert (not (= b MIN)))
    (define-fun UA () Int (iabs a))                         ; |a|, 2^31 for INT_MIN
    (define-fun ua () Int (ite (< a 0) (ite (= a MIN) MIN (- a)) a))   ; a.negative? ? neg32(a) : a
    (define-fun ub () Int (ite (< b 0) (- b) b))            ; b.negative? ? 0 - b : b
    (define-fun m () Bool (= ua MIN))
    ; m: q = INT_MAX / ub (F1, P1 = F1 ub), r = (INT_MAX % ub) + 1, and if r == ub: q = add32(q, 1), r = 0
    (declare-const F1 Int) (declare-const P1 Int)
    (assert (=> m (and (<= 0 F1) (<= F1 P1) (<= P1 MAX) (< MAX (+ P1 ub)))))
    (define-fun mr () Int (+ (- MAX P1) 1))
    (define-fun eq () Bool (and m (= mr ub)))
    ; otherwise: q = ua / ub (F2, P2 = F2 ub), r = ua % ub
    (declare-const F2 Int) (declare-const P2 Int)
    (assert (=> (not m) (and (<= 0 F2) (<= F2 P2) (<= P2 ua) (< ua (+ P2 ub)))))
    (define-fun q0 () Int (ite m (ite eq (wrap (+ F1 1)) F1) F2))
    (define-fun r0 () Int (ite m (ite eq 0 mr) (- ua P2)))
    ; the head as integers: Q ub = QUB, QUB + r0 = UA
    (define-fun Q () Int (ite m (ite eq (+ F1 1) F1) F2))
    (define-fun QUB () Int (ite m (ite eq (+ P1 ub) P1) P2))
    (define-fun q16 () Int (wrap (* 65536 q0)))            ; shl32(q, 16)
    (define-fun sb15 () Int (wrap (* 2 r0)))                  ; r = shl32(r, 1)
    (define-fun ge15 () Bool (>= (uns sb15) ub))            ; u32_ge?(r, ub)
    (define-fun rb15 () Int (ite ge15 (wrap (- sb15 ub)) sb15))   ; r = sub32(r, ub)
    (define-fun qb15 () Int (ite ge15 (+ q16 32768) q16))         ; q |= 1 << bit
    (define-fun sb14 () Int (wrap (* 2 rb15)))                  ; r = shl32(r, 1)
    (define-fun ge14 () Bool (>= (uns sb14) ub))            ; u32_ge?(r, ub)
    (define-fun rb14 () Int (ite ge14 (wrap (- sb14 ub)) sb14))   ; r = sub32(r, ub)
    (define-fun qb14 () Int (ite ge14 (+ qb15 16384) qb15))         ; q |= 1 << bit
    (define-fun sb13 () Int (wrap (* 2 rb14)))                  ; r = shl32(r, 1)
    (define-fun ge13 () Bool (>= (uns sb13) ub))            ; u32_ge?(r, ub)
    (define-fun rb13 () Int (ite ge13 (wrap (- sb13 ub)) sb13))   ; r = sub32(r, ub)
    (define-fun qb13 () Int (ite ge13 (+ qb14 8192) qb14))         ; q |= 1 << bit
    (define-fun sb12 () Int (wrap (* 2 rb13)))                  ; r = shl32(r, 1)
    (define-fun ge12 () Bool (>= (uns sb12) ub))            ; u32_ge?(r, ub)
    (define-fun rb12 () Int (ite ge12 (wrap (- sb12 ub)) sb12))   ; r = sub32(r, ub)
    (define-fun qb12 () Int (ite ge12 (+ qb13 4096) qb13))         ; q |= 1 << bit
    (define-fun sb11 () Int (wrap (* 2 rb12)))                  ; r = shl32(r, 1)
    (define-fun ge11 () Bool (>= (uns sb11) ub))            ; u32_ge?(r, ub)
    (define-fun rb11 () Int (ite ge11 (wrap (- sb11 ub)) sb11))   ; r = sub32(r, ub)
    (define-fun qb11 () Int (ite ge11 (+ qb12 2048) qb12))         ; q |= 1 << bit
    (define-fun sb10 () Int (wrap (* 2 rb11)))                  ; r = shl32(r, 1)
    (define-fun ge10 () Bool (>= (uns sb10) ub))            ; u32_ge?(r, ub)
    (define-fun rb10 () Int (ite ge10 (wrap (- sb10 ub)) sb10))   ; r = sub32(r, ub)
    (define-fun qb10 () Int (ite ge10 (+ qb11 1024) qb11))         ; q |= 1 << bit
    (define-fun sb9 () Int (wrap (* 2 rb10)))                  ; r = shl32(r, 1)
    (define-fun ge9 () Bool (>= (uns sb9) ub))            ; u32_ge?(r, ub)
    (define-fun rb9 () Int (ite ge9 (wrap (- sb9 ub)) sb9))   ; r = sub32(r, ub)
    (define-fun qb9 () Int (ite ge9 (+ qb10 512) qb10))         ; q |= 1 << bit
    (define-fun sb8 () Int (wrap (* 2 rb9)))                  ; r = shl32(r, 1)
    (define-fun ge8 () Bool (>= (uns sb8) ub))            ; u32_ge?(r, ub)
    (define-fun rb8 () Int (ite ge8 (wrap (- sb8 ub)) sb8))   ; r = sub32(r, ub)
    (define-fun qb8 () Int (ite ge8 (+ qb9 256) qb9))         ; q |= 1 << bit
    (define-fun sb7 () Int (wrap (* 2 rb8)))                  ; r = shl32(r, 1)
    (define-fun ge7 () Bool (>= (uns sb7) ub))            ; u32_ge?(r, ub)
    (define-fun rb7 () Int (ite ge7 (wrap (- sb7 ub)) sb7))   ; r = sub32(r, ub)
    (define-fun qb7 () Int (ite ge7 (+ qb8 128) qb8))         ; q |= 1 << bit
    (define-fun sb6 () Int (wrap (* 2 rb7)))                  ; r = shl32(r, 1)
    (define-fun ge6 () Bool (>= (uns sb6) ub))            ; u32_ge?(r, ub)
    (define-fun rb6 () Int (ite ge6 (wrap (- sb6 ub)) sb6))   ; r = sub32(r, ub)
    (define-fun qb6 () Int (ite ge6 (+ qb7 64) qb7))         ; q |= 1 << bit
    (define-fun sb5 () Int (wrap (* 2 rb6)))                  ; r = shl32(r, 1)
    (define-fun ge5 () Bool (>= (uns sb5) ub))            ; u32_ge?(r, ub)
    (define-fun rb5 () Int (ite ge5 (wrap (- sb5 ub)) sb5))   ; r = sub32(r, ub)
    (define-fun qb5 () Int (ite ge5 (+ qb6 32) qb6))         ; q |= 1 << bit
    (define-fun sb4 () Int (wrap (* 2 rb5)))                  ; r = shl32(r, 1)
    (define-fun ge4 () Bool (>= (uns sb4) ub))            ; u32_ge?(r, ub)
    (define-fun rb4 () Int (ite ge4 (wrap (- sb4 ub)) sb4))   ; r = sub32(r, ub)
    (define-fun qb4 () Int (ite ge4 (+ qb5 16) qb5))         ; q |= 1 << bit
    (define-fun sb3 () Int (wrap (* 2 rb4)))                  ; r = shl32(r, 1)
    (define-fun ge3 () Bool (>= (uns sb3) ub))            ; u32_ge?(r, ub)
    (define-fun rb3 () Int (ite ge3 (wrap (- sb3 ub)) sb3))   ; r = sub32(r, ub)
    (define-fun qb3 () Int (ite ge3 (+ qb4 8) qb4))         ; q |= 1 << bit
    (define-fun sb2 () Int (wrap (* 2 rb3)))                  ; r = shl32(r, 1)
    (define-fun ge2 () Bool (>= (uns sb2) ub))            ; u32_ge?(r, ub)
    (define-fun rb2 () Int (ite ge2 (wrap (- sb2 ub)) sb2))   ; r = sub32(r, ub)
    (define-fun qb2 () Int (ite ge2 (+ qb3 4) qb3))         ; q |= 1 << bit
    (define-fun sb1 () Int (wrap (* 2 rb2)))                  ; r = shl32(r, 1)
    (define-fun ge1 () Bool (>= (uns sb1) ub))            ; u32_ge?(r, ub)
    (define-fun rb1 () Int (ite ge1 (wrap (- sb1 ub)) sb1))   ; r = sub32(r, ub)
    (define-fun qb1 () Int (ite ge1 (+ qb2 2) qb2))         ; q |= 1 << bit
    (define-fun sb0 () Int (wrap (* 2 rb1)))                  ; r = shl32(r, 1)
    (define-fun ge0 () Bool (>= (uns sb0) ub))            ; u32_ge?(r, ub)
    (define-fun rb0 () Int (ite ge0 (wrap (- sb0 ub)) sb0))   ; r = sub32(r, ub)
    (define-fun qb0 () Int (ite ge0 (+ qb1 1) qb1))         ; q |= 1 << bit
    (define-fun L () Int (+ (ite ge15 32768 0) (ite ge14 16384 0) (ite ge13 8192 0) (ite ge12 4096 0) (ite ge11 2048 0) (ite ge10 1024 0) (ite ge9 512 0) (ite ge8 256 0) (ite ge7 128 0) (ite ge6 64 0) (ite ge5 32 0) (ite ge4 16 0) (ite ge3 8 0) (ite ge2 4 0) (ite ge1 2 0) (ite ge0 1 0)))
    (define-fun LUB () Int (+ (ite ge0 (* 1 ub) 0) (ite ge1 (* 2 ub) 0) (ite ge2 (* 4 ub) 0) (ite ge3 (* 8 ub) 0) (ite ge4 (* 16 ub) 0) (ite ge5 (* 32 ub) 0) (ite ge6 (* 64 ub) 0) (ite ge7 (* 128 ub) 0) (ite ge8 (* 256 ub) 0) (ite ge9 (* 512 ub) 0) (ite ge10 (* 1024 ub) 0) (ite ge11 (* 2048 ub) 0) (ite ge12 (* 4096 ub) 0) (ite ge13 (* 8192 ub) 0) (ite ge14 (* 16384 ub) 0) (ite ge15 (* 32768 ub) 0)))
    (define-fun Qt () Int (+ (* 65536 Q) L))
    (define-fun QtUB () Int (+ (* 65536 QUB) LUB))         ; Qt ub, by the pieces
    (define-fun result () Int (ite (= (< a 0) (< b 0)) qb0 (ite (= qb0 MIN) MIN (- qb0))))   ; same signs ? q : neg32(q)
    ; C: (a 2^16) / b toward zero = +-(UA 2^16 / ub, rounding down); Qt is that quotient: Qt ub <= UA 2^16 < Qt ub + ub

  SMT

  def evaluation_inputs(kind)
    edges = (0..31).flat_map { |k| [2**k, -(2**k)].flat_map { |p| [p - 1, p, p + 1] } }
    edges += [0, -2**31, (2**31) - 1, 0xffff, 0x8000, -0x8000, 0x10000, 0xff, 0x100, 10, -10, 512, 511]
    edges = edges.select { |v| v >= -2**31 && v < 2**31 }.uniq
    random = Random.new(20_261_118)
    rand32 = -> { random.rand((-2**31)..((2**31) - 1)) }
    case kind
    when :one then (edges + Array.new(100) { rand32.call }).map { |a| [a] }
    when :shift then (edges.first(40) + Array.new(30) { rand32.call }).flat_map { |a| [0, 1, 3, 8, 15, 16, 30, 31].map { |n| [a, n] } }
    else (edges.sample(60, random: random).product(edges.sample(20, random: random)) +
          Array.new(300) { [rand32.call, rand32.call] } + Array.new(100) { [random.rand(-0x40000..0x40000), random.rand(-0x40000..0x40000)] })
    end
  end

  # name => [inputs, the model's terms, the Ruby values, kind of inputs]
  def evaluations
    {
      'add32' => [%i[a b], %w[result], ->(a, b) { [add32(a, b)] }, :two],
      'sub32' => [%i[a b], %w[result], ->(a, b) { [sub32(a, b)] }, :two],
      'neg32' => [%i[a], %w[result], ->(a) { [neg32(a)] }, :one],
      'shl32' => [%i[a n], %w[result], ->(a, n) { [shl32(a, n)] }, :shift],
      'mul32' => [%i[a b], %w[result], ->(a, b) { [mul32(a, b)] }, :two],
      'fixed_mul' => [%i[a b], %w[result], ->(a, b) { [fixed_mul(a, b)] }, :two],
      'bxor' => [%i[a b], %w[result], ->(a, b) { [bxor(a, b)] }, :two],
      'bnot' => [%i[a], %w[result], ->(a) { [bnot(a)] }, :one],
      'c_abs' => [%i[v], %w[result], ->(a) { [c_abs(a)] }, :one],
      'c_div' => [%i[num den], %w[result], ->(a, b) { [c_div(a, b)] }, :two],
      'u32_compare' => [%i[a b], ['(bvslt fa fb)', '(bvsle fa fb)', '(bvsgt fa fb)', '(bvsge fa fb)'],
                        ->(a, b) { [u32_lt?(a, b), u32_le?(a, b), u32_gt?(a, b), u32_ge?(a, b)] }, :two],
      'u32_shr' => [%i[a n], %w[result], ->(a, n) { [u32_shr(a, n)] }, :shift],
      'u32_to_s' => [%i[a], %w[q d], ->(a) { q = u32_div(a, 10); [q, sub32(a, mul32(q, 10))] }, :one],
      'c_mod' => [%i[num den], %w[result], ->(a, b) { [c_mod(a, b)] }, :two],
      'u32_div' => [%i[a b], %w[result], ->(a, b) { [u32_div(a, b)] }, :two],
      'slope_div' => [%i[num den], %w[result], ->(a, b) { [slope_div(a, b)] }, :two],
      'fixed_div' => [%i[a b], %w[result], ->(a, b) { [fixed_div(a, b)] }, :two],
      'fixed_div_wide' => [%i[a b], %w[result], ->(a, b) { [fixed_div_wide(a, b)] }, :two]
    }
  end

  def value_of(text)
    case text
    when 'true' then true
    when 'false' then false
    when /\A#b/ then text[2..].to_i(2) - (text[2] == '1' ? 2**(text.size - 2) : 0)
    when /\A#x/ then text[2..].to_i(16) - (text[2].to_i(16) >= 8 ? 2**((text.size - 2) * 4) : 0)
    when /\A\(- (\d+)\)\z/ then -Regexp.last_match(1).to_i
    else text.to_i
    end
  end

  # The checks of one function: one z3 for all its inputs, each case between
  # push and pop, the answers split at an echoed marker.
  def evaluate_one(prob)
    inputs, terms, ruby, kind = evaluations.fetch(prob.name)
    body = if prob.name == 'fixed_div_wide' then INT_PRELUDE + FIXED_DIV_WIDE_MODEL + prob.exact
           elsif prob.kind == :int then INT_PRELUDE + prob.decls + prob.exact
           else retarget(PRELUDE + prob.body, prob.width)
           end
    cases = evaluation_inputs(kind)
    script = cases.map do |args|
      fixes = inputs.zip(args).map do |n, x|
        prob.kind == :int ? "(assert (= #{n} #{x.negative? ? "(- #{-x})" : x}))" : "(assert (= #{n} #{lit(x)}))"
      end.join("\n")
      fixes = retarget(fixes, prob.width) if prob.kind == :bv
      "(push)\n#{fixes}\n(check-sat)\n(get-value (#{terms.join(' ')}))\n(pop)\n(echo \"ENDCASE\")\n"
    end.join
    # Through a file: z3 answers while it reads, so writing all the cases to its
    # pipe first would wait on its full output pipe.
    answers = Tempfile.create(["int32_eval_#{prob.name}", '.smt2']) do |file|
      file.write("#{body}\n#{script}")
      file.flush
      IO.popen(['z3', '-smt2', "-T:#{ENV.fetch('Z3_TIMEOUT', '600')}", file.path], &:read)
    end.split('ENDCASE').map(&:strip).first(cases.size)
    checked = skipped = 0
    bad = cases.zip(answers).filter_map do |args, out|
      if out.nil? || !out.start_with?('sat', 'unsat')
        next [args, :no_answer, out.to_s[0, 80]]
      elsif out.start_with?('unsat') # a precondition excludes these inputs
        skipped += 1
        next
      end
      got = out.sub(/\Asat\s*/, '').scan(/\(((?:\([^()]*\)|[^()])+?) ((?:#[bx]\h+|\(- \d+\)|-?\d+|true|false))\)/)
               .map { |_, val| value_of(val) }
      want = Object.new.instance_exec(*args, &ruby) # lib/int32.rb's functions, not the term builders above
      checked += 1
      [args, got, want] unless got == want
    end
    [checked, skipped, bad]
  end

  def evaluate(names)
    require_relative '../lib/int32'
    require 'etc'
    require 'tempfile'
    $stdout.sync = true
    chosen = names.empty? ? PROBLEMS : PROBLEMS.select { |p| names.include?(p.name) }
    queue = Queue.new
    chosen.each { |p| queue << p }
    results = {}
    lock = Mutex.new
    workers = Array.new([Etc.nprocessors, chosen.size].min) do
      Thread.new do
        while (prob = queue.pop(true) rescue nil)
          started = Time.now
          checked, skipped, bad = evaluate_one(prob)
          lock.synchronize do
            results[prob.name] = bad.empty? && checked.positive?
            puts format('%-15s %4d inputs checked, %3d excluded by the precondition, %d differ (%.1f s)%s', prob.name, checked,
                        skipped, bad.size, Time.now - started, bad.empty? ? '' : ": #{bad.first(3).inspect}")
          end
        end
      end
    end
    workers.each(&:join)
    failed = chosen.reject { |p| results[p.name] }
    puts failed.empty? ? "all #{chosen.size} models are the code on every input checked" : "DIFFER: #{failed.map(&:name).join(', ')}"
    failed.empty?
  end

  # A lemma without its negated claim: its premises alone, which must have a
  # solution (else the lemma would hold for nothing).
  def premises_only(lemma)
    i = lemma.rindex('(assert (not ') or raise 'a lemma without a negated claim'
    j = lemma.index('(check-sat)', i) or raise 'a lemma without check-sat'
    lemma[0...i] + lemma[j..]
  end
  
  def run(names)
    $stdout.sync = true
    chosen = names.empty? ? PROBLEMS : PROBLEMS.select { |p| names.include?(p.name) }
    failed = chosen.reject do |prob|
      started = Time.now
      out = z3(text(prob, prob.smt))
      seconds = Time.now - started
      vacuity = z3(text(prob, prob.vacuity_smt))
      lemmas = prob.kind == :int ? prob.lemmas.map { |l| z3(INT_PRELUDE + l) } : []
      lemma_premises = prob.kind == :int ? prob.lemmas.map { |l| z3(INT_PRELUDE + premises_only(l)) } : []
      how = if prob.kind == :int
              "integers, #{lemmas.size} lemmas #{lemmas.tally.map { |k, n| "#{k} #{n}" }.join(', ')}, " \
              "their premises #{lemma_premises.tally.map { |k, n| "#{k} #{n}" }.join(', ')}"
            else
              "#{prob.width}-bit vectors"
            end
      puts format('%-15s %-8s %8.1f s   (premises %s; %s)', prob.name, out, seconds, vacuity, how)
      puts "  counterexample: #{counterexample(prob)}" if out == 'sat'
      out == 'unsat' && vacuity == 'sat' && lemmas.all?('unsat') && lemma_premises.all?('sat')
    end
    puts failed.empty? ? "all #{chosen.size} proved" : "NOT PROVED: #{failed.map(&:name).join(', ')}"
    failed.empty?
  end
end

if $PROGRAM_NAME == __FILE__
  ok = ARGV.first == '--evaluate' ? Int32Proof.evaluate(ARGV.drop(1)) : Int32Proof.run(ARGV)
  exit(ok ? 0 : 1)
end
