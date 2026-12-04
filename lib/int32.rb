# frozen_string_literal: true

# C's 32-bit integer arithmetic (int, unsigned int and 16.16 fixed point)
# for a Ruby runtime whose integers are 32-bit: a result out of
# [-2^31, 2^31 - 1] stops the program there, where Ruby would make it a big
# integer. Every function takes and returns integers in that range, and no
# value computed on the way leaves it. The runtime has no modules, no ^, ~
# or unary minus: hence top-level methods on Object, bxor, bnot and 0 - x.
class Object
  FRACBITS = 16
  FRACUNIT = 1 << FRACBITS

  INT_MAX = 2_147_483_647
  # Written from INT_MAX: the literal -2_147_483_648 is 2^31 negated, and
  # 2^31 does not fit 32 bits (mrbc loads it with OP_LOADL as a big integer);
  # 0 - rather than unary minus, which is a method call (-@) the runtime has not.
  INT_MIN = 0 - INT_MAX - 1

  # Binary angles: a turn is 2^32 (an angle is an unsigned int), and a table
  # of FINEANGLES entries is indexed by angle >> ANGLETOFINESHIFT.
  FINEANGLES = 8192
  FINEMASK = FINEANGLES - 1
  ANGLETOFINESHIFT = 19
  ANG45 = 0x20000000
  ANG90 = 0x40000000
  # An angle is unsigned; its 32 bits are held as the signed int of the
  # same bits (see "C 32-bit int arithmetic" below), so the angles of half a
  # turn and more are negative: ANG180 is 0x80000000, ANG270 0xc0000000,
  # ANG_MAX 0xffffffff.
  ANG180 = INT_MIN
  ANG270 = -0x40000000
  ANG_MAX = -1
  ANG1 = ANG45 / 45
  ANG60 = 0x2aaaaaaa # C ANG180 / 3, an unsigned division
  SLOPERANGE = 2048
  SLOPEBITS = 11
  DBITS = FRACBITS - SLOPEBITS

  # C's 32-bit int arithmetic on Ruby integers that never leave the 32-bit
  # range (the runtime's integers are 32-bit and it stops when a result
  # leaves the range; Ruby integers do not wrap). Every value is a C int:
  # an Integer in [INT_MIN, INT_MAX], the bits of a C unsigned int being
  # the same bits read as signed (as Java does with int). The comment of
  # each function gives the range of every intermediate value, for inputs
  # in that range; tools/proof.rb has Z3 check the same for all inputs.

  # a + b, wrapping. b >= 0: a + b > INT_MAX exactly when a > INT_MAX - b
  # (INT_MAX - b in [0, INT_MAX]); then a >= 1, a + INT_MIN in [INT_MIN, -1],
  # + b gives a + b - 2^31 in [0, 2^31 - 2], + INT_MIN gives a + b - 2^32.
  # b < 0: a + b < INT_MIN exactly when a < INT_MIN - b (in [INT_MIN + 1, 0]);
  # then a <= -1, a - INT_MIN in [0, INT_MAX], + b gives a + b + 2^31 in
  # [INT_MIN, -1], - INT_MIN gives a + b + 2^32.
  def add32(a, b)
    if b >= 0
      a > INT_MAX - b ? a + INT_MIN + b + INT_MIN : a + b
    else
      a < INT_MIN - b ? a - INT_MIN + b - INT_MIN : a + b
    end
  end

  # a - b, wrapping: a + (-b), where -INT_MIN wraps to INT_MIN.
  def sub32(a, b)
    b == INT_MIN ? add32(a, INT_MIN) : add32(a, 0 - b)
  end

  # -a, wrapping (-INT_MIN is INT_MIN).
  def neg32(a)
    a == INT_MIN ? INT_MIN : 0 - a
  end

  # a ^ b (the runtime has | and & but not ^). a | b and a & b are in range,
  # and their difference is a ^ b (the bits set in exactly one of them).
  def bxor(a, b)
    (a | b) - (a & b)
  end

  # ~a (the runtime has no ~): -1 - a, in range for every int.
  def bnot(a)
    -1 - a
  end

  # a << n for 0 <= n <= 31, the bits shifted past bit 31 dropped. n >= 1:
  # INT_MAX >> (n - 1) is 2^(32 - n) - 1, so low (the 32 - n bits that stay)
  # is in [0, 2^(32 - n) - 1]; top = 2^(31 - n) <= 2^30 is the bit that
  # becomes bit 31. low >= top: low - 2 top in [-2^(31 - n), -1], shifted in
  # [INT_MIN, -2^n]. low < top: low << n in [0, 2^31 - 2^n].
  def shl32(a, n)
    return a if n == 0

    low = a & (INT_MAX >> (n - 1))
    top = 1 << (31 - n)
    low >= top ? (low - top - top) << n : low << n
  end

  # a * b, wrapping (the low 32 bits of the product). With a = ah 2^16 + al
  # (ah = a >> 16 in [-2^15, 2^15 - 1], al = a & 0xffff in [0, 2^16 - 1])
  # and b alike, a b = ah bh 2^32 + (ah bl + al bh) 2^16 + al bl, and modulo
  # 2^32 the first term goes. ah bl and al bh are in [-2^31 + 2^15, 2^31 - 2^16
  # - 2^15 + 1]; their sum wraps (add32), which keeps it modulo 2^32, so
  # modulo 2^16 too, which is all shl32(.., 16) keeps. al bl, up to 2^32,
  # is x 2^8 + y with x = al (bl >> 8) and y = al (bl & 0xff), both in
  # [0, 255 (2^16 - 1)].
  def mul32(a, b)
    al = a & 0xffff
    bl = b & 0xffff
    ah = a >> 16
    bh = b >> 16
    x = al * (bl >> 8)
    y = al * (bl & 0xff)
    add32(shl32(add32(ah * bl, al * bh), 16), add32(shl32(x, 8), y))
  end

  # 16.16 fixed-point product: the 64-bit product shifted right by 16 (rounding
  # down), cut to 32 bits. With the split of mul32, a b >> 16 is
  # ah bh 2^16 + (ah bl + al bh) + floor(al bl / 2^16): the first two terms are
  # integers already. ah bh is in [-2^30 + 2^15, 2^30]. al bl = x 2^8 + y as in
  # mul32; with x = x1 2^8 + x0 (x1 = x >> 8 <= 2^16 - 2, x0 = x & 0xff),
  # floor(al bl / 2^16) = x1 + floor((x0 2^8 + y) / 2^16), x0 2^8 + y being
  # below 2^24 + 2^16. The sum is taken modulo 2^32 (add32), as the cut does.
  def fixed_mul(a, b)
    al = a & 0xffff
    bl = b & 0xffff
    ah = a >> 16
    bh = b >> 16
    x = al * (bl >> 8)
    y = al * (bl & 0xff)
    low = (x >> 8) + ((((x & 0xff) << 8) + y) >> 16)
    add32(add32(shl32(ah * bh, 16), add32(ah * bl, al * bh)), low)
  end

  # 16.16 fixed-point quotient, as C code commonly writes it: saturates when the quotient would
  # not fit (by the same test as C, with abs(INT_MIN) = INT_MIN), otherwise
  # ((int64) a << 16) / b, rounded toward zero, cut to 32 bits.
  def fixed_div(a, b)
    if (c_abs(a) >> 14) >= c_abs(b)
      (bxor(a, b)) < 0 ? INT_MIN : INT_MAX
    elsif a > -0x8000 && a < 0x8000
      # a << 16 is in [-2^31 + 2^16, 2^31 - 2^16]
      c_div(a << FRACBITS, b)
    else
      fixed_div_wide(a, b)
    end
  end

  # (a 2^16) / b rounded toward zero, modulo 2^32, for b not INT_MIN (true
  # past fixed_div's test) and b not zero. ua and ub are the magnitudes as C
  # unsigned ints (ua = 2^31 for a = INT_MIN, by neg32), ub < 2^31. The
  # quotient of ua 2^16 by ub is (ua / ub) 2^16 + (r 2^16) / ub with r =
  # ua mod ub: the first part from one division (ua = 2^31 is
  # INT_MAX + 1, done by hand), the second bit by bit (long division): r stays
  # below ub < 2^31, so 2 r is below 2^32, a C unsigned int, compared and
  # reduced with the unsigned functions. Then the sign of C's division.
  def fixed_div_wide(a, b)
    raise ZeroDivisionError, 'divided by 0' if b == 0

    ua = a < 0 ? neg32(a) : a
    ub = b < 0 ? 0 - b : b
    if ua == INT_MIN
      q = INT_MAX / ub
      r = (INT_MAX % ub) + 1
      if r == ub
        # ub = 1 gives q = 2^31: as a C unsigned int, INT_MIN's bits
        q = add32(q, 1)
        r = 0
      end
    else
      q = ua / ub
      r = ua % ub
    end
    q = shl32(q, 16)
    bit = 15
    while bit >= 0
      r = shl32(r, 1)
      if u32_ge?(r, ub)
        r = sub32(r, ub)
        q |= 1 << bit
      end
      bit -= 1
    end
    (a < 0) == b < 0 ? q : neg32(q)
  end

  # C's integer division rounds toward zero; Ruby's rounds down: one up
  # when the signs differ and it is not exact (num % den, rounded down, is
  # non-zero exactly then). INT_MIN / -1 (2^31) is the one quotient out of
  # range, undefined in C.
  def c_div(num, den)
    q = num / den
    q += 1 if (num % den) != 0 && (bxor(num, den)) < 0
    q
  end

  # num - den c_div(num, den): the product is num minus C's remainder, which
  # has num's sign and is smaller, so it lies between 0 and num.
  def c_mod(num, den)
    num - (den * c_div(num, den))
  end

  # abs() of an int: abs(INT_MIN) stays INT_MIN, as on two's complement
  # machines.
  def c_abs(value)
    value < 0 && value != INT_MIN ? 0 - value : value
  end

  # num / den in steps of 1 / SLOPERANGE, an index into a table of slopes,
  # on unsigned ints: SLOPERANGE when den < 512, else
  # (num << 3) / (den >> 8) capped at SLOPERANGE.
  def slope_div(num, den)
    return SLOPERANGE if u32_lt?(den, 512)

    ans = u32_div(shl32(num, 3), u32_shr(den, 8))
    u32_le?(ans, SLOPERANGE) ? ans : SLOPERANGE
  end

  # C unsigned int comparisons of the same bits: flipping bit 31 maps
  # unsigned order onto signed order (0 -> INT_MIN, 2^32 - 1 -> INT_MAX).
  def u32_lt?(a, b) = (bxor(a, INT_MIN)) < (bxor(b, INT_MIN))
  def u32_le?(a, b) = (bxor(a, INT_MIN)) <= (bxor(b, INT_MIN))
  def u32_gt?(a, b) = (bxor(a, INT_MIN)) > (bxor(b, INT_MIN))
  def u32_ge?(a, b) = (bxor(a, INT_MIN)) >= (bxor(b, INT_MIN))

  # a >> n on a C unsigned int, 0 <= n <= 31: the arithmetic shift, then
  # the n bits it copied from the sign cleared (INT_MAX >> (n - 1) is
  # 2^(32 - n) - 1).
  def u32_shr(a, n)
    n == 0 ? a : (a >> n) & (INT_MAX >> (n - 1))
  end

  # a / b on C unsigned ints, b != 0 (Java's Integer.divideUnsigned). b of
  # 2^31 or more: the quotient is 0 or 1. a below 2^31: both are plain
  # non-negative. Otherwise q = ((a >> 1) / b) << 1 is the quotient or one
  # below it (the halving loses at most 1 of the dividend); a - q b, taken
  # modulo 2^32, is the remainder or the remainder plus b, at most 2b - 1 <
  # 2^32, so one unsigned comparison corrects q.
  def u32_div(a, b)
    return u32_lt?(a, b) ? 0 : 1 if b < 0
    return a / b unless a < 0

    q = shl32(u32_shr(a, 1) / b, 1)
    u32_ge?(sub32(a, mul32(q, b)), b) ? q + 1 : q
  end

  # The decimal digits of a C unsigned int (printf %u): the quotient by 10
  # is below 2^31, so it prints as it is, and the last digit is the rest.
  def u32_to_s(a)
    return a.to_s unless a < 0

    q = u32_div(a, 10)
    "#{q}#{sub32(a, mul32(q, 10))}"
  end
end
