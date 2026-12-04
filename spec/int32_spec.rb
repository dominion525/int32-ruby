# frozen_string_literal: true

require_relative '../lib/int32'

# The 32-bit int functions of lib/int32.rb (add32, mul32, fixed_mul,
# fixed_div, the unsigned ones, ...) against C's semantics written out here
# on Ruby's unbounded integers: the exact result cut to 32 bits, read signed
# or unsigned. The functions must give the same value on
# every pair of edge values (0, +-1, the powers of two and their neighbours,
# INT_MIN, INT_MAX, the 16-bit halves' edges), on random pairs, and keep the
# algebraic properties of C's arithmetic. (That no intermediate value leaves
# the 32-bit range is checked by running this file with tools/range_check.rb,
# and for all inputs by tools/proof.rb with Z3.)
RSpec.describe '32-bit int arithmetic (lib/int32.rb)' do
  int_min = -2**31
  int_max = (2**31) - 1
  wrap = ->(v) { ((v + (2**31)) % (2**32)) - (2**31) }
  unsigned = ->(v) { v % (2**32) }

  # C's 16.16 division, slope division, abs and division, on unbounded integers.
  ref_abs = ->(v) { v == int_min ? int_min : v.abs }
  ref_div = lambda do |num, den|
    q = num.abs / den.abs
    num.negative? ^ den.negative? ? -q : q
  end
  ref_fixed_div = lambda do |a, b|
    if (ref_abs.call(a) >> 14) >= ref_abs.call(b)
      (a ^ b).negative? ? int_min : int_max
    else
      wrap.call(ref_div.call(a << 16, b))
    end
  end
  ref_slope_div = lambda do |num, den|
    num = unsigned.call(num)
    den = unsigned.call(den)
    next 2048 if den < 512

    ans = unsigned.call(unsigned.call(num << 3) / (den >> 8))
    ans <= 2048 ? ans : 2048
  end

  edges = (0..31).flat_map { |k| [2**k, -(2**k)].flat_map { |p| [p - 1, p, p + 1] } }
  edges += [0, int_min, int_max, 0xffff, 0x7fff, 0x8000, 0x10000, -0x8000, -0x10000, 0x1ffff, 0xff, 0x100]
  edges = edges.map { |v| wrap.call(v) }.uniq.sort
  edge_pairs = edges.product(edges)
  random = Random.new(20_261_117)
  random_pairs = Array.new(100_000) { [random.rand(int_min..int_max), random.rand(int_min..int_max)] }
  # Small values too (most fixed-point values in use are near 0).
  random_pairs += Array.new(20_000) { [random.rand(-0x40000..0x40000), random.rand(-0x40000..0x40000)] }
  pairs = edge_pairs + random_pairs
  values = (edges + random_pairs.first(20_000).map(&:first)).uniq

  # The first pairs (at most 3) where the function differs from the
  # reference, with both results.
  def mismatches(pairs, &)
    pairs.filter_map do |args|
      got, want = yield(*args)
      [args, got, want] unless got == want
    end.first(3)
  end

  it 'covers the edge values it lists' do
    expect([edges.size, edges.min, edges.max]).to eq([edges.size, int_min, int_max])
    expect(edges.size).to be > 150
  end

  describe 'add32, sub32, neg32' do
    it 'adds as C does' do
      expect(mismatches(pairs) { |a, b| [add32(a, b), wrap.call(a + b)] }).to eq([])
    end

    it 'subtracts as C does' do
      expect(mismatches(pairs) { |a, b| [sub32(a, b), wrap.call(a - b)] }).to eq([])
    end

    it 'negates as C does' do
      expect(mismatches(values.map { [_1] }) { |a| [neg32(a), wrap.call(-a)] }).to eq([])
    end

    it 'is commutative and associative, with neg32 as the inverse' do
      triples = random_pairs.first(20_000).zip(random_pairs.last(20_000).map(&:first)).map(&:flatten)
      bad = triples.reject do |a, b, c|
        add32(a, b) == add32(b, a) &&
          add32(add32(a, b), c) == add32(a, add32(b, c)) &&
          add32(a, neg32(a)).zero? &&
          sub32(a, b) == add32(a, neg32(b))
      end
      expect(bad.first(3)).to eq([])
    end
  end

  describe 'bxor, bnot' do
    it 'is ^ as C does on ints' do
      expect(mismatches(pairs) { |a, b| [bxor(a, b), a ^ b] }).to eq([])
    end

    it 'is ~ as C does on ints' do
      expect(mismatches(values.map { [_1] }) { |a| [bnot(a), ~a] }).to eq([])
    end

    it 'flips one value with 1 and clears a flag with bnot' do
      expect([bxor(0, 1), bxor(1, 1), bxor(5, INT_MIN)]).to eq([1, 0, -2_147_483_643])
      expect([bnot(0), bnot(-1), bnot(INT_MIN), 0b1110 & bnot(0b0100)]).to eq([-1, 0, int_max, 0b1010])
    end
  end

  describe 'shl32' do
    it 'shifts left as C does, for every shift count' do
      shifted = values.product((0..31).to_a)
      expect(mismatches(shifted) { |a, n| [shl32(a, n), wrap.call(a << n)] }).to eq([])
    end
  end

  describe 'mul32' do
    it 'multiplies as C does' do
      expect(mismatches(pairs) { |a, b| [mul32(a, b), wrap.call(a * b)] }).to eq([])
    end

    it 'is commutative and distributes over add32' do
      triples = random_pairs.first(20_000).zip(random_pairs.last(20_000).map(&:first)).map(&:flatten)
      bad = triples.reject do |a, b, c|
        mul32(a, b) == mul32(b, a) &&
          mul32(a, add32(b, c)) == add32(mul32(a, b), mul32(a, c))
      end
      expect(bad.first(3)).to eq([])
    end
  end

  describe 'fixed_mul' do
    it 'is the 64-bit product shifted right by 16, cut to 32 bits' do
      expect(mismatches(pairs) { |a, b| [fixed_mul(a, b), wrap.call((a * b) >> 16)] }).to eq([])
    end

    it 'has FRACUNIT as its unit and 0 as its zero' do
      bad = values.reject { |a| fixed_mul(a, FRACUNIT) == a && fixed_mul(FRACUNIT, a) == a && fixed_mul(a, 0).zero? }
      expect(bad.first(3)).to eq([])
    end
  end

  describe 'fixed_div' do
    it 'saturates as C tests it, otherwise is (a << 16) / b toward zero, cut to 32 bits' do
      divisible = pairs.reject { |a, b| b.zero? && (ref_abs.call(a) >> 14) < 0 }
      expect(mismatches(divisible) { |a, b| [fixed_div(a, b), ref_fixed_div.call(a, b)] }).to eq([])
    end

    it 'covers both of its ways and the wide one on INT_MIN' do
      ways = pairs.reject { |_, b| b.zero? }.group_by do |a, b|
        if (ref_abs.call(a) >> 14) >= ref_abs.call(b) then :saturates
        elsif a > -0x8000 && a < 0x8000 then :narrow
        else :wide
        end
      end
      expect(ways.transform_values(&:size).keys.sort).to eq(%i[narrow saturates wide])
      expect(ways[:wide].count { |a, _| a == int_min }).to be > 50
    end

    it 'raises ZeroDivisionError for INT_MIN / 0' do
      expect { fixed_div(int_min, 0) }.to raise_error(ZeroDivisionError)
      expect { ref_fixed_div.call(int_min, 0) }.to raise_error(ZeroDivisionError)
    end
  end

  describe 'c_div, c_mod, c_abs' do
    divisions = pairs.reject { |a, b| b.zero? || (a == int_min && b == -1) }

    it 'divides toward zero as C does' do
      expect(mismatches(divisions) { |a, b| [c_div(a, b), ref_div.call(a, b)] }).to eq([])
    end

    it 'takes the remainder as C does' do
      expect(mismatches(divisions) { |a, b| [c_mod(a, b), a - (b * ref_div.call(a, b))] }).to eq([])
    end

    it 'takes abs as C does, abs(INT_MIN) being INT_MIN' do
      expect(mismatches(values.map { [_1] }) { |a| [c_abs(a), ref_abs.call(a)] }).to eq([])
    end
  end

  describe 'the unsigned functions' do
    it 'compares as C unsigned ints, the four comparisons agreeing' do
      bad = pairs.reject do |a, b|
        ua = unsigned.call(a)
        ub = unsigned.call(b)
        u32_lt?(a, b) == (ua < ub) && u32_le?(a, b) == (ua <= ub) &&
          u32_gt?(a, b) == (ua > ub) && u32_ge?(a, b) == (ua >= ub)
      end
      expect(bad.first(3)).to eq([])
    end

    it 'shifts right as C unsigned ints, for every shift count' do
      shifted = values.product((0..31).to_a)
      expect(mismatches(shifted) { |a, n| [u32_shr(a, n), wrap.call(unsigned.call(a) >> n)] }).to eq([])
    end

    it 'divides as C unsigned ints, the quotient and the remainder making up the dividend' do
      nonzero = pairs.reject { |_, b| b.zero? }
      expect(mismatches(nonzero) { |a, b| [u32_div(a, b), wrap.call(unsigned.call(a) / unsigned.call(b))] }).to eq([])
      bad = nonzero.reject do |a, b|
        q = u32_div(a, b)
        r = sub32(a, mul32(q, b))
        u32_lt?(r, b)
      end
      expect(bad.first(3)).to eq([])
    end

    it 'prints as printf %u does' do
      expect(mismatches(values.map { [_1] }) { |a| [u32_to_s(a), unsigned.call(a).to_s] }).to eq([])
    end

    it 'is the slope division on unsigned ints, capped at SLOPERANGE' do
      expect(mismatches(pairs) { |a, b| [slope_div(a, b), ref_slope_div.call(a, b)] }).to eq([])
    end
  end
end
