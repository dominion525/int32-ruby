# frozen_string_literal: true

# Finds the integer operations of lib/ whose result leaves C's 32-bit int
# range. The runtime the library is for has 32-bit integers and stops on such
# a result (Ruby integers do not wrap), while CRuby goes on with a bigger
# integer, so comparing results cannot see it. Load it before the code:
#
#   bundle exec rspec -r ./tools/range_check.rb
#
# At exit it writes, to INT32_CHECK_OUT (default: standard error), one line per
# source line of lib/ with an operation out of range: the count, file:line,
# the operator and one example of operands and result. Only operations whose
# caller is in lib/ are counted (RSpec and the standard library are not).
module Int32Check
  MIN = -2_147_483_648
  MAX = 2_147_483_647
  ROOTS = [File.expand_path('../lib/', __dir__)].freeze
  HITS = {} # rubocop:disable Style/MutableConstant

  def self.out?(value)
    value.is_a?(Integer) && (value > MAX || value < MIN)
  end

  def self.hit(operator, operands, result)
    loc = caller_locations(2, 1)[0]
    path = loc.path
    return unless ROOTS.any? { |r| path.start_with?(r) }

    key = "#{path.delete_prefix("#{File.expand_path('..', __dir__)}/")}:#{loc.lineno} #{operator}"
    entry = (HITS[key] ||= [0, "#{operands.map(&:to_s).join(" #{operator} ")} = #{result}"])
    entry[0] += 1
  end

  # The checked operators of Integer.
  module Ops
    %i[+ - * / % << >> & | ^].each do |op|
      define_method(op) do |other|
        result = super(other)
        Int32Check.hit(op, [self, other], result) if Int32Check.out?(result)
        result
      end
    end

    def -@
      result = super
      Int32Check.hit(:-@, [self], result) if Int32Check.out?(result)
      result
    end

    def abs
      result = super
      Int32Check.hit(:abs, [self], result) if Int32Check.out?(result)
      result
    end
  end
end

Integer.prepend(Int32Check::Ops)

at_exit do
  lines = Int32Check::HITS.sort_by { |key, (count, _)| [-count, key] }
                          .map { |key, (count, example)| format('%9d %s  (%s)', count, key, example) }
  text = "int32_check: #{lines.size} source lines with results out of the int32 range\n#{lines.join("\n")}\n"
  if ENV['INT32_CHECK_OUT']
    File.write(ENV['INT32_CHECK_OUT'], text)
  else
    warn text
  end
end
