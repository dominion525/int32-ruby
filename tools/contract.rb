# frozen_string_literal: true

# Finds calls of the functions of lib/int32.rb with an argument out of the
# 32-bit range. These functions take C ints (and C unsigned ints as the
# signed int of the same bits) and do not cut their inputs, so a caller that
# hands them a wider value (an unsigned int written as 0..2^32 - 1, an uncut
# sum, as code that cut every result to 32 bits afterwards would) gets
# another result. Load it before the calling program:
#
#   ruby -r ./tools/contract.rb program.rb
#
# At exit it writes, to INT32_CONTRACT_OUT (default: standard error), one line
# per function and calling line under the current directory: the count and
# one example of the arguments. Nothing is stopped.
require_relative '../lib/int32'

module Int32Contract
  MIN = -2_147_483_648
  MAX = 2_147_483_647
  ROOT = Dir.pwd
  ROOTS = ["#{ROOT}/"].freeze
  FIXED = File.expand_path('../lib/int32.rb', __dir__)
  HITS = {} # rubocop:disable Style/MutableConstant
  NAMES = %i[add32 sub32 neg32 shl32 mul32 fixed_mul fixed_div fixed_div_wide c_div c_mod c_abs slope_div
             u32_lt? u32_le? u32_gt? u32_ge? u32_shr u32_div u32_to_s].freeze

  def self.check(name, args)
    return if args.all? { |a| a.is_a?(Integer) && a >= MIN && a <= MAX }

    # the first caller outside lib/int32.rb (a call between the functions is not the caller's)
    # (a path may be relative to the current directory, as the program's own is)
    loc = caller_locations(2).find { |l| File.expand_path(l.path) != FIXED && l.path != __FILE__ }
    path = loc && File.expand_path(loc.path)
    return unless path && ROOTS.any? { |r| path.start_with?(r) }

    key = "#{name} from #{path.delete_prefix("#{ROOT}/")}:#{loc.lineno}"
    (HITS[key] ||= [0, args.inspect])[0] += 1
  end

  # Wraps a method of mod (instance or singleton) keeping its visibility.
  def self.wrap(owner, name)
    original = owner.instance_method(name)
    visibility = if owner.private_method_defined?(name) then :private
                 elsif owner.protected_method_defined?(name) then :protected
                 else :public
                 end
    owner.define_method(name) do |*args|
      Int32Contract.check(name, args)
      original.bind(self).call(*args)
    end
    owner.send(visibility, name)
  end
end

Int32Contract::NAMES.each do |name|
  Int32Contract.wrap(Object, name)
end

at_exit do
  lines = Int32Contract::HITS.sort_by { |key, (count, _)| [-count, key] }
                             .map { |key, (count, example)| format('%9d %s  (%s)', count, key, example) }
  text = "int32_contract: #{lines.size} calls with an argument out of the int32 range\n#{lines.join("\n")}\n"
  if ENV['INT32_CONTRACT_OUT']
    File.write(ENV['INT32_CONTRACT_OUT'], text)
  else
    warn text
  end
end
