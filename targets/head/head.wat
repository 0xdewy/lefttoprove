(module
  (import "root" "read_byte" (func $read (result i32)))
  (import "root" "write_byte" (func $write (param i32) (result i32)))
  (import "root" "arg_count" (func $count (result i32)))
  (import "root" "arg_byte" (func $arg (param i32 i32) (result i32)))
  (import "root_host" "fail" (func $fail))
  (func $head (export "head") (result i32) (local $n i32) (local $pos i32) (local $b i32)
    i32.const 10
    local.set $n
    call $count
    if
      call $count
      i32.const 2
      i32.ne
      if i32.const 1 return end
      ;; "-n" exactly
      i32.const 0 i32.const 0 call $arg i32.const 45 i32.ne if i32.const 1 return end
      i32.const 0 i32.const 1 call $arg i32.const 110 i32.ne if i32.const 1 return end
      i32.const 0 i32.const 2 call $arg i32.const -1 i32.ne if i32.const 1 return end
      ;; nonempty digits
      i32.const 1 i32.const 0 call $arg i32.const -1 i32.eq if i32.const 1 return end
      i32.const 0 local.set $n
      i32.const 0 local.set $pos
      block $end
        loop $digit
          i32.const 1 local.get $pos call $arg local.tee $b
          i32.const -1 i32.eq br_if $end
          local.get $b i32.const 48 i32.sub local.tee $b
          i32.const 9 i32.gt_u if i32.const 1 return end
          local.get $n i32.const 214748364 i32.gt_u
          if i32.const 2147483647 local.set $n
          else
            local.get $n i32.const 10 i32.mul local.get $b i32.add local.set $n
          end
          local.get $pos i32.const 1 i32.add local.set $pos
          br $digit
        end
      end
    end
    block $done (result i32)
      loop $next
        i32.const 0
        local.get $n i32.eqz br_if $done
        drop
        call $read local.tee $b
        i32.const -1 i32.eq
        if i32.const 0 return end
        i32.const 1
        local.get $b i32.const 255 i32.gt_u br_if $done
        local.get $b call $write br_if $done
        drop
        local.get $b i32.const 10 i32.eq
        if local.get $n i32.const 1 i32.sub local.set $n end
        br $next
      end
      unreachable
    end)
  (func (export "_start") call $head if call $fail unreachable end)
)
