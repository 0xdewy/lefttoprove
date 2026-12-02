(module
  (import "root" "read_byte" (func $read (result i32)))
  (import "root" "write_byte" (func $write (param i32) (result i32)))
  (import "root" "arg_count" (func $count (result i32)))
  (import "root" "arg_byte" (func $arg (param i32 i32) (result i32)))
  (import "root" "exit" (func $exit (param i32)))

  ;; The line count the arguments give, or -1 for an argument list outside
  ;; `-n DIGITS`. Counts from 2^31 up saturate near 2^31.
  (func $parse (result i32) (local $n i32) (local $pos i32) (local $b i32)
    call $count
    local.tee $n
    i32.const 0
    i32.eq
    if
      i32.const 10
      return
    end
    ;; Exactly two arguments, the first "-n" and the second nonempty.
    local.get $n i32.const 2 i32.eq
    i32.const 0 i32.const 0 call $arg i32.const 45 i32.eq i32.and
    i32.const 0 i32.const 1 call $arg i32.const 110 i32.eq i32.and
    i32.const 0 i32.const 2 call $arg i32.const -1 i32.eq i32.and
    i32.const 1 i32.const 0 call $arg i32.const -1 i32.ne i32.and
    i32.const 0
    i32.eq
    if
      i32.const -1
      return
    end
    i32.const 0
    local.set $n
    loop $digit
      i32.const 1
      local.get $pos
      call $arg
      local.tee $b
      i32.const -1
      i32.eq
      if
        local.get $n
        return
      end
      local.get $b
      i32.const 48
      i32.sub
      local.tee $b
      i32.const 9
      i32.gt_u
      if
        i32.const -1
        return
      end
      ;; n := n > 214748364 ? 2147483647 : n * 10 + digit
      i32.const 2147483647
      local.get $n i32.const 10 i32.mul local.get $b i32.add
      local.get $n i32.const 214748364 i32.gt_u
      select
      local.set $n
      local.get $pos i32.const 1 i32.add local.set $pos
      br $digit
    end
    unreachable)

  ;; Copies stdin through the $n-th LF. Returns 0, or 1 on an I/O failure.
  (func $copy (param $n i32) (result i32) (local $b i32)
    block $done (result i32)
      loop $next
        i32.const 0
        local.get $n i32.const 0 i32.eq
        br_if $done
        call $read
        local.tee $b
        i32.const -1 i32.eq
        br_if $done
        drop
        i32.const 1
        local.get $b i32.const 255 i32.gt_u
        br_if $done
        local.get $b
        call $write
        br_if $done
        drop
        local.get $n local.get $b i32.const 10 i32.eq i32.sub
        local.set $n
        br $next
      end
      unreachable
    end)

  (func $head (export "head") (result i32) (local $n i32)
    call $parse
    local.tee $n
    i32.const -1
    i32.eq
    if (result i32)
      i32.const 1
    else
      local.get $n
      call $copy
    end)

  ;; Ends through root.exit with head's status: 0, or 1 for a usage error
  ;; or an I/O failure.
  (func (export "_start") call $head call $exit)
)
