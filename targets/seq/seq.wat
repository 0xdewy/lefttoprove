(module
  (import "root" "write_byte" (func $write (param i32) (result i32)))
  (import "root" "arg_count" (func $count (result i32)))
  (import "root" "arg_byte" (func $arg (param i32 i32) (result i32)))
  (import "root" "exit" (func $exit (param i32)))

  ;; The decimal value of argument $k, which holds only digits.
  (func $number (param $k i32) (result i32) (local $pos i32) (local $n i32) (local $b i32)
    loop $next
      local.get $k
      local.get $pos
      call $arg
      local.tee $b
      i32.const -1
      i32.eq
      if
        local.get $n
        return
      end
      local.get $n i32.const 10 i32.mul
      local.get $b i32.const 48 i32.sub
      i32.add
      local.set $n
      local.get $pos i32.const 1 i32.add local.set $pos
      br $next
    end
    unreachable)

  ;; Writes $n in decimal, most significant digit first. Returns 0.
  (func $emit (param $n i32) (result i32)
    local.get $n
    i32.const 9
    i32.gt_u
    if
      local.get $n i32.const 10 i32.div_u
      call $emit
      drop
    end
    local.get $n i32.const 10 i32.rem_u
    i32.const 48 i32.add
    call $write
    drop
    i32.const 0)

  ;; Writes FIRST through LAST, one per line. Returns 0.
  (func $seq (result i32) (local $cur i32) (local $last i32)
    i32.const 0 call $number local.set $cur
    i32.const 1 call $number local.set $last
    loop $next
      local.get $cur
      local.get $last
      i32.gt_u
      if
        i32.const 0
        return
      end
      local.get $cur call $emit drop
      i32.const 10 call $write drop
      local.get $cur i32.const 1 i32.add local.set $cur
      br $next
    end
    unreachable)

  ;; Ends through root.exit with seq's status, 0.
  (func (export "_start") call $seq call $exit)
)
