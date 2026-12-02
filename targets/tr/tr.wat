(module
  (import "root" "read_byte" (func $read (result i32)))
  (import "root" "write_byte" (func $write (param i32) (result i32)))
  (import "root" "arg_count" (func $count (result i32)))
  (import "root" "arg_byte" (func $arg (param i32 i32) (result i32)))
  (import "root" "exit" (func $exit (param i32)))

  ;; The byte of SET2 at the first position where SET1 holds $b, or $b when
  ;; SET1 does not hold it.
  (func $find (param $b i32) (result i32) (local $i i32) (local $c i32)
    loop $next
      i32.const 0
      local.get $i
      call $arg
      local.tee $c
      i32.const -1
      i32.eq
      if
        local.get $b
        return
      end
      local.get $c
      local.get $b
      i32.eq
      if
        i32.const 1
        local.get $i
        call $arg
        return
      end
      local.get $i i32.const 1 i32.add local.set $i
      br $next
    end
    unreachable)

  ;; Translates stdin to stdout through EOF. Returns 0.
  (func $tr (result i32) (local $b i32)
    loop $next
      call $read
      local.tee $b
      i32.const -1
      i32.eq
      if
        i32.const 0
        return
      end
      local.get $b
      call $find
      call $write
      drop
      br $next
    end
    unreachable)

  ;; Ends through root.exit with tr's status, 0.
  (func (export "_start") call $tr call $exit)
)
