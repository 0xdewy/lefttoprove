(module
  (import "root" "write_byte" (func $write (param i32) (result i32)))
  (import "root" "arg_count" (func $count (result i32)))
  (import "root" "arg_byte" (func $arg (param i32 i32) (result i32)))
  (import "root" "exit" (func $exit (param i32)))

  ;; The length of the parent text of argument 0: the bytes before its last
  ;; component, with trailing slashes stripped. $keep is the length of the
  ;; bytes read so far with trailing slashes stripped. A byte that is not a
  ;; slash after a slash ($i != $keep) starts a new component.
  (func $parent (result i32) (local $i i32) (local $keep i32) (local $pe i32) (local $b i32)
    loop $next
      i32.const 0
      local.get $i
      call $arg
      local.tee $b
      i32.const -1
      i32.eq
      if
        local.get $pe
        return
      end
      local.get $b
      i32.const 47
      i32.ne
      if
        local.get $i
        local.get $keep
        i32.ne
        if
          local.get $keep
          local.set $pe
        end
        local.get $i i32.const 1 i32.add local.set $keep
      end
      local.get $i i32.const 1 i32.add local.set $i
      br $next
    end
    unreachable)

  ;; Writes the first $n bytes of argument 0, or `.` when $n is 0, then LF.
  ;; Returns 0.
  (func $emit (param $n i32) (result i32) (local $j i32)
    local.get $n
    i32.const 0
    i32.eq
    if
      i32.const 46
      call $write
      drop
    end
    loop $next
      local.get $j
      local.get $n
      i32.eq
      if
        i32.const 10
        call $write
        drop
        i32.const 0
        return
      end
      i32.const 0
      local.get $j
      call $arg
      call $write
      drop
      local.get $j i32.const 1 i32.add local.set $j
      br $next
    end
    unreachable)

  (func $dirname (result i32)
    call $parent
    call $emit)

  ;; Ends through root.exit with dirname's status, 0.
  (func (export "_start") call $dirname call $exit)
)
