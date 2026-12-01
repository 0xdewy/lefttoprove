(module
  (import "wasi_snapshot_preview1" "fd_read"
    (func $fd_read (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_write"
    (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
  (import "wasi_snapshot_preview1" "args_sizes_get"
    (func $args_sizes_get (param i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "args_get"
    (func $args_get (param i32 i32) (result i32)))
  (memory (export "memory") 1)

  ;; Arguments are loaded once, on first use. argc is stored at 16, the
  ;; buffer size at 20, the argv pointers from 24 and the strings after them.
  (global $args_loaded (mut i32) (i32.const 0))

  ;; iovec at 0: buffer pointer 12, length 1. Byte count is written at 8.
  (data (i32.const 0) "\0c\00\00\00\01\00\00\00")

  (func (export "fail")
    i32.const 1
    call $exit)

  (func (export "read_byte") (result i32)
    i32.const 0  ;; stdin
    i32.const 0  ;; iovec
    i32.const 1  ;; iovec count
    i32.const 8  ;; bytes read
    call $fd_read
    if
      i32.const -2
      return
    end
    i32.const 8
    i32.load
    if (result i32)
      i32.const 12
      i32.load8_u
    else
      i32.const -1
    end)

  (func (export "write_byte") (param $byte i32) (result i32)
    i32.const 12
    local.get $byte
    i32.store8
    i32.const 1  ;; stdout
    i32.const 0  ;; iovec
    i32.const 1  ;; iovec count
    i32.const 8  ;; bytes written
    call $fd_write
    if
      i32.const 1
      return
    end
    i32.const 8
    i32.load
    i32.const 1
    i32.ne)

  (func $load_args
    (local $need i32)
    global.get $args_loaded
    if
      return
    end
    i32.const 16
    i32.const 20
    call $args_sizes_get
    if
      unreachable
    end
    ;; Bytes needed: 24 + 4 * argc + buffer size, rounded up to whole pages.
    i32.const 24
    i32.const 16
    i32.load
    i32.const 4
    i32.mul
    i32.add
    i32.const 20
    i32.load
    i32.add
    i32.const 65535
    i32.add
    i32.const 16
    i32.shr_u
    memory.size
    i32.sub
    local.tee $need
    i32.const 0
    i32.gt_s
    if
      local.get $need
      memory.grow
      i32.const -1
      i32.eq
      if
        unreachable
      end
    end
    ;; Skip args_get when there are no arguments at all.
    i32.const 16
    i32.load
    if
      i32.const 24
      i32.const 24
      i32.const 16
      i32.load
      i32.const 4
      i32.mul
      i32.add
      call $args_get
      if
        unreachable
      end
    end
    i32.const 1
    global.set $args_loaded)

  ;; The number of arguments after the program name. A failure to fetch the
  ;; arguments traps.
  (func $arg_count (export "arg_count") (result i32)
    call $load_args
    i32.const 16
    i32.load
    i32.eqz
    if
      i32.const 0
      return
    end
    i32.const 16
    i32.load
    i32.const 1
    i32.sub)

  ;; Byte pos of argument arg, counting from the first argument after the
  ;; program name, or -1 when arg or pos is out of range (read as unsigned).
  ;; Arguments are NUL-terminated and contain no NUL, so a NUL at or before
  ;; pos means pos is past the end.
  (func (export "arg_byte") (param $arg i32) (param $pos i32) (result i32)
    (local $start i32) (local $i i32)
    local.get $arg
    call $arg_count
    i32.ge_u
    if
      i32.const -1
      return
    end
    ;; argv[arg + 1]
    local.get $arg
    i32.const 1
    i32.add
    i32.const 4
    i32.mul
    i32.const 24
    i32.add
    i32.load
    local.set $start
    (block $found
      (loop $scan
        local.get $start
        local.get $i
        i32.add
        i32.load8_u
        i32.eqz
        if
          i32.const -1
          return
        end
        local.get $i
        local.get $pos
        i32.eq
        br_if $found
        local.get $i
        i32.const 1
        i32.add
        local.set $i
        br $scan))
    local.get $start
    local.get $pos
    i32.add
    i32.load8_u)
)
