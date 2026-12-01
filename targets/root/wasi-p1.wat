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
  ;; buffer size at 20, then the argv pointers, lengths, and strings from 24.
  (global $args_loaded (mut i32) (i32.const 0))

  ;; iovec at 0: buffer pointer 12, length 1. Byte count is written at 8.
  (data (i32.const 0) "\0c\00\00\00\01\00\00\00")

  (func (export "fail")
    i32.const 1
    call $exit)

  ;; exit passes the status to proc_exit, which does not return.
  (func (export "exit") (param $status i32)
    local.get $status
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
    (local $argc i32) (local $lengths i32) (local $bytes i64) (local $pages i32)
    (local $arg i32) (local $start i32) (local $length i32)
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
    i32.const 16
    i32.load
    local.set $argc
    ;; Reserve 4 bytes for the pointer and 4 for the length of each argument.
    ;; Use i64 for the layout calculation before narrowing to Wasm addresses.
    local.get $argc
    i64.extend_i32_u
    i64.const 8
    i64.mul
    i64.const 24
    i64.add
    i32.const 20
    i32.load
    i64.extend_i32_u
    i64.add
    local.tee $bytes
    i64.const 4294967296
    i64.gt_u
    if
      unreachable
    end
    local.get $bytes
    i64.const 65535
    i64.add
    i64.const 16
    i64.shr_u
    i32.wrap_i64
    local.tee $pages
    memory.size
    i32.gt_u
    if
      local.get $pages
      memory.size
      i32.sub
      memory.grow
      i32.const -1
      i32.eq
      if
        unreachable
      end
    end
    ;; Skip args_get when there are no arguments at all.
    local.get $argc
    if
      i32.const 24
      local.get $argc
      i32.const 4
      i32.mul
      i32.const 24
      i32.add
      local.tee $lengths
      local.get $argc
      i32.const 4
      i32.mul
      i32.add
      call $args_get
      if
        unreachable
      end
      ;; Skip argv[0], the program name. Scan each remaining string once.
      i32.const 1
      local.set $arg
      (block $cached
        (loop $cache
          local.get $arg
          local.get $argc
          i32.ge_u
          br_if $cached
          i32.const 24
          local.get $arg
          i32.const 4
          i32.mul
          i32.add
          i32.load
          local.set $start
          i32.const 0
          local.set $length
          (block $end
            (loop $scan
              local.get $start
              local.get $length
              i32.add
              i32.load8_u
              i32.eqz
              br_if $end
              local.get $length
              i32.const 1
              i32.add
              local.set $length
              br $scan))
          local.get $lengths
          local.get $arg
          i32.const 4
          i32.mul
          i32.add
          local.get $length
          i32.store
          local.get $arg
          i32.const 1
          i32.add
          local.set $arg
          br $cache))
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
  (func (export "arg_byte") (param $arg i32) (param $pos i32) (result i32)
    (local $offset i32)
    local.get $arg
    call $arg_count
    i32.ge_u
    if
      i32.const -1
      return
    end
    ;; Byte offset of argv[arg + 1] in the pointer and length arrays.
    local.get $arg
    i32.const 1
    i32.add
    i32.const 4
    i32.mul
    local.set $offset
    local.get $pos
    i32.const 16
    i32.load
    i32.const 4
    i32.mul
    i32.const 24
    i32.add
    local.get $offset
    i32.add
    i32.load
    i32.ge_u
    if
      i32.const -1
      return
    end
    i32.const 24
    local.get $offset
    i32.add
    i32.load
    local.get $pos
    i32.add
    i32.load8_u)
)
