(module
  (import "wasi_snapshot_preview1" "fd_read"
    (func $fd_read (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_write"
    (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
  (memory (export "memory") 1)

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
)
