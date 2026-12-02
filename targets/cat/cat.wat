(module
  (import "root" "read_byte" (func $read (result i32)))
  (import "root" "write_byte" (func $write (param i32) (result i32)))
  (import "root" "exit" (func $exit (param i32)))

  (func $copy (export "copy") (result i32) (local $byte i32)
    (block $done (result i32)
      (loop $next
        call $read
        local.set $byte
        ;; Carry 0 for EOF and 1 for a read error to $done.
        local.get $byte
        i32.const -1
        i32.ne
        local.get $byte
        i32.const 255
        i32.gt_u
        br_if $done
        drop

        ;; Carry status 1 if root reports a write error.
        i32.const 1
        local.get $byte
        call $write
        br_if $done
        drop
        br $next)
      unreachable))

  ;; Ends through root.exit with copy's status: 0 at end of input, 1 after a
  ;; read or write failure.
  (func (export "_start")
    call $copy
    call $exit)
)
