(module
  (import "root" "read_byte" (func $read (result i32)))
  (import "root" "write_byte" (func $write (param i32) (result i32)))
  (import "root" "exit" (func $exit (param i32)))

  ;; Count LF bytes and all bytes on stdin, up to the end of input or a read
  ;; error. The counters live in locals, so tally depends only on
  ;; root.read_byte. Returns the line count, the byte count and wc's exit
  ;; status: 0 at end of input (-1), 1 after a read error (-2).
  (func $tally (result i32 i32 i32)
    (local $lines i32) (local $bytes i32) (local $byte i32)
    (block $done
      (loop $next
        call $read
        local.set $byte
        local.get $byte
        i32.const 255
        i32.gt_u
        br_if $done
        local.get $lines
        local.get $byte
        i32.const 10
        i32.eq
        i32.add
        local.set $lines
        local.get $bytes
        i32.const 1
        i32.add
        local.set $bytes
        br $next))
    local.get $lines
    local.get $bytes
    local.get $byte
    i32.const -1
    i32.ne)

  (func $count (export "count") (result i32 i32)
    call $tally
    drop)

  ;; Write one byte, or exit with status 1 if root reports a write error.
  (func $emit (param $byte i32)
    local.get $byte
    call $write
    if
      i32.const 1
      call $exit
      unreachable
    end)

  ;; Write $count spaces.
  (func $pad (param $count i32)
    (block $done
      (loop $more
        local.get $count
        i32.const 0
        i32.le_s
        br_if $done
        i32.const 32
        call $emit
        local.get $count
        i32.const 1
        i32.sub
        local.set $count
        br $more)))

  ;; Write the unsigned $value in decimal, right-aligned to $width columns.
  (func $field (param $value i32) (param $width i32)
    local.get $value
    i32.const 10
    i32.ge_u
    if
      local.get $value
      i32.const 10
      i32.div_u
      local.get $width
      i32.const 1
      i32.sub
      call $field
    else
      local.get $width
      i32.const 1
      i32.sub
      call $pad
    end
    local.get $value
    i32.const 10
    i32.rem_u
    i32.const 48
    i32.add
    call $emit)

  ;; Print "%7d %7d\n" with the line and byte counts, and return the status.
  (func $report (result i32) (local $bytes i32) (local $status i32)
    call $tally
    local.set $status
    local.set $bytes
    i32.const 7
    call $field
    i32.const 32
    call $emit
    local.get $bytes
    i32.const 7
    call $field
    i32.const 10
    call $emit
    local.get $status)

  ;; Report, then exit with the status.
  (func (export "_start")
    call $report
    call $exit)
)
