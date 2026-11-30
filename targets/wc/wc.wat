(module
  (import "root" "read_byte" (func $read (result i32)))
  (import "root" "write_byte" (func $write (param i32) (result i32)))
  (import "root_host" "fail" (func $fail))

  ;; Count LF bytes and all bytes on stdin. The counters live in locals,
  ;; so count depends only on root.read_byte. A read error traps.
  (func $count (export "count") (result i32 i32)
    (local $lines i32) (local $bytes i32) (local $byte i32)
    (block $eof
      (block $error
        (loop $next
          call $read
          local.set $byte
          local.get $byte
          i32.const -1
          i32.eq
          br_if $eof
          local.get $byte
          i32.const 255
          i32.gt_u
          br_if $error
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
      unreachable)
    local.get $lines
    local.get $bytes)

  ;; Write one byte, or exit with status 1 if root reports a write error.
  (func $emit (param $byte i32)
    local.get $byte
    call $write
    if
      call $fail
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

  ;; Print "%7d %7d\n" with the line and byte counts.
  (func (export "_start") (local $bytes i32)
    call $count
    local.set $bytes
    i32.const 7
    call $field
    i32.const 32
    call $emit
    local.get $bytes
    i32.const 7
    call $field
    i32.const 10
    call $emit)
)
