(module
  (import "root" "read_byte" (func $read (result i32)))
  (import "root" "write_byte" (func $write (param i32) (result i32)))
  (import "root" "exit" (func $exit (param i32)))

  ;; 16 pages hold one line of up to 2^20 bytes. The buffer starts at 0.
  (memory 16)

  ;; Write one byte, or exit with status 1 if root reports a write error.
  (func $emit (param $byte i32)
    local.get $byte
    call $write
    if
      i32.const 1
      call $exit
      unreachable
    end)

  ;; Write the first $len bytes of memory, then LF.
  (func $flush (param $len i32) (local $i i32)
    (block $done
      (loop $next
        local.get $i
        local.get $len
        i32.eq
        br_if $done
        local.get $i
        i32.load8_u
        call $emit
        local.get $i
        i32.const 1
        i32.add
        local.set $i
        br $next))
    i32.const 10
    call $emit)

  ;; End the line in the buffer: write it unless it repeats the previous one.
  (func $end_line (param $len i32) (param $repeat i32)
    local.get $repeat
    i32.eqz
    if
      local.get $len
      call $flush
    end)

  ;; The buffer holds the current line up to $len. Past that, up to $prev,
  ;; it still holds the previous line, of length $prev (-1 before the first
  ;; line). $same is 1 while the current line is a prefix of the previous
  ;; one. Each byte is compared with the previous line's byte at the same
  ;; place and then overwrites it. A read error ends the input like end of
  ;; input does. The result is 0 at end of input and 1 after a read error.
  (func $run (result i32)
    (local $byte i32) (local $len i32) (local $prev i32) (local $same i32)
    i32.const -1
    local.set $prev
    i32.const 1
    local.set $same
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
          local.get $byte
          i32.const 10
          i32.eq
          if
            local.get $len
            local.get $same
            local.get $len
            local.get $prev
            i32.eq
            i32.and
            call $end_line
            local.get $len
            local.set $prev
            i32.const 0
            local.set $len
            i32.const 1
            local.set $same
          else
            local.get $same
            local.get $len
            local.get $prev
            i32.lt_s
            i32.and
            local.get $len
            i32.load8_u
            local.get $byte
            i32.eq
            i32.and
            local.set $same
            local.get $len
            local.get $byte
            i32.store8
            local.get $len
            i32.const 1
            i32.add
            local.set $len
          end
          br $next)))
    ;; A final line without LF is still a line.
    local.get $len
    if
      local.get $len
      local.get $same
      local.get $len
      local.get $prev
      i32.eq
      i32.and
      call $end_line
    end
    ;; $byte is -1 at end of input and the error otherwise.
    local.get $byte
    i32.const -1
    i32.ne)

  (func (export "uniq")
    call $run
    drop)

  ;; Ends through root.exit with uniq's status.
  (func (export "_start")
    call $run
    call $exit)
)
