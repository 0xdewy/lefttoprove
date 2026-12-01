(module
  (import "root_host" "read_byte" (func $read (result i32)))
  (import "root_host" "write_byte" (func $write (param i32) (result i32)))
  (import "root_host" "arg_count" (func $arg_count (result i32)))
  (import "root_host" "arg_byte" (func $arg_byte (param i32 i32) (result i32)))
  (import "root_host" "exit" (func $exit (param i32)))

  ;; read_byte returns 0..255, -1 for EOF, or -2 for an I/O error.
  (func (export "read_byte") (result i32)
    call $read)

  ;; write_byte takes 0..255 and returns 0 on success or 1 on error.
  (func (export "write_byte") (param $byte i32) (result i32)
    local.get $byte
    call $write)

  ;; arg_count returns the number of arguments after the program name.
  (func (export "arg_count") (result i32)
    call $arg_count)

  ;; arg_byte returns byte pos of argument arg as 0..255, or -1 when arg or
  ;; pos is out of range. Both are read as unsigned. Argument 0 is the first
  ;; argument after the program name.
  (func (export "arg_byte") (param $arg i32) (param $pos i32) (result i32)
    local.get $arg
    local.get $pos
    call $arg_byte)
  ;; exit passes the status to the adapter unchanged. 0 is success and 1 the
  ;; generic failure. The Preview 1 adapter's exit does not return.
  (func (export "exit") (param $status i32)
    local.get $status
    call $exit))
