From Stdlib Require Import List NArith ZArith Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
From Specs Require Import RootContract.
Import ListNotations RootContract.

(* Milestone 1: `head -n N` on stdin, through root's byte I/O and argument
   interfaces, one byte per call. This file is the whole statement a proof
   is accepted against. Every name it mentions is defined here or in
   RootContract, so a submission supplies only the artifact bytes and a
   proof of each milestone's
   statement, such as `lines`. *)

(* The bytes through the `limit`th LF, or all of the input if it has fewer
   LF bytes. *)
Fixpoint line_prefix (limit : nat) (input : list Byte.byte) {struct input}
  : list Byte.byte :=
  match limit, input with
  | S remaining, value :: rest =>
      value :: line_prefix (if Byte.eqb value Byte.x0a then remaining else limit) rest
  | _, _ => []
  end.

Example two_lines :
  line_prefix 2 [Byte.x61; Byte.x0a; Byte.x62; Byte.x0a; Byte.x63]
  = [Byte.x61; Byte.x0a; Byte.x62; Byte.x0a].
Proof. reflexivity. Qed.

Example zero_lines : line_prefix 0 [Byte.x61; Byte.x0a] = [].
Proof. reflexivity. Qed.

Example unterminated_last_line :
  line_prefix 3 [Byte.x61; Byte.x0a; Byte.x62] = [Byte.x61; Byte.x0a; Byte.x62].
Proof. reflexivity. Qed.

(* The argument grammar. Arguments exclude the program name, as in root. *)
Definition is_digit (value : Byte.byte) : bool :=
  N.leb 48 (Byte.to_N value) && N.leb (Byte.to_N value) 57.

Definition digits (text : list Byte.byte) : bool :=
  match text with
  | [] => false
  | _ => forallb is_digit text
  end.

Definition decimal (text : list Byte.byte) : nat :=
  fold_left (fun total value => total * 10 + (N.to_nat (Byte.to_N value) - 48)) text 0.

(* The line count. With no arguments it is 10, as in GNU head. With the two
   arguments `-n` and a nonempty string of ASCII digits it is that decimal
   number; leading zeros are allowed. Any other argument list is outside the
   accepted grammar. *)
Definition line_count (args : list (list Byte.byte)) : option nat :=
  match args with
  | [] => Some 10
  | [[Byte.x2d; Byte.x6e]; count] => if digits count then Some (decimal count) else None
  | _ => None
  end.

Example leading_zeros :
  line_count [[Byte.x2d; Byte.x6e]; [Byte.x30; Byte.x30; Byte.x37]] = Some 7.
Proof. reflexivity. Qed.

Example no_arguments : line_count [] = Some 10.
Proof. reflexivity. Qed.

(* root's arg_byte takes the position as an i32, so a command can only see the
   first 2^32 bytes of an argument. Two argument lists that differ beyond that
   look the same to every artifact, so the statement covers only arguments
   shorter than 2^32 bytes. Under WASI they must fit in wasm32 memory anyway. *)
Definition addressable (args : list (list Byte.byte)) : Prop :=
  Forall (fun arg => List.length arg < Nat.pow 2 32) args.

(* Counts the statement covers. A count from 2^31 up is accepted by GNU head
   but is outside this milestone. *)
Definition bound : nat := Nat.pow 2 31.

(* Bytes that can start a count GNU head accepts: a digit, a sign, C-locale
   white space, or one of GNU's size suffixes, which stand for a multiple of
   1. *)
Definition suffix (value : Byte.byte) : bool :=
  existsb (Byte.eqb value) (String.list_byte_of_string "bkKmMGTPEZYRQ").

Definition space (value : Byte.byte) : bool :=
  existsb (Byte.eqb value) [Byte.x20; Byte.x09; Byte.x0a; Byte.x0b; Byte.x0c; Byte.x0d].

Definition count_start (value : Byte.byte) : bool :=
  is_digit value || Byte.eqb value Byte.x2b || Byte.eqb value Byte.x2d ||
  space value || suffix value.

(* Argument lists that GNU head rejects with exit status 1: `-n` with no
   count, an empty count, a count that can't start a number, and digits
   followed by a byte that is neither a digit nor a size suffix. *)
Inductive usage_error : list (list Byte.byte) -> Prop :=
| missing_count : usage_error [[Byte.x2d; Byte.x6e]]
| empty_count : usage_error [[Byte.x2d; Byte.x6e]; []]
| bad_start value rest :
    count_start value = false ->
    usage_error [[Byte.x2d; Byte.x6e]; value :: rest]
| bad_suffix number value rest :
    digits number = true -> is_digit value = false -> suffix value = false ->
    usage_error [[Byte.x2d; Byte.x6e]; number ++ value :: rest].

Example letter_count :
  usage_error [[Byte.x2d; Byte.x6e]; [Byte.x78]].
Proof. apply bad_start. reflexivity. Qed.

Example digit_then_letter :
  usage_error [[Byte.x2d; Byte.x6e]; [Byte.x35; Byte.x78]].
Proof. apply (bad_suffix [Byte.x35] Byte.x78 []); reflexivity. Qed.

Definition i32 (n : Z) : value := word (Wasm_int.Int32.repr n).
Definition byte_value (b : Byte.byte) : value := i32 (Z.of_N (Byte.to_N b)).

(* head's imports: root.read_byte, root.write_byte, root.arg_count and
   root.arg_byte are root's exports. Other imports, such as root_host.fail
   for the command shim, are linked to arbitrary addresses, so `head` must
   not depend on them. *)
Definition head_imports (root_read root_write root_count root_byte : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  module_name = byte_name "root" ->
  (import_name = byte_name "read_byte" -> address = root_read) /\
  (import_name = byte_name "write_byte" -> address = root_write) /\
  (import_name = byte_name "arg_count" -> address = root_count) /\
  (import_name = byte_name "arg_byte" -> address = root_byte).

(* The head.exit milestone's imports: also root.exit is root's exit export.
   root_host.fail is no longer needed. *)
Definition head_exit_imports (root_read root_write root_count root_byte root_exit : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  head_imports root_read root_write root_count root_byte module_name import_name address /\
  (module_name = byte_name "root" -> import_name = byte_name "exit" -> address = root_exit).

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Definition machine := (host_state * store_record)%type.

(* Non-vacuity: some store and instances satisfy every linking hypothesis of
   the statement at once. *)
Definition head_linkable (root_m head_m : module) : Prop :=
  exists (s : store_record) root_inst head_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_read root_write root_count root_byte entry,
    linked s root_m root_inst
      (root_all_imports adapter_read adapter_write adapter_count adapter_byte) /\
    linked s head_m head_inst (head_imports root_read root_write root_count root_byte) /\
    exported root_m root_inst "read_byte" root_read /\
    exported root_m root_inst "write_byte" root_write /\
    exported root_m root_inst "arg_count" root_count /\
    exported root_m root_inst "arg_byte" root_byte /\
    exported head_m head_inst "head" entry.

Section Host.
(* The host model. stdin and stdout are any views of the host state as byte
   streams, args is any fixed argument list, and the adapter functions are
   any addresses. *)
Variables (stdin stdout : host_state -> list Byte.byte) (args : list (list Byte.byte))
          (adapter_read adapter_write adapter_count adapter_byte : funcaddr).

(* One adapter read, called from any frame, returns the next stdin byte and
   consumes it, or returns -1 on empty stdin. It leaves stdout alone. *)
Definition read_call (q q' : machine) : Prop :=
  stdout (fst q') = stdout (fst q) /\
  match stdin (fst q) with
  | [] =>
      stdin (fst q') = [] /\
      forall f, reduce_trans (fst q, snd q, f, invocation adapter_read [])
                             (fst q', snd q', f, [v_to_e (i32 (read_result EndOfInput))])
  | b :: rest =>
      stdin (fst q') = rest /\
      forall f, reduce_trans (fst q, snd q, f, invocation adapter_read [])
                             (fst q', snd q', f, [v_to_e (i32 (read_result (NextByte b)))])
  end.

(* One adapter write of byte b, called from any frame, returns 0, appends b
   to stdout and leaves stdin alone. *)
Definition write_call (q : machine) (b : Byte.byte) (q' : machine) : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation adapter_write [byte_value b])
                          (fst q', snd q', f, [v_to_e (i32 (write_result true))])) /\
  stdin (fst q') = stdin (fst q) /\
  stdout (fst q') = stdout (fst q) ++ [b].

(* One adapter argument call, called from any frame, answers from args and
   leaves stdin and stdout alone. *)
Definition count_call (q q' : machine) : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation adapter_count [])
                          (fst q', snd q', f, [v_to_e (i32 (arg_count_result args))])) /\
  stdin (fst q') = stdin (fst q) /\
  stdout (fst q') = stdout (fst q).

Definition byte_call (q : machine) (index position : Wasm_int.Int32.int) (q' : machine)
  : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation adapter_byte [word index; word position])
                          (fst q', snd q', f,
                           [v_to_e (i32 (arg_byte_result args
                                          (Z.to_N (Wasm_int.Int32.unsigned index))
                                          (Z.to_N (Wasm_int.Int32.unsigned position))))])) /\
  stdin (fst q') = stdin (fst q) /\
  stdout (fst q') = stdout (fst q).

(* `ready` is any invariant the host keeps between calls. From a ready state
   every call is answered as above and leads to another ready state. *)
Definition host_model (ready : machine -> Prop) : Prop :=
  (forall q, ready q -> exists q', ready q' /\ read_call q q') /\
  (forall q b, ready q -> exists q', ready q' /\ write_call q b q') /\
  (forall q, ready q -> exists q', ready q' /\ count_call q q') /\
  (forall q index position, ready q -> exists q', ready q' /\ byte_call q index position q').

End Host.

(* Both instances are linked in the state's store. *)
Definition head_linked (root_m head_m : module) (root_inst head_inst : moduleinst)
    (adapter_read adapter_write adapter_count adapter_byte
     root_read root_write root_count root_byte : funcaddr) (q : machine) : Prop :=
  linked (snd q) root_m root_inst
    (root_all_imports adapter_read adapter_write adapter_count adapter_byte) /\
  linked (snd q) head_m head_inst (head_imports root_read root_write root_count root_byte).

(* For every host meeting the model, and every linking the host keeps,
   and every argument list whose arguments are shorter than 2^32 bytes,
   calling head's `head` export from any frame and any ready state:
   - with a line count n below `bound` in the accepted grammar, returns 0
     and stdout gains exactly line_prefix n of stdin;
   - with an argument list GNU rejects, returns 1 and stdout is unchanged. *)
Definition head_stdin (root_m head_m : module) : Prop :=
  forall stdin stdout args (ready : machine -> Prop) root_inst head_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_read root_write root_count root_byte entry,
    exported root_m root_inst "read_byte" root_read ->
    exported root_m root_inst "write_byte" root_write ->
    exported root_m root_inst "arg_count" root_count ->
    exported root_m root_inst "arg_byte" root_byte ->
    exported head_m head_inst "head" entry ->
    (forall q, ready q ->
       head_linked root_m head_m root_inst head_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_read root_write root_count root_byte q) ->
    host_model stdin stdout args adapter_read adapter_write adapter_count adapter_byte ready ->
    addressable args ->
    forall q, ready q ->
      (forall n, line_count args = Some n -> n < bound ->
         exists q',
           (forall caller,
              reduce_trans (fst q, snd q, caller, invocation entry [])
                           (fst q', snd q', caller, [v_to_e (i32 0)])) /\
           stdout (fst q') = stdout (fst q) ++ line_prefix n (stdin (fst q))) /\
      (usage_error args ->
         exists q',
           (forall caller,
              reduce_trans (fst q, snd q, caller, invocation entry [])
                           (fst q', snd q', caller, [v_to_e (i32 1)])) /\
           stdout (fst q') = stdout (fst q)).

(* Non-vacuity for head.exit: some store links root, with its four byte and
   argument exports and exit, and head, with all five root imports bound and
   `_start` exported. *)
Definition head_exit_linkable (root_m head_m : module) : Prop :=
  exists (s : store_record) root_inst head_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_read root_write root_count root_byte root_exit entry,
    linked s root_m root_inst
      (root_all_imports adapter_read adapter_write adapter_count adapter_byte) /\
    linked s head_m head_inst
      (head_exit_imports root_read root_write root_count root_byte root_exit) /\
    exported root_m root_inst "read_byte" root_read /\
    exported root_m root_inst "write_byte" root_write /\
    exported root_m root_inst "arg_count" root_count /\
    exported root_m root_inst "arg_byte" root_byte /\
    exported root_m root_inst "exit" root_exit /\
    exported head_m head_inst "_start" entry.

(* Both instances are linked, with head's exit import bound to root's exit. *)
Definition head_exit_linked (root_m head_m : module) (root_inst head_inst : moduleinst)
    (adapter_read adapter_write adapter_count adapter_byte
     root_read root_write root_count root_byte root_exit : funcaddr) (q : machine) : Prop :=
  linked (snd q) root_m root_inst
    (root_all_imports adapter_read adapter_write adapter_count adapter_byte) /\
  linked (snd q) head_m head_inst
    (head_exit_imports root_read root_write root_count root_byte root_exit).

(* `_start` ends through root.exit. Under the same host model as `head`,
   calling head's `_start` from any ready state runs as `head` does, then
   calls root's exit export once with head's status: 0 after copying the
   requested line prefix, 1 for an argument list GNU rejects, which is
   RootContract.command_status of whether it failed. Whatever that exit call
   does from that state, returning with no values or trapping, `_start` ends
   the same way, between the same states. *)
Definition exits_with_status (root_m head_m : module) : Prop :=
  forall stdin stdout args (ready : machine -> Prop) root_inst head_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_read root_write root_count root_byte root_exit entry,
    exported root_m root_inst "read_byte" root_read ->
    exported root_m root_inst "write_byte" root_write ->
    exported root_m root_inst "arg_count" root_count ->
    exported root_m root_inst "arg_byte" root_byte ->
    exported root_m root_inst "exit" root_exit ->
    exported head_m head_inst "_start" entry ->
    (forall q, ready q ->
       head_exit_linked root_m head_m root_inst head_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_read root_write root_count root_byte root_exit q) ->
    host_model stdin stdout args adapter_read adapter_write adapter_count adapter_byte ready ->
    addressable args ->
    forall q, ready q ->
      forall failed : bool,
        (if failed then usage_error args
         else exists n, line_count args = Some n /\ n < bound) ->
        exists mid,
          stdout (fst mid) = stdout (fst q) ++
            (if failed then []
             else match line_count args with
                  | Some n => line_prefix n (stdin (fst q))
                  | None => []
                  end) /\
          forall q' final,
            exit_end final ->
            (forall f, reduce_trans (fst mid, snd mid, f,
                                     invocation root_exit [i32 (command_status failed)])
                                    (fst q', snd q', f, final)) ->
            forall caller,
              reduce_trans (fst q, snd q, caller, invocation entry [])
                           (fst q', snd q', caller, final).

End Execution.

(* The accepted statement. root_bytes is the assembled targets/root/root.wat
   and head_bytes is the submitted head.wasm, embedded by the replay
   environment. The proof is checked against this type exactly:

     Theorem lines_accepted : HeadContract.lines root_bytes head_bytes. *)
Definition lines (root_bytes head_bytes : list Byte.byte) : Prop :=
  exists root_m head_m,
    run_parse_module root_bytes = Some root_m /\
    run_parse_module head_bytes = Some head_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @head_linkable hfc memory root_m head_m /\
      @head_stdin hfc memory runtime root_m head_m.

(* The head.exit milestone: `_start` reports head's status through
   root.exit. The proof is checked against this type exactly:

     Theorem exit_status_accepted : HeadContract.exit_status root_bytes head_bytes. *)
Definition exit_status (root_bytes head_bytes : list Byte.byte) : Prop :=
  exists root_m head_m,
    run_parse_module root_bytes = Some root_m /\
    run_parse_module head_bytes = Some head_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @head_exit_linkable hfc memory root_m head_m /\
      @exits_with_status hfc memory runtime root_m head_m.

(* head's headline: the conjunction of its milestones, in the order
   milestones.json lists them. The acceptance check requires this shape, and
   accepts head once every milestone's theorem is checked. A scope pull
   request adds a milestone by defining its statement above, adding it here
   and registering it in milestones.json. Proved milestones stay checked. *)
Definition accepted (root_bytes head_bytes : list Byte.byte) : Prop :=
  lines root_bytes head_bytes /\ exit_status root_bytes head_bytes.
