From Stdlib Require Import List NArith ZArith Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
From Specs Require Import RootContract.
Import ListNotations RootContract.

(* Milestone 1: `seq FIRST LAST` for bounded nonnegative decimal integers
   with implicit step 1, through root's byte I/O, argument and exit
   interfaces. This file is the whole statement a proof is accepted against.
   Every name it mentions is defined here or in RootContract, so a submission
   supplies only the artifact bytes and a proof of each milestone's statement,
   such as `range`. *)

Definition lf : Byte.byte := Byte.x0a.

Definition is_digit (value : Byte.byte) : bool :=
  andb (N.leb 48 (Byte.to_N value)) (N.leb (Byte.to_N value) 57).

Definition digits (text : list Byte.byte) : bool :=
  match text with
  | [] => false
  | _ => forallb is_digit text
  end.

Definition decimal (text : list Byte.byte) : nat :=
  fold_left (fun total value => total * 10 + (N.to_nat (Byte.to_N value) - 48)) text 0.

(* Canonical decimal representation of a natural number, with no leading
   zeros (`0` renders as `"0"`). *)
Fixpoint nat_to_digits_rev (fuel n : nat) : list Byte.byte :=
  match fuel with
  | 0 => []
  | S fuel' =>
      match Byte.of_N (N.of_nat (48 + (n mod 10))) with
      | Some b =>
          match n / 10 with
          | 0 => [b]
          | q => b :: nat_to_digits_rev fuel' q
          end
      | None => []
      end
  end.

Definition decimal_bytes (n : nat) : list Byte.byte :=
  rev (nat_to_digits_rev (S n) n).

Fixpoint seq_from (start count : nat) : list Byte.byte :=
  match count with
  | 0 => []
  | S remaining => decimal_bytes start ++ [lf] ++ seq_from (S start) remaining
  end.

Definition seq_output (first last : nat) : list Byte.byte :=
  if Nat.leb first last then seq_from first (S (last - first)) else [].

Example seq_zero :
  seq_output 0 0 = byte_name "0" ++ [lf].
Proof. reflexivity. Qed.

Example seq_reversed :
  seq_output 5 2 = [].
Proof. reflexivity. Qed.

Example seq_ten_boundary :
  seq_output 9 11 = byte_name "9" ++ [lf] ++ byte_name "10" ++ [lf] ++ byte_name "11" ++ [lf].
Proof. reflexivity. Qed.

Example leading_zeros_parse :
  decimal (byte_name "007") = 7.
Proof. reflexivity. Qed.

(* Operand grammar: exactly two nonempty strings of ASCII decimal digits. *)
Definition range_bounds (args : list (list Byte.byte)) : option (nat * nat) :=
  match args with
  | [first_arg; last_arg] =>
      if andb (digits first_arg) (digits last_arg)
      then Some (decimal first_arg, decimal last_arg)
      else None
  | _ => None
  end.

(* Both operands must be below 2^31 so they fit in signed 32-bit integers
   and incrementing past `last` cannot wrap in unsigned 32-bit arithmetic. *)
Definition bound : nat := Nat.pow 2 31.

(* root's arg_byte takes the position as an i32, so a command can only see
   the first 2^32 bytes of an argument. *)
Definition addressable (args : list (list Byte.byte)) : Prop :=
  Forall (fun arg => List.length arg < Nat.pow 2 32) args.

Definition i32 (n : Z) : value := word (Wasm_int.Int32.repr n).
Definition byte_value (b : Byte.byte) : value := i32 (Z.of_N (Byte.to_N b)).

(* seq's imports: root.write_byte, root.arg_count, root.arg_byte and
   root.exit are root's exports. Other imports are linked to arbitrary
   addresses, so seq must not depend on them. *)
Definition seq_imports (root_write root_count root_byte root_exit : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  module_name = byte_name "root" ->
  (import_name = byte_name "write_byte" -> address = root_write) /\
  (import_name = byte_name "arg_count" -> address = root_count) /\
  (import_name = byte_name "arg_byte" -> address = root_byte) /\
  (import_name = byte_name "exit" -> address = root_exit).

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Definition machine := (host_state * store_record)%type.

(* Non-vacuity: some store and instances satisfy every linking hypothesis of
   the statement at once, with root's five adapter imports bound, root
   exporting write_byte, arg_count, arg_byte and exit, and seq exporting
   `_start`. *)
Definition seq_linkable (root_m seq_m : module) : Prop :=
  exists (s : store_record) root_inst seq_inst
         adapter_read adapter_write adapter_count adapter_byte adapter_exit
         root_write root_count root_byte root_exit entry,
    linked s root_m root_inst
      (root_every_import adapter_read adapter_write adapter_count adapter_byte adapter_exit) /\
    linked s seq_m seq_inst
      (seq_imports root_write root_count root_byte root_exit) /\
    exported root_m root_inst "write_byte" root_write /\
    exported root_m root_inst "arg_count" root_count /\
    exported root_m root_inst "arg_byte" root_byte /\
    exported root_m root_inst "exit" root_exit /\
    exported seq_m seq_inst "_start" entry.

Section Host.
Variables (stdin stdout : host_state -> list Byte.byte) (args : list (list Byte.byte))
          (adapter_write adapter_count adapter_byte : funcaddr).

Definition write_call (q : machine) (b : Byte.byte) (q' : machine) : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation adapter_write [byte_value b])
                          (fst q', snd q', f, [v_to_e (i32 (write_result true))])) /\
  stdin (fst q') = stdin (fst q) /\
  stdout (fst q') = stdout (fst q) ++ [b].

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

Definition host_model (ready : machine -> Prop) : Prop :=
  (forall q b, ready q -> exists q', ready q' /\ write_call q b q') /\
  (forall q, ready q -> exists q', ready q' /\ count_call q q') /\
  (forall q index position, ready q -> exists q', ready q' /\ byte_call q index position q').

End Host.

Definition seq_linked (root_m seq_m : module) (root_inst seq_inst : moduleinst)
    (adapter_read adapter_write adapter_count adapter_byte
     root_write root_count root_byte root_exit : funcaddr) (q : machine) : Prop :=
  linked (snd q) root_m root_inst
    (root_all_imports adapter_read adapter_write adapter_count adapter_byte) /\
  linked (snd q) seq_m seq_inst
    (seq_imports root_write root_count root_byte root_exit).

(* For every host meeting the model, every linking the host keeps, and every
   addressable pair of nonnegative decimal integer operands below `bound`:
   calling seq's `_start` from any ready state preserves stdin, appends
   `seq_output first last` to stdout, and calls root's `exit` export once
   with status 0. Whatever that exit call does from that state, returning with
   no values or trapping, `_start` ends the same way, between the same states. *)
Definition seq_range (root_m seq_m : module) : Prop :=
  forall stdin stdout args (ready : machine -> Prop) root_inst seq_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_write root_count root_byte root_exit entry,
    exported root_m root_inst "write_byte" root_write ->
    exported root_m root_inst "arg_count" root_count ->
    exported root_m root_inst "arg_byte" root_byte ->
    exported root_m root_inst "exit" root_exit ->
    exported seq_m seq_inst "_start" entry ->
    (forall q, ready q ->
       seq_linked root_m seq_m root_inst seq_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_write root_count root_byte root_exit q) ->
    host_model stdin stdout args adapter_write adapter_count adapter_byte ready ->
    addressable args ->
    forall first last,
      range_bounds args = Some (first, last) ->
      first < bound ->
      last < bound ->
      forall q, ready q ->
        exists mid,
          ready mid /\
          stdin (fst mid) = stdin (fst q) /\
          stdout (fst mid) = stdout (fst q) ++ seq_output first last /\
          forall q' final,
            exit_end final ->
            (forall f, reduce_trans (fst mid, snd mid, f,
                                     invocation root_exit [i32 (command_status false)])
                                    (fst q', snd q', f, final)) ->
            forall caller,
              reduce_trans (fst q, snd q, caller, invocation entry [])
                           (fst q', snd q', caller, final).

End Execution.

(* The seq.range milestone: `_start` writes the integer sequence from FIRST
   to LAST inclusive and exits with status 0 through root.exit. The proof is
   checked against this type exactly:

     Theorem range_accepted : SeqContract.range root_bytes seq_bytes. *)
Definition range (root_bytes seq_bytes : list Byte.byte) : Prop :=
  exists root_m seq_m,
    run_parse_module root_bytes = Some root_m /\
    run_parse_module seq_bytes = Some seq_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @seq_linkable hfc memory root_m seq_m /\
      @seq_range hfc memory runtime root_m seq_m.

(* seq's headline: the conjunction of its milestones, in the order
   milestones.json lists them. *)
Definition accepted (root_bytes seq_bytes : list Byte.byte) : Prop :=
  range root_bytes seq_bytes.
