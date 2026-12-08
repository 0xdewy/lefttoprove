From Stdlib Require Import List NArith ZArith Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
From Specs Require Import RootContract.
Import ListNotations RootContract.

(* Milestone 1: `tr SET1 SET2` for equal-length nonempty literal ASCII byte
   sets without duplicates or set operators, through root's byte I/O,
   argument and exit interfaces. This file is the whole statement a proof
   is accepted against. Every name it mentions is defined here or in
   RootContract, so a submission supplies only the artifact bytes and a
   proof of each milestone's statement, such as `translate_stream`. *)

(* Literal ASCII bytes allowed in SET1 and SET2 under LC_ALL=C: nonzero
   ASCII bytes excluding the tr set operators `-` (0x2d), `[` (0x5b),
   `\` (0x5c) and `]` (0x5d). Disallowing `-` everywhere also ensures
   neither operand begins with a hyphen. *)
Definition is_literal_ascii (b : Byte.byte) : bool :=
  let n := Byte.to_N b in
  andb (andb (N.leb 1 n) (N.leb n 127))
       (andb (andb (negb (Byte.eqb b Byte.x2d)) (negb (Byte.eqb b Byte.x5b)))
             (andb (negb (Byte.eqb b Byte.x5c)) (negb (Byte.eqb b Byte.x5d)))).

Definition valid_sets (set1 set2 : list Byte.byte) : Prop :=
  set1 <> [] /\
  List.length set1 = List.length set2 /\
  forallb is_literal_ascii set1 = true /\
  forallb is_literal_ascii set2 = true /\
  NoDup set1.

Fixpoint translate_byte (set1 set2 : list Byte.byte) (b : Byte.byte) : Byte.byte :=
  match set1, set2 with
  | a :: r1, c :: r2 => if Byte.eqb b a then c else translate_byte r1 r2 b
  | _, _ => b
  end.

Definition translate (set1 set2 input : list Byte.byte) : list Byte.byte :=
  map (translate_byte set1 set2) input.

Example tr_empty_input :
  translate (byte_name "abc") (byte_name "xyz") [] = [].
Proof. reflexivity. Qed.

Example tr_basic_map :
  translate (byte_name "abc") (byte_name "xyz") (byte_name "cab!") = byte_name "zxy!".
Proof. reflexivity. Qed.

Example tr_many_to_one :
  translate (byte_name "aeiou") (byte_name "xxxxx") (byte_name "hello") = byte_name "hxllx".
Proof. reflexivity. Qed.

Example tr_preserves_outside_bytes :
  translate (byte_name "az") (byte_name "ZA") [Byte.x61; Byte.x00; Byte.xff; Byte.x7a]
  = [Byte.x5a; Byte.x00; Byte.xff; Byte.x41].
Proof. reflexivity. Qed.

Definition i32 (n : Z) : value := word (Wasm_int.Int32.repr n).
Definition byte_value (b : Byte.byte) : value := i32 (Z.of_N (Byte.to_N b)).

(* tr's imports: root's five byte I/O, argument and exit exports. Other
   imports are linked to arbitrary addresses, so tr must not depend on them. *)
Definition tr_imports (root_read root_write root_count root_byte root_exit : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  module_name = byte_name "root" ->
  (import_name = byte_name "read_byte" -> address = root_read) /\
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
   exporting all five operations, and tr exporting `_start`. *)
Definition tr_linkable (root_m tr_m : module) : Prop :=
  exists (s : store_record) root_inst tr_inst
         adapter_read adapter_write adapter_count adapter_byte adapter_exit
         root_read root_write root_count root_byte root_exit entry,
    linked s root_m root_inst
      (root_every_import adapter_read adapter_write adapter_count adapter_byte adapter_exit) /\
    linked s tr_m tr_inst
      (tr_imports root_read root_write root_count root_byte root_exit) /\
    exported root_m root_inst "read_byte" root_read /\
    exported root_m root_inst "write_byte" root_write /\
    exported root_m root_inst "arg_count" root_count /\
    exported root_m root_inst "arg_byte" root_byte /\
    exported root_m root_inst "exit" root_exit /\
    exported tr_m tr_inst "_start" entry.

Section Host.
Variables (stdin stdout : host_state -> list Byte.byte) (args : list (list Byte.byte))
          (adapter_read adapter_write adapter_count adapter_byte : funcaddr).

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
  (forall q, ready q -> exists q', ready q' /\ read_call q q') /\
  (forall q b, ready q -> exists q', ready q' /\ write_call q b q') /\
  (forall q, ready q -> exists q', ready q' /\ count_call q q') /\
  (forall q index position, ready q -> exists q', ready q' /\ byte_call q index position q').

End Host.

Definition tr_linked (root_m tr_m : module) (root_inst tr_inst : moduleinst)
    (adapter_read adapter_write adapter_count adapter_byte
     root_read root_write root_count root_byte root_exit : funcaddr) (q : machine) : Prop :=
  linked (snd q) root_m root_inst
    (root_all_imports adapter_read adapter_write adapter_count adapter_byte) /\
  linked (snd q) tr_m tr_inst
    (tr_imports root_read root_write root_count root_byte root_exit).

(* For every host meeting the model, every linking the host keeps, and every
   valid pair of literal ASCII translation sets: calling tr's `_start` from
   any ready state consumes all of stdin, appends `translate set1 set2 stdin`
   to stdout, and calls root's `exit` export once with status 0. Whatever
   that exit call does from that state, returning with no values or trapping,
   `_start` ends the same way, between the same states. *)
Definition tr_stdin (root_m tr_m : module) : Prop :=
  forall stdin stdout set1 set2 (ready : machine -> Prop) root_inst tr_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_read root_write root_count root_byte root_exit entry,
    exported root_m root_inst "read_byte" root_read ->
    exported root_m root_inst "write_byte" root_write ->
    exported root_m root_inst "arg_count" root_count ->
    exported root_m root_inst "arg_byte" root_byte ->
    exported root_m root_inst "exit" root_exit ->
    exported tr_m tr_inst "_start" entry ->
    (forall q, ready q ->
       tr_linked root_m tr_m root_inst tr_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_read root_write root_count root_byte root_exit q) ->
    host_model stdin stdout [set1; set2]
      adapter_read adapter_write adapter_count adapter_byte ready ->
    valid_sets set1 set2 ->
    forall q, ready q ->
      exists mid,
        ready mid /\
        stdin (fst mid) = [] /\
        stdout (fst mid) = stdout (fst q) ++ translate set1 set2 (stdin (fst q)) /\
        forall q' final,
          exit_end final ->
          (forall f, reduce_trans (fst mid, snd mid, f,
                                   invocation root_exit [i32 (command_status false)])
                                  (fst q', snd q', f, final)) ->
          forall caller,
            reduce_trans (fst q, snd q, caller, invocation entry [])
                         (fst q', snd q', caller, final).

End Execution.

(* The tr.translate milestone: `_start` translates stdin according to SET1
   and SET2 and exits with status 0 through root.exit. The proof is checked
   against this type exactly:

     Theorem translate_accepted : TrContract.translate_stream root_bytes tr_bytes. *)
Definition translate_stream (root_bytes tr_bytes : list Byte.byte) : Prop :=
  exists root_m tr_m,
    run_parse_module root_bytes = Some root_m /\
    run_parse_module tr_bytes = Some tr_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @tr_linkable hfc memory root_m tr_m /\
      @tr_stdin hfc memory runtime root_m tr_m.

(* tr's headline: the conjunction of its milestones, in the order
   milestones.json lists them. *)
Definition accepted (root_bytes tr_bytes : list Byte.byte) : Prop :=
  translate_stream root_bytes tr_bytes.
