From Stdlib Require Import List NArith ZArith Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
From Specs Require Import RootContract.
Import ListNotations RootContract.

(* Milestone 1: `dirname NAME` for a nonempty relative pathname with no NUL
   or leading hyphen, through root's byte I/O, argument and exit interfaces.
   This file is the whole statement a proof is accepted against. Every name
   it mentions is defined here or in RootContract, so a submission supplies
   only the artifact bytes and a proof of each milestone's statement, such
   as `parent`. *)

Definition slash : Byte.byte := Byte.x2f.
Definition dot : Byte.byte := Byte.x2e.
Definition hyphen : Byte.byte := Byte.x2d.
Definition lf : Byte.byte := Byte.x0a.

Fixpoint drop_leading_slashes (bytes : list Byte.byte) : list Byte.byte :=
  match bytes with
  | b :: rest => if Byte.eqb b slash then drop_leading_slashes rest else b :: rest
  | [] => []
  end.

Fixpoint drop_leading_nonslashes (bytes : list Byte.byte) : list Byte.byte :=
  match bytes with
  | b :: rest => if Byte.eqb b slash then b :: rest else drop_leading_nonslashes rest
  | [] => []
  end.

(* Strip trailing slashes. If no slash remains, output `.`. Otherwise remove
   the final component and strip trailing slashes from what precedes it.
   For any nonempty relative pathname, `parent_rev` is empty iff the
   trailing-slash-stripped pathname contains no slash. *)
Definition dirname_stem (name : list Byte.byte) : list Byte.byte :=
  let trimmed := drop_leading_slashes (rev name) in
  let before_last := drop_leading_nonslashes trimmed in
  let parent_rev := drop_leading_slashes before_last in
  match parent_rev with
  | [] => [dot]
  | _ => rev parent_rev
  end.

Definition dirname_output (name : list Byte.byte) : list Byte.byte :=
  dirname_stem name ++ [lf].

Example single_component :
  dirname_output (byte_name "foo") = byte_name "." ++ [lf].
Proof. reflexivity. Qed.

Example single_component_trailing_slash :
  dirname_output (byte_name "foo/") = byte_name "." ++ [lf].
Proof. reflexivity. Qed.

Example two_components :
  dirname_output (byte_name "a/b") = byte_name "a" ++ [lf].
Proof. reflexivity. Qed.

Example repeated_and_trailing_slashes :
  dirname_output (byte_name "a///b///") = byte_name "a" ++ [lf].
Proof. reflexivity. Qed.

Example dot_components :
  dirname_output (byte_name "../foo") = byte_name ".." ++ [lf].
Proof. reflexivity. Qed.

Example trailing_dot_component :
  dirname_output (byte_name "a/.") = byte_name "a" ++ [lf].
Proof. reflexivity. Qed.

(* Input domain: one nonempty relative pathname (does not start with `/`),
   with no leading `-` and no NUL byte. *)
Definition valid_relative_name (name : list Byte.byte) : Prop :=
  match name with
  | [] => False
  | first :: _ =>
      first <> slash /\
      first <> hyphen /\
      ~ In Byte.x00 name
  end.

(* root's arg_byte takes the position as an i32, so a command can only see
   the first 2^32 bytes of an argument. *)
Definition addressable (args : list (list Byte.byte)) : Prop :=
  Forall (fun arg => List.length arg < Nat.pow 2 32) args.

Definition i32 (n : Z) : value := word (Wasm_int.Int32.repr n).
Definition byte_value (b : Byte.byte) : value := i32 (Z.of_N (Byte.to_N b)).

(* dirname's imports: root.write_byte, root.arg_count, root.arg_byte and
   root.exit are root's exports. Other imports are linked to arbitrary
   addresses, so dirname must not depend on them. *)
Definition dirname_imports (root_write root_count root_byte root_exit : funcaddr)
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
   exporting write_byte, arg_count, arg_byte and exit, and dirname exporting
   `_start`. *)
Definition dirname_linkable (root_m dirname_m : module) : Prop :=
  exists (s : store_record) root_inst dirname_inst
         adapter_read adapter_write adapter_count adapter_byte adapter_exit
         root_write root_count root_byte root_exit entry,
    linked s root_m root_inst
      (root_every_import adapter_read adapter_write adapter_count adapter_byte adapter_exit) /\
    linked s dirname_m dirname_inst
      (dirname_imports root_write root_count root_byte root_exit) /\
    exported root_m root_inst "write_byte" root_write /\
    exported root_m root_inst "arg_count" root_count /\
    exported root_m root_inst "arg_byte" root_byte /\
    exported root_m root_inst "exit" root_exit /\
    exported dirname_m dirname_inst "_start" entry.

Section Host.
(* The host model. stdin and stdout are any views of the host state as byte
   streams, args is any fixed argument list, and the adapter functions are
   any addresses. *)
Variables (stdin stdout : host_state -> list Byte.byte) (args : list (list Byte.byte))
          (adapter_write adapter_count adapter_byte : funcaddr).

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
   every write and argument call is answered as above and leads to another
   ready state. *)
Definition host_model (ready : machine -> Prop) : Prop :=
  (forall q b, ready q -> exists q', ready q' /\ write_call q b q') /\
  (forall q, ready q -> exists q', ready q' /\ count_call q q') /\
  (forall q index position, ready q -> exists q', ready q' /\ byte_call q index position q').

End Host.

(* Both instances are linked in the state's store. *)
Definition dirname_linked (root_m dirname_m : module) (root_inst dirname_inst : moduleinst)
    (adapter_read adapter_write adapter_count adapter_byte
     root_write root_count root_byte root_exit : funcaddr) (q : machine) : Prop :=
  linked (snd q) root_m root_inst
    (root_all_imports adapter_read adapter_write adapter_count adapter_byte) /\
  linked (snd q) dirname_m dirname_inst
    (dirname_imports root_write root_count root_byte root_exit).

(* For every host meeting the model, every linking the host keeps, and every
   single addressable nonempty relative pathname with no NUL or leading `-`:
   calling dirname's `_start` from any ready state appends `dirname_output name`
   to stdout, leaves stdin unchanged, and then calls root's `exit` export once
   with status 0. Whatever that exit call does from that state, returning with
   no values or trapping, `_start` ends the same way, between the same states. *)
Definition dirname_parent (root_m dirname_m : module) : Prop :=
  forall stdin stdout name (ready : machine -> Prop) root_inst dirname_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_write root_count root_byte root_exit entry,
    exported root_m root_inst "write_byte" root_write ->
    exported root_m root_inst "arg_count" root_count ->
    exported root_m root_inst "arg_byte" root_byte ->
    exported root_m root_inst "exit" root_exit ->
    exported dirname_m dirname_inst "_start" entry ->
    (forall q, ready q ->
       dirname_linked root_m dirname_m root_inst dirname_inst
         adapter_read adapter_write adapter_count adapter_byte
         root_write root_count root_byte root_exit q) ->
    host_model stdin stdout [name] adapter_write adapter_count adapter_byte ready ->
    valid_relative_name name ->
    addressable [name] ->
    forall q, ready q ->
      exists mid,
        ready mid /\
        stdin (fst mid) = stdin (fst q) /\
        stdout (fst mid) = stdout (fst q) ++ dirname_output name /\
        forall q' final,
          exit_end final ->
          (forall f, reduce_trans (fst mid, snd mid, f,
                                   invocation root_exit [i32 (command_status false)])
                                  (fst q', snd q', f, final)) ->
          forall caller,
            reduce_trans (fst q, snd q, caller, invocation entry [])
                         (fst q', snd q', caller, final).

End Execution.

(* The dirname.parent milestone: `_start` writes the parent text of a
   relative pathname and exits with status 0 through root.exit. The proof is
   checked against this type exactly:

     Theorem parent_accepted : DirnameContract.parent root_bytes dirname_bytes. *)
Definition parent (root_bytes dirname_bytes : list Byte.byte) : Prop :=
  exists root_m dirname_m,
    run_parse_module root_bytes = Some root_m /\
    run_parse_module dirname_bytes = Some dirname_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @dirname_linkable hfc memory root_m dirname_m /\
      @dirname_parent hfc memory runtime root_m dirname_m.

(* dirname's headline: the conjunction of its milestones, in the order
   milestones.json lists them. *)
Definition accepted (root_bytes dirname_bytes : list Byte.byte) : Prop :=
  parent root_bytes dirname_bytes.
