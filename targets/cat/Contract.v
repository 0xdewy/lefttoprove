From Stdlib Require Import List NArith ZArith Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
From Specs Require Import RootContract.
Import ListNotations RootContract.

(* Milestone 1: stdin-only byte copy through the root byte I/O interface,
   one byte per call. This file is the whole statement a proof is accepted
   against. Every name it mentions is defined here or in RootContract, so a
   submission supplies only the artifact bytes and a proof of each milestone's
   statement, such as `copy`. *)

Inductive copy_outcome :=
| Copied (stdout : list Byte.byte)
| Failed (stdout : list Byte.byte).

Definition prepend (value : Byte.byte) (outcome : copy_outcome) : copy_outcome :=
  match outcome with
  | Copied stdout => Copied (value :: stdout)
  | Failed stdout => Failed (value :: stdout)
  end.

(* A successful write emits its byte. A failed one emits no byte at this
   abstract boundary. An incomplete trace has no specified final outcome. *)
Fixpoint copy_spec (reads : list read_event) (writes : list bool)
  : option copy_outcome :=
  match reads with
  | [] => None
  | EndOfInput :: _ => Some (Copied [])
  | ReadError :: _ => Some (Failed [])
  | NextByte value :: rest =>
      match writes with
      | [] => None
      | false :: _ => Some (Failed [])
      | true :: remaining => option_map (prepend value) (copy_spec rest remaining)
      end
  end.

Example preserves_nul :
  copy_spec [NextByte Byte.x00; NextByte Byte.x61; EndOfInput] [true; true]
  = Some (Copied [Byte.x00; Byte.x61]).
Proof. reflexivity. Qed.

Example preserves_prefix_on_write_error :
  copy_spec [NextByte Byte.x61; NextByte Byte.x62; EndOfInput] [true; false]
  = Some (Failed [Byte.x61]).
Proof. reflexivity. Qed.

Example preserves_prefix_on_read_error :
  copy_spec [NextByte Byte.x61; ReadError] [true] = Some (Failed [Byte.x61]).
Proof. reflexivity. Qed.

(* `copy` returns 0 after copying to end of input and 1 after a failure. *)
Definition status (outcome : copy_outcome) : Z :=
  match outcome with Copied _ => 0 | Failed _ => 1 end.

(* The status is root's command status for whether the copy failed. *)
Example status_is_command_status outcome :
  status outcome = command_status (match outcome with Copied _ => false | Failed _ => true end).
Proof. destruct outcome; reflexivity. Qed.

Definition written (outcome : copy_outcome) : list Byte.byte :=
  match outcome with Copied stdout | Failed stdout => stdout end.

Definition i32 (n : Z) : value := word (Wasm_int.Int32.repr n).
Definition byte_value (b : Byte.byte) : value := i32 (Z.of_N (Byte.to_N b)).

(* cat's imports: root.read_byte and root.write_byte are root's exports.
   Other imports, such as root_host.fail for the command shim, are linked to
   arbitrary addresses, so `copy` must not depend on them. *)
Definition cat_imports (root_read root_write : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  module_name = byte_name "root" ->
  (import_name = byte_name "read_byte" -> address = root_read) /\
  (import_name = byte_name "write_byte" -> address = root_write).

(* The cat.exit milestone's imports: also root.exit is root's exit export.
   root_host.fail is no longer needed. *)
Definition cat_exit_imports (root_read root_write root_exit : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  cat_imports root_read root_write module_name import_name address /\
  (module_name = byte_name "root" -> import_name = byte_name "exit" -> address = root_exit).

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Definition machine := (host_state * store_record)%type.

(* Non-vacuity: some store and instances satisfy every linking hypothesis of
   the statement at once. *)
Definition cat_linkable (root_m cat_m : module) : Prop :=
  exists (s : store_record) root_inst cat_inst adapter_read adapter_write
         root_read root_write entry,
    linked s root_m root_inst (root_imports adapter_read adapter_write) /\
    linked s cat_m cat_inst (cat_imports root_read root_write) /\
    exported root_m root_inst "read_byte" root_read /\
    exported root_m root_inst "write_byte" root_write /\
    exported cat_m cat_inst "copy" entry.

Section Host.
(* The host model. stdin and stdout are any views of the host state as byte
   streams, and the adapter functions are any addresses. *)
Variables (stdin stdout : host_state -> list Byte.byte)
          (adapter_read adapter_write : funcaddr).

(* One adapter read, called from any frame, returns the encoded event.
   It leaves stdout alone. A byte is taken from the front of stdin; end of
   input happens only on empty stdin; a failed read consumes nothing. *)
Definition read_call (q : machine) (event : read_event) (q' : machine) : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation adapter_read [])
                          (fst q', snd q', f, [v_to_e (i32 (read_result event))])) /\
  stdout (fst q') = stdout (fst q) /\
  match event with
  | NextByte b => stdin (fst q) = b :: stdin (fst q')
  | EndOfInput => stdin (fst q) = [] /\ stdin (fst q') = []
  | ReadError => stdin (fst q') = stdin (fst q)
  end.

(* One adapter write of byte b, called from any frame, returns the encoded
   result. It leaves stdin alone, and appends b to stdout when it reports
   success and nothing when it reports failure. *)
Definition write_call (q : machine) (b : Byte.byte) (ok : bool) (q' : machine) : Prop :=
  (forall f, reduce_trans (fst q, snd q, f, invocation adapter_write [byte_value b])
                          (fst q', snd q', f, [v_to_e (i32 (write_result ok))])) /\
  stdin (fst q') = stdin (fst q) /\
  stdout (fst q') = stdout (fst q) ++ (if ok then [b] else []).

(* `serves good q reads writes q'`: starting in q, the host answers the
   reads and writes of a byte-at-a-time copy with these events, in states
   where `good` holds before every call, and ends in q'. The lists may run
   past the point where copying stops; copy_spec ignores the rest. *)
Inductive serves (good : machine -> Prop)
  : machine -> list read_event -> list bool -> machine -> Prop :=
| serves_end q q' reads writes :
    good q -> read_call q EndOfInput q' ->
    serves good q (EndOfInput :: reads) writes q'
| serves_read_error q q' reads writes :
    good q -> read_call q ReadError q' ->
    serves good q (ReadError :: reads) writes q'
| serves_write_error q mid q' b reads writes :
    good q -> read_call q (NextByte b) mid ->
    good mid -> write_call mid b false q' ->
    serves good q (NextByte b :: reads) (false :: writes) q'
| serves_byte q mid next q' b reads writes :
    good q -> read_call q (NextByte b) mid ->
    good mid -> write_call mid b true next ->
    serves good next reads writes q' ->
    serves good q (NextByte b :: reads) (true :: writes) q'.

End Host.

(* Both instances are linked in the state's store. *)
Definition cat_linked (root_m cat_m : module) (root_inst cat_inst : moduleinst)
    (adapter_read adapter_write root_read root_write : funcaddr) (q : machine) : Prop :=
  linked (snd q) root_m root_inst (root_imports adapter_read adapter_write) /\
  linked (snd q) cat_m cat_inst (cat_imports root_read root_write).

(* Every trace. For every host trace that keeps both instances linked,
   calling cat's `copy` export from any frame runs from the first to the last
   state of the trace and returns the status of copy_spec's outcome. stdout
   gains exactly the bytes written, which are a prefix of stdin, and after
   success they are all of stdin and stdin is empty. *)
Definition copies_traces (root_m cat_m : module) : Prop :=
  forall stdin stdout root_inst cat_inst
         adapter_read adapter_write root_read root_write entry,
    exported root_m root_inst "read_byte" root_read ->
    exported root_m root_inst "write_byte" root_write ->
    exported cat_m cat_inst "copy" entry ->
    forall q reads writes q',
      serves stdin stdout adapter_read adapter_write
        (cat_linked root_m cat_m root_inst cat_inst
           adapter_read adapter_write root_read root_write)
        q reads writes q' ->
      exists outcome,
        copy_spec reads writes = Some outcome /\
        (forall caller,
           reduce_trans (fst q, snd q, caller, invocation entry [])
                        (fst q', snd q', caller, [v_to_e (i32 (status outcome))])) /\
        stdout (fst q') = stdout (fst q) ++ written outcome /\
        (exists rest, stdin (fst q) = written outcome ++ rest) /\
        match outcome with
        | Copied copied => stdin (fst q) = copied /\ stdin (fst q') = []
        | Failed _ => True
        end.

(* Finite stdin. `ready` is any invariant the host keeps between calls that
   implies both instances are linked. From a ready state every read returns
   the next stdin byte, or -1 on empty stdin, and every write succeeds. Then
   calling `copy` from any ready state returns 0, stdout gains all of stdin,
   and stdin ends empty. *)
Definition copies_stdin (root_m cat_m : module) : Prop :=
  forall stdin stdout (ready : machine -> Prop) root_inst cat_inst
         adapter_read adapter_write root_read root_write entry,
    exported root_m root_inst "read_byte" root_read ->
    exported root_m root_inst "write_byte" root_write ->
    exported cat_m cat_inst "copy" entry ->
    (forall q, ready q ->
       cat_linked root_m cat_m root_inst cat_inst
         adapter_read adapter_write root_read root_write q) ->
    (forall q, ready q -> exists q', ready q' /\
       read_call stdin stdout adapter_read q
         (match stdin (fst q) with [] => EndOfInput | b :: _ => NextByte b end) q') ->
    (forall q b, ready q -> exists q', ready q' /\
       write_call stdin stdout adapter_write q b true q') ->
    forall q, ready q ->
      exists q',
        (forall caller,
           reduce_trans (fst q, snd q, caller, invocation entry [])
                        (fst q', snd q', caller, [v_to_e (i32 0)])) /\
        stdout (fst q') = stdout (fst q) ++ stdin (fst q) /\
        stdin (fst q') = [].

(* Non-vacuity for cat.exit: some store links root, with its read, write and
   exit exports, and cat, with all three root imports bound and `_start`
   exported. *)
Definition cat_exit_linkable (root_m cat_m : module) : Prop :=
  exists (s : store_record) root_inst cat_inst adapter_read adapter_write
         root_read root_write root_exit entry,
    linked s root_m root_inst (root_imports adapter_read adapter_write) /\
    linked s cat_m cat_inst (cat_exit_imports root_read root_write root_exit) /\
    exported root_m root_inst "read_byte" root_read /\
    exported root_m root_inst "write_byte" root_write /\
    exported root_m root_inst "exit" root_exit /\
    exported cat_m cat_inst "_start" entry.

(* Both instances are linked, with cat's exit import bound to root's exit. *)
Definition cat_exit_linked (root_m cat_m : module) (root_inst cat_inst : moduleinst)
    (adapter_read adapter_write root_read root_write root_exit : funcaddr)
    (q : machine) : Prop :=
  linked (snd q) root_m root_inst (root_imports adapter_read adapter_write) /\
  linked (snd q) cat_m cat_inst (cat_exit_imports root_read root_write root_exit).

(* Every trace ends through root.exit. For every host trace that keeps both
   instances linked, cat's `_start` copies as `copy` does and then calls
   root's exit export once, with the status of copy_spec's outcome: 0 after
   copying to end of input and 1 after a failure, which is
   RootContract.command_status of whether it failed. Whatever that exit call
   does from the trace's last state, returning with no values or trapping,
   calling `_start` from any frame ends the same way, between the same
   states. So `_start` returns right after exit returns, and nothing after
   the call can change the run's status. *)
Definition exits_with_status (root_m cat_m : module) : Prop :=
  forall stdin stdout root_inst cat_inst
         adapter_read adapter_write root_read root_write root_exit entry,
    exported root_m root_inst "read_byte" root_read ->
    exported root_m root_inst "write_byte" root_write ->
    exported root_m root_inst "exit" root_exit ->
    exported cat_m cat_inst "_start" entry ->
    forall q reads writes mid,
      serves stdin stdout adapter_read adapter_write
        (cat_exit_linked root_m cat_m root_inst cat_inst
           adapter_read adapter_write root_read root_write root_exit)
        q reads writes mid ->
      exists outcome,
        copy_spec reads writes = Some outcome /\
        forall q' final,
          exit_end final ->
          (forall f, reduce_trans (fst mid, snd mid, f, invocation root_exit [i32 (status outcome)])
                                  (fst q', snd q', f, final)) ->
          forall caller,
            reduce_trans (fst q, snd q, caller, invocation entry [])
                         (fst q', snd q', caller, final).

End Execution.

(* The accepted statement. root_bytes is the assembled targets/root/root.wat
   and cat_bytes is the submitted cat.wasm, embedded by the replay
   environment. The proof is checked against this type exactly:

     Theorem copy_accepted : CatContract.copy root_bytes cat_bytes. *)
Definition copy (root_bytes cat_bytes : list Byte.byte) : Prop :=
  exists root_m cat_m,
    run_parse_module root_bytes = Some root_m /\
    run_parse_module cat_bytes = Some cat_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @cat_linkable hfc memory root_m cat_m /\
      @copies_traces hfc memory runtime root_m cat_m /\
      @copies_stdin hfc memory runtime root_m cat_m.

(* The cat.exit milestone: `_start` reports copy's outcome through
   root.exit. The proof is checked against this type exactly:

     Theorem exit_status_accepted : CatContract.exit_status root_bytes cat_bytes. *)
Definition exit_status (root_bytes cat_bytes : list Byte.byte) : Prop :=
  exists root_m cat_m,
    run_parse_module root_bytes = Some root_m /\
    run_parse_module cat_bytes = Some cat_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @cat_exit_linkable hfc memory root_m cat_m /\
      @exits_with_status hfc memory runtime root_m cat_m.

(* cat's headline: the conjunction of its milestones, in the order
   milestones.json lists them. The acceptance check requires this shape, and
   accepts cat once every milestone's theorem is checked. A scope pull
   request adds a milestone by defining its statement above, adding it here
   and registering it in milestones.json. Proved milestones stay checked. *)
Definition accepted (root_bytes cat_bytes : list Byte.byte) : Prop :=
  copy root_bytes cat_bytes /\ exit_status root_bytes cat_bytes.
