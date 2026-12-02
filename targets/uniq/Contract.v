From Stdlib Require Import List NArith ZArith Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
From Specs Require RootContract.
Import ListNotations.

(* The uniq milestone: stdin-only `uniq` with no options, reading through
   root's read_byte and writing through root's write_byte, one byte per
   call. This file is the whole statement a proof is accepted against.
   Every name a proof must satisfy is defined here, so a submission
   supplies only the artifact bytes and a proof of each milestone's
   statement, such as `adjacent`. *)

(** * Line-level specification *)

Fixpoint equal_line (left right : list Byte.byte) : bool :=
  match left, right with
  | [], [] => true
  | a :: left_rest, b :: right_rest =>
      if Byte.eqb a b then equal_line left_rest right_rest else false
  | _, _ => false
  end.

(* Keep the first line of each run of equal adjacent lines. Lines are
   represented without their LF terminator. *)
Fixpoint distinct_runs (previous : option (list Byte.byte)) (lines : list (list Byte.byte))
  : list (list Byte.byte) :=
  match lines with
  | [] => []
  | line :: rest =>
      let remaining := distinct_runs (Some line) rest in
      match previous with
      | Some last => if equal_line last line then remaining else line :: remaining
      | None => line :: remaining
      end
  end.

(** * Byte-level specification *)

(* Split input into lines without their LF. `line` holds the bytes of the
   current line read so far. A final line without LF is still a line, as
   in GNU uniq. Empty input has no lines. *)
Fixpoint split_lines (line : list Byte.byte) (input : list Byte.byte) : list (list Byte.byte) :=
  match input with
  | [] => match line with [] => [] | _ => [line] end
  | b :: rest =>
      if Byte.eqb b Byte.x0a then line :: split_lines [] rest
      else split_lines (line ++ [b]) rest
  end.

Definition lines (input : list Byte.byte) := split_lines [] input.

(* Every output line ends with LF, including one made from a final
   unterminated input line. *)
Definition unlines (ls : list (list Byte.byte)) : list Byte.byte :=
  List.concat (List.map (fun line => line ++ [Byte.x0a]) ls).

Definition uniq_output (input : list Byte.byte) : list Byte.byte :=
  unlines (distinct_runs None (lines input)).

(* Runs collapse. A repeat in a separate run stays, so global
   deduplication is wrong. *)
Example keeps_separated_repeats :
  uniq_output [Byte.x61; Byte.x0a; Byte.x61; Byte.x0a; Byte.x62; Byte.x0a; Byte.x61; Byte.x0a]
  = [Byte.x61; Byte.x0a; Byte.x62; Byte.x0a; Byte.x61; Byte.x0a].
Proof. reflexivity. Qed.

Example rejects_global_dedup :
  uniq_output [Byte.x61; Byte.x0a; Byte.x61; Byte.x0a; Byte.x62; Byte.x0a; Byte.x61; Byte.x0a]
  <> [Byte.x61; Byte.x0a; Byte.x62; Byte.x0a].
Proof. discriminate. Qed.

(* Repeated blank lines collapse to one blank line. *)
Example blank_lines : uniq_output [Byte.x0a; Byte.x0a] = [Byte.x0a].
Proof. reflexivity. Qed.

Example empty_input : uniq_output [] = [].
Proof. reflexivity. Qed.

(* Lines compare as whole byte strings: a prefix is a different line, and
   so is a line that differs only by a trailing CR. *)
Example prefix_is_distinct :
  uniq_output [Byte.x61; Byte.x62; Byte.x0a; Byte.x61; Byte.x0a]
  = [Byte.x61; Byte.x62; Byte.x0a; Byte.x61; Byte.x0a].
Proof. reflexivity. Qed.

Example cr_is_distinct :
  uniq_output [Byte.x61; Byte.x0d; Byte.x0a; Byte.x61; Byte.x0a]
  = [Byte.x61; Byte.x0d; Byte.x0a; Byte.x61; Byte.x0a].
Proof. reflexivity. Qed.

(* A final line without LF is a line. It is compared without the LF and
   written with one, as GNU uniq does. *)
Example unterminated_distinct :
  uniq_output [Byte.x61; Byte.x0a; Byte.x62] = [Byte.x61; Byte.x0a; Byte.x62; Byte.x0a].
Proof. reflexivity. Qed.

Example unterminated_repeat :
  uniq_output [Byte.x61; Byte.x0a; Byte.x61] = [Byte.x61; Byte.x0a].
Proof. reflexivity. Qed.

Example rejects_dropped_final_line :
  uniq_output [Byte.x61; Byte.x0a; Byte.x62] <> [Byte.x61; Byte.x0a].
Proof. discriminate. Qed.

(* NUL is an ordinary byte. *)
Example nul_is_a_byte :
  uniq_output [Byte.x00; Byte.x0a; Byte.x0a] = [Byte.x00; Byte.x0a; Byte.x0a].
Proof. reflexivity. Qed.

(* Each line, without its LF, must be shorter than this. The bound is
   fixed here rather than chosen by the submission. It is far above
   POSIX's LINE_MAX of 2048. The total input is unbounded. *)
Definition line_bound : nat := Nat.pow 2 20.

(** * Execution model *)

Definition byte_name := String.list_byte_of_string.
Definition invocation (address : funcaddr) (args : list value) :=
  v_to_e_list args ++ [AI_invoke address].
Definition word (z : Z) : value := VAL_num (VAL_int32 (Wasm_int.Int32.repr z)).
Definition byte_value (b : Byte.byte) : value := word (Z.of_N (Byte.to_N b)).

(* root's read_byte result encoding, as in RootContract. *)
Definition next_read (input : list Byte.byte) : Z :=
  match input with
  | [] => -1
  | value :: _ => Z.of_N (Byte.to_N value)
  end.

(* `exported m inst name address`: the module exports a function under
   this name and the instance resolves that export to this address. *)
Definition exported (m : module) (inst : moduleinst) (name : string) (address : funcaddr) :=
  exists index,
    In (Build_module_export (byte_name name) (MED_func index)) (mod_exports m) /\
    lookup_N (inst_funcs inst) index = Some address.

(* root's pinned imports: root_host.read_byte and root_host.write_byte are
   the host adapters. *)
Definition root_imports (adapter_read adapter_write : funcaddr)
    (module_name import_name : name) address :=
  module_name = byte_name "root_host" ->
  (import_name = byte_name "read_byte" -> address = adapter_read) /\
  (import_name = byte_name "write_byte" -> address = adapter_write).

(* uniq's pinned imports: root.read_byte and root.write_byte are root's
   exports. Other imports, such as root_host.fail, are linked to arbitrary
   addresses, so `uniq` must not depend on them. *)
Definition uniq_imports (root_read root_write : funcaddr)
    (module_name import_name : name) address :=
  module_name = byte_name "root" ->
  (import_name = byte_name "read_byte" -> address = root_read) /\
  (import_name = byte_name "write_byte" -> address = root_write).

(* The uniq.exit milestone's imports: also root.exit is root's exit export.
   root_host.fail is no longer needed. *)
Definition uniq_exit_imports (root_read root_write root_exit : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  uniq_imports root_read root_write module_name import_name address /\
  (module_name = byte_name "root" -> import_name = byte_name "exit" -> address = root_exit).

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* `linked s m inst resolve`: inst is an instance of m in store s. Its
   function space is the imports followed by m's own functions, each stored
   with its decoded body. Every import resolves to a stored function with its declared type, and
   `resolve` fixes the
   address of the imports the milestone depends on. Its memories are m's own
   memories, each at least its declared minimum size, with arbitrary
   contents. Tables and globals are left unconstrained, so a proof cannot
   rely on them. *)
Definition linked (s : store_record) (m : module) (inst : moduleinst)
    (resolve : name -> name -> funcaddr -> Prop) : Prop :=
  inst_types inst = mod_types m /\
  (exists imports own,
    inst_funcs inst = imports ++ own /\
    Forall2 (fun import address =>
      (exists type_index type function,
        imp_desc import = MID_func type_index /\
        lookup_N (mod_types m) type_index = Some type /\
        lookup_N (s_funcs s) address = Some function /\
        cl_type function = type) /\
      resolve (imp_module import) (imp_name import) address)
      (mod_imports m) imports /\
    Forall2 (fun func address =>
      exists type,
        lookup_N (mod_types m) (modfunc_type func) = Some type /\
        lookup_N (s_funcs s) address = Some (FC_func_native type inst func))
      (mod_funcs m) own) /\
  Forall2 (fun mem address =>
    exists data,
      lookup_N (s_mems s) address = Some data /\
      (lim_min (modmem_type mem) * page_size <= operations.mem_length data)%N)
    (mod_mems m) (inst_mems inst).

Definition machine := (host_state * store_record)%type.

(* `own_write mems s s'`: s' is s with only the contents of the memories at
   `mems` changed. Each keeps its type and length. This is what uniq's
   stores into its own memory do. *)
Definition own_write (mems : list memaddr) (s s' : store_record) : Prop :=
  exists ms,
    s' = upd_s_mem s ms /\
    List.length ms = List.length (s_mems s) /\
    forall a old new,
      lookup_N (s_mems s) a = Some old -> lookup_N ms a = Some new ->
      new = old \/
      (In a mems /\ meminst_type new = meminst_type old /\
       operations.mem_length new = operations.mem_length old).

(* `keeps mems s s'`: the memories at `mems` are the same in s'. *)
Definition keeps (mems : list memaddr) (s s' : store_record) : Prop :=
  forall a, In a mems -> lookup_N (s_mems s') a = lookup_N (s_mems s) a.

(* The host model. `ready` is any invariant the host keeps between calls.
   `own` is uniq's memories, which the host can't see: writing to them
   keeps a state ready, and adapter calls leave them alone. From a ready
   state, calling the read adapter from any frame returns the next stdin
   byte, or -1 at end of input, and consumes exactly that byte. Calling the
   write adapter with a byte returns 0 and appends exactly that byte to
   stdout. Read and write errors are outside this milestone. *)
Definition stdio_host (stdin stdout : host_state -> list Byte.byte)
    (ready : machine -> Prop) (adapter_read adapter_write : funcaddr)
    (own : list memaddr) : Prop :=
  (forall h s s', ready (h, s) -> own_write own s s' -> ready (h, s')) /\
  (forall q, ready q ->
    exists q', ready q' /\
      stdin (fst q') = tl (stdin (fst q)) /\
      stdout (fst q') = stdout (fst q) /\
      keeps own (snd q) (snd q') /\
      forall f,
        reduce_trans (fst q, snd q, f, invocation adapter_read [])
                     (fst q', snd q', f, [v_to_e (word (next_read (stdin (fst q))))])) /\
  (forall q b, ready q ->
    exists q', ready q' /\
      stdin (fst q') = stdin (fst q) /\
      stdout (fst q') = stdout (fst q) ++ [b] /\
      keeps own (snd q) (snd q') /\
      forall f,
        reduce_trans (fst q, snd q, f, invocation adapter_write [byte_value b])
                     (fst q', snd q', f, [v_to_e (word 0)])).

(* For every host meeting the model, and every linking of root and uniq
   that the host preserves, calling uniq's `uniq` export from any ready
   state whose stdin lines are each shorter than `line_bound` returns no
   values, consumes all of stdin, and appends exactly `uniq_output stdin`
   to stdout. *)
Definition dedups_stdin (root_m uniq_m : module) : Prop :=
  forall (stdin stdout : host_state -> list Byte.byte) (ready : machine -> Prop)
         (root_inst uniq_inst : moduleinst)
         (adapter_read adapter_write root_read root_write entry : funcaddr),
    stdio_host stdin stdout ready adapter_read adapter_write (inst_mems uniq_inst) ->
    (forall q, ready q ->
       linked (snd q) root_m root_inst (root_imports adapter_read adapter_write) /\
       linked (snd q) uniq_m uniq_inst (uniq_imports root_read root_write)) ->
    exported root_m root_inst "read_byte" root_read ->
    exported root_m root_inst "write_byte" root_write ->
    exported uniq_m uniq_inst "uniq" entry ->
    forall q f,
      ready q ->
      Forall (fun line => List.length line < line_bound) (lines (stdin (fst q))) ->
      exists q',
        stdin (fst q') = [] /\
        stdout (fst q') = stdout (fst q) ++ uniq_output (stdin (fst q)) /\
        reduce_trans (fst q, snd q, f, invocation entry []) (fst q', snd q', f, []).

(* Non-vacuity. The hypotheses of `dedups_stdin` are all about the
   artifacts, so an artifact that can't be linked, or that doesn't export
   `uniq`, would make `dedups_stdin` hold trivially. `linkable` rules that
   out: some store links both modules as `dedups_stdin` assumes, with
   root's read_byte and write_byte and uniq's uniq exported. *)
Definition linkable (root_m uniq_m : module) : Prop :=
  exists (s : store_record) (root_inst uniq_inst : moduleinst)
         (adapter_read adapter_write root_read root_write entry : funcaddr),
    linked s root_m root_inst (root_imports adapter_read adapter_write) /\
    linked s uniq_m uniq_inst (uniq_imports root_read root_write) /\
    exported root_m root_inst "read_byte" root_read /\
    exported root_m root_inst "write_byte" root_write /\
    exported uniq_m uniq_inst "uniq" entry.

(* The uniq.exit host model: `stdio_host` with one more answer. At the end
   of stdin a read returns -1, or -2 when `read_fails` holds, and consumes
   nothing. No call changes `read_fails`. Write errors are outside this
   milestone. *)
Definition failing_stdio_host (stdin stdout : host_state -> list Byte.byte)
    (read_fails : host_state -> bool)
    (ready : machine -> Prop) (adapter_read adapter_write : funcaddr)
    (own : list memaddr) : Prop :=
  (forall h s s', ready (h, s) -> own_write own s s' -> ready (h, s')) /\
  (forall q, ready q ->
    exists q', ready q' /\
      stdin (fst q') = tl (stdin (fst q)) /\
      read_fails (fst q') = read_fails (fst q) /\
      stdout (fst q') = stdout (fst q) /\
      keeps own (snd q) (snd q') /\
      forall f,
        reduce_trans (fst q, snd q, f, invocation adapter_read [])
                     (fst q', snd q', f,
                      [v_to_e (word (match stdin (fst q) with
                                     | [] => if read_fails (fst q) then -2 else -1
                                     | _ => next_read (stdin (fst q))
                                     end))])) /\
  (forall q b, ready q ->
    exists q', ready q' /\
      stdin (fst q') = stdin (fst q) /\
      read_fails (fst q') = read_fails (fst q) /\
      stdout (fst q') = stdout (fst q) ++ [b] /\
      keeps own (snd q) (snd q') /\
      forall f,
        reduce_trans (fst q, snd q, f, invocation adapter_write [byte_value b])
                     (fst q', snd q', f, [v_to_e (word 0)])).

(* For every host meeting the model, and every linking of root and uniq
   that the host preserves, calling uniq's `_start` from any ready state
   whose stdin lines are each shorter than `line_bound` writes exactly
   `uniq_output stdin`, then calls root's exit export once: with 0 at end
   of input and with 1 when the read past the last byte fails, which is
   RootContract.command_status of whether it failed. Whatever that exit
   call does from the state after the output, returning with no values or
   trapping (RootContract.exit_end), `_start` ends the same way, between
   the same states. *)
Definition dedups_with_status (root_m uniq_m : module) : Prop :=
  forall (stdin stdout : host_state -> list Byte.byte) read_fails (ready : machine -> Prop)
         (root_inst uniq_inst : moduleinst)
         (adapter_read adapter_write root_read root_write root_exit entry : funcaddr),
    failing_stdio_host stdin stdout read_fails ready adapter_read adapter_write
      (inst_mems uniq_inst) ->
    (forall q, ready q ->
       linked (snd q) root_m root_inst (root_imports adapter_read adapter_write) /\
       linked (snd q) uniq_m uniq_inst (uniq_exit_imports root_read root_write root_exit)) ->
    exported root_m root_inst "read_byte" root_read ->
    exported root_m root_inst "write_byte" root_write ->
    exported root_m root_inst "exit" root_exit ->
    exported uniq_m uniq_inst "_start" entry ->
    forall q,
      ready q ->
      Forall (fun line => List.length line < line_bound) (lines (stdin (fst q))) ->
      exists mid,
        stdout (fst mid) = stdout (fst q) ++ uniq_output (stdin (fst q)) /\
        forall q' final,
          RootContract.exit_end final ->
          (forall f, reduce_trans (fst mid, snd mid, f,
                                   invocation root_exit
                                     [word (RootContract.command_status (read_fails (fst q)))])
                                  (fst q', snd q', f, final)) ->
          forall f,
            reduce_trans (fst q, snd q, f, invocation entry [])
                         (fst q', snd q', f, final).

(* Non-vacuity for uniq.exit: some store links both modules as
   `dedups_with_status` assumes, with root's read_byte, write_byte and exit
   and uniq's `_start` exported. *)
Definition exit_linkable (root_m uniq_m : module) : Prop :=
  exists (s : store_record) (root_inst uniq_inst : moduleinst)
         (adapter_read adapter_write root_read root_write root_exit entry : funcaddr),
    linked s root_m root_inst (root_imports adapter_read adapter_write) /\
    linked s uniq_m uniq_inst (uniq_exit_imports root_read root_write root_exit) /\
    exported root_m root_inst "read_byte" root_read /\
    exported root_m root_inst "write_byte" root_write /\
    exported root_m root_inst "exit" root_exit /\
    exported uniq_m uniq_inst "_start" entry.

End Execution.

(* The accepted statement. root_bytes and uniq_bytes are the assembled
   targets/root/root.wat and the submitted uniq.wasm, embedded by the
   replay environment. The proof is checked against this type exactly:

     Theorem adjacent_accepted : UniqContract.adjacent root_bytes uniq_bytes. *)
Definition adjacent (root_bytes uniq_bytes : list Byte.byte) : Prop :=
  exists root_m uniq_m,
    run_parse_module root_bytes = Some root_m /\
    run_parse_module uniq_bytes = Some uniq_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @linkable hfc memory root_m uniq_m /\
      @dedups_stdin hfc memory runtime root_m uniq_m.

(* The uniq.exit milestone: `_start` writes uniq's output and ends through
   root.exit with uniq's status. The proof is checked against this type
   exactly:

     Theorem exit_status_accepted : UniqContract.exit_status root_bytes uniq_bytes. *)
Definition exit_status (root_bytes uniq_bytes : list Byte.byte) : Prop :=
  exists root_m uniq_m,
    run_parse_module root_bytes = Some root_m /\
    run_parse_module uniq_bytes = Some uniq_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @exit_linkable hfc memory root_m uniq_m /\
      @dedups_with_status hfc memory runtime root_m uniq_m.

(* uniq's headline: the conjunction of its milestones, in the order
   milestones.json lists them. The acceptance check requires this shape, and
   accepts uniq once every milestone's theorem is checked. A scope pull
   request adds a milestone by defining its statement above, adding it here
   and registering it in milestones.json. Proved milestones stay checked. *)
Definition accepted (root_bytes uniq_bytes : list Byte.byte) : Prop :=
  adjacent root_bytes uniq_bytes /\ exit_status root_bytes uniq_bytes.
