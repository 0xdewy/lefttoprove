From Stdlib Require Import List NArith ZArith Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
From Specs Require RootContract.
Import ListNotations.

(* The wc milestone: stdin-only `wc -l -c`, counted through root's
   byte-at-a-time read_byte. This file is the whole statement a proof is
   accepted against. Every name a proof must satisfy is defined here, so a
   submission supplies only the artifact bytes and a proof of each milestone's
   statement, such as `count`. *)

Definition counts (input : list Byte.byte) : nat * nat :=
  (List.length (List.filter (Byte.eqb Byte.x0a) input), List.length input).

Example counts_lines_and_bytes :
  counts [Byte.x61; Byte.x0a; Byte.x62; Byte.x0a; Byte.x63] = (2, 5).
Proof. reflexivity. Qed.

Example counts_empty : counts [] = (0, 0).
Proof. reflexivity. Qed.

(* A carriage return is a byte, not a line. *)
Example counts_cr_is_not_newline : counts [Byte.x0d] = (0, 1).
Proof. reflexivity. Qed.

(* A trailing line without LF adds a byte but no line. *)
Example counts_unterminated_line : counts [Byte.x61; Byte.x0a; Byte.x62] = (1, 3).
Proof. reflexivity. Qed.

(* The counter range is fixed here rather than chosen by the submission:
   `count` returns two unsigned i32 values, so the proof must cover every input
   shorter than 2^32 bytes. *)
Definition bound : nat := Nat.pow 2 32.

Definition byte_name := String.list_byte_of_string.
Definition word (n : nat) : value := VAL_num (VAL_int32 (Wasm_int.Int32.repr (Z.of_nat n))).
Definition invocation (address : funcaddr) (args : list value) :=
  v_to_e_list args ++ [AI_invoke address].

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

(* Look up the declared signature using Wasm function index order. *)
Definition declared_function_type (m : module) (index : funcidx) : option function_type :=
  let imports := map (fun import =>
    match imp_desc import with
    | MID_func type_index => lookup_N (mod_types m) type_index
    | _ => None
    end) (mod_imports m) in
  let own := map (fun func => lookup_N (mod_types m) (modfunc_type func)) (mod_funcs m) in
  match lookup_N (imports ++ own) index with
  | Some type => type
  | None => None
  end.

Definition count_exported (m : module) (inst : moduleinst) (address : funcaddr) : Prop :=
  exists index,
    In (Build_module_export (byte_name "count") (MED_func index)) (mod_exports m) /\
    lookup_N (inst_funcs inst) index = Some address /\
    declared_function_type m index = Some (Tf [] [T_num T_i32; T_num T_i32]).

(* root's only pinned import: root_host.read_byte is the host adapter. *)
Definition root_imports (adapter_read : funcaddr) (module_name import_name : name) address :=
  module_name = byte_name "root_host" -> import_name = byte_name "read_byte" ->
  address = adapter_read.

(* wc's only pinned import: root.read_byte is root's read_byte export.
   Other imports, such as root.write_byte for the CLI shim, are linked to
   arbitrary addresses, so `count` must not depend on them. *)
Definition wc_imports (root_read : funcaddr) (module_name import_name : name) address :=
  module_name = byte_name "root" -> import_name = byte_name "read_byte" ->
  address = root_read.

(* The wc.exit milestone's report: "%7d %7d\n" with the line and byte
   counts, in unsigned decimal, each right-aligned to 7 columns and wider
   when it needs more digits. *)
Definition digit (d : N) : Byte.byte :=
  match Byte.of_N (48 + d) with Some b => b | None => Byte.x30 end.

Fixpoint decimal_digits (fuel : nat) (n : N) : list Byte.byte :=
  match fuel with
  | O => []
  | S fuel' =>
      (if N.ltb n 10 then [] else decimal_digits fuel' (N.div n 10)) ++
      [digit (N.modulo n 10)]
  end.

(* Every count is below 2^32, which has at most 10 digits. *)
Definition decimal_text (n : nat) : list Byte.byte := decimal_digits 10 (N.of_nat n).

Definition field (width : nat) (n : nat) : list Byte.byte :=
  repeat Byte.x20 (width - List.length (decimal_text n)) ++ decimal_text n.

Definition report (input : list Byte.byte) : list Byte.byte :=
  field 7 (fst (counts input)) ++ [Byte.x20] ++ field 7 (snd (counts input)) ++ [Byte.x0a].

(* The two-line fixture: "one\ntwo\n" reports "      2       8\n". *)
Example report_two_lines :
  report [Byte.x6f; Byte.x6e; Byte.x65; Byte.x0a; Byte.x74; Byte.x77; Byte.x6f; Byte.x0a]
  = [Byte.x20; Byte.x20; Byte.x20; Byte.x20; Byte.x20; Byte.x20; Byte.x32; Byte.x20;
     Byte.x20; Byte.x20; Byte.x20; Byte.x20; Byte.x20; Byte.x20; Byte.x38; Byte.x0a].
Proof. reflexivity. Qed.

Example report_empty :
  report [] = repeat Byte.x20 6 ++ [Byte.x30; Byte.x20] ++ repeat Byte.x20 6 ++ [Byte.x30; Byte.x0a].
Proof. reflexivity. Qed.

(* The largest count has 10 digits and no padding. *)
Example decimal_text_max :
  decimal_digits 10 4294967295%N =
  [Byte.x34; Byte.x32; Byte.x39; Byte.x34; Byte.x39; Byte.x36; Byte.x37; Byte.x32; Byte.x39; Byte.x35].
Proof. reflexivity. Qed.

Definition i32 (n : Z) : value := VAL_num (VAL_int32 (Wasm_int.Int32.repr n)).

(* The wc.exit milestone's pinned imports. root's read_byte and write_byte
   imports are the host adapter's functions. wc's root.read_byte,
   root.write_byte and root.exit are root's exports. root_host.fail is no
   longer needed. *)
Definition root_io_imports (adapter_read adapter_write : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  module_name = byte_name "root_host" ->
  (import_name = byte_name "read_byte" -> address = adapter_read) /\
  (import_name = byte_name "write_byte" -> address = adapter_write).

Definition wc_exit_imports (root_read root_write root_exit : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  module_name = byte_name "root" ->
  (import_name = byte_name "read_byte" -> address = root_read) /\
  (import_name = byte_name "write_byte" -> address = root_write) /\
  (import_name = byte_name "exit" -> address = root_exit).

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* `linked s m inst resolve`: inst is an instance of m in store s. Its
   function space is the imports followed by m's own functions, each stored
   with its decoded body. Every import resolves to a stored function with its declared type, and
   `resolve` fixes the
   address of the imports the milestone depends on. All other instance
   fields (tables, memories, globals) are left unconstrained, so a proof
   cannot rely on them. *)
Definition linked (s : store_record) (m : module) (inst : moduleinst)
    (resolve : name -> name -> funcaddr -> Prop) : Prop :=
  inst_types inst = mod_types m /\
  exists imports own,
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
      (mod_funcs m) own.

Definition machine := (host_state * store_record)%type.

(* The host model. `ready` is any invariant the host keeps between calls.
   From a ready state, calling the adapter from any frame returns the next
   stdin byte, or -1 at end of input, consumes exactly that byte, and leads
   to another ready state. Read errors are outside this milestone. *)
Definition stdin_host (stdin : host_state -> list Byte.byte) (ready : machine -> Prop)
    (adapter_read : funcaddr) : Prop :=
  forall q, ready q ->
    exists q', ready q' /\
      stdin (fst q') = tl (stdin (fst q)) /\
      forall f,
        reduce_trans (fst q, snd q, f, invocation adapter_read [])
                     (fst q', snd q', f,
                      [v_to_e (VAL_num (VAL_int32 (Wasm_int.Int32.repr (next_read (stdin (fst q))))))]).

(* For every host meeting the model, and every linking of root and wc that
   the host preserves, calling wc's `count` export from any ready state whose
   stdin is shorter than `bound` returns the line and byte counts of that
   stdin. *)
Definition counts_stdin (root_m wc_m : module) : Prop :=
  forall (stdin : host_state -> list Byte.byte) (ready : machine -> Prop)
         (root_inst wc_inst : moduleinst)
         (adapter_read root_read entry : funcaddr),
    stdin_host stdin ready adapter_read ->
    (forall q, ready q ->
       linked (snd q) root_m root_inst (root_imports adapter_read) /\
       linked (snd q) wc_m wc_inst (wc_imports root_read)) ->
    exported root_m root_inst "read_byte" root_read ->
    exported wc_m wc_inst "count" entry ->
    forall q f,
      ready q ->
      List.length (stdin (fst q)) < bound ->
      exists q',
        reduce_trans (fst q, snd q, f, invocation entry [])
                     (fst q', snd q', f,
                      v_to_e_list [word (fst (counts (stdin (fst q))));
                                   word (snd (counts (stdin (fst q))))]).

(* Non-vacuity. The hypotheses of `counts_stdin` are all about the
   artifacts, so an artifact that can't be linked, or that doesn't export
   `count`, would make `counts_stdin` hold trivially. `linkable` rules that
   out: some store links both modules as `counts_stdin` assumes, with
   root's read_byte and wc's count exported. *)
Definition linkable (root_m wc_m : module) : Prop :=
  exists (s : store_record) (root_inst wc_inst : moduleinst)
         (adapter_read root_read entry : funcaddr),
    linked s root_m root_inst (root_imports adapter_read) /\
    linked s wc_m wc_inst (wc_imports root_read) /\
    exported root_m root_inst "read_byte" root_read /\
    count_exported wc_m wc_inst entry.

(* The wc.exit host model. stdin and stdout are any views of the host
   state as byte streams, and `read_fails` says whether reading past the
   last stdin byte fails (-2) instead of reporting end of input (-1). From
   a ready state:
   - a read returns the next stdin byte and consumes it, or at the end of
     stdin returns -1, or -2 when read_fails holds, and consumes nothing;
   - a write of any byte succeeds (0) and appends it to stdout.
   Each call leaves the other views alone and leads to another ready state.
   Write failures are outside this milestone. *)
Definition report_host (stdin stdout : host_state -> list Byte.byte)
    (read_fails : host_state -> bool) (ready : machine -> Prop)
    (adapter_read adapter_write : funcaddr) : Prop :=
  (forall q, ready q ->
    exists q', ready q' /\
      stdin (fst q') = tl (stdin (fst q)) /\
      read_fails (fst q') = read_fails (fst q) /\
      stdout (fst q') = stdout (fst q) /\
      forall f,
        reduce_trans (fst q, snd q, f, invocation adapter_read [])
                     (fst q', snd q', f,
                      [v_to_e (i32 (match stdin (fst q) with
                                    | [] => if read_fails (fst q) then -2 else -1
                                    | b :: _ => Z.of_N (Byte.to_N b)
                                    end))])) /\
  (forall q b, ready q ->
    exists q', ready q' /\
      stdin (fst q') = stdin (fst q) /\
      read_fails (fst q') = read_fails (fst q) /\
      stdout (fst q') = stdout (fst q) ++ [b] /\
      forall f,
        reduce_trans (fst q, snd q, f,
                      invocation adapter_write [i32 (Z.of_N (Byte.to_N b))])
                     (fst q', snd q', f, [v_to_e (i32 (RootContract.write_result true))])).

(* For every host meeting the model, and every linking of root and wc that
   the host preserves, calling wc's `_start` from any ready state whose stdin
   is shorter than `bound` writes the report of all of stdin and then calls
   root's exit export once: with 0 at end of input, and with 1 when the read
   past the last byte fails, which is RootContract.command_status of whether
   it failed. GNU wc does the same: it reports the counts of the bytes read
   before the error and exits with 1. Whatever that exit call does from the
   state after the report, returning with no values or trapping
   (RootContract.exit_end), `_start` ends the same way, between the same
   states. *)
Definition reports_with_status (root_m wc_m : module) : Prop :=
  forall stdin stdout read_fails (ready : machine -> Prop)
         (root_inst wc_inst : moduleinst)
         (adapter_read adapter_write root_read root_write root_exit entry : funcaddr),
    report_host stdin stdout read_fails ready adapter_read adapter_write ->
    (forall q, ready q ->
       linked (snd q) root_m root_inst (root_io_imports adapter_read adapter_write) /\
       linked (snd q) wc_m wc_inst (wc_exit_imports root_read root_write root_exit)) ->
    exported root_m root_inst "read_byte" root_read ->
    exported root_m root_inst "write_byte" root_write ->
    exported root_m root_inst "exit" root_exit ->
    exported wc_m wc_inst "_start" entry ->
    forall q,
      ready q ->
      List.length (stdin (fst q)) < bound ->
      exists mid,
        stdout (fst mid) = stdout (fst q) ++ report (stdin (fst q)) /\
        forall q' final,
          RootContract.exit_end final ->
          (forall f, reduce_trans (fst mid, snd mid, f,
                                   invocation root_exit
                                     [i32 (RootContract.command_status (read_fails (fst q)))])
                                  (fst q', snd q', f, final)) ->
          forall f,
            reduce_trans (fst q, snd q, f, invocation entry [])
                         (fst q', snd q', f, final).

(* Non-vacuity for wc.exit: some store links root, with both I/O adapters
   bound and read_byte, write_byte and exit exported, and wc, with all
   three root imports bound and `_start` exported. *)
Definition exit_linkable (root_m wc_m : module) : Prop :=
  exists (s : store_record) (root_inst wc_inst : moduleinst)
         (adapter_read adapter_write root_read root_write root_exit entry : funcaddr),
    linked s root_m root_inst (root_io_imports adapter_read adapter_write) /\
    linked s wc_m wc_inst (wc_exit_imports root_read root_write root_exit) /\
    exported root_m root_inst "read_byte" root_read /\
    exported root_m root_inst "write_byte" root_write /\
    exported root_m root_inst "exit" root_exit /\
    exported wc_m wc_inst "_start" entry.

End Execution.

(* The accepted statement. root_bytes and wc_bytes are the assembled
   targets/root/root.wat and the submitted wc.wasm, embedded by the replay
   environment. The proof is checked against this type exactly:

     Theorem count_accepted : WcContract.count root_bytes wc_bytes. *)
Definition count (root_bytes wc_bytes : list Byte.byte) : Prop :=
  exists root_m wc_m,
    run_parse_module root_bytes = Some root_m /\
    run_parse_module wc_bytes = Some wc_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @linkable hfc memory root_m wc_m /\
      @counts_stdin hfc memory runtime root_m wc_m.

(* The wc.exit milestone: `_start` writes the report and ends through
   root.exit with wc's status. The proof is checked against this type
   exactly:

     Theorem exit_status_accepted : WcContract.exit_status root_bytes wc_bytes. *)
Definition exit_status (root_bytes wc_bytes : list Byte.byte) : Prop :=
  exists root_m wc_m,
    run_parse_module root_bytes = Some root_m /\
    run_parse_module wc_bytes = Some wc_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @exit_linkable hfc memory root_m wc_m /\
      @reports_with_status hfc memory runtime root_m wc_m.

(* wc's headline: the conjunction of its milestones, in the order
   milestones.json lists them. The acceptance check requires this shape, and
   accepts wc once every milestone's theorem is checked. A scope pull
   request adds a milestone by defining its statement above, adding it here
   and registering it in milestones.json. Proved milestones stay checked. *)
Definition accepted (root_bytes wc_bytes : list Byte.byte) : Prop :=
  count root_bytes wc_bytes /\ exit_status root_bytes wc_bytes.
