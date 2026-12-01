From Stdlib Require Import List NArith ZArith Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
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

(* wc's headline: the conjunction of its milestones, in the order
   milestones.json lists them. The acceptance check requires this shape, and
   accepts wc once every milestone's theorem is checked. A scope pull
   request adds a milestone by defining its statement above, adding it here
   and registering it in milestones.json. Proved milestones stay checked. *)
Definition accepted (root_bytes wc_bytes : list Byte.byte) : Prop :=
  count root_bytes wc_bytes.
