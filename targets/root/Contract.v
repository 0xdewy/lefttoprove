From Stdlib Require Import List NArith ZArith Strings.Byte Strings.String.
From Wasm Require Import datatypes operations opsem binary_format_parser.
Import ListNotations.

Local Open Scope Z_scope.

(* The root contract. This file is the whole statement a proof is
   accepted against. Every name a statement mentions is defined here, so a
   submission supplies only the artifact bytes and a proof of each milestone
   statement it proves. `accepted`, at the end, is their conjunction. *)

(* Byte I/O interface, one byte per call.
   read_byte returns a byte from 0 through 255, -1 at end of input, or -2 on
   failure. write_byte takes one byte and returns 0 when the host reports it
   written, or 1 on failure. Commands such as cat state their own contracts
   in terms of these results. *)
Inductive read_event :=
| NextByte (value : Byte.byte)
| EndOfInput
| ReadError.

Definition read_result (event : read_event) : Z :=
  match event with
  | NextByte value => Z.of_N (Byte.to_N value)
  | EndOfInput => -1
  | ReadError => -2
  end.

Definition write_result (written : bool) : Z := if written then 0 else 1.

Example end_of_input_is_minus_one : read_result EndOfInput = -1.
Proof. reflexivity. Qed.

Example nul_reads_as_zero : read_result (NextByte Byte.x00) = 0.
Proof. reflexivity. Qed.

(* Argument interface, one byte per call. The adapter's argument list
   excludes the program name: argument 0 is the first argument after it.
   arg_count returns the number of arguments. arg_byte takes an argument
   index and a byte position, both read as unsigned i32 values, and returns
   that byte from 0 through 255, or -1 when the index or the position is out
   of range. Arguments are byte strings; the WASI adapter's arguments contain
   no NUL byte. Commands such as head state their own contracts in terms of
   these results. *)
Definition arg_count_result (args : list (list Byte.byte)) : Z :=
  Z.of_nat (List.length args).

Definition arg_byte_result (args : list (list Byte.byte)) (index position : N) : Z :=
  match nth_error args (N.to_nat index) with
  | Some arg =>
      match nth_error arg (N.to_nat position) with
      | Some value => Z.of_N (Byte.to_N value)
      | None => -1
      end
  | None => -1
  end.

Example past_the_last_byte :
  arg_byte_result [[Byte.x2d; Byte.x6e]] 0 2 = -1.
Proof. reflexivity. Qed.

Example past_the_last_argument :
  arg_byte_result [[Byte.x2d; Byte.x6e]] 1 0 = -1.
Proof. reflexivity. Qed.

(* Shared vocabulary for statements about linked core Wasm modules. *)
Definition byte_name := String.list_byte_of_string.
Definition word (n : Wasm_int.Int32.int) : value := VAL_num (VAL_int32 n).
Definition invocation (address : funcaddr) (args : list value) :=
  v_to_e_list args ++ [AI_invoke address].

(* `exported m inst name address`: the module exports a function under
   this name and the instance resolves that export to this address. *)
Definition exported (m : module) (inst : moduleinst) (name : string) (address : funcaddr) :=
  exists index,
    In (Build_module_export (byte_name name) (MED_func index)) (mod_exports m) /\
    lookup_N (inst_funcs inst) index = Some address.

Section Linking.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}.

(* `linked s m inst resolve`: inst is an instance of m in store s. Its
   function space is the imports followed by m's own functions, each stored
   with its decoded body. Every import is a function, and `resolve` fixes the
   address of the imports the statement depends on. All other instance
   fields (tables, memories, globals) are left unconstrained, so a proof
   cannot rely on them. *)
Definition linked (s : store_record) (m : module) (inst : moduleinst)
    (resolve : name -> name -> funcaddr -> Prop) : Prop :=
  inst_types inst = mod_types m /\
  exists imports own,
    inst_funcs inst = imports ++ own /\
    Forall2 (fun import address =>
      (exists type_index, imp_desc import = MID_func type_index) /\
      resolve (imp_module import) (imp_name import) address)
      (mod_imports m) imports /\
    Forall2 (fun func address =>
      exists type,
        lookup_N (mod_types m) (modfunc_type func) = Some type /\
        lookup_N (s_funcs s) address = Some (FC_func_native type inst func))
      (mod_funcs m) own.

End Linking.

(* root's byte I/O imports: root_host.read_byte and root_host.write_byte are
   the host adapter's functions. Any other import is linked to an arbitrary
   address. *)
Definition root_imports (adapter_read adapter_write : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  module_name = byte_name "root_host" ->
  (import_name = byte_name "read_byte" -> address = adapter_read) /\
  (import_name = byte_name "write_byte" -> address = adapter_write).

(* root's argument imports: root_host.arg_count and root_host.arg_byte are
   the host adapter's functions. Any other import is linked to an arbitrary
   address. *)
Definition root_arg_imports (adapter_count adapter_byte : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  module_name = byte_name "root_host" ->
  (import_name = byte_name "arg_count" -> address = adapter_count) /\
  (import_name = byte_name "arg_byte" -> address = adapter_byte).

(* All four adapter imports at once. *)
Definition root_all_imports (adapter_read adapter_write adapter_count adapter_byte : funcaddr)
    (module_name import_name : name) (address : funcaddr) : Prop :=
  root_imports adapter_read adapter_write module_name import_name address /\
  root_arg_imports adapter_count adapter_byte module_name import_name address.

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* Non-vacuity: some store and instance satisfy every linking hypothesis of
   the statement at once, with all four adapter imports bound and all four
   exports present. Without it, a module that cannot be linked (no such
   export, a bad index, a non-function import) would satisfy the statement
   trivially. *)
Definition root_linkable (root_m : module) : Prop :=
  exists (s : store_record) root_inst adapter_read adapter_write adapter_count adapter_byte
         read write count byte,
    linked s root_m root_inst
      (root_all_imports adapter_read adapter_write adapter_count adapter_byte) /\
    exported root_m root_inst "read_byte" read /\
    exported root_m root_inst "write_byte" write /\
    exported root_m root_inst "arg_count" count /\
    exported root_m root_inst "arg_byte" byte.

(* read_byte forwards to the adapter. Whenever the adapter's read, called
   from any frame, runs from a host state and store to a final state and an
   i32 result, calling root's read_byte export from any frame runs between
   the same states and returns the same result. *)
Definition read_forwards (root_m : module) : Prop :=
  forall s root_inst adapter_read adapter_write entry,
    linked s root_m root_inst (root_imports adapter_read adapter_write) ->
    exported root_m root_inst "read_byte" entry ->
    forall hs hs' s' result,
      (forall f, reduce_trans (hs, s, f, invocation adapter_read [])
                              (hs', s', f, [v_to_e (word result)])) ->
      forall caller,
        reduce_trans (hs, s, caller, invocation entry [])
                     (hs', s', caller, [v_to_e (word result)]).

(* write_byte forwards its argument to the adapter and returns the
   adapter's result unchanged, for every i32 argument. *)
Definition write_forwards (root_m : module) : Prop :=
  forall s root_inst adapter_read adapter_write entry,
    linked s root_m root_inst (root_imports adapter_read adapter_write) ->
    exported root_m root_inst "write_byte" entry ->
    forall hs hs' s' argument result,
      (forall f, reduce_trans (hs, s, f, invocation adapter_write [word argument])
                              (hs', s', f, [v_to_e (word result)])) ->
      forall caller,
        reduce_trans (hs, s, caller, invocation entry [word argument])
                     (hs', s', caller, [v_to_e (word result)]).

(* arg_count forwards to the adapter and returns its result unchanged. Only
   the two argument imports are pinned, so the export must not depend on the
   byte I/O imports. *)
Definition arg_count_forwards (root_m : module) : Prop :=
  forall s root_inst adapter_count adapter_byte entry,
    linked s root_m root_inst (root_arg_imports adapter_count adapter_byte) ->
    exported root_m root_inst "arg_count" entry ->
    forall hs hs' s' result,
      (forall f, reduce_trans (hs, s, f, invocation adapter_count [])
                              (hs', s', f, [v_to_e (word result)])) ->
      forall caller,
        reduce_trans (hs, s, caller, invocation entry [])
                     (hs', s', caller, [v_to_e (word result)]).

(* arg_byte forwards both arguments to the adapter in order and returns the
   adapter's result unchanged, for every pair of i32 arguments. *)
Definition arg_byte_forwards (root_m : module) : Prop :=
  forall s root_inst adapter_count adapter_byte entry,
    linked s root_m root_inst (root_arg_imports adapter_count adapter_byte) ->
    exported root_m root_inst "arg_byte" entry ->
    forall hs hs' s' index position result,
      (forall f, reduce_trans (hs, s, f, invocation adapter_byte [word index; word position])
                              (hs', s', f, [v_to_e (word result)])) ->
      forall caller,
        reduce_trans (hs, s, caller, invocation entry [word index; word position])
                     (hs', s', caller, [v_to_e (word result)]).

End Execution.

(* The root.io milestone. root_bytes is the submitted root.wasm, embedded
   by the replay environment. The proof is checked against this type exactly:

     Theorem io_accepted : RootContract.io root_bytes. *)
Definition io (root_bytes : list Byte.byte) : Prop :=
  exists root_m,
    run_parse_module root_bytes = Some root_m /\
    forall (hfc : host_function_class) (memory : BlockUpdateMemory)
           (runtime : @host hfc memory),
      @root_linkable hfc memory root_m /\
      @read_forwards hfc memory runtime root_m /\
      @write_forwards hfc memory runtime root_m /\
      @arg_count_forwards hfc memory runtime root_m /\
      @arg_byte_forwards hfc memory runtime root_m.

(* root's headline: the conjunction of its milestones, in the order
   milestones.json lists them. The acceptance check requires this shape, and
   accepts root once every milestone's theorem is checked. A scope pull
   request adds a milestone by defining its statement above, adding it here
   and registering it in milestones.json. Proved milestones stay checked. *)
Definition accepted (root_bytes : list Byte.byte) : Prop :=
  io root_bytes.
