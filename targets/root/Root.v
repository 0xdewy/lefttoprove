From Stdlib Require Import List NArith ZArith Strings.String Relations.Relation_Operators.
From Wasm Require Import binary_format_parser opsem.
From RootIO Require Import ArtifactBytes Steps.
From Specs Require Import RootContract.

Import ListNotations RootContract.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition word_type := T_num T_i32.
Definition read_type := Tf [] [word_type].
Definition write_type := Tf [word_type] [word_type].
Definition arg_byte_type := Tf [word_type; word_type] [word_type].
Definition exit_type := Tf [word_type] [].
Definition read_code := Build_module_func 0%N [] [BI_call 0%N].
Definition write_code := Build_module_func 1%N [] [BI_local_get 0%N; BI_call 1%N].
Definition count_code := Build_module_func 0%N [] [BI_call 2%N].
Definition byte_code :=
  Build_module_func 2%N [] [BI_local_get 0%N; BI_local_get 1%N; BI_call 3%N].
Definition exit_code := Build_module_func 3%N [] [BI_local_get 0%N; BI_call 4%N].

Definition root_module :=
  Build_module [read_type; write_type; arg_byte_type; exit_type]
    [read_code; write_code; count_code; byte_code; exit_code]
    [] [] [] [] [] None
    [Build_module_import (byte_name "root_host") (byte_name "read_byte") (MID_func 0%N);
     Build_module_import (byte_name "root_host") (byte_name "write_byte") (MID_func 1%N);
     Build_module_import (byte_name "root_host") (byte_name "arg_count") (MID_func 0%N);
     Build_module_import (byte_name "root_host") (byte_name "arg_byte") (MID_func 2%N);
     Build_module_import (byte_name "root_host") (byte_name "exit") (MID_func 3%N)]
    [Build_module_export (byte_name "read_byte") (MED_func 5%N);
     Build_module_export (byte_name "write_byte") (MED_func 6%N);
     Build_module_export (byte_name "arg_count") (MED_func 7%N);
     Build_module_export (byte_name "arg_byte") (MED_func 8%N);
     Build_module_export (byte_name "exit") (MED_func 9%N)].

Lemma root_decodes : run_parse_module root_bytes = Some root_module.
Proof. vm_compute. reflexivity. Qed.

Ltac invert_forall2 :=
  repeat match goal with
  | H : Forall2 _ (_ :: _) _ |- _ => inversion H; subst; clear H
  | H : Forall2 _ [] _ |- _ => inversion H; subst; clear H
  end.

Section Linking.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}.

(* A weaker resolve relation links the same instance. *)
Lemma linked_weaken s m inst (resolve resolve' : name -> name -> funcaddr -> Prop) :
  (forall module_name import_name address,
     resolve module_name import_name address -> resolve' module_name import_name address) ->
  linked s m inst resolve -> linked s m inst resolve'.
Proof.
  intros Hweaken [Htypes [imports [own [Hfuncs [Himports Hown]]]]].
  split; [exact Htypes |]. exists imports, own. split; [exact Hfuncs |]. split; [| exact Hown].
  eapply Forall2_impl; [| exact Himports].
  intros import address [Hfunc Hresolve]. split; [exact Hfunc | apply Hweaken, Hresolve].
Qed.

(* Inverting `linked` for the decoded module, for any resolve relation. *)
Lemma root_linked_shape (s : store_record) inst resolve :
  linked s root_module inst resolve ->
  exists adapter_read adapter_write adapter_count adapter_byte adapter_exit
         read write count byte exit,
    inst_funcs inst =
      [adapter_read; adapter_write; adapter_count; adapter_byte; adapter_exit;
       read; write; count; byte; exit] /\
    resolve (byte_name "root_host") (byte_name "read_byte") adapter_read /\
    resolve (byte_name "root_host") (byte_name "write_byte") adapter_write /\
    resolve (byte_name "root_host") (byte_name "arg_count") adapter_count /\
    resolve (byte_name "root_host") (byte_name "arg_byte") adapter_byte /\
    resolve (byte_name "root_host") (byte_name "exit") adapter_exit /\
    lookup_N (s_funcs s) read = Some (FC_func_native read_type inst read_code) /\
    lookup_N (s_funcs s) write = Some (FC_func_native write_type inst write_code) /\
    lookup_N (s_funcs s) count = Some (FC_func_native read_type inst count_code) /\
    lookup_N (s_funcs s) byte = Some (FC_func_native arg_byte_type inst byte_code) /\
    lookup_N (s_funcs s) exit = Some (FC_func_native exit_type inst exit_code).
Proof.
  intros [_ [imports [own [Hfuncs [Himports Hown]]]]].
  cbn [mod_imports mod_funcs root_module] in Himports, Hown.
  invert_forall2.
  cbn [imp_module imp_name modfunc_type] in *.
  repeat match goal with
  | H : (exists _, _) /\ _ |- _ => destruct H as [_ H]
  | H : exists _, lookup_N _ _ = Some _ /\ _ |- _ =>
      let t := fresh "t" in let Ht := fresh "Ht" in let Hl := fresh "Hl" in
      destruct H as [t [Ht Hl]]; cbn in Ht; injection Ht as <-
  end.
  do 10 eexists. split; [exact Hfuncs |].
  repeat split; eassumption.
Qed.

Lemma root_read_write_shape (s : store_record) inst adapter_read adapter_write :
  linked s root_module inst (root_imports adapter_read adapter_write) ->
  exists adapter_count adapter_byte adapter_exit read write count byte exit,
    inst_funcs inst =
      [adapter_read; adapter_write; adapter_count; adapter_byte; adapter_exit;
       read; write; count; byte; exit] /\
    lookup_N (s_funcs s) read = Some (FC_func_native read_type inst read_code) /\
    lookup_N (s_funcs s) write = Some (FC_func_native write_type inst write_code).
Proof.
  intro Hlinked.
  destruct (root_linked_shape s inst _ Hlinked)
    as (r & w & c & b & e & read & write & count & byte & ex &
       Hfuncs & Hr & Hw & _ & _ & _ & Hread & Hwrite & _).
  pose proof (proj1 (Hr eq_refl) eq_refl). pose proof (proj2 (Hw eq_refl) eq_refl). subst r w.
  exists c, b, e, read, write, count, byte, ex. repeat split; assumption.
Qed.

Lemma root_arg_shape (s : store_record) inst adapter_count adapter_byte :
  linked s root_module inst (root_arg_imports adapter_count adapter_byte) ->
  exists adapter_read adapter_write adapter_exit read write count byte exit,
    inst_funcs inst =
      [adapter_read; adapter_write; adapter_count; adapter_byte; adapter_exit;
       read; write; count; byte; exit] /\
    lookup_N (s_funcs s) count = Some (FC_func_native read_type inst count_code) /\
    lookup_N (s_funcs s) byte = Some (FC_func_native arg_byte_type inst byte_code).
Proof.
  intro Hlinked.
  destruct (root_linked_shape s inst _ Hlinked)
    as (r & w & c & b & e & read & write & count & byte & ex &
       Hfuncs & _ & _ & Hc & Hb & _ & _ & _ & Hcount & Hbyte & _).
  pose proof (proj1 (Hc eq_refl) eq_refl). pose proof (proj2 (Hb eq_refl) eq_refl). subst c b.
  exists r, w, e, read, write, count, byte, ex. repeat split; assumption.
Qed.

(* Each export name resolves to its fixed function index. *)
Ltac solve_export_index :=
  intros [index [Hin Hlookup]];
  cbn [mod_exports root_module] in Hin;
  repeat destruct Hin as [Hin | Hin]; try contradiction;
  solve [vm_compute in Hin; discriminate | injection Hin; intros; subst; exact Hlookup].

Lemma root_export_read inst entry :
  exported root_module inst "read_byte" entry -> lookup_N (inst_funcs inst) 5%N = Some entry.
Proof. solve_export_index. Qed.

Lemma root_export_write inst entry :
  exported root_module inst "write_byte" entry -> lookup_N (inst_funcs inst) 6%N = Some entry.
Proof. solve_export_index. Qed.

Lemma root_export_count inst entry :
  exported root_module inst "arg_count" entry -> lookup_N (inst_funcs inst) 7%N = Some entry.
Proof. solve_export_index. Qed.

Lemma root_export_exit inst entry :
  exported root_module inst "exit" entry -> lookup_N (inst_funcs inst) 9%N = Some entry.
Proof. solve_export_index. Qed.

Lemma root_export_byte inst entry :
  exported root_module inst "arg_byte" entry -> lookup_N (inst_funcs inst) 8%N = Some entry.
Proof. solve_export_index. Qed.

(* The witness: each adapter import is played by a function of root's own
   with the same type. Commands extend this store with their own functions
   from `witness_next` on. They name root's functions through the addresses
   below and build their linking proofs from `witness_split`,
   `witness_import_types`, `witness_import_bindings` and
   `witness_own_funcs`, so a change to root's imports or exports only
   changes this file. *)
Definition witness_adapter_read := 0%N.
Definition witness_adapter_write := 1%N.
Definition witness_adapter_count := 2%N.
Definition witness_adapter_byte := 3%N.
Definition witness_adapter_exit := 4%N.
Definition witness_read := 5%N.
Definition witness_write := 6%N.
Definition witness_count := 7%N.
Definition witness_byte := 8%N.
Definition witness_exit := 9%N.

Definition witness_imports :=
  [witness_adapter_read; witness_adapter_write; witness_adapter_count; witness_adapter_byte;
   witness_adapter_exit].
Definition witness_own := [witness_read; witness_write; witness_count; witness_byte; witness_exit].

Definition witness_inst :=
  Build_moduleinst [read_type; write_type; arg_byte_type; exit_type]
    (witness_imports ++ witness_own) [] [] [] [] [] [].

Definition witness_funcs : list funcinst :=
  [FC_func_native read_type witness_inst read_code;
   FC_func_native write_type witness_inst write_code;
   FC_func_native read_type witness_inst count_code;
   FC_func_native arg_byte_type witness_inst byte_code;
   FC_func_native exit_type witness_inst exit_code;
   FC_func_native read_type witness_inst read_code;
   FC_func_native write_type witness_inst write_code;
   FC_func_native read_type witness_inst count_code;
   FC_func_native arg_byte_type witness_inst byte_code;
   FC_func_native exit_type witness_inst exit_code].

(* The first address after root's functions, and the k-th one after it. *)
Definition witness_next : N := N.of_nat (List.length witness_funcs).
Definition witness_at (k : N) : N := (witness_next + k)%N.

Definition witness_store_with (rest : list funcinst) : store_record :=
  Build_store_record (witness_funcs ++ rest) [] [] [] [] [].

Lemma witness_split : inst_funcs witness_inst = witness_imports ++ witness_own.
Proof. reflexivity. Qed.

Lemma Forall2_and {A B} (P Q : A -> B -> Prop) xs ys :
  Forall2 P xs ys -> Forall2 Q xs ys -> Forall2 (fun x y => P x y /\ Q x y) xs ys.
Proof.
  intro HP; induction HP as [| x y xs ys Hp _ IH]; intro HQ; [constructor |].
  inversion HQ; subst. constructor; [split; assumption | apply IH; assumption].
Qed.

(* The lemmas below hold for any store whose functions start with root's,
   such as `witness_store_with rest` with a memory or table added. *)

(* Each import address holds a function of the import's declared type. *)
Lemma witness_import_types (s : store_record) rest :
  s_funcs s = witness_funcs ++ rest ->
  Forall2 (fun import address =>
    exists type_index type function,
      imp_desc import = MID_func type_index /\
      lookup_N (mod_types root_module) type_index = Some type /\
      lookup_N (s_funcs s) address = Some function /\
      cl_type function = type)
    (mod_imports root_module) witness_imports.
Proof.
  intro Hs. rewrite Hs.
  repeat apply Forall2_cons; try apply Forall2_nil;
    do 3 eexists; repeat split; reflexivity.
Qed.

Ltac import_name_cases :=
  intros _; split; let H := fresh "Hname" in
  intro H; solve [reflexivity | vm_compute in H; discriminate].

Lemma witness_import_bindings :
  Forall2 (fun import address =>
    root_all_imports witness_adapter_read witness_adapter_write
      witness_adapter_count witness_adapter_byte (imp_module import) (imp_name import) address)
    (mod_imports root_module) witness_imports.
Proof.
  repeat apply Forall2_cons; try apply Forall2_nil; split; import_name_cases.
Qed.

Lemma witness_own_funcs (s : store_record) rest :
  s_funcs s = witness_funcs ++ rest ->
  Forall2 (fun func address =>
    exists type,
      lookup_N (mod_types root_module) (modfunc_type func) = Some type /\
      lookup_N (s_funcs s) address = Some (FC_func_native type witness_inst func))
    (mod_funcs root_module) witness_own.
Proof.
  intro Hs. rewrite Hs.
  repeat apply Forall2_cons; try apply Forall2_nil; eexists; split; reflexivity.
Qed.

Lemma witness_linked_in (s : store_record) rest :
  s_funcs s = witness_funcs ++ rest ->
  linked s root_module witness_inst
    (root_all_imports witness_adapter_read witness_adapter_write
       witness_adapter_count witness_adapter_byte).
Proof.
  intro Hs. split; [reflexivity |].
  exists witness_imports, witness_own. split; [exact witness_split |]. split.
  - eapply Forall2_impl; [| exact (Forall2_and _ _ _ _
      (witness_import_types s rest Hs) witness_import_bindings)].
    intros import address [(type_index & _ & _ & Hdesc & _) Hbind].
    split; [exists type_index; exact Hdesc | exact Hbind].
  - exact (witness_own_funcs s rest Hs).
Qed.

Lemma witness_linked rest :
  linked (witness_store_with rest) root_module witness_inst
    (root_all_imports witness_adapter_read witness_adapter_write
       witness_adapter_count witness_adapter_byte).
Proof. apply (witness_linked_in _ rest). reflexivity. Qed.

Lemma witness_exports :
  exported root_module witness_inst "read_byte" witness_read /\
  exported root_module witness_inst "write_byte" witness_write /\
  exported root_module witness_inst "arg_count" witness_count /\
  exported root_module witness_inst "arg_byte" witness_byte.
Proof.
  repeat split.
  - exists 5%N. split; [left; reflexivity | reflexivity].
  - exists 6%N. split; [right; left; reflexivity | reflexivity].
  - exists 7%N. split; [right; right; left; reflexivity | reflexivity].
  - exists 8%N. split; [right; right; right; left; reflexivity | reflexivity].
Qed.

Lemma root_is_linkable : root_linkable root_module.
Proof.
  destruct witness_exports as [Hr [Hw [Hc Hb]]].
  exists (witness_store_with []), witness_inst, witness_adapter_read, witness_adapter_write,
    witness_adapter_count, witness_adapter_byte, witness_read, witness_write,
    witness_count, witness_byte.
  split; [apply witness_linked |]. repeat split; assumption.
Qed.

Lemma witness_exit_export : exported root_module witness_inst "exit" witness_exit.
Proof. exists 9%N. split; [do 4 right; left; reflexivity | reflexivity]. Qed.

Lemma root_is_exit_linkable : root_exit_linkable root_module.
Proof.
  destruct witness_exports as [Hr [Hw [Hc Hb]]].
  exists (witness_store_with []), witness_inst, witness_adapter_read, witness_adapter_write,
    witness_adapter_count, witness_adapter_byte, witness_adapter_exit,
    witness_read, witness_write, witness_count, witness_byte, witness_exit.
  split; [| repeat split; first [assumption | exact witness_exit_export]].
  split; [reflexivity |].
  exists witness_imports, witness_own. split; [exact witness_split |]. split.
  - cbn [root_module mod_imports witness_imports].
    repeat apply Forall2_cons; try apply Forall2_nil;
      (split; [eexists; reflexivity |]);
      unfold root_every_import, root_all_imports, root_imports, root_arg_imports,
        root_exit_imports;
      repeat match goal with |- _ /\ _ => split | |- _ -> _ => intro end;
      try reflexivity;
      match goal with H : _ = byte_name _ |- _ => vm_compute in H; discriminate end.
  - exact (witness_own_funcs (witness_store_with []) [] eq_refl).
Qed.

End Linking.

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* Clients that only read input need to pin a single adapter binding. *)
Lemma root_read_forwards_at s inst resolve adapter_read entry :
  linked s root_module inst resolve ->
  (forall addr, resolve (byte_name "root_host") (byte_name "read_byte") addr ->
    addr = adapter_read) ->
  exported root_module inst "read_byte" entry ->
  forall hs hs' s' result,
    (forall f, reduce_trans (hs, s, f, invocation adapter_read [])
                            (hs', s', f, [v_to_e (word result)])) ->
    forall caller,
      reduce_trans (hs, s, caller, invocation entry [])
                   (hs', s', caller, [v_to_e (word result)]).
Proof.
  intros Hlinked Hresolve Hexport hs hs' s' result Hadapter caller.
  destruct (root_linked_shape s inst resolve Hlinked)
    as [host_read [w [c [b [e [read [write [count [byte [ex Hshape]]]]]]]]]].
  destruct Hshape as (Hfuncs & Hbound & _ & _ & _ & _ & Hread & _).
  specialize (Hresolve _ Hbound). subst host_read.
  pose proof (root_export_read inst entry Hexport) as Hentry.
  rewrite Hfuncs in Hentry. injection Hentry as <-.
  apply (invoke_native hs s hs' s' caller inst read 0%N [] [word_type] [] [] [BI_call 0%N]
    [] [word result] (Build_frame [] inst)); try reflexivity; [exact Hread |].
  eapply rt_trans; [| exact (Hadapter (Build_frame [] inst))].
  apply rt_step, (call_import hs s (Build_frame [] inst) [] 0%N).
  cbn. rewrite Hfuncs. reflexivity.
Qed.

Lemma root_read_forwards : read_forwards root_module.
Proof.
  intros s inst adapter_read adapter_write entry Hlinked Hexport.
  apply (root_read_forwards_at s inst (root_imports adapter_read adapter_write)
    adapter_read entry Hlinked).
  - intros addr Hbinding. exact (proj1 (Hbinding eq_refl) eq_refl).
  - exact Hexport.
Qed.

Lemma root_write_forwards : write_forwards root_module.
Proof.
  intros s inst adapter_read adapter_write entry Hlinked Hexport hs hs' s' argument result
    Hadapter caller.
  destruct (root_read_write_shape s inst adapter_read adapter_write Hlinked)
    as (c & b & e & read & write & count & byte & ex & Hfuncs & _ & Hwrite).
  pose proof (root_export_write inst entry Hexport) as Hentry.
  rewrite Hfuncs in Hentry. injection Hentry as <-.
  set (f := Build_frame [word argument] inst).
  apply (invoke_native hs s hs' s' caller inst write 1%N [word_type] [word_type] [] []
    [BI_local_get 0%N; BI_call 1%N] [word argument] [word result] f);
    try reflexivity; [exact Hwrite |].
  eapply rt_trans with (y := (hs, s, f, [v_to_e (word argument); AI_basic (BI_call 1%N)])).
  - apply rt_step, (local_get_step (hs, s) f 0%N (word argument) [] [AI_basic (BI_call 1%N)]).
    reflexivity.
  - eapply rt_trans; [| exact (Hadapter f)].
    apply rt_step, (call_import hs s f [word argument] 1%N).
    cbn. rewrite Hfuncs. reflexivity.
Qed.

Lemma root_arg_count_forwards : arg_count_forwards root_module.
Proof.
  intros s inst adapter_count adapter_byte entry Hlinked Hexport hs hs' s' result Hadapter
    caller.
  destruct (root_arg_shape s inst adapter_count adapter_byte Hlinked)
    as (r & w & e & read & write & count & byte & ex & Hfuncs & Hcount & _).
  pose proof (root_export_count inst entry Hexport) as Hentry.
  rewrite Hfuncs in Hentry. injection Hentry as <-.
  apply (invoke_native hs s hs' s' caller inst count 0%N [] [word_type] [] [] [BI_call 2%N]
    [] [word result] (Build_frame [] inst)); try reflexivity; [exact Hcount |].
  eapply rt_trans; [| exact (Hadapter (Build_frame [] inst))].
  apply rt_step, (call_import hs s (Build_frame [] inst) [] 2%N).
  cbn. rewrite Hfuncs. reflexivity.
Qed.

Lemma root_arg_byte_forwards : arg_byte_forwards root_module.
Proof.
  intros s inst adapter_count adapter_byte entry Hlinked Hexport hs hs' s' index position
    result Hadapter caller.
  destruct (root_arg_shape s inst adapter_count adapter_byte Hlinked)
    as (r & w & e & read & write & count & byte & ex & Hfuncs & _ & Hbyte).
  pose proof (root_export_byte inst entry Hexport) as Hentry.
  rewrite Hfuncs in Hentry. injection Hentry as <-.
  set (args := [word index; word position]).
  set (f := Build_frame args inst).
  apply (invoke_native hs s hs' s' caller inst byte 2%N [word_type; word_type] [word_type] [] []
    [BI_local_get 0%N; BI_local_get 1%N; BI_call 3%N] args [word result] f);
    try reflexivity; [exact Hbyte |].
  eapply rt_trans with
    (y := (hs, s, f, [v_to_e (word index); AI_basic (BI_local_get 1%N); AI_basic (BI_call 3%N)])).
  - apply rt_step, (local_get_step (hs, s) f 0%N (word index) []
      [AI_basic (BI_local_get 1%N); AI_basic (BI_call 3%N)]).
    reflexivity.
  - eapply rt_trans with (y := (hs, s, f, v_to_e_list args ++ [AI_basic (BI_call 3%N)])).
    + apply rt_step, (local_get_step (hs, s) f 1%N (word position) [word index]
        [AI_basic (BI_call 3%N)]).
      reflexivity.
    + eapply rt_trans; [| exact (Hadapter f)].
      apply rt_step, (call_import hs s f args 3%N).
      cbn. rewrite Hfuncs. reflexivity.
Qed.

(* Invoking a native function whose body, run in its fresh frame, traps:
   the trap leaves the function's label and frame. *)
Lemma invoke_native_trap hs s hs' s' caller inst entry index params result_types
    locals defaults code args final :
  lookup_N (s_funcs s) entry =
    Some (FC_func_native (Tf params result_types) inst (Build_module_func index locals code)) ->
  List.length args = List.length params ->
  default_vals locals = Some defaults ->
  reduce_trans (hs, s, Build_frame (args ++ defaults) inst, to_e_list code)
               (hs', s', final, [AI_trap]) ->
  reduce_trans (hs, s, caller, v_to_e_list args ++ [AI_invoke entry])
               (hs', s', caller, [AI_trap]).
Proof.
  intros Hentry Hargs Hdefaults Hbody.
  set (m := List.length result_types).
  eapply rt_trans with
    (y := within_wrapper m caller (hs, s, Build_frame (args ++ defaults) inst, to_e_list code)).
  - apply rt_step. cbn [within_wrapper].
    eapply r_invoke_native with (x := index) (ts := locals) (es := code)
      (ts1 := params) (ts2 := result_types) (vs := args)
      (n := List.length params) (k := List.length locals); try reflexivity; assumption.
  - eapply rt_trans; [exact (lift_into_wrapper m caller _ _ Hbody) |].
    cbn [within_wrapper].
    eapply rt_trans with (y := (hs', s', caller, [AI_frame m final [AI_trap]])).
    + apply rt_step, r_frame, r_simple, rs_label_trap.
    + apply rt_step, r_simple, rs_local_trap.
Qed.

(* exit passes its status to the adapter and ends as the adapter's call
   ends: returning with no values, or trapping. *)
Lemma root_exit_forwards : exit_forwards root_module.
Proof.
  intros s inst adapter_exit entry Hlinked Hexport hs hs' s' status final Hend Hadapter caller.
  destruct (root_linked_shape s inst _ Hlinked)
    as (r & w & c & b & e & read & write & count & byte & ex &
        Hfuncs & _ & _ & _ & _ & He & _ & _ & _ & _ & Hexit).
  pose proof (He eq_refl eq_refl). subst e.
  pose proof (root_export_exit inst entry Hexport) as Hentry.
  rewrite Hfuncs in Hentry. injection Hentry as <-.
  set (f := Build_frame [word status] inst).
  assert (Hbody : reduce_trans (hs, s, f, to_e_list [BI_local_get 0%N; BI_call 4%N])
                               (hs', s', f, final)).
  { eapply rt_trans with (y := (hs, s, f, [v_to_e (word status); AI_basic (BI_call 4%N)])).
    - apply rt_step, (local_get_step (hs, s) f 0%N (word status) [] [AI_basic (BI_call 4%N)]).
      reflexivity.
    - eapply rt_trans; [| exact (Hadapter f)].
      apply rt_step, (call_import hs s f [word status] 4%N).
      cbn. rewrite Hfuncs. reflexivity. }
  destruct Hend as [-> | ->].
  - apply (invoke_native hs s hs' s' caller inst ex 3%N [word_type] [] [] []
      [BI_local_get 0%N; BI_call 4%N] [word status] [] f);
      try reflexivity; [exact Hexit | exact Hbody].
  - apply (invoke_native_trap hs s hs' s' caller inst ex 3%N [word_type] [] [] []
      [BI_local_get 0%N; BI_call 4%N] [word status] f);
      try reflexivity; [exact Hexit | exact Hbody].
Qed.

(* The launcher a command's `_start` uses: `call run; call exit`, with run
   returning the status. Whenever run, called from any frame, returns a
   value, and exit, called with that value from any frame, ends as exit_end
   allows, calling `_start` from any frame ends the same way, between the
   same states. Each command's exit proof applies this to its own `_start`. *)
Lemma launch hs s hs1 s1 hs2 s2 caller inst start run ex type_index i j v final :
  lookup_N (s_funcs s) start =
    Some (FC_func_native (Tf [] []) inst (Build_module_func type_index [] [BI_call i; BI_call j])) ->
  lookup_N (inst_funcs inst) i = Some run ->
  lookup_N (inst_funcs inst) j = Some ex ->
  (forall f, reduce_trans (hs, s, f, invocation run []) (hs1, s1, f, [v_to_e v])) ->
  exit_end final ->
  (forall f, reduce_trans (hs1, s1, f, invocation ex [v]) (hs2, s2, f, final)) ->
  reduce_trans (hs, s, caller, invocation start []) (hs2, s2, caller, final).
Proof.
  intros Hstart Hi Hj Hrun Hend Hexit.
  set (f := Build_frame ([] ++ []) inst).
  assert (Hbody : reduce_trans (hs, s, f, to_e_list [BI_call i; BI_call j]) (hs2, s2, f, final)).
  { eapply rt_trans with (y := (hs1, s1, f, [v_to_e v; AI_basic (BI_call j)])).
    - exact (prefix_call (hs, s) (hs1, s1) f i run [] [] [v] [AI_basic (BI_call j)] Hi (Hrun f)).
    - eapply rt_trans; [| exact (Hexit f)].
      apply rt_step, (call_import hs1 s1 f [v] j). exact Hj. }
  destruct Hend as [-> | ->].
  - exact (invoke_native hs s hs2 s2 caller inst start type_index [] [] [] [] [BI_call i; BI_call j]
      [] [] f Hstart eq_refl eq_refl eq_refl Hbody).
  - exact (invoke_native_trap hs s hs2 s2 caller inst start type_index [] [] [] [] [BI_call i; BI_call j]
      [] f Hstart eq_refl eq_refl Hbody).
Qed.

End Execution.

Theorem io_accepted : RootContract.io root_bytes.
Proof.
  exists root_module. split; [exact root_decodes |].
  intros hfc memory runtime.
  split; [apply root_is_linkable |].
  split; [apply root_read_forwards |].
  split; [apply root_write_forwards |].
  split; [apply root_arg_count_forwards | apply root_arg_byte_forwards].
Qed.

Print Assumptions io_accepted.

Theorem exit_accepted : RootContract.exit root_bytes.
Proof.
  exists root_module. split; [exact root_decodes |].
  intros hfc memory runtime.
  split; [apply root_is_exit_linkable | apply root_exit_forwards].
Qed.

Print Assumptions exit_accepted.
