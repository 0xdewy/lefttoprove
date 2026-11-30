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
Definition read_code := Build_module_func 0%N [] [BI_call 0%N].
Definition write_code := Build_module_func 1%N [] [BI_local_get 0%N; BI_call 1%N].

Definition root_module :=
  Build_module [read_type; write_type] [read_code; write_code]
    [] [] [] [] [] None
    [Build_module_import (byte_name "root_host") (byte_name "read_byte") (MID_func 0%N);
     Build_module_import (byte_name "root_host") (byte_name "write_byte") (MID_func 1%N)]
    [Build_module_export (byte_name "read_byte") (MED_func 2%N);
     Build_module_export (byte_name "write_byte") (MED_func 3%N)].

Lemma root_decodes : run_parse_module artifact_bytes = Some root_module.
Proof. vm_compute. reflexivity. Qed.

(* Inverting `linked` and `exported` for the decoded module. *)
Ltac invert_forall2 :=
  repeat match goal with
  | H : Forall2 _ (_ :: _) _ |- _ => inversion H; subst; clear H
  | H : Forall2 _ [] _ |- _ => inversion H; subst; clear H
  end.

Section Linking.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}.

Lemma root_linked_shape (s : store_record) inst adapter_read adapter_write :
  linked s root_module inst (root_imports adapter_read adapter_write) ->
  exists read write,
    inst_funcs inst = [adapter_read; adapter_write; read; write] /\
    lookup_N (s_funcs s) read = Some (FC_func_native read_type inst read_code) /\
    lookup_N (s_funcs s) write = Some (FC_func_native write_type inst write_code).
Proof.
  intros [_ [imports [own [Hfuncs [Himports Hown]]]]].
  cbn [mod_imports mod_funcs root_module] in Himports, Hown.
  invert_forall2.
  cbn [imp_module imp_name] in *.
  match goal with
  | H1 : (exists _, _) /\ root_imports _ _ _ (byte_name "read_byte") ?a,
    H2 : (exists _, _) /\ root_imports _ _ _ (byte_name "write_byte") ?b |- _ =>
      destruct H1 as [_ H1]; destruct H2 as [_ H2];
      pose proof (proj1 (H1 eq_refl) eq_refl); pose proof (proj2 (H2 eq_refl) eq_refl); subst a b
  end.
  match goal with
  | H1 : exists _, _ /\ lookup_N _ ?r = Some (FC_func_native _ _ read_code),
    H2 : exists _, _ /\ lookup_N _ ?w = Some (FC_func_native _ _ write_code) |- _ =>
      destruct H1 as [t1 [Ht1 Hr]]; destruct H2 as [t2 [Ht2 Hw]];
      cbn in Ht1, Ht2; injection Ht1 as <-; injection Ht2 as <-;
      exists r, w; repeat split; assumption
  end.
Qed.

Lemma root_export_read inst entry :
  exported root_module inst "read_byte" entry ->
  lookup_N (inst_funcs inst) 2%N = Some entry.
Proof.
  intros [index [Hin Hlookup]].
  destruct Hin as [Heq | [Heq | []]].
  - injection Heq as <-. exact Hlookup.
  - vm_compute in Heq. discriminate.
Qed.

Lemma root_export_write inst entry :
  exported root_module inst "write_byte" entry ->
  lookup_N (inst_funcs inst) 3%N = Some entry.
Proof.
  intros [index [Hin Hlookup]].
  destruct Hin as [Heq | [Heq | []]].
  - vm_compute in Heq. discriminate.
  - injection Heq as <-. exact Hlookup.
Qed.

Definition witness_inst :=
  Build_moduleinst [read_type; write_type] [0%N; 1%N; 2%N; 3%N] [] [] [] [] [] [].

Definition witness_store : store_record :=
  Build_store_record
    [FC_func_native read_type witness_inst read_code;
     FC_func_native write_type witness_inst write_code;
     FC_func_native read_type witness_inst read_code;
     FC_func_native write_type witness_inst write_code] [] [] [] [] [].

Lemma witness_linked :
  linked witness_store root_module witness_inst (root_imports 0%N 1%N).
Proof.
  split; [reflexivity |].
  exists [0%N; 1%N], [2%N; 3%N]. split; [reflexivity |]. split.
  - apply Forall2_cons;
      [split; [eexists; reflexivity | intros _; split; intro Hname;
        [reflexivity | vm_compute in Hname; discriminate]] |].
    apply Forall2_cons;
      [split; [eexists; reflexivity | intros _; split; intro Hname;
        [vm_compute in Hname; discriminate | reflexivity]] | apply Forall2_nil].
  - apply Forall2_cons; [eexists; split; reflexivity |].
    apply Forall2_cons; [eexists; split; reflexivity | apply Forall2_nil].
Qed.

Lemma root_is_linkable : root_linkable root_module.
Proof.
  exists witness_store, witness_inst, 0%N, 1%N, 2%N, 3%N.
  split; [exact witness_linked |]. split.
  - exists 2%N. split; [left; reflexivity | reflexivity].
  - exists 3%N. split; [right; left; reflexivity | reflexivity].
Qed.

End Linking.

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Lemma root_read_forwards : read_forwards root_module.
Proof.
  intros s inst adapter_read adapter_write entry Hlinked Hexport hs hs' s' result Hadapter caller.
  destruct (root_linked_shape s inst adapter_read adapter_write Hlinked)
    as [read [write [Hfuncs [Hread _]]]].
  pose proof (root_export_read inst entry Hexport) as Hentry.
  rewrite Hfuncs in Hentry. injection Hentry as <-.
  apply (invoke_native hs s hs' s' caller inst read 0%N [] [word_type] [] [] [BI_call 0%N]
    [] [word result] (Build_frame [] inst)); try reflexivity; [exact Hread |].
  eapply rt_trans; [| exact (Hadapter (Build_frame [] inst))].
  apply rt_step, (call_import hs s (Build_frame [] inst) [] 0%N).
  cbn. rewrite Hfuncs. reflexivity.
Qed.

Lemma root_write_forwards : write_forwards root_module.
Proof.
  intros s inst adapter_read adapter_write entry Hlinked Hexport hs hs' s' argument result
    Hadapter caller.
  destruct (root_linked_shape s inst adapter_read adapter_write Hlinked)
    as [read [write [Hfuncs [_ Hwrite]]]].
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

End Execution.

Theorem artifact_accepted : RootContract.accepted artifact_bytes.
Proof.
  exists root_module. split; [exact root_decodes |].
  intros hfc memory runtime.
  split; [apply root_is_linkable |].
  split; [apply root_read_forwards | apply root_write_forwards].
Qed.

Print Assumptions artifact_accepted.
