From Stdlib Require Import List NArith Strings.String Relations.Relation_Operators.
From Wasm Require Import binary_format_parser opsem.
From RootIO Require Import ArtifactBytes.
From Specs Require Import RootContract.

Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition byte_name := String.list_byte_of_string.
Definition word v := VAL_num (VAL_int32 v).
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

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Definition invocation address args := v_to_e_list args ++ [AI_invoke address].

Definition within_wrapper (caller : frame)
    (cfg : host_state * store_record * frame * list administrative_instruction) :=
  let '(hs, s, f, instructions) := cfg in
  (hs, s, caller, [AI_frame 1 f [AI_label 1 [] instructions]]).

Lemma lift_into_wrapper caller start finish :
  reduce_trans start finish ->
  reduce_trans (within_wrapper caller start) (within_wrapper caller finish).
Proof.
  intro Hrun; induction Hrun.
  - apply rt_step.
    destruct x as [[[hs s] f] es], y as [[[hs' s'] f'] es']; simpl in *.
    apply r_frame.
    eapply r_label with (lh := LH_rec [] 1 [] (LH_base [] []) []).
    + exact H.
    + simpl; now rewrite List.app_nil_r.
    + simpl; now rewrite List.app_nil_r.
  - apply rt_refl.
  - eapply rt_trans; eauto.
Qed.

Lemma invoke_wrapper hs s hs' s' caller inst entry index parameters args code result :
  lookup_N (s_funcs s) entry =
    Some (FC_func_native (Tf parameters [word_type]) inst
      (Build_module_func index [] code)) ->
  List.length args = List.length parameters ->
  reduce_trans (hs, s, Build_frame args inst, to_e_list code)
               (hs', s', Build_frame args inst, [v_to_e (word result)]) ->
  reduce_trans (hs, s, caller, invocation entry args)
               (hs', s', caller, [v_to_e (word result)]).
Proof.
  intros Hentry Hlength Hbody.
  eapply rt_trans with (y := within_wrapper caller (hs, s, Build_frame args inst, to_e_list code)).
  - apply rt_step. unfold reduce_tuple, invocation; cbn [within_wrapper].
    replace (Build_frame args inst) with (Build_frame (args ++ []) inst)
      by now rewrite List.app_nil_r.
    eapply r_invoke_native with (x := index) (ts := []) (es := code)
      (ts1 := parameters) (ts2 := [word_type]) (vs := args)
      (n := List.length parameters) (m := 1%nat) (k := 0%nat)
      (defaults := []); try reflexivity; assumption.
  - eapply rt_trans.
    + exact (lift_into_wrapper caller _ _ Hbody).
    + cbn [within_wrapper].
      eapply rt_trans with (y := (hs', s', caller,
        [AI_frame 1 (Build_frame args inst) [v_to_e (word result)]])).
      * apply rt_step, r_frame, r_simple, rs_label_const; reflexivity.
      * apply rt_step, r_simple, rs_local_const; reflexivity.
Qed.

Lemma call_import hs s f args index address :
  lookup_N (inst_funcs (f_inst f)) index = Some address ->
  reduce hs s f (v_to_e_list args ++ [AI_basic (BI_call index)])
         hs s f (invocation address args).
Proof.
  intros Himport.
  eapply r_label with (lh := LH_base args []).
  - apply r_call; exact Himport.
  - reflexivity.
  - reflexivity.
Qed.

Definition linked_export inst name index entry :=
  lookup_N (inst_funcs inst) index = Some entry /\
  List.In (Build_exportinst (byte_name name) (EV_func entry)) (inst_exports inst).

Definition read_forwards (m : module) :=
  forall caller inst import entry,
    lookup_N (inst_funcs inst) 0%N = Some import ->
    linked_export inst "read_byte" 2%N entry ->
    RootContract.forwards
      (fun q (_ : unit) q' result =>
        reduce_trans (fst q, snd q, caller, invocation entry [])
                     (fst q', snd q', caller, [v_to_e (word result)]))
      (fun q _ q' result =>
        lookup_N (s_funcs (snd q)) entry =
          Some (FC_func_native read_type inst (List.nth 0 (mod_funcs m) read_code)) /\
        reduce_trans (fst q, snd q, Build_frame [] inst, invocation import [])
                     (fst q', snd q', Build_frame [] inst, [v_to_e (word result)])).

Definition write_forwards (m : module) :=
  forall caller inst import entry,
    lookup_N (inst_funcs inst) 1%N = Some import ->
    linked_export inst "write_byte" 3%N entry ->
    RootContract.forwards
      (fun q byte q' result =>
        reduce_trans (fst q, snd q, caller, invocation entry [word byte])
                     (fst q', snd q', caller, [v_to_e (word result)]))
      (fun q byte q' result =>
        lookup_N (s_funcs (snd q)) entry =
          Some (FC_func_native write_type inst (List.nth 1 (mod_funcs m) write_code)) /\
        reduce_trans (fst q, snd q, Build_frame [word byte] inst, invocation import [word byte])
                     (fst q', snd q', Build_frame [word byte] inst, [v_to_e (word result)])).

Theorem artifact_forwards_io :
  exists m, run_parse_module artifact_bytes = Some m /\
            m = root_module /\ read_forwards m /\ write_forwards m.
Proof.
  exists root_module; split; [exact root_decodes |].
  split; [reflexivity |]; split.
  - intros caller inst import entry Himport _ [hs s] [] [hs' s'] result [Hentry Hrun].
    eapply invoke_wrapper with (parameters := []) (index := 0%N) (code := [BI_call 0%N]).
    + exact Hentry.
    + reflexivity.
    + eapply rt_trans; [|exact Hrun].
      apply rt_step, (call_import hs s (Build_frame [] inst) [] 0%N).
      exact Himport.
  - intros caller inst import entry Himport _ [hs s] byte [hs' s'] result [Hentry Hrun].
    eapply invoke_wrapper with (parameters := [word_type]) (index := 1%N)
      (code := [BI_local_get 0%N; BI_call 1%N]).
    + exact Hentry.
    + reflexivity.
    + eapply rt_trans with (y := (hs, s, Build_frame [word byte] inst,
        [v_to_e (word byte); AI_basic (BI_call 1%N)])).
      * apply rt_step.
        eapply r_label with (lh := LH_base [] [AI_basic (BI_call 1%N)])
          (es := [AI_basic (BI_local_get 0%N)]) (es' := [v_to_e (word byte)]).
        -- apply r_local_get; reflexivity.
        -- reflexivity.
        -- reflexivity.
      * eapply rt_trans; [|exact Hrun].
        apply rt_step, (call_import hs s (Build_frame [word byte] inst) [word byte] 1%N).
        exact Himport.
Qed.

End Execution.

Print Assumptions artifact_forwards_io.
