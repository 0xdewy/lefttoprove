From Stdlib Require Import List NArith Bool Relations.Relation_Operators.
From mathcomp Require ssrbool ssrnat seq.
From Wasm Require Import operations opsem.

Import ListNotations.
Local Open Scope list_scope.

(* Reusable WasmCert execution steps for proofs about straight-line and
   looping core Wasm code. Nothing here mentions a particular module or
   contract, so any target can compile this file next to its proof. *)

Section Steps.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(* A configuration whose host state and store are paired up. *)
Definition at_code (q : host_state * store_record) (f : frame)
    (es : list administrative_instruction) :=
  (fst q, snd q, f, es).

Lemma one_step q f es q' f' es' :
  reduce (fst q) (snd q) f es (fst q') (snd q') f' es' ->
  reduce_trans (at_code q f es) (at_code q' f' es').
Proof. intro Hstep; apply rt_step; exact Hstep. Qed.

Lemma step_then q f es q' f' es' finish :
  reduce (fst q) (snd q) f es (fst q') (snd q') f' es' ->
  reduce_trans (at_code q' f' es') finish ->
  reduce_trans (at_code q f es) finish.
Proof. intros Hstep Hrun. eapply rt_trans; [apply one_step; exact Hstep | exact Hrun]. Qed.

(* Run a sequence inside any evaluation context given by a label hole. *)
Lemma lift_run {n} (hole : lholed n)
    (ctx : list administrative_instruction -> list administrative_instruction)
    q f es q' f' es' :
  (forall body, lfill hole body = ctx body) ->
  reduce_trans (at_code q f es) (at_code q' f' es') ->
  reduce_trans (at_code q f (ctx es)) (at_code q' f' (ctx es')).
Proof.
  intros Hfill Hrun.
  set (lift := fun (c : host_state * store_record * frame * list administrative_instruction) =>
    let '(hs, s, frame, code) := c in (hs, s, frame, ctx code)).
  change (reduce_trans (lift (at_code q f es)) (lift (at_code q' f' es'))).
  induction Hrun.
  - apply rt_step.
    destruct x as [[[hs s] f0] body], y as [[[hs' s'] f1] body']; simpl in *.
    eapply r_label; [exact H | apply Hfill | apply Hfill].
  - apply rt_refl.
  - eapply rt_trans; eauto.
Qed.

Lemma const_list_values vals : const_list (v_to_e_list vals) = true.
Proof.
  induction vals as [| v vals IH]; [reflexivity |].
  cbn [v_to_e_list List.map const_list List.forallb].
  apply andb_true_intro; split; [| exact IH].
  destruct v as [n | n | r]; [reflexivity | reflexivity | destruct r; reflexivity].
Qed.

(* The configuration a native call runs in: its own frame under a frame
   instruction of arity m, inside the function's outer label. *)
Definition within_wrapper (m : nat) (caller : frame)
    (cfg : host_state * store_record * frame * list administrative_instruction) :=
  let '(hs, s, f, instructions) := cfg in
  (hs, s, caller, [AI_frame m f [AI_label m [] instructions]]).

Lemma lift_into_wrapper m caller start finish :
  reduce_trans start finish ->
  reduce_trans (within_wrapper m caller start) (within_wrapper m caller finish).
Proof.
  intro Hrun; induction Hrun.
  - apply rt_step.
    destruct x as [[[hs s] f] es], y as [[[hs' s'] f'] es']; simpl in *.
    apply r_frame.
    eapply r_label with (lh := LH_rec [] m [] (LH_base [] []) []).
    + exact H.
    + simpl; now rewrite List.app_nil_r.
    + simpl; now rewrite List.app_nil_r.
  - apply rt_refl.
  - eapply rt_trans; eauto.
Qed.

(* Invoking a native function whose body, run in its fresh frame, returns
   the values `results`. Any number of parameters, locals and results. *)
Lemma invoke_native hs s hs' s' caller inst entry index params result_types
    locals defaults code args results final :
  lookup_N (s_funcs s) entry =
    Some (FC_func_native (Tf params result_types) inst (Build_module_func index locals code)) ->
  List.length args = List.length params ->
  default_vals locals = Some defaults ->
  List.length results = List.length result_types ->
  reduce_trans (hs, s, Build_frame (args ++ defaults) inst, to_e_list code)
               (hs', s', final, v_to_e_list results) ->
  reduce_trans (hs, s, caller, v_to_e_list args ++ [AI_invoke entry])
               (hs', s', caller, v_to_e_list results).
Proof.
  intros Hentry Hargs Hdefaults Hresults Hbody.
  set (m := List.length result_types).
  eapply rt_trans with
    (y := within_wrapper m caller (hs, s, Build_frame (args ++ defaults) inst, to_e_list code)).
  - apply rt_step. cbn [within_wrapper].
    eapply r_invoke_native with (x := index) (ts := locals) (es := code)
      (ts1 := params) (ts2 := result_types) (vs := args)
      (n := List.length params) (k := List.length locals); try reflexivity; assumption.
  - eapply rt_trans; [exact (lift_into_wrapper m caller _ _ Hbody) |].
    cbn [within_wrapper].
    eapply rt_trans with (y := (hs', s', caller, [AI_frame m final (v_to_e_list results)])).
    + apply rt_step, r_frame, r_simple, rs_label_const. apply const_list_values.
    + apply rt_step, r_simple, rs_local_const.
      * apply const_list_values.
      * unfold v_to_e_list. now rewrite List.length_map.
Qed.

Lemma call_import hs s f args index address :
  lookup_N (inst_funcs (f_inst f)) index = Some address ->
  reduce hs s f (v_to_e_list args ++ [AI_basic (BI_call index)])
         hs s f (v_to_e_list args ++ [AI_invoke address]).
Proof.
  intros Himport.
  eapply r_label with (lh := LH_base args []).
  - apply r_call; exact Himport.
  - reflexivity.
  - reflexivity.
Qed.

(* A call in the middle of the operand stack, with values below it and
   code after it, returning any number of results. *)
Lemma prefix_call q q' f index address prefix args results tail :
  lookup_N (inst_funcs (f_inst f)) index = Some address ->
  reduce_trans (at_code q f (v_to_e_list args ++ [AI_invoke address]))
               (at_code q' f (v_to_e_list results)) ->
  reduce_trans (at_code q f (v_to_e_list prefix ++ v_to_e_list args ++ AI_basic (BI_call index) :: tail))
               (at_code q' f (v_to_e_list prefix ++ v_to_e_list results ++ tail)).
Proof.
  intros Hlink Hcall.
  replace (v_to_e_list prefix ++ v_to_e_list args ++ AI_basic (BI_call index) :: tail)
    with (v_to_e_list prefix ++ (v_to_e_list args ++ [AI_basic (BI_call index)]) ++ tail)
    by now rewrite <- List.app_assoc.
  apply (lift_run (LH_base prefix tail) (fun body => v_to_e_list prefix ++ body ++ tail)
    q f (v_to_e_list args ++ [AI_basic (BI_call index)]) q' f (v_to_e_list results)).
  - reflexivity.
  - eapply step_then; [apply call_import; exact Hlink | exact Hcall].
Qed.

Lemma local_get_step q f j v prefix tail :
  lookup_N (f_locs f) j = Some v ->
  reduce (fst q) (snd q) f (v_to_e_list prefix ++ AI_basic (BI_local_get j) :: tail)
    (fst q) (snd q) f (v_to_e_list prefix ++ v_to_e v :: tail).
Proof.
  intro Hj.
  eapply r_label with (lh := LH_base prefix tail)
    (es := [AI_basic (BI_local_get j)]) (es' := [v_to_e v]).
  - apply r_local_get. exact Hj.
  - reflexivity.
  - reflexivity.
Qed.

Lemma local_set_step q f f' j v vd prefix tail :
  f_inst f' = f_inst f ->
  N.to_nat j < List.length (f_locs f) ->
  f_locs f' = seq.set_nth vd (f_locs f) (N.to_nat j) v ->
  reduce (fst q) (snd q) f (v_to_e_list prefix ++ v_to_e v :: AI_basic (BI_local_set j) :: tail)
    (fst q) (snd q) f' (v_to_e_list prefix ++ tail).
Proof.
  intros Hinst Hj Hlocs.
  eapply r_label with (lh := LH_base prefix tail)
    (es := [v_to_e v; AI_basic (BI_local_set j)]) (es' := []).
  - eapply r_local_set; [exact Hinst | exact (ssrbool.introT ssrnat.ltP Hj) | exact Hlocs].
  - reflexivity.
  - reflexivity.
Qed.

Definition i32_value n := v_to_e (VAL_num (VAL_int32 n)).

Lemma relop_i32_step q f prefix a b op test tail :
  app_relop (Relop_i op) (VAL_int32 a) (VAL_int32 b) = test ->
  reduce (fst q) (snd q) f
    (v_to_e_list prefix ++ i32_value a :: i32_value b :: AI_basic (BI_relop T_i32 (Relop_i op)) :: tail)
    (fst q) (snd q) f (v_to_e_list prefix ++ i32_value (wasm_bool test) :: tail).
Proof.
  intro Htest. subst test.
  eapply r_label with (lh := LH_base prefix tail)
    (es := [i32_value a; i32_value b; AI_basic (BI_relop T_i32 (Relop_i op))])
    (es' := [i32_value (wasm_bool (app_relop (Relop_i op) (VAL_int32 a) (VAL_int32 b)))]).
  - apply r_simple, rs_relop. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma binop_i32_step q f prefix a b op result tail :
  app_binop (Binop_i op) (VAL_int32 a) (VAL_int32 b) = Some (VAL_int32 result) ->
  reduce (fst q) (snd q) f
    (v_to_e_list prefix ++ i32_value a :: i32_value b :: AI_basic (BI_binop T_i32 (Binop_i op)) :: tail)
    (fst q) (snd q) f (v_to_e_list prefix ++ i32_value result :: tail).
Proof.
  intro Hresult.
  eapply r_label with (lh := LH_base prefix tail)
    (es := [i32_value a; i32_value b; AI_basic (BI_binop T_i32 (Binop_i op))])
    (es' := [i32_value result]).
  - apply r_simple, rs_binop_success; [reflexivity | exact Hresult].
  - reflexivity.
  - reflexivity.
Qed.

Lemma br_if_true_step q f prefix n index tail :
  n <> Wasm_int.Int32.zero ->
  reduce (fst q) (snd q) f (v_to_e_list prefix ++ i32_value n :: AI_basic (BI_br_if index) :: tail)
    (fst q) (snd q) f (v_to_e_list prefix ++ AI_basic (BI_br index) :: tail).
Proof.
  intro Hn.
  eapply r_label with (lh := LH_base prefix tail)
    (es := [i32_value n; AI_basic (BI_br_if index)]) (es' := [AI_basic (BI_br index)]).
  - apply r_simple, rs_br_if_true. exact Hn.
  - reflexivity.
  - reflexivity.
Qed.

Lemma br_if_false_step q f prefix index tail :
  reduce (fst q) (snd q) f
    (v_to_e_list prefix ++ i32_value Wasm_int.Int32.zero :: AI_basic (BI_br_if index) :: tail)
    (fst q) (snd q) f (v_to_e_list prefix ++ tail).
Proof.
  eapply r_label with (lh := LH_base prefix tail)
    (es := [i32_value Wasm_int.Int32.zero; AI_basic (BI_br_if index)]) (es' := []).
  - apply r_simple, rs_br_if_false. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma drop_step q f prefix v tail :
  reduce (fst q) (snd q) f (v_to_e_list prefix ++ v_to_e v :: AI_basic BI_drop :: tail)
    (fst q) (snd q) f (v_to_e_list prefix ++ tail).
Proof.
  eapply r_label with (lh := LH_base prefix tail) (es := [v_to_e v; AI_basic BI_drop]) (es' := []).
  - apply r_simple, rs_drop.
  - reflexivity.
  - reflexivity.
Qed.

End Steps.
