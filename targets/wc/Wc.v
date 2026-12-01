From Stdlib Require Import List NArith ZArith Lia Strings.Byte Strings.String
  Relations.Relation_Operators.
From mathcomp Require ssrbool ssrnat seq.
From Wasm Require Import datatypes operations binary_format_parser opsem.
From RootIO Require Import ArtifactBytes.
From Specs Require Import WcContract.

Import ListNotations.
Local Open Scope list_scope.

(* Proof of the wc milestone: WcContract.accepted root_bytes wc_bytes.

   The step lemmas below (lifting through labels and frames, local
   access, calls) follow targets/root/Root.v and targets/cat/Cat.v. They
   are copied here so this proof depends only on the wc contract; they can
   move to a shared targets/root/Steps.v later. *)

Module I32 := Wasm_int.Int32.

(** * The decoded artifacts *)

Definition i32_type := T_num T_i32.
Definition literal n := BI_const_num (VAL_int32 (I32.repr n)).
Definition empty_block := BT_valtype None.
Definition relop op := BI_relop T_i32 (Relop_i op).
Definition binop op := BI_binop T_i32 (Binop_i op).

(* targets/root/root.wat, as in Root.v. *)
Definition read_type := Tf [] [i32_type].
Definition write_type := Tf [i32_type] [i32_type].
Definition read_code := Build_module_func 0%N [] [BI_call 0%N].
Definition write_code := Build_module_func 1%N [] [BI_local_get 0%N; BI_call 1%N].
Definition arg_byte_type := Tf [i32_type; i32_type] [i32_type].
Definition count_args_code := Build_module_func 0%N [] [BI_call 2%N].
Definition arg_byte_code :=
  Build_module_func 2%N [] [BI_local_get 0%N; BI_local_get 1%N; BI_call 3%N].

Definition root_module :=
  Build_module [read_type; write_type; arg_byte_type]
    [read_code; write_code; count_args_code; arg_byte_code]
    [] [] [] [] [] None
    [Build_module_import (byte_name "root_host") (byte_name "read_byte") (MID_func 0%N);
     Build_module_import (byte_name "root_host") (byte_name "write_byte") (MID_func 1%N);
     Build_module_import (byte_name "root_host") (byte_name "arg_count") (MID_func 0%N);
     Build_module_import (byte_name "root_host") (byte_name "arg_byte") (MID_func 2%N)]
    [Build_module_export (byte_name "read_byte") (MED_func 4%N);
     Build_module_export (byte_name "write_byte") (MED_func 5%N);
     Build_module_export (byte_name "arg_count") (MED_func 6%N);
     Build_module_export (byte_name "arg_byte") (MED_func 7%N)].

(* targets/wc/wc.wat. Locals of count: 0 lines, 1 bytes, 2 last read. *)
Definition count_loop_body := [
  BI_call 0%N; BI_local_set 2%N;
  BI_local_get 2%N; literal (-1); relop ROI_eq; BI_br_if 2%N;
  BI_local_get 2%N; literal 255; relop (ROI_gt SX_U); BI_br_if 1%N;
  BI_local_get 0%N; BI_local_get 2%N; literal 10; relop ROI_eq; binop BOI_add;
  BI_local_set 0%N;
  BI_local_get 1%N; literal 1; binop BOI_add; BI_local_set 1%N;
  BI_br 0%N].
Definition count_loop := BI_loop empty_block count_loop_body.
Definition count_result := [BI_local_get 0%N; BI_local_get 1%N].
Definition count_type := Tf [] [i32_type; i32_type].
Definition count_code :=
  Build_module_func 3%N [i32_type; i32_type; i32_type]
    (BI_block empty_block [BI_block empty_block [count_loop]; BI_unreachable]
     :: count_result).

Definition emit_code :=
  Build_module_func 4%N []
    [BI_local_get 0%N; BI_call 1%N;
     BI_if empty_block [BI_call 2%N; BI_unreachable] []].
Definition pad_code :=
  Build_module_func 4%N []
    [BI_block empty_block
      [BI_loop empty_block
        [BI_local_get 0%N; literal 0; relop (ROI_le SX_S); BI_br_if 1%N;
         literal 32; BI_call 4%N;
         BI_local_get 0%N; literal 1; binop BOI_sub; BI_local_set 0%N;
         BI_br 0%N]]].
Definition field_code :=
  Build_module_func 5%N []
    [BI_local_get 0%N; literal 10; relop (ROI_ge SX_U);
     BI_if empty_block
       [BI_local_get 0%N; literal 10; binop (BOI_div SX_U);
        BI_local_get 1%N; literal 1; binop BOI_sub; BI_call 6%N]
       [BI_local_get 1%N; literal 1; binop BOI_sub; BI_call 5%N];
     BI_local_get 0%N; literal 10; binop (BOI_rem SX_U); literal 48; binop BOI_add;
     BI_call 4%N].
Definition start_code :=
  Build_module_func 2%N [i32_type]
    [BI_call 3%N; BI_local_set 0%N; literal 7; BI_call 6%N;
     literal 32; BI_call 4%N;
     BI_local_get 0%N; literal 7; BI_call 6%N;
     literal 10; BI_call 4%N].

Definition wc_module :=
  Build_module
    [read_type; write_type; Tf [] []; count_type; Tf [i32_type] [];
     Tf [i32_type; i32_type] []]
    [count_code; emit_code; pad_code; field_code; start_code]
    [] [] [] [] [] None
    [Build_module_import (byte_name "root") (byte_name "read_byte") (MID_func 0%N);
     Build_module_import (byte_name "root") (byte_name "write_byte") (MID_func 1%N);
     Build_module_import (byte_name "root_host") (byte_name "fail") (MID_func 2%N)]
    [Build_module_export (byte_name "count") (MED_func 3%N);
     Build_module_export (byte_name "_start") (MED_func 7%N)].

Lemma root_decodes : run_parse_module root_bytes = Some root_module.
Proof. vm_compute. reflexivity. Qed.

Lemma wc_decodes : run_parse_module wc_bytes = Some wc_module.
Proof. vm_compute. reflexivity. Qed.

(** * Arithmetic facts *)

Definition num (v : I32.int) := VAL_num (VAL_int32 v).
Definition cnt (n : nat) := I32.repr (Z.of_nat n).
Definition byte_word (b : Byte.byte) := I32.repr (Z.of_N (Byte.to_N b)).
Definition newline (b : Byte.byte) : nat := if Byte.eqb Byte.x0a b then 1 else 0.

Lemma word_cnt n : word n = num (cnt n).
Proof. reflexivity. Qed.

Lemma cnt_succ n : I32.add (cnt n) I32.one = cnt (S n).
Proof.
  unfold cnt. rewrite I32.add_unsigned. apply I32.eqm_samerepr.
  rewrite Nat2Z.inj_succ, <- Z.add_1_r.
  apply I32.eqm_add; [apply I32.eqm_unsigned_repr_l, I32.eqm_refl | apply I32.eqm_refl].
Qed.

Lemma cnt_newline n b :
  I32.add (cnt n) (wasm_bool (Byte.eqb Byte.x0a b)) = cnt (n + newline b).
Proof.
  unfold newline. destruct (Byte.eqb Byte.x0a b); simpl wasm_bool.
  - rewrite cnt_succ. f_equal. lia.
  - rewrite I32.add_zero. f_equal. lia.
Qed.

Lemma byte_not_eof b :
  wasm_bool (app_relop (Relop_i ROI_eq) (VAL_int32 (byte_word b)) (VAL_int32 (I32.repr (-1))))
  = I32.zero.
Proof. destruct b; vm_compute; reflexivity. Qed.

Lemma byte_in_range b :
  wasm_bool (app_relop (Relop_i (ROI_gt SX_U)) (VAL_int32 (byte_word b)) (VAL_int32 (I32.repr 255)))
  = I32.zero.
Proof. destruct b; vm_compute; reflexivity. Qed.

Lemma byte_is_newline b :
  app_relop (Relop_i ROI_eq) (VAL_int32 (byte_word b)) (VAL_int32 (I32.repr 10))
  = Byte.eqb Byte.x0a b.
Proof. destruct b; vm_compute; reflexivity. Qed.

Lemma counts_cons b rest :
  counts (b :: rest) = (newline b + fst (counts rest), S (snd (counts rest))).
Proof. unfold counts, newline. simpl. destruct (Byte.eqb Byte.x0a b); reflexivity. Qed.

(** * List facts for the linking hypotheses *)

Lemma forall2_right {A B} (P : A -> B -> Prop) xs ys i y :
  Forall2 P xs ys -> nth_error ys i = Some y ->
  exists x, nth_error xs i = Some x /\ P x y.
Proof.
  intro H; revert i; induction H as [| x y' xs ys Hxy H IH]; intros [| i] Hy;
    simpl in *; try discriminate.
  - injection Hy as <-. now exists x.
  - now apply IH.
Qed.

Lemma forall2_left {A B} (P : A -> B -> Prop) xs ys i x :
  Forall2 P xs ys -> nth_error xs i = Some x ->
  exists y, nth_error ys i = Some y /\ P x y.
Proof.
  intro H; revert i; induction H as [| x' y xs ys Hxy H IH]; intros [| i] Hx;
    simpl in *; try discriminate.
  - injection Hx as <-. now exists y.
  - now apply IH.
Qed.

Lemma lookup_own {T} (imports own : list T) n i a :
  List.length imports = n ->
  lookup_N (imports ++ own) (N.of_nat (n + i)) = Some a ->
  nth_error own i = Some a.
Proof.
  intros <- H. unfold lookup_N in H. rewrite Nat2N.id, nth_error_app2 in H by lia.
  now replace (List.length imports + i - List.length imports) with i in H by lia.
Qed.

Lemma lookup_import {T} (imports own : list T) i a :
  nth_error imports i = Some a ->
  lookup_N (imports ++ own) (N.of_nat i) = Some a.
Proof.
  intro H. unfold lookup_N. rewrite Nat2N.id, nth_error_app1; [exact H |].
  apply nth_error_Some. congruence.
Qed.

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

(** * Linking facts *)

(* What `linked` and `exported` pin down for root. *)
Lemma root_facts s inst adapter_read root_read :
  linked s root_module inst (root_imports adapter_read) ->
  exported root_module inst "read_byte" root_read ->
  lookup_N (inst_funcs inst) 0%N = Some adapter_read /\
  lookup_N (s_funcs s) root_read = Some (FC_func_native read_type inst read_code).
Proof.
  intros [_ [imports [own [Hfuncs [Himports Hown]]]]] [index [Hin Hlookup]].
  simpl in Hin.
  destruct Hin as [Hin | [Hin | [Hin | [Hin | []]]]]; injection Hin; intros; subst index;
    [| discriminate | discriminate | discriminate].
  pose proof (Forall2_length Himports) as Hlen; simpl in Hlen.
  rewrite Hfuncs in Hlookup |- *.
  split.
  - destruct (forall2_left _ _ _ 0 _ Himports eq_refl) as [a [Ha [_ Hresolve]]].
    rewrite (Hresolve eq_refl eq_refl) in Ha.
    apply (lookup_import _ _ 0); exact Ha.
  - apply (lookup_own _ _ 4 0) in Hlookup; [| exact (eq_sym Hlen)].
    destruct (forall2_right _ _ _ 0 _ Hown Hlookup) as [func [Hfunc [type [Htype Hstore]]]].
    injection Hfunc as <-. injection Htype as <-. exact Hstore.
Qed.

(* What `linked` and `exported` pin down for wc. *)
Lemma wc_facts s inst root_read entry :
  linked s wc_module inst (wc_imports root_read) ->
  exported wc_module inst "count" entry ->
  lookup_N (inst_funcs inst) 0%N = Some root_read /\
  lookup_N (s_funcs s) entry = Some (FC_func_native count_type inst count_code).
Proof.
  intros [_ [imports [own [Hfuncs [Himports Hown]]]]] [index [Hin Hlookup]].
  simpl in Hin.
  destruct Hin as [Hin | [Hin | []]]; injection Hin; intros; subst index;
    [| discriminate].
  pose proof (Forall2_length Himports) as Hlen; simpl in Hlen.
  rewrite Hfuncs in Hlookup |- *.
  split.
  - destruct (forall2_left _ _ _ 0 _ Himports eq_refl) as [a [Ha [_ Hresolve]]].
    rewrite (Hresolve eq_refl eq_refl) in Ha.
    apply (lookup_import _ _ 0); exact Ha.
  - apply (lookup_own _ _ 3 0) in Hlookup; [| exact (eq_sym Hlen)].
    destruct (forall2_right _ _ _ 0 _ Hown Hlookup) as [func [Hfunc [type [Htype Hstore]]]].
    injection Hfunc as <-. injection Htype as <-. exact Hstore.
Qed.

(** * Generic step lemmas *)

Definition config := (host_state * store_record * frame * list administrative_instruction)%type.
Definition at_code (q : machine) f es : config := (fst q, snd q, f, es).

Lemma step_then q f es q' f' es' finish :
  reduce (fst q) (snd q) f es (fst q') (snd q') f' es' ->
  reduce_trans (at_code q' f' es') finish ->
  reduce_trans (at_code q f es) finish.
Proof.
  intros Hstep Hrun. eapply rt_trans with (y := at_code q' f' es'); [apply rt_step; exact Hstep | exact Hrun].
Qed.

Lemma lift_hole {k} (hole : lholed k) q f es q' f' es' :
  reduce_trans (at_code q f es) (at_code q' f' es') ->
  reduce_trans (at_code q f (lfill hole es)) (at_code q' f' (lfill hole es')).
Proof.
  intro Hrun.
  set (lift := fun (c : config) =>
    let '(hs, s, fr, code) := c in (hs, s, fr, lfill hole code)).
  change (reduce_trans (lift (at_code q f es)) (lift (at_code q' f' es'))).
  induction Hrun.
  - apply rt_step.
    destruct x as [[[hs s] f0] body], y as [[[hs' s'] f1] body']; simpl in *.
    eapply r_label; [exact H | reflexivity | reflexivity].
  - apply rt_refl.
  - eapply rt_trans; eauto.
Qed.

(* Code inside a function body: a value stack (top first) and the
   remaining basic instructions. *)
Definition run_code (stack : list value) (rest : list basic_instruction) :=
  v_to_e_list (rev stack) ++ to_e_list rest.

Lemma v_to_e_list_snoc stack v :
  v_to_e_list (rev (v :: stack)) = v_to_e_list (rev stack) ++ [v_to_e v].
Proof. unfold v_to_e_list. simpl. now rewrite List.map_app. Qed.

Lemma run_code_push stack v rest :
  run_code (v :: stack) rest = v_to_e_list (rev stack) ++ [v_to_e v] ++ to_e_list rest.
Proof. unfold run_code. rewrite v_to_e_list_snoc. now rewrite <- List.app_assoc. Qed.

Lemma get_rule q f stack j v rest :
  lookup_N (f_locs f) j = Some v ->
  reduce_trans (at_code q f (run_code stack (BI_local_get j :: rest)))
               (at_code q f (run_code (v :: stack) rest)).
Proof.
  intro Hj. rewrite run_code_push. unfold run_code. simpl to_e_list.
  apply rt_step.
  eapply r_label with (lh := LH_base (rev stack) (to_e_list rest)).
  - apply r_local_get; exact Hj.
  - reflexivity.
  - reflexivity.
Qed.

Lemma const_rule q f stack c rest :
  reduce_trans (at_code q f (run_code stack (BI_const_num c :: rest)))
               (at_code q f (run_code (VAL_num c :: stack) rest)).
Proof. rewrite run_code_push. apply rt_refl. Qed.

Lemma set_rule q f stack j v rest locs :
  N.to_nat j < List.length (f_locs f) ->
  locs = seq.set_nth (VAL_num (VAL_int32 I32.zero)) (f_locs f) (N.to_nat j) v ->
  reduce_trans (at_code q f (run_code (v :: stack) (BI_local_set j :: rest)))
               (at_code q (Build_frame locs (f_inst f)) (run_code stack rest)).
Proof.
  intros Hj Hlocs. unfold run_code at 1. rewrite v_to_e_list_snoc, <- List.app_assoc.
  apply rt_step.
  eapply r_label with (lh := LH_base (rev stack) (to_e_list rest))
    (es := [v_to_e v; AI_basic (BI_local_set j)]) (es' := []).
  - eapply r_local_set with (vd := VAL_num (VAL_int32 I32.zero)); [reflexivity | exact (ssrbool.introT ssrnat.ltP Hj) | exact Hlocs].
  - reflexivity.
  - reflexivity.
Qed.

Lemma relop_rule q f stack a b op rest :
  reduce_trans (at_code q f (run_code (num b :: num a :: stack) (relop op :: rest)))
    (at_code q f (run_code (num (wasm_bool (app_relop (Relop_i op) (VAL_int32 a) (VAL_int32 b)))
                            :: stack) rest)).
Proof.
  rewrite run_code_push. unfold run_code.
  rewrite !v_to_e_list_snoc, <- !List.app_assoc.
  apply rt_step.
  eapply r_label with (lh := LH_base (rev stack) (to_e_list rest))
    (es := [v_to_e (num a); v_to_e (num b); AI_basic (relop op)]).
  - apply r_simple, rs_relop. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma add_rule q f stack a b rest :
  reduce_trans (at_code q f (run_code (num b :: num a :: stack) (binop BOI_add :: rest)))
    (at_code q f (run_code (num (I32.add a b) :: stack) rest)).
Proof.
  rewrite run_code_push. unfold run_code.
  rewrite !v_to_e_list_snoc, <- !List.app_assoc.
  apply rt_step.
  eapply r_label with (lh := LH_base (rev stack) (to_e_list rest))
    (es := [v_to_e (num a); v_to_e (num b); AI_basic (binop BOI_add)]).
  - apply r_simple. eapply rs_binop_success; reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma br_if_false_rule q f stack i rest :
  reduce_trans (at_code q f (run_code (num I32.zero :: stack) (BI_br_if i :: rest)))
               (at_code q f (run_code stack rest)).
Proof.
  unfold run_code at 1. rewrite v_to_e_list_snoc, <- List.app_assoc.
  apply rt_step.
  eapply r_label with (lh := LH_base (rev stack) (to_e_list rest))
    (es := [v_to_e (num I32.zero); AI_basic (BI_br_if i)]) (es' := []).
  - apply r_simple, rs_br_if_false. reflexivity.
  - reflexivity.
  - unfold run_code. reflexivity.
Qed.

Lemma br_if_true_rule q f stack i rest :
  reduce_trans (at_code q f (run_code (num I32.one :: stack) (BI_br_if i :: rest)))
               (at_code q f (run_code stack (BI_br i :: rest))).
Proof.
  unfold run_code at 1. rewrite v_to_e_list_snoc, <- List.app_assoc.
  apply rt_step.
  eapply r_label with (lh := LH_base (rev stack) (to_e_list rest))
    (es := [v_to_e (num I32.one); AI_basic (BI_br_if i)]) (es' := [AI_basic (BI_br i)]).
  - apply r_simple, rs_br_if_true. discriminate.
  - reflexivity.
  - reflexivity.
Qed.

Lemma call_rule q q' f stack i a r rest :
  lookup_N (inst_funcs (f_inst f)) i = Some a ->
  reduce_trans (at_code q f (invocation a [])) (at_code q' f [v_to_e r]) ->
  reduce_trans (at_code q f (run_code stack (BI_call i :: rest)))
               (at_code q' f (run_code (r :: stack) rest)).
Proof.
  intros Ha Hcall. rewrite run_code_push. unfold run_code. simpl to_e_list.
  eapply step_then.
  - eapply r_label with (lh := LH_base (rev stack) (to_e_list rest)).
    + apply r_call; exact Ha.
    + reflexivity.
    + reflexivity.
  - exact (lift_hole (LH_base (rev stack) (to_e_list rest)) _ _ _ _ _ _ Hcall).
Qed.

Definition within_wrapper (caller : frame) (arity : nat) (c : config) : config :=
  let '(hs, s, f, code) := c in
  (hs, s, caller, [AI_frame arity f [AI_label arity [] code]]).

Lemma lift_into_wrapper caller arity start finish :
  reduce_trans start finish ->
  reduce_trans (within_wrapper caller arity start) (within_wrapper caller arity finish).
Proof.
  intro Hrun; induction Hrun.
  - apply rt_step.
    destruct x as [[[hs s] f] es], y as [[[hs' s'] f'] es']; simpl in *.
    apply r_frame.
    eapply r_label with (lh := LH_rec [] arity [] (LH_base [] []) []).
    + exact H.
    + simpl; now rewrite List.app_nil_r.
    + simpl; now rewrite List.app_nil_r.
  - apply rt_refl.
  - eapply rt_trans; eauto.
Qed.

(* Run a function body inside the frame and label that invocation creates,
   then return its results to the caller. *)
Lemma invoke_native q q' caller entry inst type_index locals code ts1 ts2 defaults results final :
  lookup_N (s_funcs (snd q)) entry =
    Some (FC_func_native (Tf ts1 ts2) inst (Build_module_func type_index locals code)) ->
  ts1 = [] ->
  default_vals locals = Some defaults ->
  List.length results = List.length ts2 ->
  const_list (v_to_e_list results) = true ->
  reduce_trans (at_code q (Build_frame defaults inst) (to_e_list code))
               (at_code q' final (v_to_e_list results)) ->
  reduce_trans (at_code q caller (invocation entry []))
               (at_code q' caller (v_to_e_list results)).
Proof.
  intros Hentry -> Hdefaults Hlength Hconst Hbody.
  eapply step_then.
  - eapply r_invoke_native with (vs := []) (ts1 := []) (ts2 := ts2) (ts := locals)
      (defaults := defaults); try reflexivity; eassumption.
  - eapply rt_trans with (y := within_wrapper caller (List.length ts2)
        (at_code q' final (v_to_e_list results))).
    + exact (lift_into_wrapper caller (List.length ts2) _ _ Hbody).
    + cbn [within_wrapper at_code fst snd]. eapply step_then.
      * apply r_frame, r_simple, rs_label_const. exact Hconst.
      * apply rt_step, r_simple, rs_local_const.
        -- exact Hconst.
        -- unfold v_to_e_list. now rewrite List.length_map.
Qed.

(** * The count loop *)

Definition frame3 inst lines bytes last :=
  Build_frame [num lines; num bytes; num last] inst.

Definition tail_code := to_e_list count_result.
Definition eof_hole : lholed 1 :=
  LH_rec [] 0 [] (LH_base [] [AI_basic BI_unreachable]) tail_code.
Definition error_hole : lholed 2 :=
  LH_rec [] 0 [] (LH_rec [] 0 [] (LH_base [] []) [AI_basic BI_unreachable]) tail_code.
Definition loop_hole : lholed 3 :=
  LH_rec [] 0 []
    (LH_rec [] 0 [] (LH_rec [] 0 [AI_basic count_loop] (LH_base [] []) [])
       [AI_basic BI_unreachable])
    tail_code.
Definition enter_loop := lfill error_hole [AI_basic count_loop].
Definition in_loop es := lfill loop_hole es.

Lemma unroll q f :
  reduce_trans (at_code q f enter_loop)
               (at_code q f (in_loop (run_code [] count_loop_body))).
Proof.
  apply rt_step.
  eapply r_label with (lh := error_hole) (es := [AI_basic count_loop]).
  - eapply r_loop with (vs := []) (t1s := []) (t2s := []); reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma repeat_loop q f :
  reduce_trans (at_code q f (in_loop (run_code [] [BI_br 0%N])))
               (at_code q f enter_loop).
Proof.
  apply rt_step.
  eapply r_label with (lh := error_hole).
  - apply r_simple.
    eapply rs_br with (vs := []) (lh := LH_base [] []) (i := 0); reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma exit_loop q f rest :
  reduce_trans (at_code q f (in_loop (run_code [] (BI_br 2%N :: rest))))
               (at_code q f tail_code).
Proof.
  apply rt_step.
  eapply r_label with (lh := LH_base [] tail_code).
  - apply r_simple.
    eapply rs_br with (vs := []) (i := 2)
      (lh := LH_rec [] 0 [] (LH_rec [] 0 [AI_basic count_loop] (LH_base [] (to_e_list rest ++ [])) [])
               [AI_basic BI_unreachable]); reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Context (stdin : host_state -> list Byte.byte) (ready : machine -> Prop).
Context (root_inst wc_inst : moduleinst) (adapter_read root_read entry : funcaddr).
Hypothesis host_reads : stdin_host stdin ready adapter_read.
Hypothesis ready_linked : forall q, ready q ->
  linked (snd q) root_module root_inst (root_imports adapter_read) /\
  linked (snd q) wc_module wc_inst (wc_imports root_read).
Hypothesis root_export : exported root_module root_inst "read_byte" root_read.
Hypothesis wc_export : exported wc_module wc_inst "count" entry.

(* One call of root's read_byte returns the next stdin byte and consumes it. *)
Lemma read_through_root q caller :
  ready q ->
  exists q', ready q' /\ stdin (fst q') = tl (stdin (fst q)) /\
    reduce_trans (at_code q caller (invocation root_read []))
      (at_code q' caller [v_to_e (num (I32.repr (next_read (stdin (fst q)))))]).
Proof.
  intro Hready.
  destruct (root_facts _ _ _ _ (proj1 (ready_linked q Hready)) root_export)
    as [Himport Hentry].
  destruct (host_reads q Hready) as [q' [Hready' [Hstdin Hrun]]].
  exists q'. split; [exact Hready' | split; [exact Hstdin |]].
  apply (invoke_native q q' caller root_read root_inst 0%N [] [BI_call 0%N] [] [i32_type] []
           [num (I32.repr (next_read (stdin (fst q))))] (Build_frame [] root_inst));
    try reflexivity; try exact Hentry.
  eapply step_then.
  - apply r_call. exact Himport.
  - apply (Hrun (Build_frame [] root_inst)).
Qed.

Lemma count_call q f stack rest :
  ready q -> f_inst f = wc_inst ->
  exists q', ready q' /\ stdin (fst q') = tl (stdin (fst q)) /\
    reduce_trans (at_code q f (run_code stack (BI_call 0%N :: rest)))
      (at_code q' f (run_code (num (I32.repr (next_read (stdin (fst q)))) :: stack) rest)).
Proof.
  intros Hready Hinst.
  destruct (wc_facts _ _ _ _ (proj2 (ready_linked q Hready)) wc_export) as [Himport _].
  destruct (read_through_root q f Hready) as [q' [Hready' [Hstdin Hrun]]].
  exists q'. split; [exact Hready' | split; [exact Hstdin |]].
  eapply call_rule; [rewrite Hinst; exact Himport | exact Hrun].
Qed.

Lemma byte_iteration q b rest lines bytes last :
  ready q -> stdin (fst q) = b :: rest ->
  exists q', ready q' /\ stdin (fst q') = rest /\
    reduce_trans (at_code q (frame3 wc_inst (cnt lines) (cnt bytes) last) enter_loop)
      (at_code q' (frame3 wc_inst (cnt (lines + newline b)) (cnt (S bytes)) (byte_word b))
         enter_loop).
Proof.
  intros Hready Hstdin.
  destruct (count_call q (frame3 wc_inst (cnt lines) (cnt bytes) last) [] (List.tl count_loop_body)
              Hready eq_refl) as [q' [Hready' [Hstdin' Hcall]]].
  rewrite Hstdin in Hstdin', Hcall. simpl in Hstdin'.
  exists q'. split; [exact Hready' | split; [exact Hstdin' |]].
  eapply rt_trans; [apply unroll |].
  eapply rt_trans; [| apply repeat_loop].
  apply lift_hole.
  change (count_loop_body) with (BI_call 0%N :: List.tl count_loop_body).
  eapply rt_trans; [exact Hcall |].
  change (next_read (b :: rest)) with (Z.of_N (Byte.to_N b)).
  fold (byte_word b).
  cbn [List.tl count_loop_body].
  unfold literal, relop, binop.
  eapply rt_trans; [apply set_rule with (j := 2%N); [simpl; lia | reflexivity] |].
  eapply rt_trans; [apply get_rule with (j := 2%N); reflexivity |]; simpl f_locs.
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [apply relop_rule |]. rewrite byte_not_eof.
  eapply rt_trans; [apply br_if_false_rule |].
  eapply rt_trans; [apply get_rule with (j := 2%N); reflexivity |].
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [apply relop_rule |]. rewrite byte_in_range.
  eapply rt_trans; [apply br_if_false_rule |].
  eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
  eapply rt_trans; [apply get_rule with (j := 2%N); reflexivity |].
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [apply relop_rule |]. rewrite byte_is_newline.
  eapply rt_trans; [apply add_rule |]. rewrite cnt_newline.
  eapply rt_trans; [apply set_rule with (j := 0%N); [simpl; lia | reflexivity] |].
  eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [apply add_rule |]. change (I32.repr 1) with I32.one. rewrite cnt_succ.
  apply set_rule with (j := 1%N); [simpl; lia | reflexivity].
Qed.

Lemma eof_iteration q lines bytes last :
  ready q -> stdin (fst q) = [] ->
  exists q',
    reduce_trans (at_code q (frame3 wc_inst (cnt lines) (cnt bytes) last) enter_loop)
      (at_code q' (frame3 wc_inst (cnt lines) (cnt bytes) (I32.repr (-1))) tail_code).
Proof.
  intros Hready Hstdin.
  destruct (count_call q (frame3 wc_inst (cnt lines) (cnt bytes) last) [] (List.tl count_loop_body)
              Hready eq_refl) as [q' [_ [_ Hcall]]].
  rewrite Hstdin in Hcall.
  exists q'.
  eapply rt_trans; [apply unroll |].
  eapply rt_trans; [| apply exit_loop].
  apply lift_hole.
  change (count_loop_body) with (BI_call 0%N :: List.tl count_loop_body).
  eapply rt_trans; [exact Hcall |].
  cbn [List.tl count_loop_body next_read].
  unfold literal, relop.
  eapply rt_trans; [apply set_rule with (j := 2%N); [simpl; lia | reflexivity] |].
  eapply rt_trans; [apply get_rule with (j := 2%N); reflexivity |]; simpl f_locs.
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [apply relop_rule |].
  apply br_if_true_rule.
Qed.

Lemma count_loop_runs input : forall q lines bytes last,
  ready q -> stdin (fst q) = input ->
  exists q' last',
    reduce_trans (at_code q (frame3 wc_inst (cnt lines) (cnt bytes) last) enter_loop)
      (at_code q' (frame3 wc_inst (cnt (lines + fst (counts input)))
                                  (cnt (bytes + snd (counts input))) last') tail_code).
Proof.
  induction input as [| b rest IH]; intros q lines bytes last Hready Hstdin.
  - destruct (eof_iteration q lines bytes last Hready Hstdin) as [q' Hrun].
    exists q', (I32.repr (-1)). simpl. now rewrite !Nat.add_0_r.
  - destruct (byte_iteration q b rest lines bytes last Hready Hstdin)
      as [mid [Hmid [Hrest Hstep]]].
    destruct (IH mid (lines + newline b) (S bytes) (byte_word b) Hmid Hrest)
      as [q' [last' Hrun]].
    exists q', last'.
    replace (lines + fst (counts (b :: rest)))
      with (lines + newline b + fst (counts rest)) by (rewrite counts_cons; simpl; lia).
    replace (bytes + snd (counts (b :: rest)))
      with (S bytes + snd (counts rest)) by (rewrite counts_cons; simpl; lia).
    eapply rt_trans; [exact Hstep | exact Hrun].
Qed.

Theorem count_returns_counts q f :
  ready q ->
  exists q',
    reduce_trans (fst q, snd q, f, invocation entry [])
                 (fst q', snd q', f,
                  v_to_e_list [word (fst (counts (stdin (fst q))));
                               word (snd (counts (stdin (fst q))))]).
Proof.
  intro Hready.
  destruct (wc_facts _ _ _ _ (proj2 (ready_linked q Hready)) wc_export) as [_ Hentry].
  destruct (count_loop_runs (stdin (fst q)) q 0 0 I32.zero Hready eq_refl)
    as [q' [last Hloop]].
  exists q'. rewrite !word_cnt.
  apply (invoke_native q q' f entry wc_inst 3%N [i32_type; i32_type; i32_type]
           (BI_block empty_block [BI_block empty_block [count_loop]; BI_unreachable]
            :: count_result) [] [i32_type; i32_type]
           [num I32.zero; num I32.zero; num I32.zero]
           [num (cnt (fst (counts (stdin (fst q)))));
            num (cnt (snd (counts (stdin (fst q)))))]
           (frame3 wc_inst (cnt (fst (counts (stdin (fst q)))))
                           (cnt (snd (counts (stdin (fst q))))) last));
    try reflexivity; try exact Hentry.
  (* Enter both blocks. *)
  eapply step_then.
  { eapply r_label with (lh := LH_base [] tail_code).
    - eapply r_block with (tb := empty_block) (vs := []) (t1s := []) (t2s := []); reflexivity.
    - reflexivity.
    - reflexivity. }
  eapply step_then.
  { eapply r_label with (lh := eof_hole).
    - eapply r_block with (tb := empty_block) (vs := []) (t1s := []) (t2s := []); reflexivity.
    - reflexivity.
    - reflexivity. }
  eapply rt_trans; [exact Hloop |].
  (* Push the two counters. *)
  change tail_code with (run_code [] count_result).
  eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
  eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
  apply rt_refl.
Qed.

(* Non-vacuity of `linkable`: a concrete store links both modules. *)
Definition root_inst0 :=
  Build_moduleinst [read_type; write_type; arg_byte_type]
    [0%N; 1%N; 2%N; 3%N; 4%N; 5%N; 6%N; 7%N] [] [] [] [] [] [].
Definition wc_inst0 :=
  Build_moduleinst (mod_types wc_module) [4%N; 5%N; 13%N; 8%N; 9%N; 10%N; 11%N; 12%N]
    [] [] [] [] [] [].
Definition store0 : store_record :=
  Build_store_record
    [FC_func_native read_type root_inst0 read_code;
     FC_func_native write_type root_inst0 write_code;
     FC_func_native read_type root_inst0 count_args_code;
     FC_func_native arg_byte_type root_inst0 arg_byte_code;
     FC_func_native read_type root_inst0 read_code;
     FC_func_native write_type root_inst0 write_code;
     FC_func_native read_type root_inst0 count_args_code;
     FC_func_native arg_byte_type root_inst0 arg_byte_code;
     FC_func_native count_type wc_inst0 count_code;
     FC_func_native (Tf [i32_type] []) wc_inst0 emit_code;
     FC_func_native (Tf [i32_type] []) wc_inst0 pad_code;
     FC_func_native (Tf [i32_type; i32_type] []) wc_inst0 field_code;
     FC_func_native (Tf [] []) wc_inst0 start_code;
     FC_func_native (Tf [] []) wc_inst0 (Build_module_func 2%N [] [])]
    [] [] [] [] [].

End Execution.

Lemma artifacts_linkable {hfc : host_function_class} {memory : BlockUpdateMemory} :
  @linkable hfc memory root_module wc_module.
Proof.
  exists store0, root_inst0, wc_inst0, 0%N, 4%N, 8%N.
  split; [| split; [| split]].
  - split; [reflexivity |].
    exists [0%N; 1%N; 2%N; 3%N], [4%N; 5%N; 6%N; 7%N]. split; [reflexivity |]. split.
    + cbn [root_module mod_imports].
      repeat (apply Forall2_cons; [split | ]).
      { exists 0%N, read_type, (FC_func_native read_type root_inst0 read_code).
        repeat split; reflexivity. }
      { unfold root_imports; intros Hm Hn; first [reflexivity | discriminate Hm | discriminate Hn]. }
      { exists 1%N, write_type, (FC_func_native write_type root_inst0 write_code).
        repeat split; reflexivity. }
      { unfold root_imports; intros Hm Hn; first [reflexivity | discriminate Hm | discriminate Hn]. }
      { exists 0%N, read_type, (FC_func_native read_type root_inst0 count_args_code).
        repeat split; reflexivity. }
      { unfold root_imports; intros Hm Hn; first [reflexivity | discriminate Hm | discriminate Hn]. }
      { exists 2%N, arg_byte_type, (FC_func_native arg_byte_type root_inst0 arg_byte_code).
        repeat split; reflexivity. }
      { unfold root_imports; intros Hm Hn; first [reflexivity | discriminate Hm | discriminate Hn]. }
      apply Forall2_nil.
    + repeat constructor; eexists; split; reflexivity.
  - split; [reflexivity |].
    exists [4%N; 5%N; 13%N], [8%N; 9%N; 10%N; 11%N; 12%N]. split; [reflexivity |]. split.
    + cbn [wc_module mod_imports].
      repeat (apply Forall2_cons; [split | ]).
      { exists 0%N, read_type, (FC_func_native read_type root_inst0 read_code).
        repeat split; reflexivity. }
      { unfold wc_imports; intros Hm Hn; first [reflexivity | discriminate Hm | discriminate Hn]. }
      { exists 1%N, write_type, (FC_func_native write_type root_inst0 write_code).
        repeat split; reflexivity. }
      { unfold wc_imports; intros Hm Hn; first [reflexivity | discriminate Hm | discriminate Hn]. }
      { exists 2%N, (Tf [] []), (FC_func_native (Tf [] []) wc_inst0 (Build_module_func 2%N [] [])).
        repeat split; reflexivity. }
      { unfold wc_imports; intros Hm Hn; first [reflexivity | discriminate Hm | discriminate Hn]. }
      apply Forall2_nil.
    + repeat constructor; eexists; split; reflexivity.
  - exists 4%N. split; [left; reflexivity | reflexivity].
  - exists 3%N. split; [left; reflexivity | split; reflexivity].
Qed.

Theorem artifact_accepted : WcContract.accepted root_bytes wc_bytes.
Proof.
  exists root_module, wc_module.
  split; [exact root_decodes |]. split; [exact wc_decodes |].
  intros hfc memory runtime. split; [apply artifacts_linkable |].
  intros stdin ready root_inst wc_inst adapter_read root_read entry
    Hhost Hlinked Hroot Hwc q f Hready _.
  exact (@count_returns_counts hfc memory runtime stdin ready root_inst wc_inst
           adapter_read root_read entry Hhost Hlinked Hroot Hwc q f Hready).
Qed.

Print Assumptions artifact_accepted.
