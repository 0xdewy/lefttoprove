From Stdlib Require Import List NArith ZArith Lia Bool Strings.Byte Strings.String
  Relations.Relation_Operators.
From mathcomp Require ssrbool ssrnat seq.
From Wasm Require Import datatypes operations binary_format_parser opsem.
From RootIO Require Import ArtifactBytes Steps Root.
From Specs Require Import RootContract SeqContract.

Import ListNotations RootContract.
Local Open Scope list_scope.

Module I32 := Wasm_int.Int32.

(** * The decoded artifact *)

Definition literal n := BI_const_num (VAL_int32 (I32.repr n)).
Definition relop op := BI_relop T_i32 (Relop_i op).
Definition binop op := BI_binop T_i32 (Binop_i op).
Definition empty_block := BT_valtype None.
Definition start_type := Tf [] [].

(* Function indices: 0 write_byte, 1 arg_count, 2 arg_byte, 3 exit,
   4 number, 5 emit, 6 seq, 7 _start. *)

(* number. Locals: 0 k, 1 pos, 2 n, 3 b. *)
Definition number_body := [
  BI_local_get 0%N; BI_local_get 1%N; BI_call 2%N; BI_local_tee 3%N;
  literal (-1); relop ROI_eq;
  BI_if empty_block [BI_local_get 2%N; BI_return] [];
  BI_local_get 2%N; literal 10; binop BOI_mul;
  BI_local_get 3%N; literal 48; binop BOI_sub;
  binop BOI_add; BI_local_set 2%N;
  BI_local_get 1%N; literal 1; binop BOI_add; BI_local_set 1%N;
  BI_br 0%N].
Definition number_loop := BI_loop empty_block number_body.
Definition number_code :=
  Build_module_func 0%N [word_type; word_type; word_type] [number_loop; BI_unreachable].

(* emit. Locals: 0 n. *)
Definition emit_code := Build_module_func 0%N [] [
  BI_local_get 0%N; literal 9; relop (ROI_gt SX_U);
  BI_if empty_block [BI_local_get 0%N; literal 10; binop (BOI_div SX_U); BI_call 5%N; BI_drop] [];
  BI_local_get 0%N; literal 10; binop (BOI_rem SX_U);
  literal 48; binop BOI_add; BI_call 0%N; BI_drop;
  literal 0].

(* seq. Locals: 0 cur, 1 last. *)
Definition seq_body := [
  BI_local_get 0%N; BI_local_get 1%N; relop (ROI_gt SX_U);
  BI_if empty_block [literal 0; BI_return] [];
  BI_local_get 0%N; BI_call 5%N; BI_drop;
  literal 10; BI_call 0%N; BI_drop;
  BI_local_get 0%N; literal 1; binop BOI_add; BI_local_set 0%N;
  BI_br 0%N].
Definition seq_loop := BI_loop empty_block seq_body.
Definition seq_code := Build_module_func 1%N [word_type; word_type] [
  literal 0; BI_call 4%N; BI_local_set 0%N;
  literal 1; BI_call 4%N; BI_local_set 1%N;
  seq_loop; BI_unreachable].
(* _start. Passes seq's status to root.exit. *)
Definition start_code := Build_module_func 4%N [] [BI_call 6%N; BI_call 3%N].

Definition seq_module :=
  Build_module [write_type; read_type; arg_byte_type; exit_type; start_type]
    [number_code; emit_code; seq_code; start_code]
    [] [] [] [] [] None
    [Build_module_import (byte_name "root") (byte_name "write_byte") (MID_func 0%N);
     Build_module_import (byte_name "root") (byte_name "arg_count") (MID_func 1%N);
     Build_module_import (byte_name "root") (byte_name "arg_byte") (MID_func 2%N);
     Build_module_import (byte_name "root") (byte_name "exit") (MID_func 3%N)]
    [Build_module_export (byte_name "_start") (MED_func 7%N)].

Lemma seq_decodes : run_parse_module seq_bytes = Some seq_module.
Proof. vm_compute. reflexivity. Qed.

(** * Evaluation contexts *)

(* Put values below and code after the outermost label of a context. *)
Definition lh_push (vs : list value) (es : list administrative_instruction) {k}
    (h : lholed k) : lholed k :=
  match h in lholed k return lholed k with
  | LH_base vs' es' => LH_base (vs ++ vs') (es' ++ es)
  | LH_rec _ vs' n es0 h' es' => LH_rec (vs ++ vs') n es0 h' (es' ++ es)
  end.

(* The context `outer` with `inner` in its hole. *)
Fixpoint lh_compose {k1} (outer : lholed k1) {k2} (inner : lholed k2) {struct outer}
  : lholed (k1 + k2) :=
  match outer in lholed k1 return lholed (k1 + k2) with
  | LH_base vs es => lh_push vs es inner
  | LH_rec _ vs n es h es' => LH_rec vs n es (lh_compose h inner) es'
  end.

Lemma v_to_e_list_app vs vs' : v_to_e_list (vs ++ vs') = v_to_e_list vs ++ v_to_e_list vs'.
Proof. apply List.map_app. Qed.

Lemma lfill_compose {k1} (outer : lholed k1) {k2} (inner : lholed k2) es :
  lfill (lh_compose outer inner) es = lfill outer (lfill inner es).
Proof.
  induction outer as [vs es' | k vs n es0 h IH es'].
  - destruct inner as [vs' es'' | k' vs' n' es0' h' es''];
      cbn [lh_compose lh_push lfill]; rewrite v_to_e_list_app, <- !List.app_assoc;
      reflexivity.
  - cbn [lh_compose lfill]. rewrite IH. reflexivity.
Qed.

Section Generic.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Lemma lift_hole {k} (h : lholed k) q f es q' f' es' :
  reduce_trans (at_code q f es) (at_code q' f' es') ->
  reduce_trans (at_code q f (lfill h es)) (at_code q' f' (lfill h es')).
Proof. apply (lift_run h (lfill h)). reflexivity. Qed.

(** * Straight-line code *)

(* Code inside a function body: a value stack (top first) and the
   remaining basic instructions. *)
Definition run_code (stack : list value) (rest : list basic_instruction) :=
  v_to_e_list (rev stack) ++ to_e_list rest.

Lemma run_code_split vs stack i rest :
  run_code (rev vs ++ stack) (i :: rest)
  = v_to_e_list (rev stack) ++ (v_to_e_list vs ++ [AI_basic i]) ++ to_e_list rest.
Proof.
  unfold run_code. rewrite rev_app_distr, rev_involutive, v_to_e_list_app.
  cbn [to_e_list List.map]. rewrite <- !List.app_assoc. reflexivity.
Qed.

Lemma run_code_values vs stack rest :
  run_code (rev vs ++ stack) rest = v_to_e_list (rev stack) ++ v_to_e_list vs ++ to_e_list rest.
Proof.
  unfold run_code. rewrite rev_app_distr, rev_involutive, v_to_e_list_app, List.app_assoc.
  reflexivity.
Qed.

Lemma true_not_zero : wasm_bool true <> Wasm_int.int_zero i32m.
Proof. intro Heq. vm_compute in Heq. discriminate. Qed.

(* One simple reduction on the top of the stack. *)
Lemma simple_rule q f stack vs i outs rest :
  reduce_simple (v_to_e_list vs ++ [AI_basic i]) (v_to_e_list outs) ->
  reduce_trans (at_code q f (run_code (rev vs ++ stack) (i :: rest)))
               (at_code q f (run_code (rev outs ++ stack) rest)).
Proof.
  intro Hstep. rewrite run_code_split, run_code_values.
  apply one_step. eapply r_label with (lh := LH_base (rev stack) (to_e_list rest)).
  - apply r_simple. exact Hstep.
  - reflexivity.
  - reflexivity.
Qed.

Lemma const_rule q f stack c rest :
  reduce_trans (at_code q f (run_code stack (BI_const_num c :: rest)))
               (at_code q f (run_code (VAL_num c :: stack) rest)).
Proof.
  rewrite <- (List.app_nil_l stack) at 1.
  change (@nil value) with (rev (@nil value)).
  rewrite run_code_split.
  change (VAL_num c :: stack) with (rev [VAL_num c] ++ stack). rewrite run_code_values.
  apply rt_refl.
Qed.

Lemma get_rule q f stack j v rest :
  lookup_N (f_locs f) j = Some v ->
  reduce_trans (at_code q f (run_code stack (BI_local_get j :: rest)))
               (at_code q f (run_code (v :: stack) rest)).
Proof.
  intro Hj.
  rewrite <- (List.app_nil_l stack) at 1. change (@nil value) with (rev (@nil value)).
  rewrite run_code_split.
  change (v :: stack) with (rev [v] ++ stack). rewrite run_code_values.
  apply one_step. eapply r_label with (lh := LH_base (rev stack) (to_e_list rest)).
  - apply r_local_get. exact Hj.
  - reflexivity.
  - reflexivity.
Qed.

Lemma set_rule q f stack j v rest locs :
  N.to_nat j < List.length (f_locs f) ->
  locs = seq.set_nth (VAL_num (VAL_int32 I32.zero)) (f_locs f) (N.to_nat j) v ->
  reduce_trans (at_code q f (run_code (v :: stack) (BI_local_set j :: rest)))
               (at_code q (Build_frame locs (f_inst f)) (run_code stack rest)).
Proof.
  intros Hj Hlocs.
  change (v :: stack) with (rev [v] ++ stack). rewrite run_code_split.
  apply one_step.
  eapply r_label with (lh := LH_base (rev stack) (to_e_list rest))
    (es := [v_to_e v; AI_basic (BI_local_set j)]) (es' := []).
  - eapply r_local_set with (vd := VAL_num (VAL_int32 I32.zero));
      [reflexivity | exact (ssrbool.introT ssrnat.ltP Hj) | exact Hlocs].
  - reflexivity.
  - reflexivity.
Qed.

Lemma tee_rule q f stack j v rest locs :
  N.to_nat j < List.length (f_locs f) ->
  locs = seq.set_nth (VAL_num (VAL_int32 I32.zero)) (f_locs f) (N.to_nat j) v ->
  reduce_trans (at_code q f (run_code (v :: stack) (BI_local_tee j :: rest)))
               (at_code q (Build_frame locs (f_inst f)) (run_code (v :: stack) rest)).
Proof.
  intros Hj Hlocs.
  apply rt_trans with (y := at_code q f (run_code (v :: v :: stack) (BI_local_set j :: rest))).
  - change (v :: stack) with (rev [v] ++ stack) at 1. rewrite run_code_split.
    change (v :: v :: stack) with (rev [v; v] ++ stack). rewrite run_code_split.
    apply one_step. eapply r_label with (lh := LH_base (rev stack) (to_e_list rest)).
    + apply r_simple, rs_local_tee.
    + reflexivity.
    + reflexivity.
  - exact (set_rule q f (v :: stack) j v rest locs Hj Hlocs).
Qed.

Lemma relop_rule q f stack a b op rest :
  reduce_trans (at_code q f (run_code (word b :: word a :: stack) (BI_relop T_i32 (Relop_i op) :: rest)))
    (at_code q f (run_code (word (wasm_bool (app_relop (Relop_i op) (VAL_int32 a) (VAL_int32 b)))
                            :: stack) rest)).
Proof.
  apply (simple_rule q f stack [word a; word b] _ [_]). apply rs_relop. reflexivity.
Qed.

Lemma binop_rule q f stack a b op result rest :
  app_binop (Binop_i op) (VAL_int32 a) (VAL_int32 b) = Some (VAL_int32 result) ->
  reduce_trans (at_code q f (run_code (word b :: word a :: stack) (BI_binop T_i32 (Binop_i op) :: rest)))
    (at_code q f (run_code (word result :: stack) rest)).
Proof.
  intro Hresult.
  apply (simple_rule q f stack [word a; word b] _ [word result]).
  apply rs_binop_success; [reflexivity | exact Hresult].
Qed.

Lemma drop_rule q f stack v rest :
  reduce_trans (at_code q f (run_code (v :: stack) (BI_drop :: rest)))
               (at_code q f (run_code stack rest)).
Proof. apply (simple_rule q f stack [v] _ []). apply rs_drop. Qed.

(* A call whose arguments, in order, are on top of the stack. *)
Lemma call_rule q q' f stack args i a r rest :
  lookup_N (inst_funcs (f_inst f)) i = Some a ->
  reduce_trans (at_code q f (invocation a args)) (at_code q' f [v_to_e r]) ->
  reduce_trans (at_code q f (run_code (rev args ++ stack) (BI_call i :: rest)))
               (at_code q' f (run_code (r :: stack) rest)).
Proof.
  intros Ha Hcall. rewrite run_code_split, <- List.app_assoc.
  change (r :: stack) with (rev [r] ++ stack). rewrite run_code_values.
  apply (prefix_call q q' f i a (rev stack) args [r] (to_e_list rest) Ha Hcall).
Qed.

(** * Blocks, loops and branches *)

Definition block_hole stack m rest : lholed 1 :=
  LH_rec (rev stack) m [] (LH_base [] []) (to_e_list rest).
Definition loop_hole stack tb body rest : lholed 1 :=
  LH_rec (rev stack) 0 [AI_basic (BI_loop tb body)] (LH_base [] []) (to_e_list rest).

Lemma lfill_one vs m es body rest :
  lfill (LH_rec vs m es (LH_base [] []) rest) body = v_to_e_list vs ++ AI_label m es body :: rest.
Proof. cbn. now rewrite List.app_nil_r. Qed.

Lemma block_rule {k} (h : lholed k) q f stack tb ts es rest :
  expand (f_inst f) tb = Some (Tf [] ts) ->
  reduce_trans (at_code q f (lfill h (run_code stack (BI_block tb es :: rest))))
    (at_code q f (lfill (lh_compose h (block_hole stack (List.length ts) rest)) (run_code [] es))).
Proof.
  intro Htb. rewrite lfill_compose. apply lift_hole.
  unfold block_hole. rewrite lfill_one.
  change stack with (rev [] ++ stack) at 1. rewrite run_code_split.
  apply one_step. eapply r_label with (lh := LH_base (rev stack) (to_e_list rest)).
  1: eapply r_block with (vs := []); [exact Htb | ..].
  all: reflexivity.
Qed.

Lemma if_rule {k} (h : lholed k) q f stack test tb ts es1 es2 rest :
  expand (f_inst f) tb = Some (Tf [] ts) ->
  reduce_trans (at_code q f (lfill h (run_code (word (wasm_bool test) :: stack) (BI_if tb es1 es2 :: rest))))
    (at_code q f (lfill (lh_compose h (block_hole stack (List.length ts) rest))
                    (run_code [] (if test then es1 else es2)))).
Proof.
  intro Htb.
  apply rt_trans with (y := at_code q f (lfill h (run_code stack (BI_block tb (if test then es1 else es2) :: rest)))).
  2: apply block_rule; exact Htb.
  apply lift_hole.
  change (word (wasm_bool test) :: stack) with (rev [word (wasm_bool test)] ++ stack).
  rewrite run_code_split.
  apply one_step. eapply r_label with (lh := LH_base (rev stack) (to_e_list rest))
    (es' := [AI_basic (BI_block tb (if test then es1 else es2))]).
  1: apply r_simple; destruct test; [eapply rs_if_true; exact true_not_zero | eapply rs_if_false; reflexivity].
  all: reflexivity.
Qed.

Lemma block_done {k} (h : lholed k) q f stack vals m rest :
  List.length vals = m ->
  reduce_trans (at_code q f (lfill (lh_compose h (block_hole stack m rest)) (run_code vals [])))
    (at_code q f (lfill h (run_code (vals ++ stack) rest))).
Proof.
  intro Hm. rewrite lfill_compose. apply lift_hole.
  unfold block_hole. rewrite lfill_one.
  rewrite <- (rev_involutive vals) at 2. rewrite run_code_values.
  unfold run_code. cbn [to_e_list List.map]. rewrite List.app_nil_r.
  apply one_step. eapply r_label with (lh := LH_base (rev stack) (to_e_list rest)).
  - apply r_simple, rs_label_const. apply const_list_values.
  - reflexivity.
  - reflexivity.
Qed.

Lemma loop_rule {k} (h : lholed k) q f stack body rest :
  reduce_trans (at_code q f (lfill h (run_code stack (BI_loop (BT_valtype None) body :: rest))))
    (at_code q f (lfill (lh_compose h (loop_hole stack (BT_valtype None) body rest))
                    (run_code [] body))).
Proof.
  rewrite lfill_compose. apply lift_hole.
  unfold loop_hole. rewrite lfill_one.
  change stack with (rev [] ++ stack) at 1. rewrite run_code_split.
  apply one_step. eapply r_label with (lh := LH_base (rev stack) (to_e_list rest)).
  - eapply r_loop with (vs := []) (tb := BT_valtype None) (t1s := []) (t2s := []); reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma loop_again {k} (h : lholed k) q f stack body rest after :
  reduce_trans
    (at_code q f (lfill (lh_compose h (loop_hole stack (BT_valtype None) body rest))
                    (run_code [] (BI_br 0%N :: after))))
    (at_code q f (lfill h (run_code stack (BI_loop (BT_valtype None) body :: rest)))).
Proof.
  rewrite lfill_compose. apply lift_hole.
  unfold loop_hole. rewrite lfill_one.
  change stack with (rev [] ++ stack) at 2. rewrite run_code_split.
  apply one_step. eapply r_label with (lh := LH_base (rev stack) (to_e_list rest)).
  - apply r_simple.
    eapply rs_br with (vs := []) (i := 0) (lh := LH_base [] (to_e_list after)); reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** * Function calls *)

(* A body that has reached `return` with one value on the stack. *)
Definition returning (es : list administrative_instruction) (v : value) :=
  exists k (h : lholed k), es = lfill h (run_code [v] [BI_return]).

Lemma invoke_return hs s hs' s' caller inst entry index params result_type locals defaults
    code args v final es :
  lookup_N (s_funcs s) entry =
    Some (FC_func_native (Tf params [result_type]) inst (Build_module_func index locals code)) ->
  List.length args = List.length params ->
  default_vals locals = Some defaults ->
  reduce_trans (hs, s, Build_frame (args ++ defaults) inst, to_e_list code) (hs', s', final, es) ->
  returning es v ->
  reduce_trans (hs, s, caller, invocation entry args) (hs', s', caller, [v_to_e v]).
Proof.
  intros Hentry Hargs Hdefaults Hbody [k [h ->]].
  eapply rt_trans with
    (y := within_wrapper 1 caller (hs, s, Build_frame (args ++ defaults) inst, to_e_list code)).
  - apply rt_step. cbn [within_wrapper].
    eapply r_invoke_native with (x := index) (ts := locals) (es := code)
      (ts1 := params) (ts2 := [result_type]) (vs := args)
      (n := List.length params) (k := List.length locals); try reflexivity; assumption.
  - eapply rt_trans; [exact (lift_into_wrapper 1 caller _ _ Hbody) |].
    cbn [within_wrapper]. apply rt_step, r_simple.
    eapply rs_return with (lh := LH_rec [] 1 [] h []) (vs := [v_to_e v]).
    + change [v_to_e v] with (v_to_e_list [v]). apply const_list_values.
    + reflexivity.
    + cbn [lfill]. unfold run_code. cbn. rewrite ?List.app_nil_r. reflexivity.
Qed.

End Generic.

(** * Words *)

Definition byte_word b := I32.repr (Z.of_N (Byte.to_N b)).
Definition nat_word n := I32.repr (Z.of_nat n).
Definition eqw a b := app_relop (Relop_i ROI_eq) (VAL_int32 a) (VAL_int32 b).

Definition arg_word args index position :=
  I32.repr (arg_byte_result args (Z.to_N (I32.unsigned index)) (Z.to_N (I32.unsigned position))).

Lemma max_unsigned_value : I32.max_unsigned = 4294967295%Z.
Proof. reflexivity. Qed.

Lemma below32 n : n < Nat.pow 2 32 -> (Z.of_nat n < 4294967296)%Z.
Proof. intro H. apply Nat2Z.inj_lt in H. rewrite Nat2Z.inj_pow in H. exact H. Qed.

Lemma unsigned_nat n : (Z.of_nat n < 4294967296)%Z -> I32.unsigned (nat_word n) = Z.of_nat n.
Proof. intro H. apply I32.unsigned_repr. rewrite max_unsigned_value. lia. Qed.





Lemma pos_succ p : I32.add (nat_word p) (I32.repr 1) = nat_word (S p).
Proof.
  unfold nat_word. rewrite I32.add_unsigned. apply I32.eqm_samerepr.
  rewrite Nat2Z.inj_succ. unfold Z.succ.
  apply I32.eqm_add; apply I32.eqm_unsigned_repr_l, I32.eqm_refl.
Qed.

Lemma byte_not_end b : eqw (byte_word b) (I32.repr (-1)) = false.
Proof. destruct b; reflexivity. Qed.


(* Byte j of argument k, for any j up to its length. *)
Lemma arg_text args k text j :
  nth_error args k = Some text -> (Z.of_nat k < 4294967296)%Z ->
  (Z.of_nat (List.length text) < 4294967296)%Z -> j <= List.length text ->
  arg_word args (nat_word k) (nat_word j) =
  match nth_error text j with Some c => byte_word c | None => I32.repr (-1) end.
Proof.
  intros Hk Hkb Hb Hj. unfold arg_word.
  rewrite !unsigned_nat by lia.
  rewrite <- !nat_N_Z, !N2Z.id. unfold arg_byte_result. rewrite !Nat2N.id, Hk.
  destruct (nth_error text j); reflexivity.
Qed.

Lemma text_at args k text pre c rest :
  nth_error args k = Some text -> (Z.of_nat k < 4294967296)%Z ->
  (Z.of_nat (List.length text) < 4294967296)%Z -> text = pre ++ c :: rest ->
  arg_word args (nat_word k) (nat_word (List.length pre)) = byte_word c.
Proof.
  intros Hk Hkb Hb Htext. rewrite (arg_text args k text) by (try assumption;
    rewrite Htext, length_app; cbn; lia).
  rewrite Htext, nth_error_app2, Nat.sub_diag by lia. reflexivity.
Qed.

Lemma text_end args k text :
  nth_error args k = Some text -> (Z.of_nat k < 4294967296)%Z ->
  (Z.of_nat (List.length text) < 4294967296)%Z ->
  arg_word args (nat_word k) (nat_word (List.length text)) = I32.repr (-1).
Proof.
  intros Hk Hkb Hb. rewrite (arg_text args k text) by (try assumption; lia).
  destruct (nth_error text (List.length text)) eqn:H; [| reflexivity].
  assert (Hs : nth_error text (List.length text) <> None) by congruence.
  apply nth_error_Some in Hs. lia.
Qed.

Definition gtu a b := app_relop (Relop_i (ROI_gt SX_U)) (VAL_int32 a) (VAL_int32 b).

Lemma gtu_nat m n :
  (Z.of_nat m < 4294967296)%Z -> (Z.of_nat n < 4294967296)%Z ->
  gtu (nat_word m) (nat_word n) = Nat.ltb n m.
Proof.
  intros Hm Hn. change (I32.ltu (nat_word n) (nat_word m) = Nat.ltb n m). unfold I32.ltu.
  rewrite !unsigned_nat by assumption.
  destruct (Coqlib.zlt (Z.of_nat n) (Z.of_nat m)); destruct (Nat.ltb_spec n m); lia.
Qed.

Lemma divu_nat n : (Z.of_nat n < 4294967296)%Z ->
  I32.divu (nat_word n) (I32.repr 10) = nat_word (n / 10).
Proof.
  intro H. unfold I32.divu. rewrite unsigned_nat by exact H.
  change (I32.unsigned (I32.repr 10)) with 10%Z. unfold nat_word. f_equal.
  rewrite Nat2Z.inj_div. reflexivity.
Qed.

Lemma modu_nat n : (Z.of_nat n < 4294967296)%Z ->
  I32.modu (nat_word n) (I32.repr 10) = nat_word (n mod 10).
Proof.
  intro H. unfold I32.modu. rewrite unsigned_nat by exact H.
  change (I32.unsigned (I32.repr 10)) with 10%Z. unfold nat_word. f_equal.
  rewrite Nat2Z.inj_mod. reflexivity.
Qed.

Lemma mul_add_nat n d : (Z.of_nat (n * 10 + d) < 4294967296)%Z ->
  I32.add (I32.mul (nat_word n) (I32.repr 10)) (nat_word d) = nat_word (n * 10 + d).
Proof.
  intro H. unfold I32.add, I32.mul, nat_word.
  change (I32.unsigned (I32.repr 10)) with 10%Z.
  rewrite (I32.unsigned_repr (Z.of_nat n)) by (rewrite max_unsigned_value; lia).
  rewrite (I32.unsigned_repr (Z.of_nat d)) by (rewrite max_unsigned_value; lia).
  rewrite (I32.unsigned_repr (Z.of_nat n * 10)) by (rewrite max_unsigned_value; lia).
  f_equal. lia.
Qed.

Lemma bound_value : bound = Nat.pow 2 31.
Proof. reflexivity. Qed.

Lemma below_bound n : n < bound -> (Z.of_nat n < 2147483648)%Z.
Proof. rewrite bound_value. intro H. apply Nat2Z.inj_lt in H. rewrite Nat2Z.inj_pow in H. exact H. Qed.

Lemma upto_bound n : n <= bound -> (Z.of_nat n <= 2147483648)%Z.
Proof. rewrite bound_value. intro H. apply Nat2Z.inj_le in H. rewrite Nat2Z.inj_pow in H. exact H. Qed.

(** * The pure model of number *)

Definition digit_total (total : nat) (value : Byte.byte) :=
  total * 10 + (N.to_nat (Byte.to_N value) - 48).

Lemma digit_value b :
  is_digit b = true ->
  I32.sub (byte_word b) (I32.repr 48) = nat_word (N.to_nat (Byte.to_N b) - 48).
Proof. intro H. destruct b; try discriminate H; reflexivity. Qed.

Lemma fold_grows text acc : acc <= fold_left digit_total text acc.
Proof.
  revert acc. induction text as [| b rest IH]; intro acc; cbn [fold_left]; [lia |].
  specialize (IH (digit_total acc b)). unfold digit_total in *. lia.
Qed.

Lemma prefix_value pre rest : fold_left digit_total pre 0 <= decimal (pre ++ rest).
Proof.
  unfold decimal. fold digit_total. rewrite fold_left_app. apply fold_grows.
Qed.

(** * The pure model of emit *)

Definition digit_byte d :=
  match Byte.of_N (N.of_nat (48 + d)) with Some b => b | None => Byte.x00 end.

Lemma digit_word d : d < 10 -> I32.add (nat_word d) (I32.repr 48) = byte_word (digit_byte d).
Proof. intro H. do 10 (destruct d as [| d]; [reflexivity |]). lia. Qed.

Lemma digits_rev_step f n :
  nat_to_digits_rev (S f) n =
  digit_byte (n mod 10) :: (if Nat.eqb (n / 10) 0 then [] else nat_to_digits_rev f (n / 10)).
Proof.
  cbn [nat_to_digits_rev]. unfold digit_byte.
  assert (Hd : n mod 10 < 10) by (apply Nat.mod_upper_bound; lia).
  destruct (n mod 10) as [| [| [| [| [| [| [| [| [| [| d]]]]]]]]]]; try lia;
    destruct (n / 10); reflexivity.
Qed.

Lemma ten_div_pos n : Nat.eqb (n / 10) 0 = false -> n / 10 < n.
Proof.
  intro H. apply Nat.eqb_neq in H. apply Nat.div_lt; [| lia].
  destruct n; [cbn in H; lia | lia].
Qed.

Lemma fuel_eq f g n : n < f -> n < g -> nat_to_digits_rev f n = nat_to_digits_rev g n.
Proof.
  revert g n. induction f as [| f IH]; intros g n Hf Hg; [lia |].
  destruct g as [| g]; [lia |].
  rewrite !digits_rev_step. destruct (Nat.eqb (n / 10) 0) eqn:H; [reflexivity |].
  pose proof (ten_div_pos n H). f_equal. apply IH; lia.
Qed.

Lemma decimal_bytes_step n :
  decimal_bytes n =
  (if Nat.eqb (n / 10) 0 then [] else decimal_bytes (n / 10)) ++ [digit_byte (n mod 10)].
Proof.
  unfold decimal_bytes. rewrite digits_rev_step. cbn [rev].
  destruct (Nat.eqb (n / 10) 0) eqn:H; [reflexivity |].
  pose proof (ten_div_pos n H). f_equal. f_equal. apply fuel_eq; lia.
Qed.

Lemma ten_test n : Nat.eqb (n / 10) 0 = negb (Nat.ltb 9 n).
Proof.
  destruct (Nat.ltb_spec 9 n); cbn [negb].
  - apply Nat.eqb_neq. pose proof (Nat.div_str_pos n 10 ltac:(lia)). lia.
  - apply Nat.eqb_eq. apply Nat.div_small. lia.
Qed.

(** * The pure model of seq *)

Lemma seq_from_step cur last :
  cur <= last ->
  seq_from cur (S last - cur) = decimal_bytes cur ++ [lf] ++ seq_from (S cur) (S last - S cur).
Proof. intro H. replace (S last - cur) with (S (S last - S cur)) by lia. reflexivity. Qed.

Lemma seq_output_from first last : seq_output first last = seq_from first (S last - first).
Proof.
  unfold seq_output. destruct (Nat.leb_spec first last).
  - f_equal. lia.
  - replace (S last - first) with 0 by lia. reflexivity.
Qed.

(** * Linking *)

Section Linking.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}.

Lemma seq_linked_shape (s : store_record) inst rw rc rb re :
  linked s seq_module inst (seq_imports rw rc rb re) ->
  exists number emit seq start,
    inst_funcs inst = [rw; rc; rb; re; number; emit; seq; start] /\
    lookup_N (s_funcs s) number = Some (FC_func_native write_type inst number_code) /\
    lookup_N (s_funcs s) emit = Some (FC_func_native write_type inst emit_code) /\
    lookup_N (s_funcs s) seq = Some (FC_func_native read_type inst seq_code) /\
    lookup_N (s_funcs s) start = Some (FC_func_native start_type inst start_code).
Proof.
  intros [_ [imports [own [Hfuncs [Himports Hown]]]]].
  cbn [mod_imports mod_funcs seq_module] in Himports, Hown.
  invert_forall2.
  cbn [imp_module imp_name] in *.
  match goal with
  | H1 : (exists _, _) /\ seq_imports _ _ _ _ _ (byte_name "write_byte") ?a,
    H2 : (exists _, _) /\ seq_imports _ _ _ _ _ (byte_name "arg_count") ?b,
    H3 : (exists _, _) /\ seq_imports _ _ _ _ _ (byte_name "arg_byte") ?c,
    H4 : (exists _, _) /\ seq_imports _ _ _ _ _ (byte_name "exit") ?d |- _ =>
      destruct H1 as [_ H1]; destruct H2 as [_ H2];
      destruct H3 as [_ H3]; destruct H4 as [_ H4];
      pose proof (proj1 (H1 eq_refl) eq_refl);
      pose proof (proj1 (proj2 (H2 eq_refl)) eq_refl);
      pose proof (proj1 (proj2 (proj2 (H3 eq_refl))) eq_refl);
      pose proof (proj2 (proj2 (proj2 (H4 eq_refl))) eq_refl); subst a b c d
  end.
  match goal with
  | Hp : exists _, _ /\ lookup_N _ ?p = Some (FC_func_native _ _ number_code),
    He : exists _, _ /\ lookup_N _ ?e = Some (FC_func_native _ _ emit_code),
    Hd : exists _, _ /\ lookup_N _ ?d = Some (FC_func_native _ _ seq_code),
    Hs : exists _, _ /\ lookup_N _ ?t = Some (FC_func_native _ _ start_code) |- _ =>
      destruct Hp as [tp [Htp Hp]]; cbn in Htp; injection Htp as <-;
      destruct He as [te [Hte He]]; cbn in Hte; injection Hte as <-;
      destruct Hd as [td [Htd Hd]]; cbn in Htd; injection Htd as <-;
      destruct Hs as [ts [Hts Hs]]; cbn in Hts; injection Hts as <-;
      exists p, e, d, t; auto
  end.
Qed.

Lemma seq_export_start inst entry :
  exported seq_module inst "_start" entry ->
  lookup_N (inst_funcs inst) 7%N = Some entry.
Proof. intros [index [[Heq | []] Hlookup]]. injection Heq as <-. exact Hlookup. Qed.

(* root's witness store from Root.v, extended with seq's functions at
   witness_at 0 to 3. *)
Definition witness_seq_inst :=
  Build_moduleinst [write_type; read_type; arg_byte_type; exit_type; start_type]
    [witness_write; witness_count; witness_byte; witness_exit;
     witness_at 0; witness_at 1; witness_at 2; witness_at 3] [] [] [] [] [] [].

Definition witness_seq_funcs :=
  [FC_func_native write_type witness_seq_inst number_code;
   FC_func_native write_type witness_seq_inst emit_code;
   FC_func_native read_type witness_seq_inst seq_code;
   FC_func_native start_type witness_seq_inst start_code].

Lemma seq_is_linkable : seq_linkable root_module seq_module.
Proof.
  destruct witness_exports as [_ [Hwrite [Hcount Hbyte]]].
  exists (witness_store_with witness_seq_funcs), witness_inst, witness_seq_inst,
    witness_adapter_read, witness_adapter_write, witness_adapter_count, witness_adapter_byte,
    witness_adapter_exit, witness_write, witness_count, witness_byte, witness_exit, (witness_at 3).
  split; [| split; [| split; [exact Hwrite | split; [exact Hcount |
    split; [exact Hbyte | split; [exact witness_exit_export |]]]]]].
  - split; [reflexivity |].
    exists witness_imports, witness_own. split; [exact witness_split |]. split.
    + cbn [root_module mod_imports witness_imports].
      repeat apply Forall2_cons; try apply Forall2_nil;
        (split; [eexists; reflexivity |]);
        unfold root_every_import, root_all_imports, root_imports, root_arg_imports,
          root_exit_imports;
        repeat match goal with |- _ /\ _ => split | |- _ -> _ => intro end;
        try reflexivity;
        match goal with H : _ = byte_name _ |- _ => vm_compute in H; discriminate end.
    + exact (witness_own_funcs (witness_store_with witness_seq_funcs) _ eq_refl).
  - split; [reflexivity |].
    exists [witness_write; witness_count; witness_byte; witness_exit],
      [witness_at 0; witness_at 1; witness_at 2; witness_at 3].
    split; [reflexivity |]. split.
    + repeat apply Forall2_cons; try apply Forall2_nil;
        (split; [eexists; reflexivity |]);
        intros _; repeat split; intro Hname;
        solve [reflexivity | vm_compute in Hname; discriminate].
    + repeat apply Forall2_cons; try apply Forall2_nil; eexists; split; reflexivity.
  - exists 7%N. split; [left; reflexivity | reflexivity].
Qed.

End Linking.

(** * Execution *)

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Variables (stdin stdout : host_state -> list Byte.byte) (first_arg last_arg : list Byte.byte)
  (ready : host_state * store_record -> Prop) (root_inst seq_inst : moduleinst)
  (ar aw ac ab rw rc rb re : funcaddr).
Let args := [first_arg; last_arg].
Hypothesis Hwrite_export : exported root_module root_inst "write_byte" rw.
Hypothesis Hbyte_export : exported root_module root_inst "arg_byte" rb.
Hypothesis Hlinked : forall q, ready q ->
  seq_linked root_module seq_module root_inst seq_inst ar aw ac ab rw rc rb re q.
Hypothesis Hmodel : host_model stdin stdout args aw ac ab ready.
Variables (number_at emit_at seq_at start_at : funcaddr).
Hypothesis Hfuncs :
  inst_funcs seq_inst = [rw; rc; rb; re; number_at; emit_at; seq_at; start_at].

Lemma code_at q :
  ready q ->
  lookup_N (s_funcs (snd q)) number_at = Some (FC_func_native write_type seq_inst number_code) /\
  lookup_N (s_funcs (snd q)) emit_at = Some (FC_func_native write_type seq_inst emit_code) /\
  lookup_N (s_funcs (snd q)) seq_at = Some (FC_func_native read_type seq_inst seq_code).
Proof.
  intro Hq. destruct (Hlinked q Hq) as [_ Hseq].
  destruct (seq_linked_shape _ _ _ _ _ _ Hseq) as (p & e & d & t & Hf & Hp & He & Hd & _).
  rewrite Hfuncs in Hf.
  assert (Ep : p = number_at) by congruence.
  assert (Ee : e = emit_at) by congruence.
  assert (Ed : d = seq_at) by congruence.
  subst p e d. auto.
Qed.

Lemma root_at q :
  ready q ->
  linked (snd q) root_module root_inst (root_imports ar aw) /\
  linked (snd q) root_module root_inst (root_arg_imports ac ab).
Proof.
  intro Hq. destruct (Hlinked q Hq) as [Hroot _]. split.
  - eapply linked_weaken; [| exact Hroot]. intros ? ? ? H. exact (proj1 H).
  - eapply linked_weaken; [| exact Hroot]. intros ? ? ? H. exact (proj2 H).
Qed.

(** Runs of a function body *)

Definition runs q f es (P : host_state * store_record -> frame -> list administrative_instruction -> Prop) :=
  exists q' f' es', reduce_trans (at_code q f es) (at_code q' f' es') /\ P q' f' es'.

Lemma runs_then q f es q1 f1 es1 P :
  reduce_trans (at_code q f es) (at_code q1 f1 es1) -> runs q1 f1 es1 P -> runs q f es P.
Proof.
  intros H1 [q' [f' [es' [H2 HP]]]]. exists q', f', es'. split; [eapply rt_trans; eassumption | exact HP].
Qed.

Lemma runs_now q f es (P : _ -> _ -> _ -> Prop) : P q f es -> runs q f es P.
Proof. intro HP. exists q, f, es. split; [apply rt_refl | exact HP]. Qed.

Lemma runs_weaken q f es (P P' : _ -> _ -> _ -> Prop) :
  runs q f es P -> (forall q' f' es', P q' f' es' -> P' q' f' es') -> runs q f es P'.
Proof. intros [q' [f' [es' [H HP]]]] HPP. exists q', f', es'. auto. Qed.

(** Wrapped rules, so terms keep the names the pure lemmas use *)

Lemma eq_then {k} (h : lholed k) q f a b stack rest P :
  runs q f (lfill h (run_code (word (wasm_bool (eqw a b)) :: stack) rest)) P ->
  runs q f (lfill h (run_code (word b :: word a :: stack) (relop ROI_eq :: rest))) P.
Proof. apply runs_then, lift_hole, relop_rule. Qed.



Lemma add_then {k} (h : lholed k) q f a b stack rest P :
  runs q f (lfill h (run_code (word (I32.add a b) :: stack) rest)) P ->
  runs q f (lfill h (run_code (word b :: word a :: stack) (binop BOI_add :: rest))) P.
Proof. apply runs_then, lift_hole, binop_rule. reflexivity. Qed.

Lemma const_then {k} (h : lholed k) q f n stack rest P :
  runs q f (lfill h (run_code (word (I32.repr n) :: stack) rest)) P ->
  runs q f (lfill h (run_code stack (literal n :: rest))) P.
Proof. apply runs_then, lift_hole, const_rule. Qed.

Lemma get_then {k} (h : lholed k) q f j v stack rest P :
  lookup_N (f_locs f) j = Some v ->
  runs q f (lfill h (run_code (v :: stack) rest)) P ->
  runs q f (lfill h (run_code stack (BI_local_get j :: rest))) P.
Proof. intro Hj. apply runs_then, lift_hole, get_rule, Hj. Qed.

Lemma set_then {k} (h : lholed k) q locs j v stack rest locs' P :
  N.to_nat j < List.length locs ->
  locs' = seq.set_nth (VAL_num (VAL_int32 I32.zero)) locs (N.to_nat j) v ->
  runs q (Build_frame locs' seq_inst) (lfill h (run_code stack rest)) P ->
  runs q (Build_frame locs seq_inst) (lfill h (run_code (v :: stack) (BI_local_set j :: rest))) P.
Proof.
  intros Hj Hlocs. apply runs_then, lift_hole.
  exact (set_rule q (Build_frame locs seq_inst) stack j v rest locs' Hj Hlocs).
Qed.

Lemma tee_then {k} (h : lholed k) q locs j v stack rest locs' P :
  N.to_nat j < List.length locs ->
  locs' = seq.set_nth (VAL_num (VAL_int32 I32.zero)) locs (N.to_nat j) v ->
  runs q (Build_frame locs' seq_inst) (lfill h (run_code (v :: stack) rest)) P ->
  runs q (Build_frame locs seq_inst) (lfill h (run_code (v :: stack) (BI_local_tee j :: rest))) P.
Proof.
  intros Hj Hlocs. apply runs_then, lift_hole.
  exact (tee_rule q (Build_frame locs seq_inst) stack j v rest locs' Hj Hlocs).
Qed.

Lemma drop_then {k} (h : lholed k) q f v stack rest P :
  runs q f (lfill h (run_code stack rest)) P ->
  runs q f (lfill h (run_code (v :: stack) (BI_drop :: rest))) P.
Proof. apply runs_then, lift_hole, drop_rule. Qed.

Lemma call_then {k} (h : lholed k) q q' f i a args0 r stack rest P :
  lookup_N (inst_funcs (f_inst f)) i = Some a ->
  reduce_trans (at_code q f (invocation a args0)) (at_code q' f [v_to_e r]) ->
  runs q' f (lfill h (run_code (r :: stack) rest)) P ->
  runs q f (lfill h (run_code (rev args0 ++ stack) (BI_call i :: rest))) P.
Proof.
  intros Ha Hcall. apply runs_then, lift_hole.
  exact (call_rule q q' f stack args0 i a r rest Ha Hcall).
Qed.

(** Host calls *)

Lemma byte_then {k} (h : lholed k) q f index position stack rest P :
  ready q -> f_inst f = seq_inst ->
  (forall q', ready q' -> stdin (fst q') = stdin (fst q) -> stdout (fst q') = stdout (fst q) ->
     runs q' f (lfill h (run_code (word (arg_word args index position) :: stack) rest)) P) ->
  runs q f (lfill h (run_code (word position :: word index :: stack) (BI_call 2%N :: rest))) P.
Proof.
  intros Hq Hf Hnext.
  destruct Hmodel as [_ [_ Hbyte]].
  destruct (Hbyte q index position Hq) as [q' [Hq' [Hrun [Hin Hout]]]].
  eapply runs_then; [apply lift_hole | exact (Hnext q' Hq' Hin Hout)].
  change (word position :: word index :: stack) with (rev [word index; word position] ++ stack).
  apply call_rule with (a := rb); [rewrite Hf, Hfuncs; reflexivity |].
  unfold at_code.
  exact (root_arg_byte_forwards (snd q) root_inst ac ab rb (proj2 (root_at q Hq))
           Hbyte_export (fst q) (fst q') (snd q') index position _ Hrun f).
Qed.

Lemma write_then {k} (h : lholed k) q f c stack rest P :
  ready q -> f_inst f = seq_inst ->
  (forall q', ready q' -> stdin (fst q') = stdin (fst q) ->
     stdout (fst q') = stdout (fst q) ++ [c] ->
     runs q' f (lfill h (run_code (word (I32.repr 0) :: stack) rest)) P) ->
  runs q f (lfill h (run_code (word (byte_word c) :: stack) (BI_call 0%N :: rest))) P.
Proof.
  intros Hq Hf Hnext.
  destruct Hmodel as [Hwrite _].
  destruct (Hwrite q c Hq) as [q' [Hq' [Hrun [Hin Hout]]]].
  eapply runs_then; [apply lift_hole | exact (Hnext q' Hq' Hin Hout)].
  change (word (byte_word c) :: stack) with (rev [word (byte_word c)] ++ stack).
  apply call_rule with (a := rw); [rewrite Hf, Hfuncs; reflexivity |].
  unfold at_code.
  exact (root_write_forwards (snd q) root_inst ar aw rw (proj1 (root_at q Hq))
           Hwrite_export (fst q) (fst q') (snd q') (byte_word c) _ Hrun f).
Qed.

(** Blocks from `if` *)

Lemma if_enter {k} (h : lholed k) q f stack es rest P :
  runs q f (lfill (lh_compose h (block_hole stack 0 rest)) (run_code [] es)) P ->
  runs q f (lfill h (run_code (word (wasm_bool true) :: stack) (BI_if empty_block es [] :: rest))) P.
Proof.
  apply runs_then. exact (if_rule h q f stack true empty_block [] es [] rest eq_refl).
Qed.

Lemma if_skip {k} (h : lholed k) q f stack es rest P :
  runs q f (lfill h (run_code stack rest)) P ->
  runs q f (lfill h (run_code (word (wasm_bool false) :: stack) (BI_if empty_block es [] :: rest))) P.
Proof.
  intro H. eapply runs_then; [exact (if_rule h q f stack false empty_block [] es [] rest eq_refl) |].
  eapply runs_then; [exact (block_done h q f stack [] 0 rest eq_refl) | exact H].
Qed.

Lemma if_leave {k} (h : lholed k) q f rest P :
  runs q f (lfill h (run_code [] rest)) P ->
  runs q f (lfill (lh_compose h (block_hole [] 0 rest)) (run_code [] [])) P.
Proof. apply runs_then. exact (block_done h q f [] [] 0 rest eq_refl). Qed.

(* set or tee a local of a concrete frame. *)
Ltac put lemma :=
  eapply lemma;
  [ cbn; lia
  | cbv [seq.set_nth N.to_nat Pos.to_nat Pos.iter_op Nat.add]; reflexivity
  | cbn [f_inst] ].
Ltac get := eapply get_then; [reflexivity |].

Lemma sub_then {k} (h : lholed k) q f a b stack rest P :
  runs q f (lfill h (run_code (word (I32.sub a b) :: stack) rest)) P ->
  runs q f (lfill h (run_code (word b :: word a :: stack) (binop BOI_sub :: rest))) P.
Proof. apply runs_then, lift_hole, binop_rule. reflexivity. Qed.

Lemma mul_then {k} (h : lholed k) q f a b stack rest P :
  runs q f (lfill h (run_code (word (I32.mul a b) :: stack) rest)) P ->
  runs q f (lfill h (run_code (word b :: word a :: stack) (binop BOI_mul :: rest))) P.
Proof. apply runs_then, lift_hole, binop_rule. reflexivity. Qed.

Lemma divu_then {k} (h : lholed k) q f a stack rest P :
  runs q f (lfill h (run_code (word (I32.divu a (I32.repr 10)) :: stack) rest)) P ->
  runs q f (lfill h (run_code (word (I32.repr 10) :: word a :: stack)
                          (binop (BOI_div SX_U) :: rest))) P.
Proof. apply runs_then, lift_hole, binop_rule. reflexivity. Qed.

Lemma remu_then {k} (h : lholed k) q f a stack rest P :
  runs q f (lfill h (run_code (word (I32.modu a (I32.repr 10)) :: stack) rest)) P ->
  runs q f (lfill h (run_code (word (I32.repr 10) :: word a :: stack)
                          (binop (BOI_rem SX_U) :: rest))) P.
Proof. apply runs_then, lift_hole, binop_rule. reflexivity. Qed.

Lemma gtu_then {k} (h : lholed k) q f a b stack rest P :
  runs q f (lfill h (run_code (word (wasm_bool (gtu a b)) :: stack) rest)) P ->
  runs q f (lfill h (run_code (word b :: word a :: stack) (relop (ROI_gt SX_U) :: rest))) P.
Proof. apply runs_then, lift_hole, relop_rule. Qed.

Lemma top_fill code : to_e_list code = lfill (LH_base [] []) (run_code [] code).
Proof. unfold run_code. cbn. rewrite List.app_nil_r. reflexivity. Qed.

(** number's loop *)

Lemma digit_in text c : forallb is_digit text = true -> In c text -> is_digit c = true.
Proof. intros H Hc. exact (proj1 (forallb_forall _ _) H c Hc). Qed.

Lemma number_loop_runs text index (Htext : nth_error args index = Some text)
    (Hindex : index < 2) (Htb : (Z.of_nat (List.length text) < 4294967296)%Z)
    (Hdigits : forallb is_digit text = true) (Hvalue : decimal text < bound) rest :
  forall pre q pos n b0 k (h : lholed k),
  ready q -> text = pre ++ rest -> pos = List.length pre -> n = fold_left digit_total pre 0 ->
  runs q (Build_frame [word (nat_word index); word (nat_word pos); word (nat_word n); b0] seq_inst)
    (lfill h (run_code [] [number_loop; BI_unreachable]))
    (fun q' _ es' => ready q' /\ stdin (fst q') = stdin (fst q) /\
       stdout (fst q') = stdout (fst q) /\ returning es' (word (nat_word (decimal text)))).
Proof.
  assert (Hib : (Z.of_nat index < 4294967296)%Z) by lia.
  apply below_bound in Hvalue.
  induction rest as [| c rest IH]; intros pre q pos n b0 k h Hq Hpre Hpos Hn;
    (eapply runs_then; [apply loop_rule |]); unfold number_body;
    get; get;
    (apply byte_then; [exact Hq | reflexivity | intros q1 Hq1 Hin1 Hout1]).
  - rewrite app_nil_r in Hpre. subst pre pos n.
    rewrite (text_end args index text Htext Hib Htb).
    put @tee_then. apply const_then. apply eq_then.
    replace (eqw (I32.repr (-1)) (I32.repr (-1))) with true by reflexivity.
    apply if_enter. get. apply runs_now.
    split; [exact Hq1 | split; [exact Hin1 | split; [exact Hout1 |]]].
    eexists _, _. reflexivity.
  - subst pos. rewrite (text_at args index text pre c rest Htext Hib Htb Hpre).
    put @tee_then. apply const_then. apply eq_then. rewrite byte_not_end.
    apply if_skip. get. apply const_then. apply mul_then.
    get. apply const_then. apply sub_then.
    rewrite digit_value by (apply (digit_in text c Hdigits); rewrite Hpre; apply in_elt).
    apply add_then.
    pose proof (prefix_value (pre ++ [c]) rest) as Hgrow.
    rewrite <- List.app_assoc in Hgrow. cbn [app] in Hgrow. rewrite <- Hpre in Hgrow.
    rewrite fold_left_app in Hgrow. cbn [fold_left] in Hgrow. rewrite <- Hn in Hgrow.
    unfold digit_total in Hgrow.
    rewrite mul_add_nat by lia.
    put @set_then. get. apply const_then. apply add_then. rewrite pos_succ.
    put @set_then.
    eapply runs_then; [apply loop_again |].
    eapply runs_weaken; [apply (IH (pre ++ [c])) |].
    + exact Hq1.
    + rewrite <- List.app_assoc. exact Hpre.
    + rewrite length_app. cbn. lia.
    + rewrite fold_left_app, <- Hn. reflexivity.
    + intros q' f' es' [Hq' [Hin' [Hout' Hret]]].
      split; [exact Hq' | split; [congruence | split; [congruence | exact Hret]]].
Qed.

Lemma number_runs q index text :
  ready q -> nth_error args index = Some text -> index < 2 ->
  (Z.of_nat (List.length text) < 4294967296)%Z -> digits text = true -> decimal text < bound ->
  exists q', ready q' /\ stdin (fst q') = stdin (fst q) /\ stdout (fst q') = stdout (fst q) /\
    forall caller,
      reduce_trans (fst q, snd q, caller, invocation number_at [word (nat_word index)])
        (fst q', snd q', caller, [v_to_e (word (nat_word (decimal text)))]).
Proof.
  intros Hq Htext Hindex Htb Hdigits Hvalue.
  assert (Hall : forallb is_digit text = true) by (destruct text; [discriminate | exact Hdigits]).
  assert (Hbody : runs q
    (Build_frame [word (nat_word index); word (nat_word 0); word (nat_word 0); word I32.zero] seq_inst)
    (to_e_list [number_loop; BI_unreachable])
    (fun q' _ es' => ready q' /\ stdin (fst q') = stdin (fst q) /\
       stdout (fst q') = stdout (fst q) /\ returning es' (word (nat_word (decimal text))))).
  { rewrite top_fill.
    apply (number_loop_runs text index Htext Hindex Htb Hall Hvalue text []);
      first [exact Hq | reflexivity]. }
  destruct Hbody as [q' [f' [es' [Hrun [Hq' [Hin [Hout Hret]]]]]]].
  exists q'. split; [exact Hq' | split; [exact Hin | split; [exact Hout |]]]. intro caller.
  eapply invoke_return with (args := [word (nat_word index)]) (params := [word_type])
    (defaults := [word I32.zero; word I32.zero; word I32.zero]).
  - exact (proj1 (code_at q Hq)).
  - reflexivity.
  - reflexivity.
  - exact Hrun.
  - exact Hret.
Qed.

(** emit *)

Definition emit_tail := [
  BI_local_get 0%N; literal 10; binop (BOI_rem SX_U);
  literal 48; binop BOI_add; BI_call 0%N; BI_drop;
  literal 0].

Lemma emit_tail_runs q n :
  ready q -> (Z.of_nat n < 4294967296)%Z ->
  runs q (Build_frame [word (nat_word n)] seq_inst) (lfill (LH_base [] []) (run_code [] emit_tail))
    (fun q' _ es' => ready q' /\ stdin (fst q') = stdin (fst q) /\
       stdout (fst q') = stdout (fst q) ++ [digit_byte (n mod 10)] /\
       es' = v_to_e_list [word (I32.repr 0)]).
Proof.
  intros Hq Hb. unfold emit_tail.
  get. apply const_then. apply remu_then. rewrite modu_nat by exact Hb.
  apply const_then. apply add_then.
  rewrite digit_word by (apply Nat.mod_upper_bound; lia).
  apply write_then; [exact Hq | reflexivity | intros q1 Hq1 Hin1 Hout1].
  apply drop_then. apply const_then. apply runs_now.
  split; [exact Hq1 | split; [exact Hin1 | split; [exact Hout1 | reflexivity]]].
Qed.

Lemma emit_runs n : forall q,
  ready q -> (Z.of_nat n < 4294967296)%Z ->
  exists q', ready q' /\ stdin (fst q') = stdin (fst q) /\
    stdout (fst q') = stdout (fst q) ++ decimal_bytes n /\
    forall caller,
      reduce_trans (fst q, snd q, caller, invocation emit_at [word (nat_word n)])
        (fst q', snd q', caller, [v_to_e (word (I32.repr 0))]).
Proof.
  induction n as [n IH] using (well_founded_induction lt_wf). intros q Hq Hb.
  assert (Hbody : runs q (Build_frame [word (nat_word n)] seq_inst)
    (to_e_list (modfunc_body emit_code))
    (fun q' _ es' => ready q' /\ stdin (fst q') = stdin (fst q) /\
       stdout (fst q') = stdout (fst q) ++ decimal_bytes n /\
       es' = v_to_e_list [word (I32.repr 0)])).
  { rewrite top_fill. cbn [modfunc_body emit_code].
    get. apply const_then. apply gtu_then.
    change (gtu (nat_word n) (I32.repr 9)) with (gtu (nat_word n) (nat_word 9)).
    rewrite gtu_nat by lia. rewrite (decimal_bytes_step n), ten_test.
    destruct (Nat.ltb_spec 9 n); cbn [negb].
    - apply if_enter. get. apply const_then. apply divu_then. rewrite divu_nat by exact Hb.
      assert (Hlt : n / 10 < n) by (apply Nat.div_lt; lia).
      destruct (IH (n / 10) Hlt q Hq ltac:(lia)) as [q1 [Hq1 [Hin1 [Hout1 Hcall1]]]].
      eapply call_then with (args0 := [word (nat_word (n / 10))]) (stack := []);
        [cbn [f_inst]; rewrite Hfuncs; reflexivity | apply Hcall1 |].
      apply drop_then. apply if_leave.
      eapply runs_weaken; [exact (emit_tail_runs q1 n Hq1 Hb) |].
      intros q' f' es' [Hq' [Hin' [Hout' Hes]]].
      split; [exact Hq' | split; [congruence | split; [| exact Hes]]].
      rewrite Hout', Hout1, <- List.app_assoc. reflexivity.
    - apply if_skip.
      eapply runs_weaken; [exact (emit_tail_runs q n Hq Hb) |].
      intros q' f' es' [Hq' [Hin' [Hout' Hes]]].
      split; [exact Hq' | split; [exact Hin' | split; [exact Hout' | exact Hes]]]. }
  destruct Hbody as [q' [f' [es' [Hrun [Hq' [Hin [Hout ->]]]]]]].
  exists q'. split; [exact Hq' | split; [exact Hin | split; [exact Hout |]]]. intro caller.
  eapply invoke_native with (args := [word (nat_word n)]) (defaults := [])
    (results := [word (I32.repr 0)]).
  - exact (proj1 (proj2 (code_at q Hq))).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite List.app_nil_r. exact Hrun.
Qed.

(** seq's loop *)

Lemma seq_loop_runs m : forall q cur last k (h : lholed k),
  ready q -> S last - cur = m -> cur <= bound -> last < bound ->
  runs q (Build_frame [word (nat_word cur); word (nat_word last)] seq_inst)
    (lfill h (run_code [] [seq_loop; BI_unreachable]))
    (fun q' _ es' => stdin (fst q') = stdin (fst q) /\
       stdout (fst q') = stdout (fst q) ++ seq_from cur m /\
       returning es' (word (I32.repr 0))).
Proof.
  induction m as [| m IH]; intros q cur last k h Hq Hm Hcur Hlast;
    pose proof (below_bound last Hlast) as Hlast32; pose proof (upto_bound cur Hcur) as Hcur32;
    (eapply runs_then; [apply loop_rule |]); unfold seq_body;
    get; get; apply gtu_then; rewrite gtu_nat by lia.
  - replace (Nat.ltb last cur) with true by (symmetry; apply Nat.ltb_lt; lia).
    apply if_enter. apply const_then. apply runs_now.
    split; [reflexivity | split; [rewrite app_nil_r; reflexivity |]].
    eexists _, _. reflexivity.
  - replace (Nat.ltb last cur) with false by (symmetry; apply Nat.ltb_ge; lia).
    apply if_skip. get.
    destruct (emit_runs cur q Hq ltac:(lia)) as [q1 [Hq1 [Hin1 [Hout1 Hcall1]]]].
    eapply call_then with (args0 := [word (nat_word cur)]) (stack := []);
      [cbn [f_inst]; rewrite Hfuncs; reflexivity | apply Hcall1 |].
    apply drop_then. apply const_then. change (I32.repr 10) with (byte_word lf).
    apply write_then; [exact Hq1 | reflexivity | intros q2 Hq2 Hin2 Hout2].
    apply drop_then. get. apply const_then. apply add_then. rewrite pos_succ.
    put @set_then.
    eapply runs_then; [apply loop_again |].
    eapply runs_weaken; [apply (IH q2 (S cur) last) |].
    + exact Hq2.
    + lia.
    + apply Nat.le_trans with (m := S last); [lia | exact Hlast].
    + exact Hlast.
    + intros q' f' es' [Hin' [Hout' Hret]].
      split; [congruence | split; [| exact Hret]].
      rewrite Hout', Hout2, Hout1, <- !List.app_assoc. reflexivity.
Qed.

(** seq *)

Lemma seq_runs q :
  ready q ->
  (Z.of_nat (List.length first_arg) < 4294967296)%Z ->
  (Z.of_nat (List.length last_arg) < 4294967296)%Z ->
  digits first_arg = true -> digits last_arg = true ->
  decimal first_arg < bound -> decimal last_arg < bound ->
  exists q', stdin (fst q') = stdin (fst q) /\
    stdout (fst q') = stdout (fst q) ++ seq_output (decimal first_arg) (decimal last_arg) /\
    forall caller,
      reduce_trans (fst q, snd q, caller, invocation seq_at [])
        (fst q', snd q', caller, [v_to_e (i32 (command_status false))]).
Proof.
  intros Hq Hb1 Hb2 Hd1 Hd2 Hv1 Hv2.
  destruct (number_runs q 0 first_arg Hq eq_refl ltac:(lia) Hb1 Hd1 Hv1)
    as [q1 [Hq1 [Hin1 [Hout1 Hcall1]]]].
  destruct (number_runs q1 1 last_arg Hq1 eq_refl ltac:(lia) Hb2 Hd2 Hv2)
    as [q2 [Hq2 [Hin2 [Hout2 Hcall2]]]].
  assert (Hbody : runs q (Build_frame [word I32.zero; word I32.zero] seq_inst)
    (to_e_list (modfunc_body seq_code))
    (fun q' _ es' => stdin (fst q') = stdin (fst q) /\
       stdout (fst q') = stdout (fst q) ++ seq_output (decimal first_arg) (decimal last_arg) /\
       returning es' (word (I32.repr 0)))).
  { rewrite top_fill. cbn [modfunc_body seq_code].
    apply const_then. change (I32.repr 0) with (nat_word 0).
    eapply call_then with (args0 := [word (nat_word 0)]) (stack := []);
      [cbn [f_inst]; rewrite Hfuncs; reflexivity | apply Hcall1 |].
    put @set_then. apply const_then. change (I32.repr 1) with (nat_word 1).
    eapply call_then with (args0 := [word (nat_word 1)]) (stack := []);
      [cbn [f_inst]; rewrite Hfuncs; reflexivity | apply Hcall2 |].
    put @set_then.
    eapply runs_weaken; [apply (seq_loop_runs (S (decimal last_arg) - decimal first_arg)) |].
    - exact Hq2.
    - reflexivity.
    - apply Nat.lt_le_incl. exact Hv1.
    - exact Hv2.
    - intros q' f' es' [Hin' [Hout' Hret]].
      split; [congruence | split; [| exact Hret]].
      rewrite Hout', Hout2, Hout1, seq_output_from. reflexivity. }
  destruct Hbody as [q' [f' [es' [Hrun [Hin [Hout Hret]]]]]].
  exists q'. split; [exact Hin | split; [exact Hout |]]. intro caller.
  eapply invoke_return with (args := []) (params := []) (defaults := [word I32.zero; word I32.zero]).
  - exact (proj2 (proj2 (code_at q Hq))).
  - reflexivity.
  - reflexivity.
  - exact Hrun.
  - exact Hret.
Qed.

End Execution.

(** * The statement *)

Lemma range_shape args first last :
  range_bounds args = Some (first, last) ->
  exists first_arg last_arg, args = [first_arg; last_arg] /\
    digits first_arg = true /\ digits last_arg = true /\
    first = decimal first_arg /\ last = decimal last_arg.
Proof.
  intro H. destruct args as [| a [| b [| c rest]]]; try discriminate H.
  cbn [range_bounds] in H.
  destruct (digits a) eqn:Ha, (digits b) eqn:Hb; cbn in H; try discriminate H.
  injection H as <- <-. exists a, b. auto.
Qed.

Lemma seq_range_proof {hfc : host_function_class} {memory : BlockUpdateMemory}
    (runtime : @host hfc memory) :
  @seq_range hfc memory runtime root_module seq_module.
Proof.
  intros stdin stdout args ready root_inst seq_inst ar aw ac ab rw rc rb re entry
    Hw Hc Hb He Hentry Hlinked Hmodel Haddr first last Hrange Hfirst Hlast q Hq.
  destruct (range_shape args first last Hrange) as (a1 & a2 & -> & Hd1 & Hd2 & -> & ->).
  destruct (Hlinked q Hq) as [_ Hseq].
  destruct (seq_linked_shape _ _ _ _ _ _ Hseq) as (p & e & d & t & Hf & _ & _ & _ & Hstart).
  pose proof (seq_export_start _ _ Hentry) as Ht. rewrite Hf in Ht. cbn in Ht.
  injection Ht as Ht. subst entry.
  inversion Haddr as [| ? ? Ha1 Hrest]. inversion Hrest as [| ? ? Ha2 _].
  destruct (seq_runs stdin stdout a1 a2 ready root_inst seq_inst ar aw ac ab rw rc rb re
              Hw Hb Hlinked Hmodel p e d t Hf q Hq (below32 _ Ha1) (below32 _ Ha2)
              Hd1 Hd2 Hfirst Hlast) as [q1 [Hin [Hout Hcall]]].
  exists q1. split; [exact Hin | split; [exact Hout |]].
  intros q' final Hend Hend_run caller.
  exact (launch _ _ _ _ _ _ caller seq_inst t d re 4%N 6%N 3%N _ final
    Hstart ltac:(rewrite Hf; reflexivity) ltac:(rewrite Hf; reflexivity) Hcall Hend Hend_run).
Qed.

Theorem range_accepted : SeqContract.range root_bytes seq_bytes.
Proof.
  exists root_module, seq_module.
  split; [exact root_decodes | split; [exact seq_decodes |]].
  intros hfc memory runtime. split; [exact seq_is_linkable | exact (seq_range_proof runtime)].
Qed.

Print Assumptions range_accepted.
