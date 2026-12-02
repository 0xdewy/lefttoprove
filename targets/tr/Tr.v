From Stdlib Require Import List NArith ZArith Lia Bool Strings.Byte Strings.String
  Relations.Relation_Operators.
From mathcomp Require ssrbool ssrnat seq.
From Wasm Require Import datatypes operations binary_format_parser opsem.
From RootIO Require Import ArtifactBytes Steps Root.
From Specs Require Import RootContract TrContract.

Import ListNotations RootContract.
Local Open Scope list_scope.

Module I32 := Wasm_int.Int32.

(** * The decoded artifact *)

Definition literal n := BI_const_num (VAL_int32 (I32.repr n)).
Definition relop op := BI_relop T_i32 (Relop_i op).
Definition binop op := BI_binop T_i32 (Binop_i op).
Definition empty_block := BT_valtype None.
Definition start_type := Tf [] [].

(* Function indices: 0 read_byte, 1 write_byte, 2 arg_count, 3 arg_byte,
   4 exit, 5 find, 6 tr, 7 _start. *)

(* find. Locals: 0 b, 1 i, 2 c. *)
Definition find_body := [
  literal 0; BI_local_get 1%N; BI_call 3%N; BI_local_tee 2%N;
  literal (-1); relop ROI_eq;
  BI_if empty_block [BI_local_get 0%N; BI_return] [];
  BI_local_get 2%N; BI_local_get 0%N; relop ROI_eq;
  BI_if empty_block [literal 1; BI_local_get 1%N; BI_call 3%N; BI_return] [];
  BI_local_get 1%N; literal 1; binop BOI_add; BI_local_set 1%N;
  BI_br 0%N].
Definition find_loop := BI_loop empty_block find_body.
Definition find_code := Build_module_func 1%N [word_type; word_type] [find_loop; BI_unreachable].

(* tr. Locals: 0 b. *)
Definition tr_body := [
  BI_call 0%N; BI_local_tee 0%N; literal (-1); relop ROI_eq;
  BI_if empty_block [literal 0; BI_return] [];
  BI_local_get 0%N; BI_call 5%N; BI_call 1%N; BI_drop;
  BI_br 0%N].
Definition tr_loop := BI_loop empty_block tr_body.
Definition tr_code := Build_module_func 0%N [word_type] [tr_loop; BI_unreachable].
(* _start. Passes tr's status to root.exit. *)
Definition start_code := Build_module_func 4%N [] [BI_call 6%N; BI_call 4%N].

Definition tr_module :=
  Build_module [read_type; write_type; arg_byte_type; exit_type; start_type]
    [find_code; tr_code; start_code]
    [] [] [] [] [] None
    [Build_module_import (byte_name "root") (byte_name "read_byte") (MID_func 0%N);
     Build_module_import (byte_name "root") (byte_name "write_byte") (MID_func 1%N);
     Build_module_import (byte_name "root") (byte_name "arg_count") (MID_func 0%N);
     Build_module_import (byte_name "root") (byte_name "arg_byte") (MID_func 2%N);
     Build_module_import (byte_name "root") (byte_name "exit") (MID_func 3%N)]
    [Build_module_export (byte_name "_start") (MED_func 7%N)].

Lemma tr_decodes : run_parse_module tr_bytes = Some tr_module.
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


Lemma byte_word_eq a b : eqw (byte_word a) (byte_word b) = Byte.eqb b a.
Proof.
  change (I32.eq (byte_word a) (byte_word b) = Byte.eqb b a). unfold I32.eq, byte_word.
  pose proof (Byte.to_N_bounded a). pose proof (Byte.to_N_bounded b).
  rewrite !I32.unsigned_repr by (rewrite max_unsigned_value; lia).
  destruct (Byte.eqb b a) eqn:E.
  - apply Byte.byte_dec_bl in E. subst. destruct (Coqlib.zeq _ _); [reflexivity | contradiction].
  - apply Byte.eqb_false in E. destruct (Coqlib.zeq _ _) as [Heq |]; [| reflexivity].
    exfalso. apply E. apply N2Z.inj in Heq.
    apply (f_equal Byte.of_N) in Heq. rewrite !Byte.of_to_N in Heq. congruence.
Qed.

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

(* A set without duplicates has at most 256 bytes. *)
Definition all_bytes :=
  map (fun n => match Byte.of_N (N.of_nat n) with Some b => b | None => Byte.x00 end)
    (seq 0 256).

Lemma in_all_bytes b : In b all_bytes.
Proof.
  apply in_map_iff. exists (N.to_nat (Byte.to_N b)). split.
  - rewrite N2Nat.id, Byte.of_to_N. reflexivity.
  - apply in_seq. pose proof (Byte.to_N_bounded b). lia.
Qed.

Lemma nodup_bound (set : list Byte.byte) : NoDup set -> List.length set <= 256.
Proof.
  intro H. replace 256 with (List.length all_bytes) by reflexivity.
  apply NoDup_incl_length; [exact H | intros b _; apply in_all_bytes].
Qed.

(** * Linking *)

Section Linking.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}.

Lemma tr_linked_shape (s : store_record) inst rr rw rc rb re :
  linked s tr_module inst (tr_imports rr rw rc rb re) ->
  exists find tr start,
    inst_funcs inst = [rr; rw; rc; rb; re; find; tr; start] /\
    lookup_N (s_funcs s) find = Some (FC_func_native write_type inst find_code) /\
    lookup_N (s_funcs s) tr = Some (FC_func_native read_type inst tr_code) /\
    lookup_N (s_funcs s) start = Some (FC_func_native start_type inst start_code).
Proof.
  intros [_ [imports [own [Hfuncs [Himports Hown]]]]].
  cbn [mod_imports mod_funcs tr_module] in Himports, Hown.
  invert_forall2.
  cbn [imp_module imp_name] in *.
  match goal with
  | H1 : (exists _, _) /\ tr_imports _ _ _ _ _ _ (byte_name "read_byte") ?a,
    H2 : (exists _, _) /\ tr_imports _ _ _ _ _ _ (byte_name "write_byte") ?b,
    H3 : (exists _, _) /\ tr_imports _ _ _ _ _ _ (byte_name "arg_count") ?c,
    H4 : (exists _, _) /\ tr_imports _ _ _ _ _ _ (byte_name "arg_byte") ?d,
    H5 : (exists _, _) /\ tr_imports _ _ _ _ _ _ (byte_name "exit") ?e |- _ =>
      destruct H1 as [_ H1]; destruct H2 as [_ H2]; destruct H3 as [_ H3];
      destruct H4 as [_ H4]; destruct H5 as [_ H5];
      pose proof (proj1 (H1 eq_refl) eq_refl);
      pose proof (proj1 (proj2 (H2 eq_refl)) eq_refl);
      pose proof (proj1 (proj2 (proj2 (H3 eq_refl))) eq_refl);
      pose proof (proj1 (proj2 (proj2 (proj2 (H4 eq_refl)))) eq_refl);
      pose proof (proj2 (proj2 (proj2 (proj2 (H5 eq_refl)))) eq_refl); subst a b c d e
  end.
  match goal with
  | Hf : exists _, _ /\ lookup_N _ ?p = Some (FC_func_native _ _ find_code),
    Ht : exists _, _ /\ lookup_N _ ?t = Some (FC_func_native _ _ tr_code),
    Hs : exists _, _ /\ lookup_N _ ?u = Some (FC_func_native _ _ start_code) |- _ =>
      destruct Hf as [tf [Htf Hf]]; cbn in Htf; injection Htf as <-;
      destruct Ht as [tt [Htt Ht]]; cbn in Htt; injection Htt as <-;
      destruct Hs as [ts [Hts Hs]]; cbn in Hts; injection Hts as <-;
      exists p, t, u; auto
  end.
Qed.

Lemma tr_export_start inst entry :
  exported tr_module inst "_start" entry ->
  lookup_N (inst_funcs inst) 7%N = Some entry.
Proof. intros [index [[Heq | []] Hlookup]]. injection Heq as <-. exact Hlookup. Qed.

(* root's witness store from Root.v, extended with tr's functions at
   witness_at 0 to 2. *)
Definition witness_tr_inst :=
  Build_moduleinst [read_type; write_type; arg_byte_type; exit_type; start_type]
    [witness_read; witness_write; witness_count; witness_byte; witness_exit;
     witness_at 0; witness_at 1; witness_at 2] [] [] [] [] [] [].

Definition witness_tr_funcs :=
  [FC_func_native write_type witness_tr_inst find_code;
   FC_func_native read_type witness_tr_inst tr_code;
   FC_func_native start_type witness_tr_inst start_code].

Lemma tr_is_linkable : tr_linkable root_module tr_module.
Proof.
  destruct witness_exports as [Hread [Hwrite [Hcount Hbyte]]].
  exists (witness_store_with witness_tr_funcs), witness_inst, witness_tr_inst,
    witness_adapter_read, witness_adapter_write, witness_adapter_count, witness_adapter_byte,
    witness_adapter_exit, witness_read, witness_write, witness_count, witness_byte, witness_exit,
    (witness_at 2).
  split; [| split; [| split; [exact Hread | split; [exact Hwrite | split; [exact Hcount |
    split; [exact Hbyte | split; [exact witness_exit_export |]]]]]]].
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
    + exact (witness_own_funcs (witness_store_with witness_tr_funcs) _ eq_refl).
  - split; [reflexivity |].
    exists [witness_read; witness_write; witness_count; witness_byte; witness_exit],
      [witness_at 0; witness_at 1; witness_at 2].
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

Variables (stdin stdout : host_state -> list Byte.byte) (set1 set2 : list Byte.byte)
  (ready : host_state * store_record -> Prop) (root_inst tr_inst : moduleinst)
  (ar aw ac ab rr rw rc rb re : funcaddr).
Let args := [set1; set2].
Hypothesis Hread_export : exported root_module root_inst "read_byte" rr.
Hypothesis Hwrite_export : exported root_module root_inst "write_byte" rw.
Hypothesis Hbyte_export : exported root_module root_inst "arg_byte" rb.
Hypothesis Hlinked : forall q, ready q ->
  tr_linked root_module tr_module root_inst tr_inst ar aw ac ab rr rw rc rb re q.
Hypothesis Hmodel : host_model stdin stdout args ar aw ac ab ready.
Hypothesis Hlengths : List.length set1 = List.length set2.
Hypothesis Hbound : (Z.of_nat (List.length set1) < 4294967296)%Z.
Variables (find_at tr_at start_at : funcaddr).
Hypothesis Hfuncs : inst_funcs tr_inst = [rr; rw; rc; rb; re; find_at; tr_at; start_at].

Lemma code_at q :
  ready q ->
  lookup_N (s_funcs (snd q)) find_at = Some (FC_func_native write_type tr_inst find_code) /\
  lookup_N (s_funcs (snd q)) tr_at = Some (FC_func_native read_type tr_inst tr_code).
Proof.
  intro Hq. destruct (Hlinked q Hq) as [_ Htr].
  destruct (tr_linked_shape _ _ _ _ _ _ _ Htr) as (p & t & u & Hf & Hp & Ht & _).
  rewrite Hfuncs in Hf.
  assert (Ep : p = find_at) by congruence.
  assert (Et : t = tr_at) by congruence.
  subst p t. auto.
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
  runs q (Build_frame locs' tr_inst) (lfill h (run_code stack rest)) P ->
  runs q (Build_frame locs tr_inst) (lfill h (run_code (v :: stack) (BI_local_set j :: rest))) P.
Proof.
  intros Hj Hlocs. apply runs_then, lift_hole.
  exact (set_rule q (Build_frame locs tr_inst) stack j v rest locs' Hj Hlocs).
Qed.

Lemma tee_then {k} (h : lholed k) q locs j v stack rest locs' P :
  N.to_nat j < List.length locs ->
  locs' = seq.set_nth (VAL_num (VAL_int32 I32.zero)) locs (N.to_nat j) v ->
  runs q (Build_frame locs' tr_inst) (lfill h (run_code (v :: stack) rest)) P ->
  runs q (Build_frame locs tr_inst) (lfill h (run_code (v :: stack) (BI_local_tee j :: rest))) P.
Proof.
  intros Hj Hlocs. apply runs_then, lift_hole.
  exact (tee_rule q (Build_frame locs tr_inst) stack j v rest locs' Hj Hlocs).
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
  ready q -> f_inst f = tr_inst ->
  (forall q', ready q' -> stdin (fst q') = stdin (fst q) -> stdout (fst q') = stdout (fst q) ->
     runs q' f (lfill h (run_code (word (arg_word args index position) :: stack) rest)) P) ->
  runs q f (lfill h (run_code (word position :: word index :: stack) (BI_call 3%N :: rest))) P.
Proof.
  intros Hq Hf Hnext.
  destruct Hmodel as [_ [_ [_ Hbyte]]].
  destruct (Hbyte q index position Hq) as [q' [Hq' [Hrun [Hin Hout]]]].
  eapply runs_then; [apply lift_hole | exact (Hnext q' Hq' Hin Hout)].
  change (word position :: word index :: stack) with (rev [word index; word position] ++ stack).
  apply call_rule with (a := rb); [rewrite Hf, Hfuncs; reflexivity |].
  unfold at_code.
  exact (root_arg_byte_forwards (snd q) root_inst ac ab rb (proj2 (root_at q Hq))
           Hbyte_export (fst q) (fst q') (snd q') index position _ Hrun f).
Qed.

Lemma write_then {k} (h : lholed k) q f c stack rest P :
  ready q -> f_inst f = tr_inst ->
  (forall q', ready q' -> stdin (fst q') = stdin (fst q) ->
     stdout (fst q') = stdout (fst q) ++ [c] ->
     runs q' f (lfill h (run_code (word (I32.repr 0) :: stack) rest)) P) ->
  runs q f (lfill h (run_code (word (byte_word c) :: stack) (BI_call 1%N :: rest))) P.
Proof.
  intros Hq Hf Hnext.
  destruct Hmodel as [_ [Hwrite _]].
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



(* set or tee a local of a concrete frame. *)
Ltac put lemma :=
  eapply lemma;
  [ cbn; lia
  | cbv [seq.set_nth N.to_nat Pos.to_nat Pos.iter_op Nat.add]; reflexivity
  | cbn [f_inst] ].
Ltac get := eapply get_then; [reflexivity |].

Lemma read_end {k} (h : lholed k) q f stack rest P :
  ready q -> f_inst f = tr_inst -> stdin (fst q) = [] ->
  (forall q', ready q' -> stdin (fst q') = [] -> stdout (fst q') = stdout (fst q) ->
     runs q' f (lfill h (run_code (word (I32.repr (-1)) :: stack) rest)) P) ->
  runs q f (lfill h (run_code stack (BI_call 0%N :: rest))) P.
Proof.
  intros Hq Hf Hempty Hnext.
  destruct Hmodel as [Hread _].
  destruct (Hread q Hq) as [q' [Hq' [Hout Hmatch]]].
  rewrite Hempty in Hmatch. destruct Hmatch as [Hin Hrun].
  eapply runs_then; [apply lift_hole | exact (Hnext q' Hq' Hin Hout)].
  change stack with (rev [] ++ stack) at 1.
  apply call_rule with (a := rr); [rewrite Hf, Hfuncs; reflexivity |].
  unfold at_code.
  exact (root_read_forwards (snd q) root_inst ar aw rr (proj1 (root_at q Hq))
           Hread_export (fst q) (fst q') (snd q') _ Hrun f).
Qed.

Lemma read_next {k} (h : lholed k) q f stack rest c tail P :
  ready q -> f_inst f = tr_inst -> stdin (fst q) = c :: tail ->
  (forall q', ready q' -> stdin (fst q') = tail -> stdout (fst q') = stdout (fst q) ->
     runs q' f (lfill h (run_code (word (byte_word c) :: stack) rest)) P) ->
  runs q f (lfill h (run_code stack (BI_call 0%N :: rest))) P.
Proof.
  intros Hq Hf Hnext_input Hnext.
  destruct Hmodel as [Hread _].
  destruct (Hread q Hq) as [q' [Hq' [Hout Hmatch]]].
  rewrite Hnext_input in Hmatch. destruct Hmatch as [Hin Hrun].
  eapply runs_then; [apply lift_hole | exact (Hnext q' Hq' Hin Hout)].
  change stack with (rev [] ++ stack) at 1.
  apply call_rule with (a := rr); [rewrite Hf, Hfuncs; reflexivity |].
  unfold at_code.
  exact (root_read_forwards (snd q) root_inst ar aw rr (proj1 (root_at q Hq))
           Hread_export (fst q) (fst q') (snd q') _ Hrun f).
Qed.

Lemma top_fill code : to_e_list code = lfill (LH_base [] []) (run_code [] code).
Proof. unfold run_code. cbn. rewrite List.app_nil_r. reflexivity. Qed.

Lemma set1_bytes pre a rest : set1 = pre ++ a :: rest ->
  arg_word args (I32.repr 0) (nat_word (List.length pre)) = byte_word a.
Proof. apply (text_at args 0 set1); [reflexivity | lia | exact Hbound]. Qed.

Lemma set1_end : arg_word args (I32.repr 0) (nat_word (List.length set1)) = I32.repr (-1).
Proof. apply (text_end args 0 set1); [reflexivity | lia | exact Hbound]. Qed.

Lemma set2_bytes pre c rest : set2 = pre ++ c :: rest ->
  arg_word args (I32.repr 1) (nat_word (List.length pre)) = byte_word c.
Proof. apply (text_at args 1 set2); [reflexivity | lia | rewrite <- Hlengths; exact Hbound]. Qed.

(** find's loop *)

Lemma find_loop_runs b r1 : forall r2 p1 p2 q i c0 k (h : lholed k),
  ready q -> set1 = p1 ++ r1 -> set2 = p2 ++ r2 -> List.length p1 = List.length p2 ->
  i = List.length p1 ->
  runs q (Build_frame [word (byte_word b); word (nat_word i); c0] tr_inst)
    (lfill h (run_code [] [find_loop; BI_unreachable]))
    (fun q' _ es' => ready q' /\ stdin (fst q') = stdin (fst q) /\
       stdout (fst q') = stdout (fst q) /\
       returning es' (word (byte_word (translate_byte r1 r2 b)))).
Proof.
  induction r1 as [| a r1 IH]; intros r2 p1 p2 q i c0 k h Hq H1 H2 Hp Hi;
    (eapply runs_then; [apply loop_rule |]); unfold find_body;
    apply const_then; get;
    (apply byte_then; [exact Hq | reflexivity | intros q1 Hq1 Hin1 Hout1]).
  - rewrite app_nil_r in H1. subst p1 i. rewrite set1_end.
    put @tee_then. apply const_then. apply eq_then.
    replace (eqw (I32.repr (-1)) (I32.repr (-1))) with true by reflexivity.
    apply if_enter. get. apply runs_now.
    split; [exact Hq1 | split; [exact Hin1 | split; [exact Hout1 |]]].
    destruct r2; eexists _, _; reflexivity.
  - assert (Hr2 : List.length r2 = S (List.length r1)).
    { apply (f_equal (@List.length Byte.byte)) in H1, H2.
      rewrite length_app in H1, H2. cbn in H1. lia. }
    destruct r2 as [| c r2]; [discriminate Hr2 |].
    subst i. rewrite (set1_bytes p1 a r1 H1).
    put @tee_then. apply const_then. apply eq_then. rewrite byte_not_end.
    apply if_skip. get. get. apply eq_then. rewrite byte_word_eq.
    cbn [translate_byte].
    destruct (Byte.eqb b a).
    + apply if_enter. apply const_then. get.
      apply byte_then; [exact Hq1 | reflexivity | intros q2 Hq2 Hin2 Hout2].
      rewrite Hp, (set2_bytes p2 c r2 H2). apply runs_now.
      split; [exact Hq2 | split; [congruence | split; [congruence |]]].
      eexists _, _. reflexivity.
    + apply if_skip. get. apply const_then. apply add_then. rewrite pos_succ.
      put @set_then.
      eapply runs_then; [apply loop_again |].
      eapply runs_weaken; [apply (IH r2 (p1 ++ [a]) (p2 ++ [c])) |].
      * exact Hq1.
      * rewrite <- List.app_assoc. exact H1.
      * rewrite <- List.app_assoc. exact H2.
      * rewrite !length_app, Hp. reflexivity.
      * rewrite length_app. cbn. lia.
      * intros q' f' es' [Hq' [Hin' [Hout' Hret]]].
        split; [exact Hq' | split; [congruence | split; [congruence | exact Hret]]].
Qed.

Lemma find_runs q b :
  ready q ->
  exists q', ready q' /\ stdin (fst q') = stdin (fst q) /\ stdout (fst q') = stdout (fst q) /\
    forall caller,
      reduce_trans (fst q, snd q, caller, invocation find_at [word (byte_word b)])
        (fst q', snd q', caller, [v_to_e (word (byte_word (translate_byte set1 set2 b)))]).
Proof.
  intro Hq.
  assert (Hbody : runs q (Build_frame [word (byte_word b); word (nat_word 0); word I32.zero] tr_inst)
    (to_e_list [find_loop; BI_unreachable])
    (fun q' _ es' => ready q' /\ stdin (fst q') = stdin (fst q) /\
       stdout (fst q') = stdout (fst q) /\
       returning es' (word (byte_word (translate_byte set1 set2 b))))).
  { rewrite top_fill. apply (find_loop_runs b set1 set2 [] []); first [exact Hq | reflexivity]. }
  destruct Hbody as [q' [f' [es' [Hrun [Hq' [Hin [Hout Hret]]]]]]].
  exists q'. split; [exact Hq' | split; [exact Hin | split; [exact Hout |]]]. intro caller.
  eapply invoke_return with (args := [word (byte_word b)]) (params := [word_type])
    (defaults := [word I32.zero; word I32.zero]).
  - exact (proj1 (code_at q Hq)).
  - reflexivity.
  - reflexivity.
  - exact Hrun.
  - exact Hret.
Qed.

(** tr's loop *)

Lemma tr_loop_runs input : forall q b k (h : lholed k),
  ready q -> stdin (fst q) = input ->
  runs q (Build_frame [b] tr_inst) (lfill h (run_code [] [tr_loop; BI_unreachable]))
    (fun q' _ es' => stdin (fst q') = [] /\
       stdout (fst q') = stdout (fst q) ++ translate set1 set2 input /\
       returning es' (word (I32.repr 0))).
Proof.
  induction input as [| c tail IH]; intros q b k h Hq Hin;
    (eapply runs_then; [apply loop_rule |]); unfold tr_body.
  - apply read_end; [exact Hq | reflexivity | exact Hin | intros q1 Hq1 Hin1 Hout1].
    put @tee_then. apply const_then. apply eq_then.
    replace (eqw (I32.repr (-1)) (I32.repr (-1))) with true by reflexivity.
    apply if_enter. apply const_then. apply runs_now.
    split; [exact Hin1 | split; [rewrite Hout1, app_nil_r; reflexivity |]].
    eexists _, _. reflexivity.
  - apply read_next with (c := c) (tail := tail);
      [exact Hq | reflexivity | exact Hin | intros q1 Hq1 Hin1 Hout1].
    put @tee_then. apply const_then. apply eq_then. rewrite byte_not_end.
    apply if_skip. get.
    destruct (find_runs q1 c Hq1) as [q2 [Hq2 [Hin2 [Hout2 Hcall2]]]].
    eapply call_then with (args0 := [word (byte_word c)]) (stack := []);
      [cbn [f_inst]; rewrite Hfuncs; reflexivity | apply Hcall2 |].
    apply write_then; [exact Hq2 | reflexivity | intros q3 Hq3 Hin3 Hout3].
    apply drop_then.
    eapply runs_then; [apply loop_again |].
    eapply runs_weaken; [apply IH |].
    + exact Hq3.
    + congruence.
    + intros q' f' es' [Hin' [Hout' Hret]].
      split; [exact Hin' | split; [| exact Hret]].
      rewrite Hout', Hout3, Hout2, Hout1, <- List.app_assoc. reflexivity.
Qed.

Lemma tr_runs q :
  ready q ->
  exists q', stdin (fst q') = [] /\
    stdout (fst q') = stdout (fst q) ++ translate set1 set2 (stdin (fst q)) /\
    forall caller,
      reduce_trans (fst q, snd q, caller, invocation tr_at [])
        (fst q', snd q', caller, [v_to_e (i32 (command_status false))]).
Proof.
  intro Hq.
  assert (Hbody : runs q (Build_frame [word I32.zero] tr_inst) (to_e_list [tr_loop; BI_unreachable])
    (fun q' _ es' => stdin (fst q') = [] /\
       stdout (fst q') = stdout (fst q) ++ translate set1 set2 (stdin (fst q)) /\
       returning es' (word (I32.repr 0)))).
  { rewrite top_fill. apply tr_loop_runs; [exact Hq | reflexivity]. }
  destruct Hbody as [q' [f' [es' [Hrun [Hin [Hout Hret]]]]]].
  exists q'. split; [exact Hin | split; [exact Hout |]]. intro caller.
  eapply invoke_return with (args := []) (params := []) (defaults := [word I32.zero]).
  - exact (proj2 (code_at q Hq)).
  - reflexivity.
  - reflexivity.
  - exact Hrun.
  - exact Hret.
Qed.

End Execution.

(** * The statement *)

Lemma tr_stdin_proof {hfc : host_function_class} {memory : BlockUpdateMemory}
    (runtime : @host hfc memory) :
  @tr_stdin hfc memory runtime root_module tr_module.
Proof.
  intros stdin stdout set1 set2 ready root_inst tr_inst ar aw ac ab rr rw rc rb re entry
    Hr Hw Hc Hb He Hentry Hlinked Hmodel Hvalid q Hq.
  destruct Hvalid as (_ & Hlengths & _ & _ & Hnodup).
  destruct (Hlinked q Hq) as [_ Htr].
  destruct (tr_linked_shape _ _ _ _ _ _ _ Htr) as (p & t & u & Hf & _ & _ & Hstart).
  pose proof (tr_export_start _ _ Hentry) as Hu. rewrite Hf in Hu. cbn in Hu.
  injection Hu as Hu. subst entry.
  assert (Hbound : (Z.of_nat (List.length set1) < 4294967296)%Z)
    by (pose proof (nodup_bound set1 Hnodup); lia).
  destruct (tr_runs stdin stdout set1 set2 ready root_inst tr_inst ar aw ac ab rr rw rc rb re
              Hr Hw Hb Hlinked Hmodel Hlengths Hbound p t u Hf q Hq) as [q1 [Hin [Hout Hcall]]].
  exists q1. split; [exact Hin | split; [exact Hout |]].
  intros q' final Hend Hend_run caller.
  exact (launch _ _ _ _ _ _ caller tr_inst u t re 4%N 6%N 4%N _ final
    Hstart ltac:(rewrite Hf; reflexivity) ltac:(rewrite Hf; reflexivity) Hcall Hend Hend_run).
Qed.

Theorem translate_accepted : TrContract.translate_stream root_bytes tr_bytes.
Proof.
  exists root_module, tr_module.
  split; [exact root_decodes | split; [exact tr_decodes |]].
  intros hfc memory runtime. split; [exact tr_is_linkable | exact (tr_stdin_proof runtime)].
Qed.

Print Assumptions translate_accepted.
