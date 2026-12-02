From Stdlib Require Import List NArith ZArith Lia Bool Strings.Byte Strings.String
  Relations.Relation_Operators.
From mathcomp Require ssrbool ssrnat seq.
From Wasm Require Import datatypes operations binary_format_parser opsem.
From RootIO Require Import ArtifactBytes Steps Root.
From Specs Require Import RootContract HeadContract.

Import ListNotations RootContract.
Local Open Scope list_scope.

Module I32 := Wasm_int.Int32.

(** * The decoded artifact *)

Definition literal n := BI_const_num (VAL_int32 (I32.repr n)).
Definition relop op := BI_relop T_i32 (Relop_i op).
Definition binop op := BI_binop T_i32 (Binop_i op).
Definition empty_block := BT_valtype None.
Definition result_block := BT_valtype (Some word_type).
Definition start_type := Tf [] [].

(* Function indices: 0 read_byte, 1 write_byte, 2 arg_count, 3 arg_byte,
   4 exit, 5 parse, 6 copy, 7 head, 8 _start. *)

(* parse. Locals: 0 n, 1 pos, 2 b. *)
Definition prefix_check := [
  BI_local_get 0%N; literal 2; relop ROI_eq;
  literal 0; literal 0; BI_call 3%N; literal 45; relop ROI_eq; binop BOI_and;
  literal 0; literal 1; BI_call 3%N; literal 110; relop ROI_eq; binop BOI_and;
  literal 0; literal 2; BI_call 3%N; literal (-1); relop ROI_eq; binop BOI_and;
  literal 1; literal 0; BI_call 3%N; literal (-1); relop ROI_ne; binop BOI_and;
  literal 0; relop ROI_eq;
  BI_if empty_block [literal (-1); BI_return] []].
Definition digit_body := [
  literal 1; BI_local_get 1%N; BI_call 3%N; BI_local_tee 2%N;
  literal (-1); relop ROI_eq;
  BI_if empty_block [BI_local_get 0%N; BI_return] [];
  BI_local_get 2%N; literal 48; binop BOI_sub; BI_local_tee 2%N;
  literal 9; relop (ROI_gt SX_U);
  BI_if empty_block [literal (-1); BI_return] [];
  literal 2147483647;
  BI_local_get 0%N; literal 10; binop BOI_mul; BI_local_get 2%N; binop BOI_add;
  BI_local_get 0%N; literal 214748364; relop (ROI_gt SX_U);
  BI_select None; BI_local_set 0%N;
  BI_local_get 1%N; literal 1; binop BOI_add; BI_local_set 1%N;
  BI_br 0%N].
Definition digit_loop := BI_loop empty_block digit_body.
Definition parse_body :=
  [BI_call 2%N; BI_local_tee 0%N; literal 0; relop ROI_eq;
   BI_if empty_block [literal 10; BI_return] []] ++
  prefix_check ++
  [literal 0; BI_local_set 0%N; digit_loop; BI_unreachable].
Definition parse_code := Build_module_func 0%N [word_type; word_type; word_type] parse_body.

(* copy. Locals: 0 n, 1 b. *)
Definition copy_body := [
  literal 0; BI_local_get 0%N; literal 0; relop ROI_eq; BI_br_if 1%N;
  BI_call 0%N; BI_local_tee 1%N; literal (-1); relop ROI_eq; BI_br_if 1%N;
  BI_drop;
  literal 1; BI_local_get 1%N; literal 255; relop (ROI_gt SX_U); BI_br_if 1%N;
  BI_local_get 1%N; BI_call 1%N; BI_br_if 1%N;
  BI_drop;
  BI_local_get 0%N; BI_local_get 1%N; literal 10; relop ROI_eq; binop BOI_sub;
  BI_local_set 0%N;
  BI_br 0%N].
Definition copy_loop := BI_loop empty_block copy_body.
Definition copy_code :=
  Build_module_func 1%N [word_type] [BI_block result_block [copy_loop; BI_unreachable]].

(* head. Locals: 0 n. *)
Definition head_body := [
  BI_call 5%N; BI_local_tee 0%N; literal (-1); relop ROI_eq;
  BI_if result_block [literal 1] [BI_local_get 0%N; BI_call 6%N]].
Definition head_code := Build_module_func 0%N [word_type] head_body.
(* _start. Passes head's status to root.exit. *)
Definition start_code := Build_module_func 4%N [] [BI_call 7%N; BI_call 4%N].

Definition head_module :=
  Build_module [read_type; write_type; arg_byte_type; exit_type; start_type]
    [parse_code; copy_code; head_code; start_code]
    [] [] [] [] [] None
    [Build_module_import (byte_name "root") (byte_name "read_byte") (MID_func 0%N);
     Build_module_import (byte_name "root") (byte_name "write_byte") (MID_func 1%N);
     Build_module_import (byte_name "root") (byte_name "arg_count") (MID_func 0%N);
     Build_module_import (byte_name "root") (byte_name "arg_byte") (MID_func 2%N);
     Build_module_import (byte_name "root") (byte_name "exit") (MID_func 3%N)]
    [Build_module_export (byte_name "head") (MED_func 7%N);
     Build_module_export (byte_name "_start") (MED_func 8%N)].

Lemma head_decodes : run_parse_module head_bytes = Some head_module.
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

Lemma select_rule q f stack v1 v2 test t rest :
  reduce_trans (at_code q f (run_code (word (wasm_bool test) :: v2 :: v1 :: stack) (BI_select t :: rest)))
    (at_code q f (run_code ((if test then v1 else v2) :: stack) rest)).
Proof.
  apply (simple_rule q f stack [v1; v2; word (wasm_bool test)] _ [_]).
  destruct test; [apply rs_select_true; exact true_not_zero | apply rs_select_false; reflexivity].
Qed.

Lemma drop_rule q f stack v rest :
  reduce_trans (at_code q f (run_code (v :: stack) (BI_drop :: rest)))
               (at_code q f (run_code stack rest)).
Proof. apply (simple_rule q f stack [v] _ []). apply rs_drop. Qed.

Lemma br_if_rule q f stack test i rest :
  reduce_trans (at_code q f (run_code (word (wasm_bool test) :: stack) (BI_br_if i :: rest)))
    (at_code q f (run_code stack (if test then BI_br i :: rest else rest))).
Proof.
  destruct test.
  - change (run_code stack (BI_br i :: rest)) with (run_code (rev [] ++ stack) (BI_br i :: rest)).
    rewrite run_code_split.
    change (word (wasm_bool true) :: stack) with (rev [word (wasm_bool true)] ++ stack).
    rewrite run_code_split.
    apply one_step. eapply r_label with (lh := LH_base (rev stack) (to_e_list rest)).
    + apply r_simple, rs_br_if_true. exact true_not_zero.
    + reflexivity.
    + reflexivity.
  - apply (simple_rule q f stack [_] _ []). apply rs_br_if_false. reflexivity.
Qed.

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

(* `br 1` from a loop directly inside a block with one result. *)
Lemma break_out {k} (h : lholed k) q f outer rest tb body after v stack inner :
  reduce_trans
    (at_code q f (lfill (lh_compose (lh_compose h (block_hole outer 1 rest))
                                    (loop_hole [] tb body after))
                    (run_code (v :: stack) (BI_br 1%N :: inner))))
    (at_code q f (lfill h (run_code (v :: outer) rest))).
Proof.
  rewrite !lfill_compose. apply lift_hole.
  unfold block_hole. rewrite lfill_one.
  change (v :: outer) with (rev [v] ++ outer). rewrite run_code_values.
  apply one_step. eapply r_label with (lh := LH_base (rev outer) (to_e_list rest)).
  - apply r_simple.
    eapply rs_br with (vs := [v_to_e v]) (i := 1)
      (lh := LH_rec [] 0 [AI_basic (BI_loop tb body)]
               (LH_base (rev stack) (to_e_list inner)) (to_e_list after)).
    + change [v_to_e v] with (v_to_e_list [v]). apply const_list_values.
    + reflexivity.
    + reflexivity.
  - unfold loop_hole. rewrite lfill_one.
    change (v :: stack) with (rev [v] ++ stack). rewrite run_code_split.
    cbn [lfill]. rewrite ?List.app_nil_r. reflexivity.
  - reflexivity.
Qed.

(** * Function calls *)

(* A body that has reached `return` with one value on the stack. *)
Definition returning (es : list administrative_instruction) (v : value) :=
  exists k (h : lholed k), es = lfill h (run_code [v] [BI_return]).

Lemma invoke_return hs s hs' s' caller inst entry index result_type locals defaults code v
    final es :
  lookup_N (s_funcs s) entry =
    Some (FC_func_native (Tf [] [result_type]) inst (Build_module_func index locals code)) ->
  default_vals locals = Some defaults ->
  reduce_trans (hs, s, Build_frame defaults inst, to_e_list code) (hs', s', final, es) ->
  returning es v ->
  reduce_trans (hs, s, caller, invocation entry []) (hs', s', caller, [v_to_e v]).
Proof.
  intros Hentry Hdefaults Hbody [k [h ->]].
  eapply rt_trans with
    (y := within_wrapper 1 caller (hs, s, Build_frame ([] ++ defaults) inst, to_e_list code)).
  - apply rt_step. cbn [within_wrapper].
    eapply r_invoke_native with (x := index) (ts := locals) (es := code)
      (ts1 := []) (ts2 := [result_type]) (vs := [])
      (n := 0) (k := List.length locals); try reflexivity; assumption.
  - eapply rt_trans; [exact (lift_into_wrapper 1 caller _ _ Hbody) |].
    cbn [within_wrapper]. apply rt_step, r_simple.
    eapply rs_return with (lh := LH_rec [] 1 [] h []) (vs := [v_to_e v]).
    + change [v_to_e v] with (v_to_e_list [v]). apply const_list_values.
    + reflexivity.
    + cbn [lfill]. unfold run_code. cbn. rewrite ?List.app_nil_r. reflexivity.
Qed.

End Generic.

(** * Words and the pure model of parse *)



Definition byte_word b := I32.repr (Z.of_N (Byte.to_N b)).
Definition nat_word n := I32.repr (Z.of_nat n).
Definition eqw a b := app_relop (Relop_i ROI_eq) (VAL_int32 a) (VAL_int32 b).
Definition new a b := app_relop (Relop_i ROI_ne) (VAL_int32 a) (VAL_int32 b).
Definition gtu a b := app_relop (Relop_i (ROI_gt SX_U)) (VAL_int32 a) (VAL_int32 b).
Definition digit_word b := I32.sub (byte_word b) (I32.repr 48).

(* One digit step of the saturating accumulator. *)
Definition step n d :=
  if gtu n (I32.repr 214748364) then I32.repr 2147483647
  else I32.add (I32.mul n (I32.repr 10)) d.

Fixpoint scan n text :=
  match text with
  | [] => n
  | b :: rest =>
      if gtu (digit_word b) (I32.repr 9) then I32.repr (-1)
      else scan (step n (digit_word b)) rest
  end.

Definition arg_word args index position :=
  I32.repr (arg_byte_result args (Z.to_N (I32.unsigned index)) (Z.to_N (I32.unsigned position))).
Definition count_word args := I32.repr (arg_count_result args).

(* The and-chain that checks for `-n` and a nonempty second argument. *)
Definition prefix_word args :=
  I32.and (I32.and (I32.and (I32.and
    (wasm_bool (eqw (count_word args) (I32.repr 2)))
    (wasm_bool (eqw (arg_word args (I32.repr 0) (I32.repr 0)) (I32.repr 45))))
    (wasm_bool (eqw (arg_word args (I32.repr 0) (I32.repr 1)) (I32.repr 110))))
    (wasm_bool (eqw (arg_word args (I32.repr 0) (I32.repr 2)) (I32.repr (-1)))))
    (wasm_bool (new (arg_word args (I32.repr 1) (I32.repr 0)) (I32.repr (-1)))).

Definition count_text (args : list (list Byte.byte)) :=
  match nth_error args 1 with Some text => text | None => [] end.

(* What parse returns, step for step. *)
Definition parse_word args :=
  if eqw (count_word args) (I32.repr 0) then I32.repr 10
  else if eqw (prefix_word args) (I32.repr 0) then I32.repr (-1)
  else scan (I32.repr 0) (count_text args).

Lemma max_unsigned_value : I32.max_unsigned = 4294967295%Z.
Proof. reflexivity. Qed.

Lemma below32 n : n < Nat.pow 2 32 -> (Z.of_nat n < 4294967296)%Z.
Proof. intro H. apply Nat2Z.inj_lt in H. rewrite Nat2Z.inj_pow in H. exact H. Qed.

Lemma below31 n : n < Nat.pow 2 31 -> (Z.of_nat n < 2147483648)%Z.
Proof. intro H. apply Nat2Z.inj_lt in H. rewrite Nat2Z.inj_pow in H. exact H. Qed.

Lemma bound_value : bound = Nat.pow 2 31.
Proof. reflexivity. Qed.

Lemma unsigned_nat n : (Z.of_nat n < 4294967296)%Z -> I32.unsigned (nat_word n) = Z.of_nat n.
Proof. intro H. apply I32.unsigned_repr. rewrite max_unsigned_value. lia. Qed.

Lemma eqw_zero n : (Z.of_nat n < 4294967296)%Z -> eqw (nat_word n) (I32.repr 0) = Nat.eqb n 0.
Proof.
  intro H. change (I32.eq (nat_word n) (I32.repr 0) = Nat.eqb n 0). unfold I32.eq.
  rewrite unsigned_nat by exact H. change (I32.unsigned (I32.repr 0)) with 0%Z.
  destruct (Coqlib.zeq (Z.of_nat n) 0); destruct n; cbn [Nat.eqb]; try reflexivity; lia.
Qed.

Lemma eqw_end n : (Z.of_nat n < 4294967295)%Z -> eqw (nat_word n) (I32.repr (-1)) = false.
Proof.
  intro H. change (I32.eq (nat_word n) (I32.repr (-1)) = false). unfold I32.eq.
  rewrite unsigned_nat by lia. change (I32.unsigned (I32.repr (-1))) with 4294967295%Z.
  destruct (Coqlib.zeq (Z.of_nat n) 4294967295); [lia | reflexivity].
Qed.

Lemma pos_succ p : I32.add (nat_word p) (I32.repr 1) = nat_word (S p).
Proof.
  unfold nat_word. rewrite I32.add_unsigned. apply I32.eqm_samerepr.
  rewrite Nat2Z.inj_succ. unfold Z.succ.
  apply I32.eqm_add; apply I32.eqm_unsigned_repr_l, I32.eqm_refl.
Qed.

Lemma byte_not_end b : eqw (byte_word b) (I32.repr (-1)) = false.
Proof. destruct b; reflexivity. Qed.

Lemma byte_small b : gtu (byte_word b) (I32.repr 255) = false.
Proof. destruct b; reflexivity. Qed.

Lemma byte_newline b : eqw (byte_word b) (I32.repr 10) = Byte.eqb b Byte.x0a.
Proof. destruct b; reflexivity. Qed.

Lemma digit_test b : gtu (digit_word b) (I32.repr 9) = negb (is_digit b).
Proof. destruct b; reflexivity. Qed.

Lemma digit_value b :
  is_digit b = true ->
  digit_word b = nat_word (N.to_nat (Byte.to_N b) - 48) /\ N.to_nat (Byte.to_N b) - 48 <= 9.
Proof.
  intro H. destruct b; try discriminate H; split; try reflexivity; apply Nat.leb_le; reflexivity.
Qed.

Lemma count_down m b :
  (Z.of_nat (S m) < 4294967296)%Z ->
  I32.sub (nat_word (S m)) (wasm_bool (eqw (byte_word b) (I32.repr 10)))
  = nat_word (if Byte.eqb b Byte.x0a then m else S m).
Proof.
  intro H. rewrite byte_newline. destruct (Byte.eqb b Byte.x0a).
  - change (wasm_bool true) with I32.one. unfold I32.sub.
    rewrite unsigned_nat by exact H. change (I32.unsigned I32.one) with 1%Z.
    unfold nat_word. f_equal. lia.
  - apply I32.sub_zero_l.
Qed.

Lemma scan_cons n b rest :
  scan n (b :: rest) =
  if gtu (digit_word b) (I32.repr 9) then I32.repr (-1) else scan (step n (digit_word b)) rest.
Proof. reflexivity. Qed.

Definition digit_total (total : nat) (value : Byte.byte) :=
  total * 10 + (N.to_nat (Byte.to_N value) - 48).

Lemma fold_grows text acc : acc <= fold_left digit_total text acc.
Proof.
  revert acc. induction text as [| b rest IH]; intro acc; cbn [fold_left]; [lia |].
  specialize (IH (digit_total acc b)). unfold digit_total in *. lia.
Qed.

Lemma step_small acc d :
  d <= 9 -> (Z.of_nat (acc * 10 + d) < 2147483648)%Z ->
  step (nat_word acc) (nat_word d) = nat_word (acc * 10 + d).
Proof.
  intros Hd Hbound. unfold step.
  change (gtu (nat_word acc) (I32.repr 214748364))
    with (I32.ltu (I32.repr 214748364) (nat_word acc)).
  unfold I32.ltu. rewrite unsigned_nat by lia.
  change (I32.unsigned (I32.repr 214748364)) with 214748364%Z.
  destruct (Coqlib.zlt 214748364 (Z.of_nat acc)); [lia |].
  unfold I32.add, I32.mul, nat_word.
  change (I32.unsigned (I32.repr 10)) with 10%Z.
  rewrite (I32.unsigned_repr (Z.of_nat acc)) by (rewrite max_unsigned_value; lia).
  rewrite (I32.unsigned_repr (Z.of_nat d)) by (rewrite max_unsigned_value; lia).
  rewrite (I32.unsigned_repr (Z.of_nat acc * 10)) by (rewrite max_unsigned_value; lia).
  f_equal. lia.
Qed.

Lemma scan_digits text acc :
  forallb is_digit text = true ->
  (Z.of_nat (fold_left digit_total text acc) < 2147483648)%Z ->
  scan (nat_word acc) text = nat_word (fold_left digit_total text acc).
Proof.
  revert acc. induction text as [| b rest IH]; intros acc Hdigits Hbound; [reflexivity |].
  cbn [forallb] in Hdigits. apply andb_prop in Hdigits as [Hb Hrest].
  cbn [fold_left] in Hbound |- *.
  destruct (digit_value b Hb) as [Hword Hsmall].
  rewrite scan_cons, digit_test, Hb. cbn [negb].
  pose proof (fold_grows rest (digit_total acc b)) as Hgrow.
  rewrite Hword. unfold digit_total in *.
  rewrite step_small by lia.
  apply IH; assumption.
Qed.

Lemma scan_bad value rest number acc :
  forallb is_digit number = true -> is_digit value = false ->
  scan acc (number ++ value :: rest) = I32.repr (-1).
Proof.
  revert acc. induction number as [| b number IH]; intros acc Hnumber Hvalue.
  - cbn [app]. rewrite scan_cons, digit_test, Hvalue. reflexivity.
  - cbn [forallb] in Hnumber. apply andb_prop in Hnumber as [Hb Hrest].
    cbn [app]. rewrite scan_cons, digit_test, Hb. cbn [negb]. apply IH; assumption.
Qed.

Lemma parse_two b t :
  parse_word [[Byte.x2d; Byte.x6e]; b :: t] = scan (I32.repr 0) (b :: t).
Proof.
  unfold parse_word.
  replace (eqw (count_word [[Byte.x2d; Byte.x6e]; b :: t]) (I32.repr 0)) with false
    by reflexivity.
  replace (eqw (prefix_word [[Byte.x2d; Byte.x6e]; b :: t]) (I32.repr 0)) with false
    by (destruct b; reflexivity).
  reflexivity.
Qed.

Ltac first_arg H a :=
  let x := fresh "x" in let y := fresh "y" in
  destruct a as [| x a]; [discriminate H |];
  destruct x; try discriminate H;
  destruct a as [| y a]; [discriminate H |];
  destruct y; try discriminate H;
  destruct a; [| discriminate H].

Lemma count_shape a t n :
  line_count [a; t] = Some n ->
  a = [Byte.x2d; Byte.x6e] /\ digits t = true /\ n = decimal t.
Proof.
  intro H. first_arg H a.
  cbn [line_count] in H. destruct (digits t); [injection H as <-; auto | discriminate].
Qed.

Lemma parse_digits b t :
  digits (b :: t) = true -> (Z.of_nat (decimal (b :: t)) < 2147483648)%Z ->
  parse_word [[Byte.x2d; Byte.x6e]; b :: t] = nat_word (decimal (b :: t)).
Proof.
  intros Hdigits Hbound. rewrite parse_two. change (I32.repr 0) with (nat_word 0).
  apply scan_digits; [exact Hdigits | exact Hbound].
Qed.

Lemma count_one a : line_count [a] = None.
Proof.
  destruct (line_count [a]) eqn:H; [| reflexivity].
  first_arg H a; discriminate H.
Qed.

Lemma count_many a t u tl : line_count (a :: t :: u :: tl) = None.
Proof.
  destruct (line_count (a :: t :: u :: tl)) eqn:H; [| reflexivity].
  first_arg H a; discriminate H.
Qed.

Lemma parse_valid args n :
  line_count args = Some n -> n < bound -> parse_word args = nat_word n.
Proof.
  intros Hcount Hbound. rewrite bound_value in Hbound. apply below31 in Hbound.
  destruct args as [| a [| t [| u tl]]].
  - injection Hcount as <-. reflexivity.
  - rewrite count_one in Hcount. discriminate Hcount.
  - apply count_shape in Hcount as [-> [Hdigits ->]].
    destruct t as [| b t]; [discriminate Hdigits |].
    apply parse_digits; assumption.
  - rewrite count_many in Hcount. discriminate Hcount.
Qed.

Lemma parse_usage args : usage_error args -> parse_word args = I32.repr (-1).
Proof.
  intro Husage.
  destruct Husage as [| | value rest Hstart | number value rest Hnumber Hvalue _].
  - reflexivity.
  - reflexivity.
  - rewrite parse_two, scan_cons, digit_test.
    unfold count_start in Hstart.
    destruct (is_digit value); [discriminate | reflexivity].
  - destruct number as [| b number]; [discriminate |].
    cbn [app]. rewrite parse_two.
    change (b :: number ++ value :: rest) with ((b :: number) ++ value :: rest).
    apply scan_bad; assumption.
Qed.

(** * Linking *)

Section Linking.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}.

Lemma head_linked_shape (s : store_record) inst rr rw rc rb :
  linked s head_module inst (head_imports rr rw rc rb) ->
  exists exit parse copy head start,
    inst_funcs inst = [rr; rw; rc; rb; exit; parse; copy; head; start] /\
    lookup_N (s_funcs s) parse = Some (FC_func_native read_type inst parse_code) /\
    lookup_N (s_funcs s) copy = Some (FC_func_native write_type inst copy_code) /\
    lookup_N (s_funcs s) head = Some (FC_func_native read_type inst head_code).
Proof.
  intros [_ [imports [own [Hfuncs [Himports Hown]]]]].
  cbn [mod_imports mod_funcs head_module] in Himports, Hown.
  invert_forall2.
  cbn [imp_module imp_name] in *.
  match goal with
  | H1 : (exists _, _) /\ head_imports _ _ _ _ _ (byte_name "read_byte") ?a,
    H2 : (exists _, _) /\ head_imports _ _ _ _ _ (byte_name "write_byte") ?b,
    H3 : (exists _, _) /\ head_imports _ _ _ _ _ (byte_name "arg_count") ?c,
    H4 : (exists _, _) /\ head_imports _ _ _ _ _ (byte_name "arg_byte") ?d |- _ =>
      destruct H1 as [_ H1]; destruct H2 as [_ H2];
      destruct H3 as [_ H3]; destruct H4 as [_ H4];
      pose proof (proj1 (H1 eq_refl) eq_refl);
      pose proof (proj1 (proj2 (H2 eq_refl)) eq_refl);
      pose proof (proj1 (proj2 (proj2 (H3 eq_refl))) eq_refl);
      pose proof (proj2 (proj2 (proj2 (H4 eq_refl))) eq_refl); subst a b c d
  end.
  match goal with
  | Hp : exists _, _ /\ lookup_N _ ?p = Some (FC_func_native _ _ parse_code),
    Hc : exists _, _ /\ lookup_N _ ?c = Some (FC_func_native _ _ copy_code),
    Hh : exists _, _ /\ lookup_N _ ?h = Some (FC_func_native _ _ head_code),
    Hs : exists _, _ /\ lookup_N _ ?t = Some (FC_func_native _ _ start_code),
    Hf : (exists _, _) /\ head_imports _ _ _ _ _ (byte_name "exit") ?x |- _ =>
      destruct Hp as [tp [Htp Hp]]; cbn in Htp; injection Htp as <-;
      destruct Hc as [tc [Htc Hc]]; cbn in Htc; injection Htc as <-;
      destruct Hh as [th [Hth Hh]]; cbn in Hth; injection Hth as <-;
      exists x, p, c, h, t; split; [exact Hfuncs |]; split; [exact Hp |]; split; assumption
  end.
Qed.

Lemma head_export_head inst entry :
  exported head_module inst "head" entry ->
  lookup_N (inst_funcs inst) 7%N = Some entry.
Proof.
  intros [index [Hin Hlookup]].
  destruct Hin as [Heq | [Heq | []]].
  - injection Heq as <-. exact Hlookup.
  - vm_compute in Heq. discriminate.
Qed.

Lemma head_export_start inst entry :
  exported head_module inst "_start" entry ->
  lookup_N (inst_funcs inst) 8%N = Some entry.
Proof.
  intros [index [Hin Hlookup]].
  destruct Hin as [Heq | [Heq | []]].
  - vm_compute in Heq. discriminate.
  - injection Heq as <-. exact Hlookup.
Qed.

(* With head.exit's linking, head's exit import is root's exit and `_start`
   holds start_code. *)
Lemma head_exit_shape (s : store_record) inst rr rw rc rb re :
  linked s head_module inst (head_exit_imports rr rw rc rb re) ->
  exists parse copy head start,
    inst_funcs inst = [rr; rw; rc; rb; re; parse; copy; head; start] /\
    lookup_N (s_funcs s) start = Some (FC_func_native start_type inst start_code).
Proof.
  intros [_ [imports [own [Hfuncs [Himports Hown]]]]].
  cbn [mod_imports mod_funcs head_module] in Himports, Hown.
  invert_forall2.
  cbn [imp_module imp_name] in *.
  match goal with
  | H1 : (exists _, _) /\ head_exit_imports _ _ _ _ _ _ (byte_name "read_byte") ?a,
    H2 : (exists _, _) /\ head_exit_imports _ _ _ _ _ _ (byte_name "write_byte") ?b,
    H3 : (exists _, _) /\ head_exit_imports _ _ _ _ _ _ (byte_name "arg_count") ?c,
    H4 : (exists _, _) /\ head_exit_imports _ _ _ _ _ _ (byte_name "arg_byte") ?d,
    H5 : (exists _, _) /\ head_exit_imports _ _ _ _ _ _ (byte_name "exit") ?e |- _ =>
      destruct H1 as [_ [H1 _]]; destruct H2 as [_ [H2 _]];
      destruct H3 as [_ [H3 _]]; destruct H4 as [_ [H4 _]]; destruct H5 as [_ [_ H5]];
      pose proof (proj1 (H1 eq_refl) eq_refl);
      pose proof (proj1 (proj2 (H2 eq_refl)) eq_refl);
      pose proof (proj1 (proj2 (proj2 (H3 eq_refl))) eq_refl);
      pose proof (proj2 (proj2 (proj2 (H4 eq_refl))) eq_refl);
      pose proof (H5 eq_refl eq_refl); subst a b c d e
  end.
  match goal with
  | Hp : exists _, _ /\ lookup_N _ ?p = Some (FC_func_native _ _ parse_code),
    Hc : exists _, _ /\ lookup_N _ ?c = Some (FC_func_native _ _ copy_code),
    Hh : exists _, _ /\ lookup_N _ ?h = Some (FC_func_native _ _ head_code),
    Hs : exists _, _ /\ lookup_N _ ?t = Some (FC_func_native _ _ start_code) |- _ =>
      destruct Hs as [ts [Hts Hs]]; cbn in Hts; injection Hts as <-;
      exists p, c, h, t; split; [exact Hfuncs | exact Hs]
  end.
Qed.

(* root's witness store from Root.v, extended with head's functions at
   witness_at 0 to 3. head's exit import is root's exit. *)
Definition witness_head_inst :=
  Build_moduleinst [read_type; write_type; arg_byte_type; exit_type; start_type]
    [witness_read; witness_write; witness_count; witness_byte; witness_exit;
     witness_at 0; witness_at 1; witness_at 2; witness_at 3] [] [] [] [] [] [].

Definition witness_head_store : store_record :=
  witness_store_with
    [FC_func_native read_type witness_head_inst parse_code;
     FC_func_native write_type witness_head_inst copy_code;
     FC_func_native read_type witness_head_inst head_code;
     FC_func_native start_type witness_head_inst start_code].

Lemma head_is_linkable : head_linkable root_module head_module.
Proof.
  destruct witness_exports as [Hread [Hwrite [Hcount Hbyte]]].
  exists witness_head_store, witness_inst, witness_head_inst,
    witness_adapter_read, witness_adapter_write, witness_adapter_count, witness_adapter_byte,
    witness_read, witness_write, witness_count, witness_byte, (witness_at 2).
  split; [apply witness_linked |].
  split; [| split; [exact Hread | split; [exact Hwrite | split; [exact Hcount |
    split; [exact Hbyte |]]]]].
  - split; [reflexivity |].
    exists [witness_read; witness_write; witness_count; witness_byte; witness_exit],
      [witness_at 0; witness_at 1; witness_at 2; witness_at 3].
    split; [reflexivity |]. split.
    + repeat apply Forall2_cons; try apply Forall2_nil;
        (split; [eexists; reflexivity |]).
      1-5: intros _; repeat split; intro Hname;
        solve [reflexivity | vm_compute in Hname; discriminate].
    + repeat apply Forall2_cons; try apply Forall2_nil; eexists; split; reflexivity.
  - exists 7%N. split; [left; reflexivity | reflexivity].
Qed.

Lemma head_is_exit_linkable : head_exit_linkable root_module head_module.
Proof.
  destruct witness_exports as [Hread [Hwrite [Hcount Hbyte]]].
  exists witness_head_store, witness_inst, witness_head_inst,
    witness_adapter_read, witness_adapter_write, witness_adapter_count, witness_adapter_byte,
    witness_read, witness_write, witness_count, witness_byte, witness_exit, (witness_at 3).
  split; [apply witness_linked |].
  split; [| split; [exact Hread | split; [exact Hwrite | split; [exact Hcount |
    split; [exact Hbyte | split; [exact witness_exit_export |]]]]]].
  - split; [reflexivity |].
    exists [witness_read; witness_write; witness_count; witness_byte; witness_exit],
      [witness_at 0; witness_at 1; witness_at 2; witness_at 3].
    split; [reflexivity |]. split.
    + repeat apply Forall2_cons; try apply Forall2_nil;
        (split; [eexists; reflexivity |]); split.
      1-10: intros _; repeat split; intro Hname;
        solve [reflexivity | vm_compute in Hname; discriminate].
    + repeat apply Forall2_cons; try apply Forall2_nil; eexists; split; reflexivity.
  - exists 8%N. split; [right; left; reflexivity | reflexivity].
Qed.

End Linking.

(** * Execution *)

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Variables (stdin stdout : host_state -> list Byte.byte) (args : list (list Byte.byte))
  (ready : host_state * store_record -> Prop) (root_inst head_inst : moduleinst)
  (ar aw ac ab rr rw rc rb : funcaddr).
Hypothesis Hread_export : exported root_module root_inst "read_byte" rr.
Hypothesis Hwrite_export : exported root_module root_inst "write_byte" rw.
Hypothesis Hcount_export : exported root_module root_inst "arg_count" rc.
Hypothesis Hbyte_export : exported root_module root_inst "arg_byte" rb.
Hypothesis Hlinked : forall q, ready q ->
  head_linked root_module head_module root_inst head_inst ar aw ac ab rr rw rc rb q.
Hypothesis Hmodel : host_model stdin stdout args ar aw ac ab ready.
Hypothesis Haddr : addressable args.
Variables (exit_at parse_at copy_at head_at start_at : funcaddr).
Hypothesis Hfuncs :
  inst_funcs head_inst = [rr; rw; rc; rb; exit_at; parse_at; copy_at; head_at; start_at].

Lemma code_at q :
  ready q ->
  lookup_N (s_funcs (snd q)) parse_at = Some (FC_func_native read_type head_inst parse_code) /\
  lookup_N (s_funcs (snd q)) copy_at = Some (FC_func_native write_type head_inst copy_code) /\
  lookup_N (s_funcs (snd q)) head_at = Some (FC_func_native read_type head_inst head_code).
Proof.
  intro Hq. destruct (Hlinked q Hq) as [_ Hhead].
  destruct (head_linked_shape _ _ _ _ _ _ Hhead) as (x & p & c & h & t & Hf & Hp & Hc & Hh).
  rewrite Hfuncs in Hf.
  assert (Ep : p = parse_at) by congruence.
  assert (Ec : c = copy_at) by congruence.
  assert (Eh : h = head_at) by congruence.
  subst p c h. auto.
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

Lemma ne_then {k} (h : lholed k) q f a b stack rest P :
  runs q f (lfill h (run_code (word (wasm_bool (new a b)) :: stack) rest)) P ->
  runs q f (lfill h (run_code (word b :: word a :: stack) (relop ROI_ne :: rest))) P.
Proof. apply runs_then, lift_hole, relop_rule. Qed.

Lemma gtu_then {k} (h : lholed k) q f a b stack rest P :
  runs q f (lfill h (run_code (word (wasm_bool (gtu a b)) :: stack) rest)) P ->
  runs q f (lfill h (run_code (word b :: word a :: stack) (relop (ROI_gt SX_U) :: rest))) P.
Proof. apply runs_then, lift_hole, relop_rule. Qed.

Lemma and_then {k} (h : lholed k) q f a b stack rest P :
  runs q f (lfill h (run_code (word (I32.and a b) :: stack) rest)) P ->
  runs q f (lfill h (run_code (word b :: word a :: stack) (binop BOI_and :: rest))) P.
Proof. apply runs_then, lift_hole, binop_rule. reflexivity. Qed.

Lemma sub_then {k} (h : lholed k) q f a b stack rest P :
  runs q f (lfill h (run_code (word (I32.sub a b) :: stack) rest)) P ->
  runs q f (lfill h (run_code (word b :: word a :: stack) (binop BOI_sub :: rest))) P.
Proof. apply runs_then, lift_hole, binop_rule. reflexivity. Qed.

Lemma add_then {k} (h : lholed k) q f a b stack rest P :
  runs q f (lfill h (run_code (word (I32.add a b) :: stack) rest)) P ->
  runs q f (lfill h (run_code (word b :: word a :: stack) (binop BOI_add :: rest))) P.
Proof. apply runs_then, lift_hole, binop_rule. reflexivity. Qed.

Lemma mul_then {k} (h : lholed k) q f a b stack rest P :
  runs q f (lfill h (run_code (word (I32.mul a b) :: stack) rest)) P ->
  runs q f (lfill h (run_code (word b :: word a :: stack) (binop BOI_mul :: rest))) P.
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
  runs q (Build_frame locs' head_inst) (lfill h (run_code stack rest)) P ->
  runs q (Build_frame locs head_inst) (lfill h (run_code (v :: stack) (BI_local_set j :: rest))) P.
Proof.
  intros Hj Hlocs. apply runs_then, lift_hole.
  exact (set_rule q (Build_frame locs head_inst) stack j v rest locs' Hj Hlocs).
Qed.

Lemma tee_then {k} (h : lholed k) q locs j v stack rest locs' P :
  N.to_nat j < List.length locs ->
  locs' = seq.set_nth (VAL_num (VAL_int32 I32.zero)) locs (N.to_nat j) v ->
  runs q (Build_frame locs' head_inst) (lfill h (run_code (v :: stack) rest)) P ->
  runs q (Build_frame locs head_inst) (lfill h (run_code (v :: stack) (BI_local_tee j :: rest))) P.
Proof.
  intros Hj Hlocs. apply runs_then, lift_hole.
  exact (tee_rule q (Build_frame locs head_inst) stack j v rest locs' Hj Hlocs).
Qed.

Lemma select_then {k} (h : lholed k) q f a b (test : bool) stack rest P :
  runs q f (lfill h (run_code (word (if test then a else b) :: stack) rest)) P ->
  runs q f (lfill h (run_code (word (wasm_bool test) :: word b :: word a :: stack)
                          (BI_select None :: rest))) P.
Proof.
  intro H. eapply runs_then; [apply lift_hole, select_rule |]. destruct test; exact H.
Qed.

Lemma drop_then {k} (h : lholed k) q f v stack rest P :
  runs q f (lfill h (run_code stack rest)) P ->
  runs q f (lfill h (run_code (v :: stack) (BI_drop :: rest))) P.
Proof. apply runs_then, lift_hole, drop_rule. Qed.

Lemma br_if_then {k} (h : lholed k) q f (test : bool) i stack rest P :
  runs q f (lfill h (run_code stack (if test then BI_br i :: rest else rest))) P ->
  runs q f (lfill h (run_code (word (wasm_bool test) :: stack) (BI_br_if i :: rest))) P.
Proof. apply runs_then, lift_hole, br_if_rule. Qed.

(** Host calls *)

Lemma count_then {k} (h : lholed k) q f stack rest P :
  ready q -> f_inst f = head_inst ->
  (forall q', ready q' -> stdin (fst q') = stdin (fst q) -> stdout (fst q') = stdout (fst q) ->
     runs q' f (lfill h (run_code (word (count_word args) :: stack) rest)) P) ->
  runs q f (lfill h (run_code stack (BI_call 2%N :: rest))) P.
Proof.
  intros Hq Hf Hnext.
  destruct Hmodel as [_ [_ [Hcount _]]].
  destruct (Hcount q Hq) as [q' [Hq' [Hrun [Hin Hout]]]].
  eapply runs_then; [apply lift_hole | exact (Hnext q' Hq' Hin Hout)].
  change stack with (rev [] ++ stack) at 1.
  apply call_rule with (a := rc); [rewrite Hf, Hfuncs; reflexivity |].
  unfold at_code.
  exact (root_arg_count_forwards (snd q) root_inst ac ab rc (proj2 (root_at q Hq))
           Hcount_export (fst q) (fst q') (snd q') _ Hrun f).
Qed.

Lemma byte_then {k} (h : lholed k) q f index position stack rest P :
  ready q -> f_inst f = head_inst ->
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

Lemma read_end {k} (h : lholed k) q f stack rest P :
  ready q -> f_inst f = head_inst -> stdin (fst q) = [] ->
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
  ready q -> f_inst f = head_inst -> stdin (fst q) = c :: tail ->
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

Lemma write_then {k} (h : lholed k) q f c stack rest P :
  ready q -> f_inst f = head_inst ->
  (forall q', ready q' -> stdin (fst q') = stdin (fst q) ->
     stdout (fst q') = stdout (fst q) ++ [c] ->
     runs q' f (lfill h (run_code (word (wasm_bool false) :: stack) rest)) P) ->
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

(** parse's digit loop *)

Lemma digit_runs text : forall q n pos b k (h : lholed k),
  ready q ->
  (forall j, j <= List.length text ->
     arg_word args (I32.repr 1) (nat_word (pos + j)) =
     match nth_error text j with Some c => byte_word c | None => I32.repr (-1) end) ->
  runs q (Build_frame [word n; word (nat_word pos); b] head_inst)
    (lfill h (run_code [] [digit_loop; BI_unreachable]))
    (fun q' _ es' => ready q' /\ stdin (fst q') = stdin (fst q) /\
       stdout (fst q') = stdout (fst q) /\ returning es' (word (scan n text))).
Proof.
  induction text as [| c rest IH]; intros q n pos b k h Hq Hbytes;
    pose proof (Hbytes 0 (Nat.le_0_l _)) as H0; rewrite Nat.add_0_r in H0; cbn [nth_error] in H0;
    (eapply runs_then; [apply loop_rule |]); unfold digit_body;
    apply const_then; get;
    (apply byte_then; [exact Hq | reflexivity | intros q1 Hq1 Hin1 Hout1]).
  all: rewrite H0; put @tee_then; apply const_then; apply eq_then.
  - replace (eqw (I32.repr (-1)) (I32.repr (-1))) with true by reflexivity.
    apply if_enter. get. apply runs_now.
    split; [exact Hq1 | split; [exact Hin1 | split; [exact Hout1 |]]].
    eexists _, _. reflexivity.
  - rewrite byte_not_end. apply if_skip.
    get. apply const_then. apply sub_then.
    change (I32.sub (byte_word c) (I32.repr 48)) with (digit_word c).
    put @tee_then. apply const_then. apply gtu_then. rewrite digit_test.
    destruct (is_digit c) eqn:Hd; cbn [negb].
    + apply if_skip.
      apply const_then. get. apply const_then. apply mul_then. get. apply add_then.
      get. apply const_then. apply gtu_then. apply select_then.
      change (if gtu n (I32.repr 214748364) then I32.repr 2147483647
              else I32.add (I32.mul n (I32.repr 10)) (digit_word c))
        with (step n (digit_word c)).
      put @set_then. get. apply const_then. apply add_then. rewrite pos_succ.
      put @set_then.
      eapply runs_then; [apply loop_again |].
      eapply runs_weaken; [apply IH |].
      * exact Hq1.
      * intros j Hj. replace (S pos + j) with (pos + S j) by lia.
        exact (Hbytes (S j) ltac:(cbn; lia)).
      * intros q' f' es' [Hq' [Hin' [Hout' Hret]]].
        split; [exact Hq' | split; [congruence | split; [congruence |]]].
        rewrite scan_cons, digit_test, Hd. exact Hret.
    + apply if_enter. apply const_then. apply runs_now.
      split; [exact Hq1 | split; [exact Hin1 | split; [exact Hout1 |]]].
      rewrite scan_cons, digit_test, Hd. eexists _, _. reflexivity.
Qed.

(** parse *)

Lemma top_fill code : to_e_list code = lfill (LH_base [] []) (run_code [] code).
Proof. unfold run_code. cbn. rewrite List.app_nil_r. reflexivity. Qed.

Lemma text_bound : (Z.of_nat (List.length (count_text args)) < 4294967296)%Z.
Proof.
  unfold count_text. destruct (nth_error args 1) as [text |] eqn:Htext.
  - apply nth_error_In in Htext. apply below32.
    exact (proj1 (Forall_forall _ _) Haddr text Htext).
  - cbn. lia.
Qed.

Lemma count_bytes j :
  j <= List.length (count_text args) ->
  arg_word args (I32.repr 1) (nat_word (0 + j)) =
  match nth_error (count_text args) j with Some c => byte_word c | None => I32.repr (-1) end.
Proof.
  intro Hj. pose proof text_bound as Hb. cbn [Nat.add]. unfold arg_word.
  rewrite unsigned_nat by lia. change (Z.to_N (I32.unsigned (I32.repr 1))) with 1%N.
  rewrite <- nat_N_Z, N2Z.id. unfold arg_byte_result. change (N.to_nat 1) with 1.
  rewrite Nat2N.id. unfold count_text.
  destruct (nth_error args 1) as [text |]; [destruct (nth_error text j); reflexivity | destruct j; reflexivity].
Qed.

Definition zero_frame := Build_frame [word I32.zero; word I32.zero; word I32.zero] head_inst.

Lemma parse_body_runs q :
  ready q ->
  runs q zero_frame (to_e_list parse_body)
    (fun q' _ es' => ready q' /\ stdin (fst q') = stdin (fst q) /\
       stdout (fst q') = stdout (fst q) /\ returning es' (word (parse_word args))).
Proof.
  intro Hq. rewrite top_fill. unfold parse_body, prefix_check, zero_frame. cbn [app].
  apply count_then; [exact Hq | reflexivity | intros q1 Hq1 Hin1 Hout1].
  put @tee_then. apply const_then. apply eq_then.
  destruct (eqw (count_word args) (I32.repr 0)) eqn:E0.
  { apply if_enter. apply const_then. apply runs_now.
    split; [exact Hq1 | split; [exact Hin1 | split; [exact Hout1 |]]].
    unfold parse_word. rewrite E0. eexists _, _. reflexivity. }
  apply if_skip. get. apply const_then. apply eq_then.
  apply const_then. apply const_then.
  apply byte_then; [exact Hq1 | reflexivity | intros q2 Hq2 Hin2 Hout2].
  apply const_then. apply eq_then. apply and_then.
  apply const_then. apply const_then.
  apply byte_then; [exact Hq2 | reflexivity | intros q3 Hq3 Hin3 Hout3].
  apply const_then. apply eq_then. apply and_then.
  apply const_then. apply const_then.
  apply byte_then; [exact Hq3 | reflexivity | intros q4 Hq4 Hin4 Hout4].
  apply const_then. apply eq_then. apply and_then.
  apply const_then. apply const_then.
  apply byte_then; [exact Hq4 | reflexivity | intros q5 Hq5 Hin5 Hout5].
  apply const_then. apply ne_then. apply and_then.
  apply const_then. apply eq_then.
  match goal with |- context [wasm_bool (eqw ?x (I32.repr 0))] =>
    change x with (prefix_word args) end.
  destruct (eqw (prefix_word args) (I32.repr 0)) eqn:E1.
  { apply if_enter. apply const_then. apply runs_now.
    split; [exact Hq5 | split; [congruence | split; [congruence |]]].
    unfold parse_word. rewrite E0, E1. eexists _, _. reflexivity. }
  apply if_skip. apply const_then. put @set_then.
  change (word I32.zero) with (word (nat_word 0)) at 1.
  eapply runs_weaken; [apply (digit_runs (count_text args)) |].
  - exact Hq5.
  - exact count_bytes.
  - intros q' f' es' [Hq' [Hin' [Hout' Hret]]].
    split; [exact Hq' | split; [congruence | split; [congruence |]]].
    unfold parse_word. rewrite E0, E1. exact Hret.
Qed.

Lemma parse_runs q :
  ready q ->
  exists q', ready q' /\ stdin (fst q') = stdin (fst q) /\ stdout (fst q') = stdout (fst q) /\
    forall caller,
      reduce_trans (fst q, snd q, caller, invocation parse_at [])
                   (fst q', snd q', caller, [v_to_e (word (parse_word args))]).
Proof.
  intro Hq.
  destruct (parse_body_runs q Hq) as [q' [f' [es' [Hrun [Hq' [Hin [Hout Hret]]]]]]].
  exists q'. split; [exact Hq' | split; [exact Hin | split; [exact Hout |]]]. intro caller.
  eapply invoke_return with (defaults := [word I32.zero; word I32.zero; word I32.zero]).
  - exact (proj1 (code_at q Hq)).
  - reflexivity.
  - exact Hrun.
  - exact Hret.
Qed.

(** copy *)

Lemma br_if_skip {k} (h : lholed k) q f i stack rest P :
  runs q f (lfill h (run_code stack rest)) P ->
  runs q f (lfill h (run_code (word (wasm_bool false) :: stack) (BI_br_if i :: rest))) P.
Proof. exact (br_if_then h q f false i stack rest P). Qed.

Lemma br_if_take {k} (h : lholed k) q f i stack rest P :
  runs q f (lfill h (run_code stack (BI_br i :: rest))) P ->
  runs q f (lfill h (run_code (word (wasm_bool true) :: stack) (BI_br_if i :: rest))) P.
Proof. exact (br_if_then h q f true i stack rest P). Qed.

Lemma copy_loop_runs input : forall q m b k (h : lholed k),
  ready q -> stdin (fst q) = input -> (Z.of_nat m < 4294967296)%Z ->
  runs q (Build_frame [word (nat_word m); b] head_inst)
    (lfill (lh_compose h (block_hole [] 1 [])) (run_code [] [copy_loop; BI_unreachable]))
    (fun q' _ es' => ready q' /\ stdout (fst q') = stdout (fst q) ++ line_prefix m input /\
       es' = lfill h (run_code [word (I32.repr 0)] [])).
Proof.
  induction input as [| c tail IH]; intros q m b k h Hq Hin Hm;
    (eapply runs_then; [apply loop_rule |]); unfold copy_body;
    apply const_then; get; apply const_then; apply eq_then; rewrite eqw_zero by exact Hm;
    (destruct m as [| m]; cbn [Nat.eqb]).
  1, 3:
    apply br_if_take; eapply runs_then; [apply break_out |]; apply runs_now;
    split; [exact Hq | split; [cbn [line_prefix]; rewrite List.app_nil_r; reflexivity | reflexivity]].
  all: apply br_if_skip.
  - apply read_end; [exact Hq | reflexivity | exact Hin | intros q1 Hq1 Hin1 Hout1].
    put @tee_then. apply const_then. apply eq_then.
    replace (eqw (I32.repr (-1)) (I32.repr (-1))) with true by reflexivity.
    apply br_if_take. eapply runs_then; [apply break_out |]. apply runs_now.
    split; [exact Hq1 | split; [| reflexivity]].
    cbn [line_prefix]. rewrite List.app_nil_r. exact Hout1.
  - apply read_next with (c := c) (tail := tail);
      [exact Hq | reflexivity | exact Hin | intros q1 Hq1 Hin1 Hout1].
    put @tee_then. apply const_then. apply eq_then. rewrite byte_not_end.
    apply br_if_skip. apply drop_then.
    apply const_then. get. apply const_then. apply gtu_then. rewrite byte_small.
    apply br_if_skip. get.
    apply write_then; [exact Hq1 | reflexivity | intros q2 Hq2 Hin2 Hout2].
    apply br_if_skip. apply drop_then.
    get. get. apply const_then. apply eq_then. apply sub_then.
    rewrite count_down by exact Hm.
    put @set_then.
    eapply runs_then; [apply loop_again |].
    eapply runs_weaken; [apply IH |].
    + exact Hq2.
    + congruence.
    + destruct (Byte.eqb c Byte.x0a); lia.
    + intros q' f' es' [Hq' [Hout' Hes]].
      split; [exact Hq' | split; [| exact Hes]].
      rewrite Hout', Hout2, Hout1, <- List.app_assoc. reflexivity.
Qed.

Lemma copy_runs q m :
  ready q -> (Z.of_nat m < 4294967296)%Z ->
  exists q', ready q' /\ stdout (fst q') = stdout (fst q) ++ line_prefix m (stdin (fst q)) /\
    forall caller,
      reduce_trans (fst q, snd q, caller, invocation copy_at [word (nat_word m)])
                   (fst q', snd q', caller, [v_to_e (word (I32.repr 0))]).
Proof.
  intros Hq Hm.
  assert (Hbody : runs q (Build_frame [word (nat_word m); word I32.zero] head_inst)
    (to_e_list [BI_block result_block [copy_loop; BI_unreachable]])
    (fun q' _ es' => ready q' /\ stdout (fst q') = stdout (fst q) ++ line_prefix m (stdin (fst q)) /\
       es' = lfill (LH_base [] []) (run_code [word (I32.repr 0)] []))).
  { rewrite top_fill. eapply runs_then; [apply block_rule; reflexivity |].
    apply copy_loop_runs; [exact Hq | reflexivity | exact Hm]. }
  destruct Hbody as [q' [f' [es' [Hrun [Hq' [Hout ->]]]]]].
  exists q'. split; [exact Hq' | split; [exact Hout |]]. intro caller.
  eapply invoke_native with (args := [word (nat_word m)]) (defaults := [word I32.zero])
    (results := [word (I32.repr 0)]).
  - exact (proj1 (proj2 (code_at q Hq))).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact Hrun.
Qed.

(** head *)

Lemma call_then {k} (h : lholed k) q q' f i a args0 r stack rest P :
  lookup_N (inst_funcs (f_inst f)) i = Some a ->
  reduce_trans (at_code q f (invocation a args0)) (at_code q' f [v_to_e r]) ->
  runs q' f (lfill h (run_code (r :: stack) rest)) P ->
  runs q f (lfill h (run_code (rev args0 ++ stack) (BI_call i :: rest))) P.
Proof.
  intros Ha Hcall. apply runs_then, lift_hole.
  exact (call_rule q q' f stack args0 i a r rest Ha Hcall).
Qed.

Definition head_frame := Build_frame [word I32.zero] head_inst.

Lemma head_valid q n :
  ready q -> line_count args = Some n -> n < bound ->
  exists q',
    (forall caller,
       reduce_trans (fst q, snd q, caller, invocation head_at [])
                    (fst q', snd q', caller, [v_to_e (i32 0)])) /\
    stdout (fst q') = stdout (fst q) ++ line_prefix n (stdin (fst q)).
Proof.
  intros Hq Hcount Hn.
  pose proof (parse_valid args n Hcount Hn) as Hparse.
  rewrite bound_value in Hn. pose proof (below31 _ Hn) as Hn31.
  destruct (parse_runs q Hq) as [q1 [Hq1 [Hin1 [Hout1 Hcall1]]]].
  destruct (copy_runs q1 n Hq1 ltac:(lia)) as [q2 [Hq2 [Hout2 Hcall2]]].
  assert (Hbody : runs q head_frame (to_e_list head_body)
    (fun q' _ es' => q' = q2 /\ es' = v_to_e_list [word (I32.repr 0)])).
  { rewrite top_fill. unfold head_body, head_frame.
    eapply call_then with (args0 := []) (stack := []);
      [cbn [f_inst]; rewrite Hfuncs; reflexivity | apply Hcall1 |].
    rewrite Hparse. put @tee_then. apply const_then. apply eq_then.
    rewrite eqw_end by lia.
    eapply runs_then; [apply if_rule; reflexivity |].
    get.
    eapply call_then with (args0 := [word (nat_word n)]) (stack := []);
      [cbn [f_inst]; rewrite Hfuncs; reflexivity | apply Hcall2 |].
    eapply runs_then; [apply block_done; reflexivity |].
    apply runs_now. split; reflexivity. }
  destruct Hbody as [q' [f' [es' [Hrun [-> ->]]]]].
  exists q2. split.
  - intro caller.
    eapply invoke_native with (args := []) (defaults := [word I32.zero])
      (results := [word (I32.repr 0)]).
    + exact (proj2 (proj2 (code_at q Hq))).
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + exact Hrun.
  - rewrite Hout2, Hin1, Hout1. reflexivity.
Qed.

Lemma head_usage q :
  ready q -> usage_error args ->
  exists q',
    (forall caller,
       reduce_trans (fst q, snd q, caller, invocation head_at [])
                    (fst q', snd q', caller, [v_to_e (i32 1)])) /\
    stdout (fst q') = stdout (fst q).
Proof.
  intros Hq Husage.
  pose proof (parse_usage args Husage) as Hparse.
  destruct (parse_runs q Hq) as [q1 [Hq1 [Hin1 [Hout1 Hcall1]]]].
  assert (Hbody : runs q head_frame (to_e_list head_body)
    (fun q' _ es' => q' = q1 /\ es' = v_to_e_list [word (I32.repr 1)])).
  { rewrite top_fill. unfold head_body, head_frame.
    eapply call_then with (args0 := []) (stack := []);
      [cbn [f_inst]; rewrite Hfuncs; reflexivity | apply Hcall1 |].
    rewrite Hparse. put @tee_then. apply const_then. apply eq_then.
    replace (eqw (I32.repr (-1)) (I32.repr (-1))) with true by reflexivity.
    eapply runs_then; [apply if_rule; reflexivity |].
    apply const_then.
    eapply runs_then; [apply block_done; reflexivity |].
    apply runs_now. split; reflexivity. }
  destruct Hbody as [q' [f' [es' [Hrun [-> ->]]]]].
  exists q1. split.
  - intro caller.
    eapply invoke_native with (args := []) (defaults := [word I32.zero])
      (results := [word (I32.repr 1)]).
    + exact (proj2 (proj2 (code_at q Hq))).
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + exact Hrun.
  - exact Hout1.
Qed.

End Execution.

(** * The statement *)

Lemma head_stdin_proof {hfc : host_function_class} {memory : BlockUpdateMemory}
    (runtime : @host hfc memory) :
  @head_stdin hfc memory runtime root_module head_module.
Proof.
  intros stdin stdout args ready root_inst head_inst ar aw ac ab rr rw rc rb entry
    Hr Hw Hc Hb Hentry Hlinked Hmodel Haddr q Hq.
  destruct (Hlinked q Hq) as [_ Hhead].
  destruct (head_linked_shape _ _ _ _ _ _ Hhead) as (x & p & c & h & t & Hf & _).
  pose proof (head_export_head _ _ Hentry) as He. rewrite Hf in He. cbn in He.
  injection He as He. subst entry.
  split.
  - intros n Hcount Hn. eapply head_valid; eassumption.
  - intro Husage. eapply head_usage; eassumption.
Qed.

Theorem lines_accepted : HeadContract.lines root_bytes head_bytes.
Proof.
  exists root_module, head_module.
  split; [exact root_decodes | split; [exact head_decodes |]].
  intros hfc memory runtime. split; [exact head_is_linkable | exact (head_stdin_proof runtime)].
Qed.

Print Assumptions lines_accepted.

(** * head.exit *)

Lemma head_exit_proof {hfc : host_function_class} {memory : BlockUpdateMemory}
    (runtime : @host hfc memory) :
  @exits_with_status hfc memory runtime root_module head_module.
Proof.
  intros stdin stdout args ready root_inst head_inst ar aw ac ab rr rw rc rb re entry
    Hr Hw Hc Hb He Hentry Hlinked Hmodel Haddr q Hq failed Hfailed.
  (* head.exit's linking includes head.lines' linking. *)
  assert (Hlines : forall q, ready q ->
    head_linked root_module head_module root_inst head_inst ar aw ac ab rr rw rc rb q).
  { intros q0 Hq0. destruct (Hlinked q0 Hq0) as [Hroot Hhead]. split; [exact Hroot |].
    eapply linked_weaken; [| exact Hhead]. intros ? ? ? H. exact (proj1 H). }
  destruct (Hlinked q Hq) as [_ Hhead].
  destruct (head_exit_shape _ _ _ _ _ _ _ Hhead) as (p & c & h & t & Hf & Hstart).
  pose proof (head_export_start _ _ Hentry) as Ht. rewrite Hf in Ht. cbn in Ht.
  injection Ht as Ht. subst entry.
  assert (Hrun : lookup_N (inst_funcs head_inst) 7%N = Some h) by (rewrite Hf; reflexivity).
  assert (Hexit : lookup_N (inst_funcs head_inst) 4%N = Some re) by (rewrite Hf; reflexivity).
  destruct failed.
  - edestruct (head_usage stdin stdout args ready root_inst head_inst ar aw ac ab rr rw rc rb)
      as [q1 [Hcall Hout]]; try eassumption.
    exists q1. split; [rewrite Hout, List.app_nil_r; reflexivity |].
    intros q' final Hend Hend_run caller.
    exact (launch _ _ _ _ _ _ caller head_inst t h re 4%N 7%N 4%N (i32 1) final
      Hstart Hrun Hexit Hcall Hend Hend_run).
  - destruct Hfailed as [n [Hcount Hn]].
    edestruct (head_valid stdin stdout args ready root_inst head_inst ar aw ac ab rr rw rc rb)
      as [q1 [Hcall Hout]]; try eassumption.
    exists q1. split; [rewrite Hcount; exact Hout |].
    intros q' final Hend Hend_run caller.
    exact (launch _ _ _ _ _ _ caller head_inst t h re 4%N 7%N 4%N (i32 0) final
      Hstart Hrun Hexit Hcall Hend Hend_run).
Qed.

Theorem exit_status_accepted : HeadContract.exit_status root_bytes head_bytes.
Proof.
  exists root_module, head_module.
  split; [exact root_decodes | split; [exact head_decodes |]].
  intros hfc memory runtime. split; [exact head_is_exit_linkable | exact (head_exit_proof runtime)].
Qed.

Print Assumptions exit_status_accepted.
