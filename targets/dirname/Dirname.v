From Stdlib Require Import List NArith ZArith Lia Bool Strings.Byte Strings.String
  Relations.Relation_Operators.
From mathcomp Require ssrbool ssrnat seq.
From Wasm Require Import datatypes operations binary_format_parser opsem.
From RootIO Require Import ArtifactBytes Steps Root.
From Specs Require Import RootContract DirnameContract.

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
   4 parent, 5 emit, 6 dirname, 7 _start. *)

(* parent. Locals: 0 i, 1 keep, 2 pe, 3 b. *)
Definition keep_body := [
  BI_local_get 0%N; BI_local_get 1%N; relop ROI_ne;
  BI_if empty_block [BI_local_get 1%N; BI_local_set 2%N] [];
  BI_local_get 0%N; literal 1; binop BOI_add; BI_local_set 1%N].
Definition parent_body := [
  literal 0; BI_local_get 0%N; BI_call 2%N; BI_local_tee 3%N;
  literal (-1); relop ROI_eq;
  BI_if empty_block [BI_local_get 2%N; BI_return] [];
  BI_local_get 3%N; literal 47; relop ROI_ne;
  BI_if empty_block keep_body [];
  BI_local_get 0%N; literal 1; binop BOI_add; BI_local_set 0%N;
  BI_br 0%N].
Definition parent_loop := BI_loop empty_block parent_body.
Definition parent_code :=
  Build_module_func 1%N [word_type; word_type; word_type; word_type] [parent_loop; BI_unreachable].

(* emit. Locals: 0 n, 1 j. *)
Definition emit_body := [
  BI_local_get 1%N; BI_local_get 0%N; relop ROI_eq;
  BI_if empty_block [literal 10; BI_call 0%N; BI_drop; literal 0; BI_return] [];
  literal 0; BI_local_get 1%N; BI_call 2%N; BI_call 0%N; BI_drop;
  BI_local_get 1%N; literal 1; binop BOI_add; BI_local_set 1%N;
  BI_br 0%N].
Definition emit_loop := BI_loop empty_block emit_body.
Definition emit_code :=
  Build_module_func 0%N [word_type]
    [BI_local_get 0%N; literal 0; relop ROI_eq;
     BI_if empty_block [literal 46; BI_call 0%N; BI_drop] [];
     emit_loop; BI_unreachable].

Definition dirname_code := Build_module_func 1%N [] [BI_call 4%N; BI_call 5%N].
(* _start. Passes dirname's status to root.exit. *)
Definition start_code := Build_module_func 4%N [] [BI_call 6%N; BI_call 3%N].

Definition dirname_module :=
  Build_module [write_type; read_type; arg_byte_type; exit_type; start_type]
    [parent_code; emit_code; dirname_code; start_code]
    [] [] [] [] [] None
    [Build_module_import (byte_name "root") (byte_name "write_byte") (MID_func 0%N);
     Build_module_import (byte_name "root") (byte_name "arg_count") (MID_func 1%N);
     Build_module_import (byte_name "root") (byte_name "arg_byte") (MID_func 2%N);
     Build_module_import (byte_name "root") (byte_name "exit") (MID_func 3%N)]
    [Build_module_export (byte_name "_start") (MED_func 7%N)].

Lemma dirname_decodes : run_parse_module dirname_bytes = Some dirname_module.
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

(** * The pure model of parent *)

(* What parent has read so far, with trailing slashes stripped, and the
   parent text of it. *)
Definition stripped xs := rev (drop_leading_slashes (rev xs)).
Definition parent_of xs :=
  rev (drop_leading_slashes (drop_leading_nonslashes (drop_leading_slashes (rev xs)))).

Lemma drop_slashes_length l : List.length (drop_leading_slashes l) <= List.length l.
Proof.
  induction l as [| b l IH]; cbn; [lia |]. destruct (Byte.eqb b slash); cbn; lia.
Qed.

Lemma stripped_slash xs : stripped (xs ++ [slash]) = stripped xs.
Proof. unfold stripped. rewrite rev_app_distr. reflexivity. Qed.

Lemma parent_slash xs : parent_of (xs ++ [slash]) = parent_of xs.
Proof. unfold parent_of. rewrite rev_app_distr. reflexivity. Qed.

Lemma stripped_other xs b : Byte.eqb b slash = false -> stripped (xs ++ [b]) = xs ++ [b].
Proof.
  intro Hb. unfold stripped. rewrite rev_app_distr. cbn [rev app drop_leading_slashes].
  rewrite Hb. cbn [rev]. rewrite rev_involutive. reflexivity.
Qed.

Lemma parent_other xs b :
  Byte.eqb b slash = false ->
  parent_of (xs ++ [b]) =
    if Nat.eqb (List.length xs) (List.length (stripped xs)) then parent_of xs else stripped xs.
Proof.
  intro Hb. unfold parent_of, stripped. rewrite rev_app_distr. cbn [rev app].
  cbn [drop_leading_slashes]. rewrite Hb. cbn [drop_leading_nonslashes]. rewrite Hb.
  replace (List.length xs) with (List.length (rev xs)) by apply length_rev.
  destruct (rev xs) as [| c r]; [reflexivity |].
  cbn [drop_leading_slashes drop_leading_nonslashes].
  destruct (Byte.eqb c slash) eqn:Hc.
  - pose proof (drop_slashes_length r). cbn [drop_leading_slashes]. rewrite Hc, length_rev.
    cbn [List.length].
    destruct (Nat.eqb_spec (S (List.length r)) (List.length (drop_leading_slashes r))); [lia |].
    reflexivity.
  - rewrite length_rev, Nat.eqb_refl. cbn [drop_leading_nonslashes]. rewrite Hc. reflexivity.
Qed.

Lemma drop_slashes_suffix l : exists pre, l = pre ++ drop_leading_slashes l.
Proof.
  induction l as [| b l [pre IH]]; [exists []; reflexivity |]. cbn.
  destruct (Byte.eqb b slash); [exists (b :: pre); cbn; congruence | exists []; reflexivity].
Qed.

Lemma drop_nonslashes_suffix l : exists pre, l = pre ++ drop_leading_nonslashes l.
Proof.
  induction l as [| b l [pre IH]]; [exists []; reflexivity |]. cbn.
  destruct (Byte.eqb b slash); [exists []; reflexivity | exists (b :: pre); cbn; congruence].
Qed.

(* The parent text is a prefix of the name. *)
Lemma parent_prefix name : exists suffix, name = parent_of name ++ suffix.
Proof.
  unfold parent_of.
  destruct (drop_slashes_suffix (rev name)) as [p1 H1].
  destruct (drop_nonslashes_suffix (drop_leading_slashes (rev name))) as [p2 H2].
  destruct (drop_slashes_suffix (drop_leading_nonslashes (drop_leading_slashes (rev name))))
    as [p3 H3].
  exists (rev (p1 ++ p2 ++ p3)).
  rewrite <- rev_app_distr, <- !List.app_assoc, <- H3, <- H2, <- H1, rev_involutive.
  reflexivity.
Qed.

Lemma stem_parent name :
  dirname_stem name = if Nat.eqb (List.length (parent_of name)) 0 then [dot] else parent_of name.
Proof.
  unfold dirname_stem, parent_of.
  destruct (drop_leading_slashes (drop_leading_nonslashes (drop_leading_slashes (rev name))))
    as [| b l]; [reflexivity |].
  rewrite length_rev. reflexivity.
Qed.

(** * Words *)

Definition byte_word b := I32.repr (Z.of_N (Byte.to_N b)).
Definition nat_word n := I32.repr (Z.of_nat n).
Definition eqw a b := app_relop (Relop_i ROI_eq) (VAL_int32 a) (VAL_int32 b).
Definition new a b := app_relop (Relop_i ROI_ne) (VAL_int32 a) (VAL_int32 b).

Definition arg_word args index position :=
  I32.repr (arg_byte_result args (Z.to_N (I32.unsigned index)) (Z.to_N (I32.unsigned position))).

Lemma max_unsigned_value : I32.max_unsigned = 4294967295%Z.
Proof. reflexivity. Qed.

Lemma below32 n : n < Nat.pow 2 32 -> (Z.of_nat n < 4294967296)%Z.
Proof. intro H. apply Nat2Z.inj_lt in H. rewrite Nat2Z.inj_pow in H. exact H. Qed.

Lemma unsigned_nat n : (Z.of_nat n < 4294967296)%Z -> I32.unsigned (nat_word n) = Z.of_nat n.
Proof. intro H. apply I32.unsigned_repr. rewrite max_unsigned_value. lia. Qed.

Lemma eqw_nat m n :
  (Z.of_nat m < 4294967296)%Z -> (Z.of_nat n < 4294967296)%Z ->
  eqw (nat_word m) (nat_word n) = Nat.eqb m n.
Proof.
  intros Hm Hn. change (I32.eq (nat_word m) (nat_word n) = Nat.eqb m n). unfold I32.eq.
  rewrite !unsigned_nat by assumption.
  destruct (Coqlib.zeq (Z.of_nat m) (Z.of_nat n)); destruct (Nat.eqb_spec m n); lia.
Qed.

Lemma new_nat m n :
  (Z.of_nat m < 4294967296)%Z -> (Z.of_nat n < 4294967296)%Z ->
  new (nat_word m) (nat_word n) = negb (Nat.eqb m n).
Proof.
  intros Hm Hn. rewrite <- (eqw_nat m n Hm Hn). reflexivity.
Qed.

Lemma pos_succ p : I32.add (nat_word p) (I32.repr 1) = nat_word (S p).
Proof.
  unfold nat_word. rewrite I32.add_unsigned. apply I32.eqm_samerepr.
  rewrite Nat2Z.inj_succ. unfold Z.succ.
  apply I32.eqm_add; apply I32.eqm_unsigned_repr_l, I32.eqm_refl.
Qed.

Lemma byte_not_end b : eqw (byte_word b) (I32.repr (-1)) = false.
Proof. destruct b; reflexivity. Qed.

Lemma byte_slash b : new (byte_word b) (I32.repr 47) = negb (Byte.eqb b slash).
Proof. destruct b; reflexivity. Qed.

(* Byte j of argument 0 of [name], for any j up to its length. *)
Lemma name_byte name j :
  (Z.of_nat (List.length name) < 4294967296)%Z -> j <= List.length name ->
  arg_word [name] (I32.repr 0) (nat_word j) =
  match nth_error name j with Some c => byte_word c | None => I32.repr (-1) end.
Proof.
  intros Hb Hj. unfold arg_word.
  rewrite unsigned_nat by lia. change (Z.to_N (I32.unsigned (I32.repr 0))) with 0%N.
  rewrite <- nat_N_Z, N2Z.id. unfold arg_byte_result. rewrite Nat2N.id.
  cbn [N.to_nat nth_error]. destruct (nth_error name j); reflexivity.
Qed.

Lemma stripped_length xs : List.length (stripped xs) <= List.length xs.
Proof.
  unfold stripped. rewrite length_rev, <- (length_rev xs). apply drop_slashes_length.
Qed.

Lemma parent_length name : List.length (parent_of name) <= List.length name.
Proof.
  destruct (parent_prefix name) as [suffix Hs].
  rewrite Hs at 2. rewrite length_app. lia.
Qed.

Lemma slash_eqb c : Byte.eqb c slash = true -> c = slash.
Proof. destruct c; first [reflexivity | discriminate]. Qed.

(** * Linking *)

Section Linking.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}.

Lemma dirname_linked_shape (s : store_record) inst rw rc rb re :
  linked s dirname_module inst (dirname_imports rw rc rb re) ->
  exists parent emit dirname start,
    inst_funcs inst = [rw; rc; rb; re; parent; emit; dirname; start] /\
    lookup_N (s_funcs s) parent = Some (FC_func_native read_type inst parent_code) /\
    lookup_N (s_funcs s) emit = Some (FC_func_native write_type inst emit_code) /\
    lookup_N (s_funcs s) dirname = Some (FC_func_native read_type inst dirname_code) /\
    lookup_N (s_funcs s) start = Some (FC_func_native start_type inst start_code).
Proof.
  intros [_ [imports [own [Hfuncs [Himports Hown]]]]].
  cbn [mod_imports mod_funcs dirname_module] in Himports, Hown.
  invert_forall2.
  cbn [imp_module imp_name] in *.
  match goal with
  | H1 : (exists _, _) /\ dirname_imports _ _ _ _ _ (byte_name "write_byte") ?a,
    H2 : (exists _, _) /\ dirname_imports _ _ _ _ _ (byte_name "arg_count") ?b,
    H3 : (exists _, _) /\ dirname_imports _ _ _ _ _ (byte_name "arg_byte") ?c,
    H4 : (exists _, _) /\ dirname_imports _ _ _ _ _ (byte_name "exit") ?d |- _ =>
      destruct H1 as [_ H1]; destruct H2 as [_ H2];
      destruct H3 as [_ H3]; destruct H4 as [_ H4];
      pose proof (proj1 (H1 eq_refl) eq_refl);
      pose proof (proj1 (proj2 (H2 eq_refl)) eq_refl);
      pose proof (proj1 (proj2 (proj2 (H3 eq_refl))) eq_refl);
      pose proof (proj2 (proj2 (proj2 (H4 eq_refl))) eq_refl); subst a b c d
  end.
  match goal with
  | Hp : exists _, _ /\ lookup_N _ ?p = Some (FC_func_native _ _ parent_code),
    He : exists _, _ /\ lookup_N _ ?e = Some (FC_func_native _ _ emit_code),
    Hd : exists _, _ /\ lookup_N _ ?d = Some (FC_func_native _ _ dirname_code),
    Hs : exists _, _ /\ lookup_N _ ?t = Some (FC_func_native _ _ start_code) |- _ =>
      destruct Hp as [tp [Htp Hp]]; cbn in Htp; injection Htp as <-;
      destruct He as [te [Hte He]]; cbn in Hte; injection Hte as <-;
      destruct Hd as [td [Htd Hd]]; cbn in Htd; injection Htd as <-;
      destruct Hs as [ts [Hts Hs]]; cbn in Hts; injection Hts as <-;
      exists p, e, d, t; auto
  end.
Qed.

Lemma dirname_export_start inst entry :
  exported dirname_module inst "_start" entry ->
  lookup_N (inst_funcs inst) 7%N = Some entry.
Proof. intros [index [[Heq | []] Hlookup]]. injection Heq as <-. exact Hlookup. Qed.

(* root's witness store from Root.v, extended with dirname's functions at
   witness_at 0 to 3. *)
Definition witness_dirname_inst :=
  Build_moduleinst [write_type; read_type; arg_byte_type; exit_type; start_type]
    [witness_write; witness_count; witness_byte; witness_exit;
     witness_at 0; witness_at 1; witness_at 2; witness_at 3] [] [] [] [] [] [].

Definition witness_dirname_funcs :=
  [FC_func_native read_type witness_dirname_inst parent_code;
   FC_func_native write_type witness_dirname_inst emit_code;
   FC_func_native read_type witness_dirname_inst dirname_code;
   FC_func_native start_type witness_dirname_inst start_code].

Lemma dirname_is_linkable : dirname_linkable root_module dirname_module.
Proof.
  destruct witness_exports as [_ [Hwrite [Hcount Hbyte]]].
  exists (witness_store_with witness_dirname_funcs), witness_inst, witness_dirname_inst,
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
    + exact (witness_own_funcs (witness_store_with witness_dirname_funcs) _ eq_refl).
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

Variables (stdin stdout : host_state -> list Byte.byte) (name : list Byte.byte)
  (ready : host_state * store_record -> Prop) (root_inst dirname_inst : moduleinst)
  (ar aw ac ab rw rc rb re : funcaddr).
Hypothesis Hwrite_export : exported root_module root_inst "write_byte" rw.
Hypothesis Hbyte_export : exported root_module root_inst "arg_byte" rb.
Hypothesis Hlinked : forall q, ready q ->
  dirname_linked root_module dirname_module root_inst dirname_inst ar aw ac ab rw rc rb re q.
Hypothesis Hmodel : host_model stdin stdout [name] aw ac ab ready.
Hypothesis Hbound : (Z.of_nat (List.length name) < 4294967296)%Z.
Variables (parent_at emit_at dirname_at start_at : funcaddr).
Hypothesis Hfuncs :
  inst_funcs dirname_inst = [rw; rc; rb; re; parent_at; emit_at; dirname_at; start_at].

Lemma code_at q :
  ready q ->
  lookup_N (s_funcs (snd q)) parent_at = Some (FC_func_native read_type dirname_inst parent_code) /\
  lookup_N (s_funcs (snd q)) emit_at = Some (FC_func_native write_type dirname_inst emit_code) /\
  lookup_N (s_funcs (snd q)) dirname_at =
    Some (FC_func_native read_type dirname_inst dirname_code).
Proof.
  intro Hq. destruct (Hlinked q Hq) as [_ Hdirname].
  destruct (dirname_linked_shape _ _ _ _ _ _ Hdirname) as (p & e & d & t & Hf & Hp & He & Hd & _).
  rewrite Hfuncs in Hf.
  assert (Ep : p = parent_at) by congruence.
  assert (Ee : e = emit_at) by congruence.
  assert (Ed : d = dirname_at) by congruence.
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

Lemma ne_then {k} (h : lholed k) q f a b stack rest P :
  runs q f (lfill h (run_code (word (wasm_bool (new a b)) :: stack) rest)) P ->
  runs q f (lfill h (run_code (word b :: word a :: stack) (relop ROI_ne :: rest))) P.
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
  runs q (Build_frame locs' dirname_inst) (lfill h (run_code stack rest)) P ->
  runs q (Build_frame locs dirname_inst) (lfill h (run_code (v :: stack) (BI_local_set j :: rest))) P.
Proof.
  intros Hj Hlocs. apply runs_then, lift_hole.
  exact (set_rule q (Build_frame locs dirname_inst) stack j v rest locs' Hj Hlocs).
Qed.

Lemma tee_then {k} (h : lholed k) q locs j v stack rest locs' P :
  N.to_nat j < List.length locs ->
  locs' = seq.set_nth (VAL_num (VAL_int32 I32.zero)) locs (N.to_nat j) v ->
  runs q (Build_frame locs' dirname_inst) (lfill h (run_code (v :: stack) rest)) P ->
  runs q (Build_frame locs dirname_inst) (lfill h (run_code (v :: stack) (BI_local_tee j :: rest))) P.
Proof.
  intros Hj Hlocs. apply runs_then, lift_hole.
  exact (tee_rule q (Build_frame locs dirname_inst) stack j v rest locs' Hj Hlocs).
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
  ready q -> f_inst f = dirname_inst ->
  (forall q', ready q' -> stdin (fst q') = stdin (fst q) -> stdout (fst q') = stdout (fst q) ->
     runs q' f (lfill h (run_code (word (arg_word [name] index position) :: stack) rest)) P) ->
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
  ready q -> f_inst f = dirname_inst ->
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

Lemma top_fill code : to_e_list code = lfill (LH_base [] []) (run_code [] code).
Proof. unfold run_code. cbn. rewrite List.app_nil_r. reflexivity. Qed.

Lemma name_at xs c rest : name = xs ++ c :: rest ->
  arg_word [name] (I32.repr 0) (nat_word (List.length xs)) = byte_word c.
Proof.
  intro Hname. rewrite name_byte by (rewrite Hname, length_app in *; cbn in *; lia).
  rewrite Hname, nth_error_app2, Nat.sub_diag by lia. reflexivity.
Qed.

Lemma name_end : arg_word [name] (I32.repr 0) (nat_word (List.length name)) = I32.repr (-1).
Proof.
  rewrite name_byte by lia.
  destruct (nth_error name (List.length name)) eqn:H; [| reflexivity].
  assert (Hs : nth_error name (List.length name) <> None) by congruence.
  apply nth_error_Some in Hs. lia.
Qed.

(** parent's loop *)

Definition parent_frame i keep pe b :=
  Build_frame [word (nat_word i); word (nat_word keep); word (nat_word pe); b] dirname_inst.

Lemma parent_loop_runs rest : forall xs q i keep pe b k (h : lholed k),
  ready q -> name = xs ++ rest ->
  i = List.length xs -> keep = List.length (stripped xs) -> pe = List.length (parent_of xs) ->
  runs q (parent_frame i keep pe b) (lfill h (run_code [] [parent_loop; BI_unreachable]))
    (fun q' _ es' => ready q' /\ stdin (fst q') = stdin (fst q) /\
       stdout (fst q') = stdout (fst q) /\
       returning es' (word (nat_word (List.length (parent_of name))))).
Proof.
  induction rest as [| c rest IH]; intros xs q i keep pe b k h Hq Hname Hi Hkeep Hpe;
    (eapply runs_then; [apply loop_rule |]); unfold parent_body, parent_frame;
    apply const_then; get;
    (apply byte_then; [exact Hq | reflexivity | intros q1 Hq1 Hin1 Hout1]).
  - rewrite app_nil_r in Hname. subst xs i. rewrite name_end.
    put @tee_then. apply const_then. apply eq_then.
    replace (eqw (I32.repr (-1)) (I32.repr (-1))) with true by reflexivity.
    apply if_enter. get. apply runs_now.
    split; [exact Hq1 | split; [exact Hin1 | split; [exact Hout1 |]]].
    subst pe. eexists _, _. reflexivity.
  - assert (Hlen : List.length name = List.length xs + S (List.length rest))
      by (rewrite Hname, length_app; reflexivity).
    pose proof (stripped_length xs) as Hk.
    subst i. rewrite (name_at xs c rest Hname).
    put @tee_then. apply const_then. apply eq_then. rewrite byte_not_end.
    apply if_skip. get. apply const_then. apply ne_then. rewrite byte_slash.
    destruct (Byte.eqb c slash) eqn:Hc; cbn [negb].
    + apply slash_eqb in Hc. subst c.
      apply if_skip. get. apply const_then. apply add_then. rewrite pos_succ.
      put @set_then.
      eapply runs_then; [apply loop_again |].
      eapply runs_weaken; [apply (IH (xs ++ [slash])) |].
      * exact Hq1.
      * rewrite <- List.app_assoc. exact Hname.
      * rewrite length_app. cbn. lia.
      * rewrite stripped_slash. exact Hkeep.
      * rewrite parent_slash. exact Hpe.
      * intros q' f' es' [Hq' [Hin' [Hout' Hret]]].
        split; [exact Hq' | split; [congruence | split; [congruence | exact Hret]]].
    + apply if_enter. unfold keep_body. get. get. apply ne_then.
      rewrite new_nat by lia.
      destruct (Nat.eqb (List.length xs) keep) eqn:Hik; cbn [negb].
      * apply if_skip. get. apply const_then. apply add_then. rewrite pos_succ.
        put @set_then. apply if_leave.
        get. apply const_then. apply add_then. rewrite pos_succ.
        put @set_then.
        eapply runs_then; [apply loop_again |].
        eapply runs_weaken; [apply (IH (xs ++ [c])) |].
        -- exact Hq1.
        -- rewrite <- List.app_assoc. exact Hname.
        -- rewrite length_app. cbn. lia.
        -- rewrite stripped_other, length_app by exact Hc. cbn. lia.
        -- rewrite parent_other by exact Hc. rewrite <- Hkeep, Hik. exact Hpe.
        -- intros q' f' es' [Hq' [Hin' [Hout' Hret]]].
           split; [exact Hq' | split; [congruence | split; [congruence | exact Hret]]].
      * apply if_enter. get. put @set_then. apply if_leave.
        get. apply const_then. apply add_then. rewrite pos_succ.
        put @set_then. apply if_leave.
        get. apply const_then. apply add_then. rewrite pos_succ.
        put @set_then.
        eapply runs_then; [apply loop_again |].
        eapply runs_weaken; [apply (IH (xs ++ [c])) |].
        -- exact Hq1.
        -- rewrite <- List.app_assoc. exact Hname.
        -- rewrite length_app. cbn. lia.
        -- rewrite stripped_other, length_app by exact Hc. cbn. lia.
        -- rewrite parent_other by exact Hc. rewrite <- Hkeep, Hik. exact Hkeep.
        -- intros q' f' es' [Hq' [Hin' [Hout' Hret]]].
           split; [exact Hq' | split; [congruence | split; [congruence | exact Hret]]].
Qed.

Lemma parent_runs q :
  ready q ->
  exists q', ready q' /\ stdin (fst q') = stdin (fst q) /\ stdout (fst q') = stdout (fst q) /\
    forall caller,
      reduce_trans (fst q, snd q, caller, invocation parent_at [])
        (fst q', snd q', caller, [v_to_e (word (nat_word (List.length (parent_of name))))]).
Proof.
  intro Hq.
  assert (Hbody : runs q (parent_frame 0 0 0 (word I32.zero))
    (to_e_list [parent_loop; BI_unreachable])
    (fun q' _ es' => ready q' /\ stdin (fst q') = stdin (fst q) /\
       stdout (fst q') = stdout (fst q) /\
       returning es' (word (nat_word (List.length (parent_of name)))))).
  { rewrite top_fill. apply (parent_loop_runs name []); first [exact Hq | reflexivity]. }
  destruct Hbody as [q' [f' [es' [Hrun [Hq' [Hin [Hout Hret]]]]]]].
  exists q'. split; [exact Hq' | split; [exact Hin | split; [exact Hout |]]]. intro caller.
  eapply invoke_return with (args := []) (params := [])
    (defaults := [word I32.zero; word I32.zero; word I32.zero; word I32.zero]).
  - exact (proj1 (code_at q Hq)).
  - reflexivity.
  - reflexivity.
  - exact Hrun.
  - exact Hret.
Qed.

(** emit *)

Definition parent_len := List.length (parent_of name).
Definition emit_frame j := Build_frame [word (nat_word parent_len); word (nat_word j)] dirname_inst.

Lemma parent_bound : (Z.of_nat parent_len < 4294967296)%Z.
Proof. pose proof (parent_length name). unfold parent_len. lia. Qed.

Lemma emit_loop_runs rest : forall written q j k (h : lholed k),
  ready q -> parent_of name = written ++ rest -> j = List.length written ->
  runs q (emit_frame j) (lfill h (run_code [] [emit_loop; BI_unreachable]))
    (fun q' _ es' => ready q' /\ stdin (fst q') = stdin (fst q) /\
       stdout (fst q') = stdout (fst q) ++ rest ++ [lf] /\ returning es' (word (I32.repr 0))).
Proof.
  pose proof parent_bound as Hpb.
  induction rest as [| c rest IH]; intros written q j k h Hq Hparent Hj;
    (eapply runs_then; [apply loop_rule |]); unfold emit_body, emit_frame;
    get; get; apply eq_then.
  - assert (Hlen : parent_len = j)
      by (unfold parent_len; rewrite Hparent, app_nil_r; congruence).
    rewrite eqw_nat by lia. rewrite Hlen, Nat.eqb_refl.
    apply if_enter. apply const_then. change (I32.repr 10) with (byte_word lf).
    apply write_then; [exact Hq | reflexivity | intros q1 Hq1 Hin1 Hout1].
    apply drop_then. apply const_then. apply runs_now.
    split; [exact Hq1 | split; [exact Hin1 | split; [exact Hout1 |]]].
    eexists _, _. reflexivity.
  - assert (Hlen : parent_len = j + S (List.length rest))
      by (unfold parent_len; rewrite Hparent, length_app; cbn; lia).
    rewrite eqw_nat by lia.
    replace (Nat.eqb j parent_len) with false by (symmetry; apply Nat.eqb_neq; lia).
    apply if_skip. apply const_then. get.
    apply byte_then; [exact Hq | reflexivity | intros q1 Hq1 Hin1 Hout1].
    destruct (parent_prefix name) as [suffix Hsuffix].
    rewrite Hj, (name_at written c (rest ++ suffix))
      by (rewrite Hsuffix at 1; rewrite Hparent, <- List.app_assoc; reflexivity).
    apply write_then; [exact Hq1 | reflexivity | intros q2 Hq2 Hin2 Hout2].
    apply drop_then. get. apply const_then. apply add_then. rewrite pos_succ.
    put @set_then.
    eapply runs_then; [apply loop_again |].
    eapply runs_weaken; [apply (IH (written ++ [c])) |].
    + exact Hq2.
    + rewrite <- List.app_assoc. exact Hparent.
    + rewrite length_app. cbn. lia.
    + intros q' f' es' [Hq' [Hin' [Hout' Hret]]].
      split; [exact Hq' | split; [congruence | split; [| exact Hret]]].
      rewrite Hout', Hout2, Hout1, <- !List.app_assoc. reflexivity.
Qed.

Lemma emit_runs q :
  ready q ->
  exists q', ready q' /\ stdin (fst q') = stdin (fst q) /\
    stdout (fst q') = stdout (fst q) ++ dirname_output name /\
    forall caller,
      reduce_trans (fst q, snd q, caller, invocation emit_at [word (nat_word parent_len)])
        (fst q', snd q', caller, [v_to_e (word (I32.repr 0))]).
Proof.
  intro Hq. pose proof parent_bound as Hpb.
  assert (Hbody : runs q (Build_frame [word (nat_word parent_len); word I32.zero] dirname_inst)
    (to_e_list (modfunc_body emit_code))
    (fun q' _ es' => ready q' /\ stdin (fst q') = stdin (fst q) /\
       stdout (fst q') = stdout (fst q) ++ dirname_output name /\
       returning es' (word (I32.repr 0)))).
  { rewrite top_fill. cbn [modfunc_body emit_code].
    get. apply const_then. apply eq_then.
    change (eqw (nat_word parent_len) (I32.repr 0)) with (eqw (nat_word parent_len) (nat_word 0)).
    rewrite eqw_nat by lia.
    unfold dirname_output. rewrite stem_parent. fold parent_len.
    change (word I32.zero) with (word (nat_word 0)).
    destruct (Nat.eqb parent_len 0) eqn:Hzero.
    - apply if_enter. apply const_then. change (I32.repr 46) with (byte_word dot).
      apply write_then; [exact Hq | reflexivity | intros q1 Hq1 Hin1 Hout1].
      apply drop_then. apply if_leave.
      eapply runs_weaken; [apply (emit_loop_runs [] []) |].
      + exact Hq1.
      + apply Nat.eqb_eq in Hzero. apply length_zero_iff_nil in Hzero. exact Hzero.
      + reflexivity.
      + intros q' f' es' [Hq' [Hin' [Hout' Hret]]].
        split; [exact Hq' | split; [congruence | split; [| exact Hret]]].
        rewrite Hout', Hout1, <- List.app_assoc. reflexivity.
    - apply if_skip.
      eapply runs_weaken; [apply (emit_loop_runs (parent_of name) []) |].
      + exact Hq.
      + reflexivity.
      + reflexivity.
      + intros q' f' es' [Hq' [Hin' [Hout' Hret]]].
        split; [exact Hq' | split; [exact Hin' | split; [exact Hout' | exact Hret]]]. }
  destruct Hbody as [q' [f' [es' [Hrun [Hq' [Hin [Hout Hret]]]]]]].
  exists q'. split; [exact Hq' | split; [exact Hin | split; [exact Hout |]]]. intro caller.
  eapply invoke_return with (args := [word (nat_word parent_len)]) (params := [word_type])
    (defaults := [word I32.zero]).
  - exact (proj1 (proj2 (code_at q Hq))).
  - reflexivity.
  - reflexivity.
  - exact Hrun.
  - exact Hret.
Qed.

(** dirname *)

Lemma dirname_runs q :
  ready q ->
  exists q', stdin (fst q') = stdin (fst q) /\
    stdout (fst q') = stdout (fst q) ++ dirname_output name /\
    forall caller,
      reduce_trans (fst q, snd q, caller, invocation dirname_at [])
        (fst q', snd q', caller, [v_to_e (i32 (command_status false))]).
Proof.
  intro Hq.
  destruct (parent_runs q Hq) as [q1 [Hq1 [Hin1 [Hout1 Hcall1]]]].
  destruct (emit_runs q1 Hq1) as [q2 [Hq2 [Hin2 [Hout2 Hcall2]]]].
  assert (Hbody : runs q (Build_frame [] dirname_inst) (to_e_list (modfunc_body dirname_code))
    (fun q' _ es' => q' = q2 /\ es' = v_to_e_list [word (I32.repr 0)])).
  { rewrite top_fill. cbn [modfunc_body dirname_code].
    eapply call_then with (args0 := []) (stack := []);
      [cbn [f_inst]; rewrite Hfuncs; reflexivity | apply Hcall1 |].
    eapply call_then with (args0 := [word (nat_word parent_len)]) (stack := []);
      [cbn [f_inst]; rewrite Hfuncs; reflexivity | apply Hcall2 |].
    apply runs_now. split; reflexivity. }
  destruct Hbody as [q' [f' [es' [Hrun [-> ->]]]]].
  exists q2. split; [congruence | split; [rewrite Hout2, Hout1; reflexivity |]]. intro caller.
  eapply invoke_native with (args := []) (defaults := []) (results := [word (I32.repr 0)]).
  - exact (proj2 (proj2 (code_at q Hq))).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact Hrun.
Qed.

End Execution.

(** * The statement *)

Lemma dirname_parent_proof {hfc : host_function_class} {memory : BlockUpdateMemory}
    (runtime : @host hfc memory) :
  @dirname_parent hfc memory runtime root_module dirname_module.
Proof.
  intros stdin stdout name ready root_inst dirname_inst ar aw ac ab rw rc rb re entry
    Hw Hc Hb He Hentry Hlinked Hmodel _ Haddr q Hq.
  destruct (Hlinked q Hq) as [_ Hdirname].
  destruct (dirname_linked_shape _ _ _ _ _ _ Hdirname) as (p & e & d & t & Hf & _ & _ & _ & Hstart).
  pose proof (dirname_export_start _ _ Hentry) as Ht. rewrite Hf in Ht. cbn in Ht.
  injection Ht as Ht. subst entry.
  assert (Hbound : (Z.of_nat (List.length name) < 4294967296)%Z).
  { apply below32. inversion Haddr. assumption. }
  destruct (dirname_runs stdin stdout name ready root_inst dirname_inst ar aw ac ab rw rc rb re
              Hw Hb Hlinked Hmodel Hbound p e d t Hf q Hq) as [q1 [Hin [Hout Hcall]]].
  exists q1. split; [exact Hin | split; [exact Hout |]].
  intros q' final Hend Hend_run caller.
  exact (launch _ _ _ _ _ _ caller dirname_inst t d re 4%N 6%N 3%N _ final
    Hstart ltac:(rewrite Hf; reflexivity) ltac:(rewrite Hf; reflexivity) Hcall Hend Hend_run).
Qed.

Theorem parent_accepted : DirnameContract.parent root_bytes dirname_bytes.
Proof.
  exists root_module, dirname_module.
  split; [exact root_decodes | split; [exact dirname_decodes |]].
  intros hfc memory runtime. split; [exact dirname_is_linkable | exact (dirname_parent_proof runtime)].
Qed.

Print Assumptions parent_accepted.
