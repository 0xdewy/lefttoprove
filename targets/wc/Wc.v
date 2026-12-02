From Stdlib Require Import List NArith ZArith Lia Strings.Byte Strings.String
  Relations.Relation_Operators.
From mathcomp Require ssrbool ssrnat seq.
From Wasm Require Import datatypes operations binary_format_parser opsem.
From RootIO Require Import ArtifactBytes.
From RootIO Require Root.
From Specs Require RootContract.
From Specs Require Import WcContract.

Import ListNotations.
Local Open Scope list_scope.

(* Proof of the wc milestone: WcContract.accepted root_bytes wc_bytes.

   The command proof uses root's byte-read forwarding theorem. *)

Module I32 := Wasm_int.Int32.

(** * The decoded artifacts *)

Definition i32_type := T_num T_i32.
Definition literal n := BI_const_num (VAL_int32 (I32.repr n)).
Definition empty_block := BT_valtype None.
Definition relop op := BI_relop T_i32 (Relop_i op).
Definition binop op := BI_binop T_i32 (Binop_i op).

(* targets/wc/wc.wat. Locals of tally: 0 lines, 1 bytes, 2 last read. *)
Definition tally_loop_body := [
  BI_call 0%N; BI_local_set 2%N;
  BI_local_get 2%N; literal 255; relop (ROI_gt SX_U); BI_br_if 1%N;
  BI_local_get 0%N; BI_local_get 2%N; literal 10; relop ROI_eq; binop BOI_add;
  BI_local_set 0%N;
  BI_local_get 1%N; literal 1; binop BOI_add; BI_local_set 1%N;
  BI_br 0%N].
Definition tally_loop := BI_loop empty_block tally_loop_body.
Definition tally_tail :=
  [BI_local_get 0%N; BI_local_get 1%N; BI_local_get 2%N; literal (-1); relop ROI_ne].
Definition tally_type := Tf [] [i32_type; i32_type; i32_type].
Definition tally_code :=
  Build_module_func 3%N [i32_type; i32_type; i32_type]
    (BI_block empty_block [tally_loop] :: tally_tail).
Definition count_type := Tf [] [i32_type; i32_type].
Definition count_code := Build_module_func 4%N [] [BI_call 3%N; BI_drop].

Definition one_type := Tf [i32_type] [].
Definition emit_code :=
  Build_module_func 2%N []
    [BI_local_get 0%N; BI_call 1%N;
     BI_if empty_block [literal 1; BI_call 2%N; BI_unreachable] []].
Definition pad_loop_body :=
  [BI_local_get 0%N; literal 0; relop (ROI_le SX_S); BI_br_if 1%N;
   literal 32; BI_call 5%N;
   BI_local_get 0%N; literal 1; binop BOI_sub; BI_local_set 0%N;
   BI_br 0%N].
Definition pad_loop := BI_loop empty_block pad_loop_body.
Definition pad_code := Build_module_func 2%N [] [BI_block empty_block [pad_loop]].
Definition field_then :=
  [BI_local_get 0%N; literal 10; binop (BOI_div SX_U);
   BI_local_get 1%N; literal 1; binop BOI_sub; BI_call 7%N].
Definition field_else := [BI_local_get 1%N; literal 1; binop BOI_sub; BI_call 6%N].
Definition field_tail :=
  [BI_local_get 0%N; literal 10; binop (BOI_rem SX_U); literal 48; binop BOI_add;
   BI_call 5%N].
Definition field_type := Tf [i32_type; i32_type] [].
Definition field_code :=
  Build_module_func 5%N []
    (BI_local_get 0%N :: literal 10 :: relop (ROI_ge SX_U) ::
     BI_if empty_block field_then field_else :: field_tail).
(* Locals of report: 0 bytes, 1 status. *)
Definition report_body :=
  [BI_call 3%N; BI_local_set 1%N; BI_local_set 0%N; literal 7; BI_call 7%N;
   literal 32; BI_call 5%N;
   BI_local_get 0%N; literal 7; BI_call 7%N;
   literal 10; BI_call 5%N; BI_local_get 1%N].
Definition report_code := Build_module_func 0%N [i32_type; i32_type] report_body.
Definition start_code := Build_module_func 6%N [] [BI_call 8%N; BI_call 2%N].

Definition wc_module :=
  Build_module
    [Root.read_type; Root.write_type; one_type; tally_type; count_type; field_type; Tf [] []]
    [tally_code; count_code; emit_code; pad_code; field_code; report_code; start_code]
    [] [] [] [] [] None
    [Build_module_import (byte_name "root") (byte_name "read_byte") (MID_func 0%N);
     Build_module_import (byte_name "root") (byte_name "write_byte") (MID_func 1%N);
     Build_module_import (byte_name "root") (byte_name "exit") (MID_func 2%N)]
    [Build_module_export (byte_name "count") (MED_func 4%N);
     Build_module_export (byte_name "_start") (MED_func 9%N)].

Lemma wc_decodes : run_parse_module wc_bytes = Some wc_module.
Proof. vm_compute. reflexivity. Qed.


(** * Arithmetic facts *)

Definition num (v : I32.int) := VAL_num (VAL_int32 v).
Definition cnt (n : nat) := I32.repr (Z.of_nat n).
Definition byte_word (b : Byte.byte) := I32.repr (Z.of_N (Byte.to_N b)).
Definition newline (b : Byte.byte) : nat := if Byte.eqb Byte.x0a b then 1 else 0.

(* root's read_byte result: the next byte, or -1 at the end of input, or -2
   when reading past the last byte fails. *)
Definition read_val (input : list Byte.byte) (failed : bool) : Z :=
  match input with
  | [] => if failed then -2 else -1
  | b :: _ => Z.of_N (Byte.to_N b)
  end.

Lemma word_cnt n : word n = num (cnt n).
Proof. reflexivity. Qed.

Lemma cnt_N n : cnt n = I32.repr (Z.of_N (N.of_nat n)).
Proof. unfold cnt. now rewrite nat_N_Z. Qed.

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

Lemma byte_in_range b :
  wasm_bool (app_relop (Relop_i (ROI_gt SX_U)) (VAL_int32 (byte_word b)) (VAL_int32 (I32.repr 255)))
  = I32.zero.
Proof. destruct b; vm_compute; reflexivity. Qed.

Lemma end_out_of_range failed :
  wasm_bool (app_relop (Relop_i (ROI_gt SX_U)) (VAL_int32 (I32.repr (read_val [] failed)))
                       (VAL_int32 (I32.repr 255)))
  = I32.one.
Proof. destruct failed; vm_compute; reflexivity. Qed.

Lemma end_status failed :
  wasm_bool (app_relop (Relop_i ROI_ne) (VAL_int32 (I32.repr (read_val [] failed)))
                       (VAL_int32 (I32.repr (-1))))
  = wasm_bool failed.
Proof. destruct failed; vm_compute; reflexivity. Qed.

Lemma byte_is_newline b :
  app_relop (Relop_i ROI_eq) (VAL_int32 (byte_word b)) (VAL_int32 (I32.repr 10))
  = Byte.eqb Byte.x0a b.
Proof. destruct b; vm_compute; reflexivity. Qed.

Lemma counts_cons b rest :
  counts (b :: rest) = (newline b + fst (counts rest), S (snd (counts rest))).
Proof. unfold counts, newline. simpl. destruct (Byte.eqb Byte.x0a b); reflexivity. Qed.

Lemma counts_le input : fst (counts input) <= List.length input /\ snd (counts input) = List.length input.
Proof.
  unfold counts; simpl. split; [apply filter_length_le | reflexivity].
Qed.

Lemma max_unsigned_value : I32.max_unsigned = 4294967295%Z.
Proof. reflexivity. Qed.

Lemma unsigned_N n : (n < 4294967296)%N -> I32.unsigned (I32.repr (Z.of_N n)) = Z.of_N n.
Proof. intro H. apply I32.unsigned_repr. rewrite max_unsigned_value. lia. Qed.

Lemma signed_small c : (-1000 <= c <= 1000)%Z -> I32.signed (I32.repr c) = c.
Proof.
  intro H. apply I32.signed_repr.
  assert (I32.min_signed = (-2147483648)%Z) as -> by reflexivity.
  assert (I32.max_signed = 2147483647%Z) as -> by reflexivity. lia.
Qed.

Lemma ge_ten n : (n < 4294967296)%N ->
  app_relop (Relop_i (ROI_ge SX_U)) (VAL_int32 (I32.repr (Z.of_N n))) (VAL_int32 (I32.repr 10))
  = N.leb 10 n.
Proof.
  intro H. change (negb (I32.ltu (I32.repr (Z.of_N n)) (I32.repr 10)) = N.leb 10 n).
  unfold I32.ltu. rewrite unsigned_N by exact H.
  change (I32.unsigned (I32.repr 10)) with 10%Z.
  destruct (Coqlib.zlt _ _); destruct (N.leb_spec 10 n); simpl; first [reflexivity | lia].
Qed.

Lemma div_ten n : (n < 4294967296)%N ->
  app_binop (Binop_i (BOI_div SX_U)) (VAL_int32 (I32.repr (Z.of_N n))) (VAL_int32 (I32.repr 10))
  = Some (VAL_int32 (I32.repr (Z.of_N (n / 10)))).
Proof.
  intro H. change (option_map VAL_int32 (if I32.eq (I32.repr 10) I32.zero then None
    else Some (I32.divu (I32.repr (Z.of_N n)) (I32.repr 10)))
    = Some (VAL_int32 (I32.repr (Z.of_N (n / 10))))).
  simpl. unfold I32.divu. rewrite unsigned_N by exact H.
  change (I32.unsigned (I32.repr 10)) with 10%Z. now rewrite N2Z.inj_div.
Qed.

Lemma rem_ten n : (n < 4294967296)%N ->
  app_binop (Binop_i (BOI_rem SX_U)) (VAL_int32 (I32.repr (Z.of_N n))) (VAL_int32 (I32.repr 10))
  = Some (VAL_int32 (I32.repr (Z.of_N (n mod 10)))).
Proof.
  intro H. change (option_map VAL_int32 (if I32.eq (I32.repr 10) I32.zero then None
    else Some (I32.modu (I32.repr (Z.of_N n)) (I32.repr 10)))
    = Some (VAL_int32 (I32.repr (Z.of_N (n mod 10))))).
  simpl. unfold I32.modu. rewrite unsigned_N by exact H.
  change (I32.unsigned (I32.repr 10)) with 10%Z. now rewrite N2Z.inj_mod.
Qed.

Lemma sub_one c : (-1000 <= c <= 1000)%Z ->
  app_binop (Binop_i BOI_sub) (VAL_int32 (I32.repr c)) (VAL_int32 (I32.repr 1))
  = Some (VAL_int32 (I32.repr (c - 1))).
Proof.
  intro H. change (Some (VAL_int32 (I32.sub (I32.repr c) (I32.repr 1)))
    = Some (VAL_int32 (I32.repr (c - 1)))).
  rewrite I32.sub_signed, signed_small by exact H. reflexivity.
Qed.

Lemma le_zero_pos c : (0 < c <= 1000)%Z ->
  wasm_bool (app_relop (Relop_i (ROI_le SX_S)) (VAL_int32 (I32.repr c)) (VAL_int32 (I32.repr 0)))
  = I32.zero.
Proof.
  intro H. change (wasm_bool (negb (I32.lt (I32.repr 0) (I32.repr c))) = I32.zero).
  unfold I32.lt. rewrite (signed_small c) by lia. change (I32.signed (I32.repr 0)) with 0%Z.
  destruct (Coqlib.zlt _ _); [reflexivity | lia].
Qed.

Lemma le_zero_neg c : (-1000 <= c <= 0)%Z ->
  wasm_bool (app_relop (Relop_i (ROI_le SX_S)) (VAL_int32 (I32.repr c)) (VAL_int32 (I32.repr 0)))
  = I32.one.
Proof.
  intro H. change (wasm_bool (negb (I32.lt (I32.repr 0) (I32.repr c))) = I32.one).
  unfold I32.lt. rewrite (signed_small c) by lia. change (I32.signed (I32.repr 0)) with 0%Z.
  destruct (Coqlib.zlt _ _); [lia | reflexivity].
Qed.

Lemma digit_add d : (d < 10)%N ->
  I32.add (I32.repr (Z.of_N d)) (I32.repr 48) = byte_word (digit d).
Proof.
  intro H.
  assert (d = 0 \/ d = 1 \/ d = 2 \/ d = 3 \/ d = 4 \/ d = 5 \/ d = 6 \/ d = 7 \/ d = 8 \/ d = 9)%N
    as Hd by lia.
  repeat destruct Hd as [-> | Hd]; [..| subst d]; vm_compute; reflexivity.
Qed.

Lemma decimal_digits_cons fuel n :
  decimal_digits (S fuel) n =
  (if N.ltb n 10 then [] else decimal_digits fuel (N.div n 10)) ++ [digit (N.modulo n 10)].
Proof. reflexivity. Qed.

(* The report's padding, with the column count as an i32 difference. *)
Lemma field_text n :
  repeat Byte.x20 (Z.to_nat (7 - Z.of_nat (List.length (decimal_digits 10 (N.of_nat n)))))
    ++ decimal_digits 10 (N.of_nat n) = field 7 n.
Proof. unfold field, decimal_text. f_equal. f_equal. lia. Qed.


Lemma bool_nonzero : wasm_bool true <> Wasm_int.int_zero i32m.
Proof. intro Heq. apply (f_equal I32.unsigned) in Heq. discriminate. Qed.

(** * Lists and linking *)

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

Lemma set_nth_length {A} (d y : A) l n :
  n < List.length l -> List.length (seq.set_nth d l n y) = List.length l.
Proof.
  revert n; induction l as [| x l IH]; intros [| n] Hn; simpl in *; try lia; try reflexivity.
  rewrite IH by lia. reflexivity.
Qed.

Lemma set_nth_lookup {A} (d y : A) l n i :
  n < List.length l ->
  nth_error (seq.set_nth d l n y) i = if Nat.eqb i n then Some y else nth_error l i.
Proof.
  revert n i; induction l as [| x l IH]; intros [| n] [| i] Hn; simpl in *; try lia;
    try reflexivity.
  apply IH. lia.
Qed.

Lemma skipn_nth {A} (l : list A) i x :
  nth_error l i = Some x -> List.skipn i l = x :: List.skipn (S i) l.
Proof.
  revert i; induction l as [| y l IH]; intros [| i] H; simpl in *; try discriminate.
  - now injection H as ->.
  - now apply IH.
Qed.

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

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

Lemma v_to_e_list_app xs ys : v_to_e_list (xs ++ ys) = v_to_e_list xs ++ v_to_e_list ys.
Proof. unfold v_to_e_list. apply List.map_app. Qed.

Lemma v_to_e_list_snoc stack v :
  v_to_e_list (rev (v :: stack)) = v_to_e_list (rev stack) ++ [v_to_e v].
Proof. simpl. now rewrite v_to_e_list_app. Qed.

Lemma run_code_push stack v rest :
  run_code (v :: stack) rest = v_to_e_list (rev stack) ++ [v_to_e v] ++ to_e_list rest.
Proof. unfold run_code. rewrite v_to_e_list_snoc. now rewrite <- List.app_assoc. Qed.

(* One step of a short instruction sequence `es` on top of `stack`. *)
Lemma local_step q f stack top es rest q' f' out :
  reduce (fst q) (snd q) f (v_to_e_list (rev top) ++ to_e_list es) (fst q') (snd q') f'
    (v_to_e_list (rev out)) ->
  reduce_trans (at_code q f (run_code (top ++ stack) (es ++ rest)))
               (at_code q' f' (run_code (out ++ stack) rest)).
Proof.
  intro H. apply rt_step. unfold run_code.
  eapply r_label with (lh := LH_base (rev stack) (to_e_list rest)); [exact H | |].
  - simpl. rewrite rev_app_distr, v_to_e_list_app. unfold to_e_list. rewrite List.map_app.
    now rewrite <- !List.app_assoc.
  - simpl. rewrite rev_app_distr, v_to_e_list_app. now rewrite <- !List.app_assoc.
Qed.

Lemma get_rule q f stack j v rest :
  lookup_N (f_locs f) j = Some v ->
  reduce_trans (at_code q f (run_code stack (BI_local_get j :: rest)))
               (at_code q f (run_code (v :: stack) rest)).
Proof.
  intro Hj. apply (local_step q f stack [] [BI_local_get j] rest q f [v]).
  apply r_local_get; exact Hj.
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
  intros Hj Hlocs.
  apply (local_step q f stack [v] [BI_local_set j] rest q _ []).
  eapply r_local_set with (vd := VAL_num (VAL_int32 I32.zero));
    [reflexivity | exact (ssrbool.introT ssrnat.ltP Hj) | exact Hlocs].
Qed.

Lemma relop_rule q f stack a b op rest :
  reduce_trans (at_code q f (run_code (num b :: num a :: stack) (relop op :: rest)))
    (at_code q f (run_code (num (wasm_bool (app_relop (Relop_i op) (VAL_int32 a) (VAL_int32 b)))
                            :: stack) rest)).
Proof.
  apply (local_step q f stack [num b; num a] [relop op] rest q f [_]).
  apply r_simple, rs_relop. reflexivity.
Qed.

Lemma binop_rule q f stack a b op r rest :
  app_binop (Binop_i op) (VAL_int32 a) (VAL_int32 b) = Some (VAL_int32 r) ->
  reduce_trans (at_code q f (run_code (num b :: num a :: stack) (binop op :: rest)))
    (at_code q f (run_code (num r :: stack) rest)).
Proof.
  intro H.
  apply (local_step q f stack [num b; num a] [binop op] rest q f [num r]).
  apply r_simple. eapply rs_binop_success; [reflexivity | exact H].
Qed.

Lemma add_rule q f stack a b rest :
  reduce_trans (at_code q f (run_code (num b :: num a :: stack) (binop BOI_add :: rest)))
    (at_code q f (run_code (num (I32.add a b) :: stack) rest)).
Proof. apply binop_rule. reflexivity. Qed.

Lemma br_if_false_rule q f stack i rest :
  reduce_trans (at_code q f (run_code (num I32.zero :: stack) (BI_br_if i :: rest)))
               (at_code q f (run_code stack rest)).
Proof.
  apply (local_step q f stack [num I32.zero] [BI_br_if i] rest q f []).
  apply r_simple, rs_br_if_false. reflexivity.
Qed.

Lemma br_if_true_rule q f stack i rest :
  reduce_trans (at_code q f (run_code (num I32.one :: stack) (BI_br_if i :: rest)))
               (at_code q f (run_code stack (BI_br i :: rest))).
Proof.
  apply rt_step. unfold run_code at 1. rewrite v_to_e_list_snoc, <- List.app_assoc.
  eapply r_label with (lh := LH_base (rev stack) (to_e_list rest))
    (es := [v_to_e (num I32.one); AI_basic (BI_br_if i)]) (es' := [AI_basic (BI_br i)]).
  - apply r_simple, rs_br_if_true. discriminate.
  - reflexivity.
  - reflexivity.
Qed.

Lemma if_true_rule q f stack c b1 b2 rest :
  c <> Wasm_int.int_zero i32m ->
  reduce_trans (at_code q f (run_code (num c :: stack) (BI_if empty_block b1 b2 :: rest)))
               (at_code q f (run_code stack (BI_block empty_block b1 :: rest))).
Proof.
  intro Hc. apply rt_step. unfold run_code at 1. rewrite v_to_e_list_snoc, <- List.app_assoc.
  eapply r_label with (lh := LH_base (rev stack) (to_e_list rest))
    (es := [v_to_e (num c); AI_basic (BI_if empty_block b1 b2)])
    (es' := [AI_basic (BI_block empty_block b1)]).
  - apply r_simple, rs_if_true. exact Hc.
  - reflexivity.
  - reflexivity.
Qed.

Lemma if_false_rule q f stack b1 b2 rest :
  reduce_trans (at_code q f (run_code (num I32.zero :: stack) (BI_if empty_block b1 b2 :: rest)))
               (at_code q f (run_code stack (BI_block empty_block b2 :: rest))).
Proof.
  apply rt_step. unfold run_code at 1. rewrite v_to_e_list_snoc, <- List.app_assoc.
  eapply r_label with (lh := LH_base (rev stack) (to_e_list rest))
    (es := [v_to_e (num I32.zero); AI_basic (BI_if empty_block b1 b2)])
    (es' := [AI_basic (BI_block empty_block b2)]).
  - apply r_simple, rs_if_false. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(* A block with no parameters or results whose body runs to the end. *)
Lemma block_rule q q' f f' stack body rest :
  reduce_trans (at_code q f (to_e_list body)) (at_code q' f' []) ->
  reduce_trans (at_code q f (run_code stack (BI_block empty_block body :: rest)))
               (at_code q' f' (run_code stack rest)).
Proof.
  intro Hbody.
  set (hole := LH_rec (rev stack) 0 [] (LH_base [] []) (to_e_list rest) : lholed 1).
  eapply step_then.
  { eapply r_label with (lh := LH_base (rev stack) (to_e_list rest))
      (es := [AI_basic (BI_block empty_block body)]).
    - eapply r_block with (vs := []) (t1s := []) (t2s := []); reflexivity.
    - reflexivity.
    - reflexivity. }
  eapply rt_trans.
  { pose proof (lift_hole hole _ _ _ _ _ _ Hbody) as H.
    simpl in H. rewrite List.app_nil_r in H. exact H. }
  apply rt_step.
  eapply r_label with (lh := LH_base (rev stack) (to_e_list rest))
    (es := [AI_label 0 [] []]) (es' := []).
  - apply r_simple, rs_label_const. reflexivity.
  - reflexivity.
  - unfold run_code. reflexivity.
Qed.

Lemma call_rule q q' f stack i a args results rest :
  lookup_N (inst_funcs (f_inst f)) i = Some a ->
  reduce_trans (at_code q f (invocation a args)) (at_code q' f (v_to_e_list results)) ->
  reduce_trans (at_code q f (run_code (rev args ++ stack) (BI_call i :: rest)))
               (at_code q' f (run_code (rev results ++ stack) rest)).
Proof.
  intros Ha Hcall.
  eapply (step_then q f _ q f (v_to_e_list (rev stack) ++ invocation a args ++ to_e_list rest)).
  { eapply r_label with (lh := LH_base (rev stack ++ args) (to_e_list rest))
      (es := [AI_basic (BI_call i)]) (es' := [AI_invoke a]).
    - apply r_call; exact Ha.
    - unfold run_code. simpl. rewrite rev_app_distr, rev_involutive, !v_to_e_list_app.
      now rewrite <- !List.app_assoc.
    - unfold invocation. simpl. rewrite v_to_e_list_app. now rewrite <- !List.app_assoc. }
  pose proof (lift_hole (LH_base (rev stack) (to_e_list rest)) _ _ _ _ _ _ Hcall) as H.
  simpl in H.
  unfold run_code. rewrite rev_app_distr, rev_involutive, v_to_e_list_app, <- List.app_assoc.
  exact H.
Qed.

Lemma body_start q f code finish :
  reduce_trans (at_code q f (run_code [] code)) finish ->
  reduce_trans (at_code q f (to_e_list code)) finish.
Proof. exact (fun H => H). Qed.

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
Lemma invoke_native q q' caller a inst type_index locals code ts1 ts2 args defaults
    results final :
  lookup_N (s_funcs (snd q)) a =
    Some (FC_func_native (Tf ts1 ts2) inst (Build_module_func type_index locals code)) ->
  List.length args = List.length ts1 ->
  default_vals locals = Some defaults ->
  List.length results = List.length ts2 ->
  const_list (v_to_e_list results) = true ->
  reduce_trans (at_code q (Build_frame (args ++ defaults) inst) (to_e_list code))
               (at_code q' final (v_to_e_list results)) ->
  reduce_trans (at_code q caller (invocation a args))
               (at_code q' caller (v_to_e_list results)).
Proof.
  intros Hentry Hargs Hdefaults Hlength Hconst Hbody.
  eapply step_then.
  - eapply r_invoke_native with (vs := args) (ts1 := ts1) (ts2 := ts2) (ts := locals)
      (defaults := defaults) (n := List.length args); try reflexivity; try eassumption.
    symmetry; exact Hargs.
  - eapply rt_trans with (y := within_wrapper caller (List.length ts2)
        (at_code q' final (v_to_e_list results))).
    + exact (lift_into_wrapper caller (List.length ts2) _ _ Hbody).
    + cbn [within_wrapper at_code fst snd]. eapply step_then.
      * apply r_frame, r_simple, rs_label_const. exact Hconst.
      * apply rt_step, r_simple, rs_local_const.
        -- exact Hconst.
        -- unfold v_to_e_list. now rewrite List.length_map.
Qed.


(** * Linking facts *)

Lemma wc_own s inst resolve k func type :
  linked s wc_module inst resolve ->
  nth_error (mod_funcs wc_module) k = Some func ->
  lookup_N (mod_types wc_module) (modfunc_type func) = Some type ->
  exists a, lookup_N (inst_funcs inst) (N.of_nat (3 + k)) = Some a /\
    lookup_N (s_funcs s) a = Some (FC_func_native type inst func).
Proof.
  intros [_ [imports [own [Hfuncs [Himports Hown]]]]] Hfunc Htype.
  pose proof (Forall2_length Himports) as Hlen.
  change (3 = List.length imports) in Hlen.
  destruct (forall2_left _ _ _ k _ Hown Hfunc) as [a [Ha [type' [Htype' Hstore]]]].
  rewrite Htype in Htype'. injection Htype' as <-.
  exists a. split; [| exact Hstore].
  rewrite Hfuncs. unfold lookup_N. rewrite Nat2N.id, nth_error_app2 by (rewrite <- Hlen; lia).
  now rewrite <- Hlen, (Nat.add_comm 3 k), Nat.add_sub.
Qed.

Lemma wc_import s inst resolve i imp :
  linked s wc_module inst resolve ->
  nth_error (mod_imports wc_module) i = Some imp ->
  exists a, lookup_N (inst_funcs inst) (N.of_nat i) = Some a /\
    resolve (imp_module imp) (imp_name imp) a.
Proof.
  intros [_ [imports [own [Hfuncs [Himports _]]]]] Himp.
  destruct (forall2_left _ _ _ i _ Himports Himp) as [a [Ha [_ Hres]]].
  exists a. split; [| exact Hres].
  rewrite Hfuncs. exact (lookup_import _ _ i a Ha).
Qed.

(* Forget the stored function typing, keeping the resolver. *)
Lemma root_linked_forget s inst resolve :
  linked s Root.root_module inst resolve ->
  RootContract.linked s Root.root_module inst resolve.
Proof.
  intros [Htypes [imports [own [Hfuncs [Himports Hown]]]]].
  split; [exact Htypes |].
  exists imports, own. split; [exact Hfuncs | split; [| exact Hown]].
  clear Hfuncs.
  induction Himports as [| imp addr imps addrs [[index [ty [fn [Hdesc _]]]] Hresolve] _ IH].
  - constructor.
  - constructor; [| exact IH]. split; [now exists index | exact Hresolve].
Qed.

(** * Loops with one block around them *)

Definition exit_hole (tail : list administrative_instruction) : lholed 1 :=
  LH_rec [] 0 [] (LH_base [] []) tail.
Definition loop_hole body (tail : list administrative_instruction) : lholed 2 :=
  LH_rec [] 0 [] (LH_rec [] 0 [AI_basic (BI_loop empty_block body)] (LH_base [] []) []) tail.
Definition enter_loop body tail := lfill (exit_hole tail) [AI_basic (BI_loop empty_block body)].
Definition in_loop body tail es := lfill (loop_hole body tail) es.

Ltac fill_eq :=
  unfold enter_loop, in_loop, loop_hole, exit_hole, run_code; cbn;
  rewrite ?List.app_nil_r; reflexivity.

Lemma unroll q f body tail :
  reduce_trans (at_code q f (enter_loop body tail))
               (at_code q f (in_loop body tail (run_code [] body))).
Proof.
  apply rt_step.
  eapply r_label with (lh := exit_hole tail) (es := [AI_basic (BI_loop empty_block body)]).
  - eapply r_loop with (vs := []) (t1s := []) (t2s := []); fill_eq.
  - fill_eq.
  - fill_eq.
Qed.

Lemma repeat_loop q f body tail :
  reduce_trans (at_code q f (in_loop body tail (run_code [] [BI_br 0%N])))
               (at_code q f (enter_loop body tail)).
Proof.
  apply rt_step.
  eapply r_label with (lh := exit_hole tail).
  - apply r_simple.
    eapply rs_br with (vs := []) (lh := LH_base [] []) (i := 0); fill_eq.
  - fill_eq.
  - fill_eq.
Qed.

Lemma exit_loop q f body tail rest :
  reduce_trans (at_code q f (in_loop body tail (run_code [] (BI_br 1%N :: rest))))
               (at_code q f tail).
Proof.
  apply rt_step.
  eapply r_label with (lh := LH_base [] tail).
  - apply r_simple.
    eapply rs_br with (vs := []) (i := 1)
      (lh := LH_rec [] 0 [AI_basic (BI_loop empty_block body)]
               (LH_base [] (to_e_list rest ++ [])) []);
      fill_eq.
  - fill_eq.
  - fill_eq.
Qed.

Lemma enter_block q f body tail finish :
  reduce_trans (at_code q f (enter_loop body tail)) finish ->
  reduce_trans (at_code q f (to_e_list (BI_block empty_block [BI_loop empty_block body] :: [])
                              ++ tail)) finish.
Proof.
  apply step_then.
  eapply r_label with (lh := LH_base [] tail).
  - eapply r_block with (tb := empty_block) (vs := []) (t1s := []) (t2s := []); fill_eq.
  - fill_eq.
  - fill_eq.
Qed.

(** * wc's functions, for a host that keeps `ready` *)

Section Wc.
Context (stdin stdout : host_state -> list Byte.byte) (fails : bool) (ready : machine -> Prop).
Context (wc_inst : moduleinst) (resolve : name -> name -> funcaddr -> Prop) (rr : funcaddr).
Hypothesis wc_linked : forall q, ready q -> linked (snd q) wc_module wc_inst resolve.
Hypothesis read_link : lookup_N (inst_funcs wc_inst) 0%N = Some rr.
Hypothesis read_spec : forall q, ready q ->
  exists q', ready q' /\ stdin (fst q') = tl (stdin (fst q)) /\ stdout (fst q') = stdout (fst q) /\
    forall f, reduce_trans (at_code q f (invocation rr []))
      (at_code q' f [v_to_e (num (I32.repr (read_val (stdin (fst q)) fails)))]).

Lemma read_call q f stack rest :
  ready q -> f_inst f = wc_inst ->
  exists q', ready q' /\ stdin (fst q') = tl (stdin (fst q)) /\ stdout (fst q') = stdout (fst q) /\
    reduce_trans (at_code q f (run_code stack (BI_call 0%N :: rest)))
      (at_code q' f (run_code (num (I32.repr (read_val (stdin (fst q)) fails)) :: stack) rest)).
Proof.
  intros Hready Hinst.
  destruct (read_spec q Hready) as [q' [Hready' [Hin [Hout Hrun]]]].
  exists q'. do 3 (split; [assumption |]).
  apply (call_rule q q' f stack 0%N rr [] [num (I32.repr (read_val (stdin (fst q)) fails))] rest).
  - rewrite Hinst. exact read_link.
  - exact (Hrun f).
Qed.

Definition ttail := to_e_list tally_tail.
Definition tframe lines bytes last := Build_frame [num (cnt lines); num (cnt bytes); last] wc_inst.

Lemma tally_loop_runs input : forall q lines bytes last,
  ready q -> stdin (fst q) = input ->
  exists q', ready q' /\ stdin (fst q') = [] /\ stdout (fst q') = stdout (fst q) /\
    reduce_trans (at_code q (tframe lines bytes last) (enter_loop tally_loop_body ttail))
      (at_code q' (tframe (lines + fst (counts input)) (bytes + snd (counts input))
                          (num (I32.repr (read_val [] fails)))) ttail).
Proof.
  induction input as [| b rest IH]; intros q lines bytes last Hready Hin.
  - destruct (read_call q (tframe lines bytes last) [] (List.tl tally_loop_body) Hready eq_refl)
      as [q1 [Hready1 [Hin1 [Hout1 Hrun]]]].
    rewrite Hin in Hin1, Hrun. simpl List.tl in Hrun.
    exists q1. split; [exact Hready1 |]. split; [exact Hin1 |]. split; [exact Hout1 |].
    cbn [counts List.filter List.length fst snd]. rewrite !Nat.add_0_r.
    eapply rt_trans; [apply unroll |]. eapply rt_trans; [| apply exit_loop].
    apply lift_hole. unfold tally_loop_body, relop, literal.
    eapply rt_trans; [exact Hrun |].
    eapply rt_trans; [apply set_rule with (j := 2%N)
      (locs := [num (cnt lines); num (cnt bytes); num (I32.repr (read_val [] fails))]);
      [simpl; lia | reflexivity] |].
    eapply rt_trans; [apply get_rule with (j := 2%N); reflexivity |].
    eapply rt_trans; [apply const_rule |].
    eapply rt_trans; [apply relop_rule |].
    rewrite end_out_of_range.
    apply br_if_true_rule.
  - destruct (read_call q (tframe lines bytes last) [] (List.tl tally_loop_body) Hready eq_refl)
      as [q1 [Hready1 [Hin1 [Hout1 Hrun]]]].
    rewrite Hin in Hin1, Hrun. simpl List.tl in Hrun. simpl tl in Hin1.
    change (I32.repr (read_val (b :: rest) fails)) with (byte_word b) in Hrun.
    destruct (IH q1 (lines + newline b) (S bytes) (num (byte_word b)) Hready1 Hin1)
      as [q2 [Hready2 [Hin2 [Hout2 Hrun2]]]].
    exists q2. split; [exact Hready2 |]. split; [exact Hin2 |]. split; [congruence |].
    rewrite counts_cons. cbn [fst snd].
    replace (lines + (newline b + fst (counts rest))) with (lines + newline b + fst (counts rest))
      by lia.
    replace (bytes + S (snd (counts rest))) with (S bytes + snd (counts rest)) by lia.
    eapply rt_trans; [apply unroll |]. eapply rt_trans; [| exact Hrun2].
    eapply rt_trans; [| apply repeat_loop].
    apply lift_hole. unfold tally_loop_body, relop, binop, literal.
    eapply rt_trans; [exact Hrun |].
    eapply rt_trans; [apply set_rule with (j := 2%N)
      (locs := [num (cnt lines); num (cnt bytes); num (byte_word b)]);
      [simpl; lia | reflexivity] |].
    eapply rt_trans; [apply get_rule with (j := 2%N); reflexivity |].
    eapply rt_trans; [apply const_rule |].
    eapply rt_trans; [apply relop_rule |].
    rewrite byte_in_range.
    eapply rt_trans; [apply br_if_false_rule |].
    eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
    eapply rt_trans; [apply get_rule with (j := 2%N); reflexivity |].
    eapply rt_trans; [apply const_rule |].
    eapply rt_trans; [apply relop_rule |].
    rewrite byte_is_newline.
    eapply rt_trans; [apply add_rule |].
    rewrite cnt_newline.
    eapply rt_trans; [apply set_rule with (j := 0%N)
      (locs := [num (cnt (lines + newline b)); num (cnt bytes); num (byte_word b)]);
      [simpl; lia | reflexivity] |].
    eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
    eapply rt_trans; [apply const_rule |].
    eapply rt_trans; [apply add_rule |].
    change (I32.repr 1) with I32.one. rewrite cnt_succ.
    eapply rt_trans; [apply set_rule with (j := 1%N)
      (locs := [num (cnt (lines + newline b)); num (cnt (S bytes)); num (byte_word b)]);
      [simpl; lia | reflexivity] |].
    apply rt_refl.
Qed.

(* tally returns the line count, the byte count and whether the last read failed. *)
Lemma tally_call q f stack rest :
  ready q -> f_inst f = wc_inst ->
  exists q', ready q' /\ stdin (fst q') = [] /\ stdout (fst q') = stdout (fst q) /\
    reduce_trans (at_code q f (run_code stack (BI_call 3%N :: rest)))
      (at_code q' f (run_code (num (wasm_bool fails) :: num (cnt (snd (counts (stdin (fst q)))))
                               :: num (cnt (fst (counts (stdin (fst q))))) :: stack) rest)).
Proof.
  intros Hready Hinst.
  destruct (wc_own (snd q) wc_inst resolve 0 tally_code tally_type (wc_linked q Hready)
              eq_refl eq_refl) as [a [Ha Hfunc]].
  destruct (tally_loop_runs (stdin (fst q)) q 0 0 (num I32.zero) Hready eq_refl)
    as [q' [Hready' [Hin' [Hout' Hrun]]]].
  exists q'. split; [exact Hready' |]. split; [exact Hin' |]. split; [exact Hout' |].
  apply (call_rule q q' f stack 3%N a []
           [num (cnt (fst (counts (stdin (fst q))))); num (cnt (snd (counts (stdin (fst q)))));
            num (wasm_bool fails)] rest);
    [rewrite Hinst; exact Ha |].
  apply (invoke_native q q' f a wc_inst 3%N [i32_type; i32_type; i32_type]
           (BI_block empty_block [tally_loop] :: tally_tail) [] [i32_type; i32_type; i32_type]
           [] [num I32.zero; num I32.zero; num I32.zero]
           [num (cnt (fst (counts (stdin (fst q))))); num (cnt (snd (counts (stdin (fst q)))));
            num (wasm_bool fails)]
           (tframe (fst (counts (stdin (fst q)))) (snd (counts (stdin (fst q))))
                   (num (I32.repr (read_val [] fails)))));
    try reflexivity; [exact Hfunc |].
  apply (enter_block q _ tally_loop_body ttail).
  eapply rt_trans; [exact Hrun |].
  change ttail with (run_code [] tally_tail). unfold tally_tail, relop, literal.
  eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
  eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
  eapply rt_trans; [apply get_rule with (j := 2%N); reflexivity |].
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [apply relop_rule |].
  rewrite end_status.
  apply rt_refl.
Qed.

(* The count export. *)
Lemma count_runs q a :
  ready q -> lookup_N (inst_funcs wc_inst) 4%N = Some a ->
  exists q', forall f,
    reduce_trans (at_code q f (invocation a []))
      (at_code q' f (v_to_e_list [num (cnt (fst (counts (stdin (fst q)))));
                                  num (cnt (snd (counts (stdin (fst q)))))])).
Proof.
  intros Hready Hentry.
  destruct (wc_own (snd q) wc_inst resolve 1 count_code count_type (wc_linked q Hready)
              eq_refl eq_refl) as [a' [Ha Hfunc]].
  change (N.of_nat (3 + 1)) with 4%N in Ha. rewrite Hentry in Ha. injection Ha as <-.
  destruct (tally_call q (Build_frame [] wc_inst) [] [BI_drop] Hready eq_refl)
    as [q' [_ [_ [_ Hrun]]]].
  exists q'. intro f.
  apply (invoke_native q q' f a wc_inst 4%N [] [BI_call 3%N; BI_drop] [] [i32_type; i32_type]
           [] [] _ (Build_frame [] wc_inst));
    try reflexivity; [exact Hfunc |].
  apply body_start.
  eapply rt_trans; [exact Hrun |].
  apply (local_step q' _ [num (cnt (snd (counts (stdin (fst q)))));
                          num (cnt (fst (counts (stdin (fst q)))))]
           [num (wasm_bool fails)] [BI_drop] [] q' _ []).
  apply r_simple, rs_drop.
Qed.

Section Report.
Context (rw : funcaddr).
Hypothesis write_link : lookup_N (inst_funcs wc_inst) 1%N = Some rw.
Hypothesis write_spec : forall q b, ready q ->
  exists q', ready q' /\ stdin (fst q') = stdin (fst q) /\ stdout (fst q') = stdout (fst q) ++ [b] /\
    forall f, reduce_trans (at_code q f (invocation rw [num (byte_word b)]))
      (at_code q' f [v_to_e (num (I32.repr 0))]).

Lemma emit_call q f b stack rest :
  ready q -> f_inst f = wc_inst ->
  exists q', ready q' /\ stdin (fst q') = stdin (fst q) /\ stdout (fst q') = stdout (fst q) ++ [b] /\
    reduce_trans (at_code q f (run_code (num (byte_word b) :: stack) (BI_call 5%N :: rest)))
      (at_code q' f (run_code stack rest)).
Proof.
  intros Hready Hinst.
  destruct (wc_own (snd q) wc_inst resolve 2 emit_code one_type (wc_linked q Hready)
              eq_refl eq_refl) as [a [Ha Hfunc]].
  set (g := Build_frame [num (byte_word b)] wc_inst).
  destruct (write_spec q b Hready) as [q' [Hready' [Hin [Hout Hwrite]]]].
  exists q'. do 3 (split; [assumption |]).
  apply (call_rule q q' f stack 5%N a [num (byte_word b)] [] rest).
  - rewrite Hinst. exact Ha.
  - apply (invoke_native q q' f a wc_inst 2%N []
             [BI_local_get 0%N; BI_call 1%N;
              BI_if empty_block [literal 1; BI_call 2%N; BI_unreachable] []]
             [i32_type] [] [num (byte_word b)] [] [] g);
      try reflexivity; try exact Hfunc.
    apply body_start.
    eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
    eapply rt_trans.
    { apply (call_rule q q' g [] 1%N rw [num (byte_word b)] [num (I32.repr 0)]).
      - exact write_link.
      - exact (Hwrite g). }
    eapply rt_trans; [apply if_false_rule |].
    apply block_rule. apply rt_refl.
Qed.

Definition pframe c := Build_frame [num (I32.repr c)] wc_inst.

Lemma pad_loop_runs k : forall c q,
  Z.to_nat c = k -> (-1000 <= c <= 1000)%Z -> ready q ->
  exists q' c', ready q' /\ stdin (fst q') = stdin (fst q) /\
    stdout (fst q') = stdout (fst q) ++ repeat Byte.x20 k /\
    reduce_trans (at_code q (pframe c) (enter_loop pad_loop_body []))
                 (at_code q' (pframe c') []).
Proof.
  induction k as [| k IH]; intros c q Hk Hc Hready.
  - exists q, c. split; [exact Hready |]. split; [reflexivity |].
    split; [symmetry; apply List.app_nil_r |].
    eapply rt_trans; [apply unroll |]. eapply rt_trans; [| apply exit_loop].
    apply lift_hole. unfold pad_loop_body, relop, literal.
    eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
    eapply rt_trans; [apply const_rule |].
    eapply rt_trans; [apply relop_rule |].
    rewrite le_zero_neg by lia.
    apply br_if_true_rule.
  - destruct (emit_call q (pframe c) Byte.x20 []
                [BI_local_get 0%N; literal 1; binop BOI_sub; BI_local_set 0%N; BI_br 0%N]
                Hready eq_refl) as [q1 [Hready1 [Hin1 [Hout1 Hrun1]]]].
    destruct (IH (c - 1)%Z q1 ltac:(lia) ltac:(lia) Hready1)
      as [q2 [c2 [Hready2 [Hin2 [Hout2 Hrun2]]]]].
    exists q2, c2. split; [exact Hready2 |]. split; [congruence |].
    split; [rewrite Hout2, Hout1, <- List.app_assoc; reflexivity |].
    eapply rt_trans; [apply unroll |]. eapply rt_trans; [| exact Hrun2].
    eapply rt_trans; [| apply repeat_loop].
    apply lift_hole. unfold pad_loop_body, relop, binop, literal.
    eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
    eapply rt_trans; [apply const_rule |].
    eapply rt_trans; [apply relop_rule |].
    rewrite le_zero_pos by lia.
    eapply rt_trans; [apply br_if_false_rule |].
    eapply rt_trans; [apply const_rule |].
    eapply rt_trans; [exact Hrun1 |].
    eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
    eapply rt_trans; [apply const_rule |].
    eapply rt_trans; [apply binop_rule; apply sub_one; lia |].
    eapply rt_trans; [apply set_rule with (j := 0%N) (locs := [num (I32.repr (c - 1))]);
      [simpl; lia | reflexivity] |].
    apply rt_refl.
Qed.

Lemma pad_call q f c stack rest :
  ready q -> f_inst f = wc_inst -> (-1000 <= c <= 1000)%Z ->
  exists q', ready q' /\ stdin (fst q') = stdin (fst q) /\
    stdout (fst q') = stdout (fst q) ++ repeat Byte.x20 (Z.to_nat c) /\
    reduce_trans (at_code q f (run_code (num (I32.repr c) :: stack) (BI_call 6%N :: rest)))
      (at_code q' f (run_code stack rest)).
Proof.
  intros Hready Hinst Hc.
  destruct (wc_own (snd q) wc_inst resolve 3 pad_code one_type (wc_linked q Hready)
              eq_refl eq_refl) as [a [Ha Hfunc]].
  destruct (pad_loop_runs (Z.to_nat c) c q eq_refl Hc Hready)
    as [q' [c' [Hready' [Hin [Hout Hrun]]]]].
  exists q'. do 3 (split; [assumption |]).
  apply (call_rule q q' f stack 6%N a [num (I32.repr c)] [] rest); [rewrite Hinst; exact Ha |].
  apply (invoke_native q q' f a wc_inst 2%N [] [BI_block empty_block [pad_loop]] [i32_type] []
           [num (I32.repr c)] [] [] (pframe c'));
    try reflexivity; [exact Hfunc |].
  apply (enter_block q _ pad_loop_body []).
  exact Hrun.
Qed.

Lemma field_runs fuel : forall n w q f stack rest,
  ready q -> f_inst f = wc_inst ->
  (n < 10 ^ N.of_nat (S fuel))%N -> (n < 4294967296)%N ->
  (-100 + Z.of_nat fuel <= w <= 100)%Z ->
  exists q', ready q' /\ stdin (fst q') = stdin (fst q) /\
    stdout (fst q') = stdout (fst q) ++
      repeat Byte.x20 (Z.to_nat (w - Z.of_nat (List.length (decimal_digits (S fuel) n))))
      ++ decimal_digits (S fuel) n /\
    reduce_trans
      (at_code q f (run_code (num (I32.repr w) :: num (I32.repr (Z.of_N n)) :: stack)
                             (BI_call 7%N :: rest)))
      (at_code q' f (run_code stack rest)).
Proof.
  induction fuel as [| fuel IH]; intros n w q f stack rest Hready Hinst Hn Hn32 Hw;
  destruct (wc_own (snd q) wc_inst resolve 4 field_code field_type (wc_linked q Hready)
              eq_refl eq_refl) as [a [Ha Hfunc]];
  set (g := Build_frame [num (I32.repr (Z.of_N n)); num (I32.repr w)] wc_inst);
  assert (Hdigit : (N.modulo n 10 < 10)%N) by (apply N.mod_lt; lia);
  destruct (N.ltb_spec n 10) as [Hsmall | Hlarge].
  (* A single digit: pad to w - 1, then the digit. *)
  1, 3:
    destruct (pad_call q g (w - 1) [] [] Hready eq_refl ltac:(lia))
      as [q1 [Hready1 [Hin1 [Hout1 Hrun1]]]];
    destruct (emit_call q1 g (digit (N.modulo n 10)) [] [] Hready1 eq_refl)
      as [q2 [Hready2 [Hin2 [Hout2 Hrun2]]]];
    exists q2; split; [exact Hready2 |]; split; [congruence |];
    split; [rewrite Hout2, Hout1, decimal_digits_cons;
            replace (N.ltb n 10) with true by (symmetry; apply N.ltb_lt; lia);
            simpl List.length; rewrite <- List.app_assoc; reflexivity |];
    apply (call_rule q q2 f stack 7%N a [num (I32.repr (Z.of_N n)); num (I32.repr w)] [] rest);
    [rewrite Hinst; exact Ha |];
    apply (invoke_native q q2 f a wc_inst 5%N []
             (BI_local_get 0%N :: literal 10 :: relop (ROI_ge SX_U) ::
              BI_if empty_block field_then field_else :: field_tail)
             [i32_type; i32_type] [] [num (I32.repr (Z.of_N n)); num (I32.repr w)] [] [] g);
    try reflexivity; [exact Hfunc |];
    apply body_start; unfold literal, relop;
    eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |];
    eapply rt_trans; [apply const_rule |];
    eapply rt_trans; [apply relop_rule |];
    rewrite ge_ten by exact Hn32;
    replace (N.leb 10 n) with false by (symmetry; apply N.leb_gt; lia);
    eapply rt_trans; [apply if_false_rule |];
    eapply rt_trans;
    [apply block_rule; unfold field_else, literal, binop; apply body_start;
     eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |];
     eapply rt_trans; [apply const_rule |];
     eapply rt_trans; [apply binop_rule; apply sub_one; lia |];
     exact Hrun1 |];
    unfold field_tail, literal, binop;
    eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |];
    eapply rt_trans; [apply const_rule |];
    eapply rt_trans; [apply binop_rule; apply rem_ten; exact Hn32 |];
    eapply rt_trans; [apply const_rule |];
    eapply rt_trans; [apply add_rule |];
    rewrite digit_add by exact Hdigit;
    exact Hrun2.
  - (* fuel 0 leaves no room for a second digit. *)
    exfalso. simpl in Hn. lia.
  - (* More digits: the field of n / 10 one column narrower, then the last digit. *)
    assert (Hdiv : (N.div n 10 < 10 ^ N.of_nat (S fuel))%N).
    { apply N.Div0.div_lt_upper_bound. rewrite <- N.pow_succ_r'.
      rewrite Nat2N.inj_succ in Hn. exact Hn. }
    destruct (IH (N.div n 10) (w - 1)%Z q g [] [] Hready eq_refl Hdiv
                ltac:(apply (N.le_lt_trans _ n); [apply N.Div0.div_le_upper_bound; lia | exact Hn32])
                ltac:(lia))
      as [q1 [Hready1 [Hin1 [Hout1 Hrun1]]]].
    destruct (emit_call q1 g (digit (N.modulo n 10)) [] [] Hready1 eq_refl)
      as [q2 [Hready2 [Hin2 [Hout2 Hrun2]]]].
    exists q2. split; [exact Hready2 |]. split; [congruence |].
    split.
    { rewrite Hout2, Hout1, (decimal_digits_cons (S fuel) n).
      replace (N.ltb n 10) with false by (symmetry; apply N.ltb_ge; lia).
      rewrite List.length_app. simpl (List.length [_]).
      replace (w - 1 - Z.of_nat (List.length (decimal_digits (S fuel) (n / 10))))%Z
        with (w - Z.of_nat (List.length (decimal_digits (S fuel) (n / 10)) + 1))%Z by lia.
      rewrite !List.app_assoc. reflexivity. }
    apply (call_rule q q2 f stack 7%N a [num (I32.repr (Z.of_N n)); num (I32.repr w)] [] rest);
      [rewrite Hinst; exact Ha |].
    apply (invoke_native q q2 f a wc_inst 5%N []
             (BI_local_get 0%N :: literal 10 :: relop (ROI_ge SX_U) ::
              BI_if empty_block field_then field_else :: field_tail)
             [i32_type; i32_type] [] [num (I32.repr (Z.of_N n)); num (I32.repr w)] [] [] g);
      try reflexivity; [exact Hfunc |].
    apply body_start. unfold literal, relop.
    eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
    eapply rt_trans; [apply const_rule |].
    eapply rt_trans; [apply relop_rule |].
    rewrite ge_ten by exact Hn32.
    replace (N.leb 10 n) with true by (symmetry; apply N.leb_le; lia).
    eapply rt_trans; [apply if_true_rule; exact bool_nonzero |].
    eapply rt_trans.
    { apply block_rule. unfold field_then, literal, binop. apply body_start.
      eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
      eapply rt_trans; [apply const_rule |].
      eapply rt_trans; [apply binop_rule; apply div_ten; exact Hn32 |].
      eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
      eapply rt_trans; [apply const_rule |].
      eapply rt_trans; [apply binop_rule; apply sub_one; lia |].
      exact Hrun1. }
    unfold field_tail, literal, binop.
    eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
    eapply rt_trans; [apply const_rule |].
    eapply rt_trans; [apply binop_rule; apply rem_ten; exact Hn32 |].
    eapply rt_trans; [apply const_rule |].
    eapply rt_trans; [apply add_rule |].
    rewrite digit_add by exact Hdigit.
    exact Hrun2.
Qed.

Lemma bound_value : Z.of_nat bound = 4294967296%Z.
Proof. unfold bound. rewrite Nat2Z.inj_pow. reflexivity. Qed.

Lemma bound_N n : n < bound -> (N.of_nat n < 4294967296)%N.
Proof. intro H. apply Nat2Z.inj_lt in H. rewrite bound_value in H. lia. Qed.

Lemma field_report q f n stack rest :
  ready q -> f_inst f = wc_inst -> n < bound ->
  exists q', ready q' /\ stdin (fst q') = stdin (fst q) /\
    stdout (fst q') = stdout (fst q) ++ field 7 n /\
    reduce_trans (at_code q f (run_code (num (I32.repr 7) :: num (cnt n) :: stack)
                                        (BI_call 7%N :: rest)))
      (at_code q' f (run_code stack rest)).
Proof.
  intros Hready Hinst Hn. pose proof (bound_N n Hn) as Hn32.
  rewrite cnt_N, <- field_text.
  apply (field_runs 9 (N.of_nat n) 7 q f stack rest Hready Hinst); [| exact Hn32 | lia].
  apply N.lt_le_trans with 4294967296%N; [exact Hn32 |].
  change (10 ^ N.of_nat 10)%N with 10000000000%N. lia.
Qed.

(* report writes "%7d %7d\n" and returns whether the last read failed. *)
Lemma report_runs q :
  ready q -> List.length (stdin (fst q)) < bound ->
  exists a mid, lookup_N (inst_funcs wc_inst) 8%N = Some a /\ ready mid /\
    stdout (fst mid) = stdout (fst q) ++ report (stdin (fst q)) /\
    forall f, reduce_trans (at_code q f (invocation a []))
                           (at_code mid f [v_to_e (num (wasm_bool fails))]).
Proof.
  intros Hready Hlen.
  destruct (counts_le (stdin (fst q))) as [Hl Hb].
  destruct (wc_own (snd q) wc_inst resolve 5 report_code Root.read_type (wc_linked q Hready)
              eq_refl eq_refl) as [a [Ha Hfunc]].
  set (g1 := Build_frame [num (cnt (snd (counts (stdin (fst q))))); num (wasm_bool fails)] wc_inst).
  destruct (tally_call q (Build_frame [num I32.zero; num I32.zero] wc_inst) [] (List.tl report_body)
              Hready eq_refl) as [q1 [Hready1 [_ [Hout1 Hrun1]]]].
  destruct (field_report q1 g1 (fst (counts (stdin (fst q)))) []
              [literal 32; BI_call 5%N; BI_local_get 0%N; literal 7; BI_call 7%N;
               literal 10; BI_call 5%N; BI_local_get 1%N] Hready1 eq_refl (Nat.le_lt_trans _ _ _ Hl Hlen))
    as [q2 [Hready2 [_ [Hout2 Hrun2]]]].
  destruct (emit_call q2 g1 Byte.x20 []
              [BI_local_get 0%N; literal 7; BI_call 7%N; literal 10; BI_call 5%N; BI_local_get 1%N]
              Hready2 eq_refl) as [q3 [Hready3 [_ [Hout3 Hrun3]]]].
  destruct (field_report q3 g1 (snd (counts (stdin (fst q)))) []
              [literal 10; BI_call 5%N; BI_local_get 1%N] Hready3 eq_refl ltac:(rewrite Hb; exact Hlen))
    as [q4 [Hready4 [_ [Hout4 Hrun4]]]].
  destruct (emit_call q4 g1 Byte.x0a [] [BI_local_get 1%N] Hready4 eq_refl)
    as [q5 [Hready5 [_ [Hout5 Hrun5]]]].
  exists a, q5. split; [exact Ha |]. split; [exact Hready5 |].
  split; [rewrite Hout5, Hout4, Hout3, Hout2, Hout1; unfold report; now rewrite <- !List.app_assoc |].
  intro f.
  apply (invoke_native q q5 f a wc_inst 0%N [i32_type; i32_type] report_body [] [i32_type]
           [] [num I32.zero; num I32.zero] [num (wasm_bool fails)] g1);
    try reflexivity; [exact Hfunc |].
  apply body_start. simpl List.tl in Hrun1. unfold report_body, literal.
  eapply rt_trans; [exact Hrun1 |].
  eapply rt_trans; [apply set_rule with (j := 1%N)
    (locs := [num I32.zero; num (wasm_bool fails)]); [simpl; lia | reflexivity] |].
  eapply rt_trans; [apply set_rule with (j := 0%N)
    (locs := [num (cnt (snd (counts (stdin (fst q))))); num (wasm_bool fails)]);
    [simpl; lia | reflexivity] |].
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [exact Hrun2 |].
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [exact Hrun3 |].
  eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [exact Hrun4 |].
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [exact Hrun5 |].
  eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
  apply rt_refl.
Qed.

(* `_start` runs report and passes its status to the exit import. *)
Lemma start_runs q start re :
  ready q -> List.length (stdin (fst q)) < bound ->
  lookup_N (inst_funcs wc_inst) 2%N = Some re ->
  lookup_N (inst_funcs wc_inst) 9%N = Some start ->
  exists mid,
    stdout (fst mid) = stdout (fst q) ++ report (stdin (fst q)) /\
    forall q' final,
      RootContract.exit_end final ->
      (forall f, reduce_trans (fst mid, snd mid, f, invocation re [num (wasm_bool fails)])
                              (fst q', snd q', f, final)) ->
      forall f, reduce_trans (fst q, snd q, f, invocation start []) (fst q', snd q', f, final).
Proof.
  intros Hready Hlen Hre Hstart.
  destruct (report_runs q Hready Hlen) as [r [mid [Hr [_ [Hout Hrun]]]]].
  destruct (wc_own (snd q) wc_inst resolve 6 start_code (Tf [] []) (wc_linked q Hready)
              eq_refl eq_refl) as [a [Ha Hfunc]].
  change (N.of_nat (3 + 6)) with 9%N in Ha. rewrite Hstart in Ha. injection Ha as <-.
  exists mid. split; [exact Hout |].
  intros q' final Hend Hcall f.
  exact (Root.launch (fst q) (snd q) (fst mid) (snd mid) (fst q') (snd q') f wc_inst start r re
           6%N 8%N 2%N (num (wasm_bool fails)) final Hfunc Hr Hre Hrun Hend Hcall).
Qed.

End Report.
End Wc.
End Execution.

Lemma read_val_false input : read_val input false = next_read input.
Proof. destruct input; reflexivity. Qed.

Lemma status_value failed : i32 (RootContract.command_status failed) = num (wasm_bool failed).
Proof. destruct failed; reflexivity. Qed.

(** * Non-vacuity: a concrete store links both modules *)

Section Store.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}.

Definition wc_inst0 :=
  Build_moduleinst (mod_types wc_module)
    [Root.witness_read; Root.witness_write; Root.witness_exit; Root.witness_at 0;
     Root.witness_at 1; Root.witness_at 2; Root.witness_at 3; Root.witness_at 4;
     Root.witness_at 5; Root.witness_at 6]
    [] [] [] [] [] [].
Definition store0 : store_record :=
  Root.witness_store_with
    [FC_func_native tally_type wc_inst0 tally_code;
     FC_func_native count_type wc_inst0 count_code;
     FC_func_native one_type wc_inst0 emit_code;
     FC_func_native one_type wc_inst0 pad_code;
     FC_func_native field_type wc_inst0 field_code;
     FC_func_native Root.read_type wc_inst0 report_code;
     FC_func_native (Tf [] []) wc_inst0 start_code].

Lemma store0_root_linked :
  linked store0 Root.root_module Root.witness_inst
    (root_io_imports Root.witness_adapter_read Root.witness_adapter_write).
Proof.
  split; [reflexivity |].
  exists Root.witness_imports, Root.witness_own. split; [exact Root.witness_split |]. split.
  - eapply Forall2_impl; [| exact (Root.Forall2_and _ _ _ _
      (Root.witness_import_types store0 _ eq_refl) Root.witness_import_bindings)].
    intros import address [Htype [Hio _]]. split; [exact Htype |].
    intros Hm. exact (Hio Hm).
  - exact (Root.witness_own_funcs store0 _ eq_refl).
Qed.

Lemma store0_root_read_linked :
  linked store0 Root.root_module Root.witness_inst (root_imports Root.witness_adapter_read).
Proof.
  destruct store0_root_linked as [Htypes [imports [own [Hfuncs [Himports Hown]]]]].
  split; [exact Htypes |]. exists imports, own. split; [exact Hfuncs |]. split; [| exact Hown].
  eapply Forall2_impl; [| exact Himports].
  intros import address [Htype Hio]. split; [exact Htype |].
  intros Hm Hn. exact (proj1 (Hio Hm) Hn).
Qed.

(* wc's imports are bound to root's read_byte, write_byte and exit. *)
Lemma store0_wc_linked (resolve : name -> name -> funcaddr -> Prop) :
  resolve (byte_name "root") (byte_name "read_byte") Root.witness_read ->
  resolve (byte_name "root") (byte_name "write_byte") Root.witness_write ->
  resolve (byte_name "root") (byte_name "exit") Root.witness_exit ->
  linked store0 wc_module wc_inst0 resolve.
Proof.
  intros Hr Hw He.
  split; [reflexivity |].
  exists [Root.witness_read; Root.witness_write; Root.witness_exit],
    [Root.witness_at 0; Root.witness_at 1; Root.witness_at 2; Root.witness_at 3;
     Root.witness_at 4; Root.witness_at 5; Root.witness_at 6]. split; [reflexivity |]. split.
  - cbn [wc_module mod_imports].
    apply Forall2_cons; [split; [do 3 eexists; repeat split; reflexivity | exact Hr] |].
    apply Forall2_cons; [split; [do 3 eexists; repeat split; reflexivity | exact Hw] |].
    apply Forall2_cons; [split; [do 3 eexists; repeat split; reflexivity | exact He] |].
    apply Forall2_nil.
  - repeat (constructor; [eexists; split; reflexivity |]). constructor.
Qed.

Ltac names_differ :=
  first [reflexivity | match goal with H : _ = _ |- _ => solve [vm_compute in H; discriminate H] end].

Lemma artifacts_linkable : @linkable hfc memory Root.root_module wc_module.
Proof.
  exists store0, Root.witness_inst, wc_inst0, Root.witness_adapter_read, Root.witness_read,
    (Root.witness_at 1).
  split; [exact store0_root_read_linked |]. split.
  - apply store0_wc_linked; unfold wc_imports; intros; names_differ.
  - split; [exact (proj1 Root.witness_exports) |].
    exists 4%N. split; [left; reflexivity | split; reflexivity].
Qed.

Lemma artifacts_exit_linkable : @exit_linkable hfc memory Root.root_module wc_module.
Proof.
  exists store0, Root.witness_inst, wc_inst0, Root.witness_adapter_read,
    Root.witness_adapter_write, Root.witness_read, Root.witness_write, Root.witness_exit,
    (Root.witness_at 6).
  split; [exact store0_root_linked |]. split.
  - apply store0_wc_linked; unfold wc_exit_imports; intros Hm; repeat split; intros; names_differ.
  - split; [exact (proj1 Root.witness_exports) |].
    split; [exact (proj1 (proj2 Root.witness_exports)) |].
    split; [exact Root.witness_exit_export |].
    exists 9%N. split; [right; left; reflexivity | reflexivity].
Qed.

End Store.

Theorem count_accepted : WcContract.count root_bytes wc_bytes.
Proof.
  exists Root.root_module, wc_module.
  split; [exact Root.root_decodes |]. split; [exact wc_decodes |].
  intros hfc memory runtime. split; [apply artifacts_linkable |].
  intros stdin ready root_inst wc_inst adapter_read root_read entry
    Hhost Hlinked Hroot Hwc q f Hready _.
  assert (Hrr : lookup_N (inst_funcs wc_inst) 0%N = Some root_read).
  { destruct (wc_import _ _ _ 0 _ (proj2 (Hlinked q Hready)) eq_refl) as [a [Ha Hres]].
    rewrite (Hres eq_refl eq_refl) in Ha. exact Ha. }
  assert (Hentry : lookup_N (inst_funcs wc_inst) 4%N = Some entry).
  { destruct Hwc as [i [Hi Hli]]. simpl in Hi.
    destruct Hi as [Hi | [Hi | []]]; vm_compute in Hi; inversion Hi; subst; exact Hli. }
  assert (Hread : forall q0, ready q0 ->
    exists q1, ready q1 /\ stdin (fst q1) = tl (stdin (fst q0)) /\
      (fun _ : host_state => @nil Byte.byte) (fst q1) = (fun _ : host_state => @nil Byte.byte) (fst q0) /\
      forall g, reduce_trans (at_code q0 g (invocation root_read []))
        (at_code q1 g [v_to_e (num (I32.repr (read_val (stdin (fst q0)) false)))])).
  { intros q0 Hq0. destruct (Hhost q0 Hq0) as [q1 [Hq1 [Hin Hrun]]].
    exists q1. split; [exact Hq1 |]. split; [exact Hin |]. split; [reflexivity |].
    intro g. rewrite read_val_false.
    exact (Root.root_read_forwards_at (snd q0) root_inst (root_imports adapter_read) adapter_read
      root_read (root_linked_forget _ _ _ (proj1 (Hlinked q0 Hq0))) (fun _ H => H eq_refl eq_refl)
      Hroot (fst q0) (fst q1) (snd q1) (I32.repr (next_read (stdin (fst q0)))) Hrun g). }
  destruct (count_runs stdin (fun _ => []) false ready wc_inst (wc_imports root_read) root_read
              (fun q0 H => proj2 (Hlinked q0 H)) Hrr Hread q entry Hready Hentry) as [q' Hrun].
  exists q'. exact (Hrun f).
Qed.

Print Assumptions count_accepted.

(** * wc.exit *)

Theorem exit_status_accepted : WcContract.exit_status root_bytes wc_bytes.
Proof.
  exists Root.root_module, wc_module.
  split; [exact Root.root_decodes |]. split; [exact wc_decodes |].
  intros hfc memory runtime. split; [apply artifacts_exit_linkable |].
  intros stdin stdout read_fails ready root_inst wc_inst adapter_read adapter_write
    root_read root_write root_exit entry [Hreads Hwrites] Hlinked Hroot_r Hroot_w Hroot_e Hstart
    q Hready Hlen.
  pose proof (proj2 (Hlinked q Hready)) as Hwc.
  destruct (wc_import _ _ _ 0 _ Hwc eq_refl) as [a0 [Ha0 Hres0]].
  destruct (wc_import _ _ _ 1 _ Hwc eq_refl) as [a1 [Ha1 Hres1]].
  destruct (wc_import _ _ _ 2 _ Hwc eq_refl) as [a2 [Ha2 Hres2]].
  rewrite (proj1 (Hres0 eq_refl) eq_refl) in Ha0.
  rewrite (proj1 (proj2 (Hres1 eq_refl)) eq_refl) in Ha1.
  rewrite (proj2 (proj2 (Hres2 eq_refl)) eq_refl) in Ha2.
  assert (Hentry : lookup_N (inst_funcs wc_inst) 9%N = Some entry).
  { destruct Hstart as [i [Hi Hli]]. simpl in Hi.
    destruct Hi as [Hi | [Hi | []]]; vm_compute in Hi; inversion Hi; subst; exact Hli. }
  set (ready' := fun q0 : machine => ready q0 /\ read_fails (fst q0) = read_fails (fst q)).
  assert (Hread : forall q0, ready' q0 ->
    exists q1, ready' q1 /\ stdin (fst q1) = tl (stdin (fst q0)) /\ stdout (fst q1) = stdout (fst q0) /\
      forall g, reduce_trans (at_code q0 g (invocation root_read []))
        (at_code q1 g [v_to_e (num (I32.repr (read_val (stdin (fst q0)) (read_fails (fst q)))))])).
  { intros q0 [Hq0 Hf0]. destruct (Hreads q0 Hq0) as [q1 [Hq1 [Hin [Hf1 [Hout Hrun]]]]].
    exists q1. split; [split; [exact Hq1 | congruence] |]. split; [exact Hin |]. split; [exact Hout |].
    intro g. rewrite <- Hf0.
    exact (Root.root_read_forwards_at (snd q0) root_inst (root_io_imports adapter_read adapter_write)
      adapter_read root_read (root_linked_forget _ _ _ (proj1 (Hlinked q0 Hq0)))
      (fun _ H => proj1 (H eq_refl) eq_refl) Hroot_r (fst q0) (fst q1) (snd q1)
      (I32.repr (read_val (stdin (fst q0)) (read_fails (fst q0)))) Hrun g). }
  assert (Hwrite : forall q0 b, ready' q0 ->
    exists q1, ready' q1 /\ stdin (fst q1) = stdin (fst q0) /\ stdout (fst q1) = stdout (fst q0) ++ [b] /\
      forall g, reduce_trans (at_code q0 g (invocation root_write [num (byte_word b)]))
        (at_code q1 g [v_to_e (num (I32.repr 0))])).
  { intros q0 b [Hq0 Hf0]. destruct (Hwrites q0 b Hq0) as [q1 [Hq1 [Hin [Hf1 [Hout Hrun]]]]].
    exists q1. split; [split; [exact Hq1 | congruence] |]. split; [exact Hin |]. split; [exact Hout |].
    intro g.
    exact (Root.root_write_forwards (snd q0) root_inst adapter_read adapter_write root_write
      (root_linked_forget _ _ _ (proj1 (Hlinked q0 Hq0))) Hroot_w (fst q0) (fst q1) (snd q1)
      (byte_word b) (I32.repr 0) Hrun g). }
  destruct (start_runs stdin stdout (read_fails (fst q)) ready' wc_inst
              (wc_exit_imports root_read root_write root_exit) root_read
              (fun q0 H => proj2 (Hlinked q0 (proj1 H))) Ha0 Hread root_write Ha1 Hwrite
              q entry root_exit (conj Hready eq_refl) Hlen Ha2 Hentry) as [mid [Hout Hrest]].
  exists mid. split; [exact Hout |].
  intros q' final Hend Hcall f.
  apply (Hrest q' final Hend). intro g. rewrite <- status_value. exact (Hcall g).
Qed.

Print Assumptions exit_status_accepted.
