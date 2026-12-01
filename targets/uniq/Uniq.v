From Stdlib Require Import List NArith ZArith Lia Bool Strings.Byte Strings.String
  Relations.Relation_Operators.
From mathcomp Require ssrbool ssrnat seq.
From Wasm Require Import datatypes operations memory binary_format_parser opsem.
From RootIO Require Import ArtifactBytes.
From Specs Require Import UniqContract.

Import ListNotations.
Local Open Scope list_scope.

(* Proof of the uniq milestone: UniqContract.accepted root_bytes uniq_bytes.

   The generic step lemmas (lifting through labels and frames, local
   access, calls) follow targets/wc/Wc.v. They are copied here so this
   proof depends only on the uniq contract; they can move to a shared
   targets/root/Steps.v later. *)

Module I32 := Wasm_int.Int32.

(** * The decoded artifacts *)

Definition i32_type := T_num T_i32.
Definition literal n := BI_const_num (VAL_int32 (I32.repr n)).
Definition empty_block := BT_valtype None.
Definition relop op := BI_relop T_i32 (Relop_i op).
Definition binop op := BI_binop T_i32 (Binop_i op).
Definition at0 := {| memarg_offset := 0%N; memarg_align := 0%N |}.
Definition load8 := BI_load T_i32 (Some (Tp_i8, SX_U)) at0.
Definition store8 := BI_store T_i32 (Some Tp_i8) at0.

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

(* targets/uniq/uniq.wat. Functions: 0 read, 1 write, 2 fail (imports),
   3 emit, 4 flush, 5 end_line, 6 uniq. *)
Definition void_type := Tf [] [].
Definition one_type := Tf [i32_type] [].
Definition two_type := Tf [i32_type; i32_type] [].

Definition emit_code :=
  Build_module_func 3%N []
    [BI_local_get 0%N; BI_call 1%N;
     BI_if empty_block [BI_call 2%N; BI_unreachable] []].

(* Locals of flush: 0 len, 1 i. *)
Definition flush_loop_body := [
  BI_local_get 1%N; BI_local_get 0%N; relop ROI_eq; BI_br_if 1%N;
  BI_local_get 1%N; load8; BI_call 3%N;
  BI_local_get 1%N; literal 1; binop BOI_add; BI_local_set 1%N;
  BI_br 0%N].
Definition flush_loop := BI_loop empty_block flush_loop_body.
Definition flush_tail := [literal 10; BI_call 3%N].
Definition flush_code :=
  Build_module_func 3%N [i32_type] (BI_block empty_block [flush_loop] :: flush_tail).

(* Locals of end_line: 0 len, 1 repeat. *)
Definition end_line_code :=
  Build_module_func 4%N []
    [BI_local_get 1%N; BI_testop T_i32 TO_eqz;
     BI_if empty_block [BI_local_get 0%N; BI_call 4%N] []].

(* Locals of uniq: 0 byte, 1 len, 2 prev, 3 same. *)
Definition end_call := [
  BI_local_get 1%N; BI_local_get 3%N; BI_local_get 1%N; BI_local_get 2%N;
  relop ROI_eq; binop BOI_and; BI_call 5%N].
Definition lf_branch :=
  end_call ++
  [BI_local_get 1%N; BI_local_set 2%N;
   literal 0; BI_local_set 1%N;
   literal 1; BI_local_set 3%N].
Definition byte_branch := [
  BI_local_get 3%N; BI_local_get 1%N; BI_local_get 2%N; relop (ROI_lt SX_S);
  binop BOI_and;
  BI_local_get 1%N; load8; BI_local_get 0%N; relop ROI_eq; binop BOI_and;
  BI_local_set 3%N;
  BI_local_get 1%N; BI_local_get 0%N; store8;
  BI_local_get 1%N; literal 1; binop BOI_add; BI_local_set 1%N].
Definition main_loop_body := [
  BI_call 0%N; BI_local_set 0%N;
  BI_local_get 0%N; literal (-1); relop ROI_eq; BI_br_if 2%N;
  BI_local_get 0%N; literal 255; relop (ROI_gt SX_U); BI_br_if 1%N;
  BI_local_get 0%N; literal 10; relop ROI_eq;
  BI_if empty_block lf_branch byte_branch;
  BI_br 0%N].
Definition main_loop := BI_loop empty_block main_loop_body.
Definition main_tail := [BI_local_get 1%N; BI_if empty_block end_call []].
Definition uniq_code :=
  Build_module_func 2%N [i32_type; i32_type; i32_type; i32_type]
    ([literal (-1); BI_local_set 2%N; literal 1; BI_local_set 3%N;
      BI_block empty_block [BI_block empty_block [main_loop]; BI_unreachable]]
     ++ main_tail).

Definition uniq_module :=
  Build_module
    [read_type; write_type; void_type; one_type; two_type]
    [emit_code; flush_code; end_line_code; uniq_code]
    [] [Build_module_mem (Build_limits 16%N None)] [] [] [] None
    [Build_module_import (byte_name "root") (byte_name "read_byte") (MID_func 0%N);
     Build_module_import (byte_name "root") (byte_name "write_byte") (MID_func 1%N);
     Build_module_import (byte_name "root_host") (byte_name "fail") (MID_func 2%N)]
    [Build_module_export (byte_name "uniq") (MED_func 6%N);
     Build_module_export (byte_name "_start") (MED_func 6%N)].

Lemma root_decodes : run_parse_module root_bytes = Some root_module.
Proof. vm_compute. reflexivity. Qed.

Lemma uniq_decodes : run_parse_module uniq_bytes = Some uniq_module.
Proof. vm_compute. reflexivity. Qed.

(** * Arithmetic facts *)

Definition num (v : I32.int) := VAL_num (VAL_int32 v).
Definition cnt (n : nat) := I32.repr (Z.of_nat n).
Definition byte_word (b : Byte.byte) := I32.repr (Z.of_N (Byte.to_N b)).

(* Line lengths and buffer offsets stay far below 2^31. *)
Definition small (n : nat) := (Z.of_nat n < 1048576)%Z.

Lemma bound_value : Z.of_nat line_bound = 1048576%Z.
Proof. unfold line_bound. rewrite Nat2Z.inj_pow. reflexivity. Qed.

Lemma small_bound n : n < line_bound -> small n.
Proof. unfold small. pose proof bound_value. lia. Qed.

Lemma word_cnt n : word (Z.of_nat n) = num (cnt n).
Proof. reflexivity. Qed.

Lemma cnt_succ n : I32.add (cnt n) I32.one = cnt (S n).
Proof.
  unfold cnt. rewrite I32.add_unsigned. apply I32.eqm_samerepr.
  rewrite Nat2Z.inj_succ, <- Z.add_1_r.
  apply I32.eqm_add; [apply I32.eqm_unsigned_repr_l, I32.eqm_refl | apply I32.eqm_refl].
Qed.

Lemma unsigned_cnt n : small n -> I32.unsigned (cnt n) = Z.of_nat n.
Proof.
  unfold small, cnt. intro H. apply I32.unsigned_repr.
  assert (I32.max_unsigned = 4294967295%Z) as -> by reflexivity. lia.
Qed.

Lemma signed_cnt n : small n -> I32.signed (cnt n) = Z.of_nat n.
Proof.
  unfold small, cnt. intro H. apply I32.signed_repr.
  assert (I32.min_signed = (-2147483648)%Z) as -> by reflexivity.
  assert (I32.max_signed = 2147483647%Z) as -> by reflexivity. lia.
Qed.

Lemma eq_cnt m n : small m -> small n -> I32.eq (cnt m) (cnt n) = Nat.eqb m n.
Proof.
  intros Hm Hn. unfold I32.eq. rewrite !unsigned_cnt by assumption.
  destruct (Coqlib.zeq (Z.of_nat m) (Z.of_nat n)); destruct (Nat.eqb_spec m n); lia.
Qed.

Lemma eq_cnt_none m : small m -> I32.eq (cnt m) (I32.repr (-1)) = false.
Proof.
  intro Hm. unfold I32.eq. rewrite unsigned_cnt by assumption.
  assert (I32.unsigned (I32.repr (-1)) = 4294967295%Z) as -> by reflexivity.
  unfold small in Hm. destruct (Coqlib.zeq _ _); [lia | reflexivity].
Qed.

Lemma lt_cnt m n : small m -> small n -> I32.lt (cnt m) (cnt n) = Nat.ltb m n.
Proof.
  intros Hm Hn. unfold I32.lt. rewrite !signed_cnt by assumption.
  destruct (Coqlib.zlt (Z.of_nat m) (Z.of_nat n)); destruct (Nat.ltb_spec m n); lia.
Qed.

Lemma lt_cnt_none m : small m -> I32.lt (cnt m) (I32.repr (-1)) = false.
Proof.
  intro Hm. unfold I32.lt. rewrite signed_cnt by assumption.
  assert (I32.signed (I32.repr (-1)) = (-1)%Z) as -> by reflexivity.
  destruct (Coqlib.zlt _ _); [lia | reflexivity].
Qed.

Lemma cnt_nonzero n : small n -> 0 < n -> cnt n <> Wasm_int.int_zero i32m.
Proof.
  intros Hn Hpos Heq. apply (f_equal I32.unsigned) in Heq.
  rewrite unsigned_cnt in Heq by assumption. assert (I32.unsigned (Wasm_int.int_zero i32m) = 0%Z) as Hz by reflexivity.
  rewrite Hz in Heq. lia.
Qed.

Lemma bool_nonzero : wasm_bool true <> Wasm_int.int_zero i32m.
Proof. intro Heq. apply (f_equal I32.unsigned) in Heq. discriminate. Qed.

Lemma and_bool a b : I32.iand (wasm_bool a) (wasm_bool b) = wasm_bool (a && b).
Proof. destruct a, b; reflexivity. Qed.

Lemma eqz_bool a : app_testop_i i32m TO_eqz (wasm_bool a) = negb a.
Proof. destruct a; reflexivity. Qed.

Lemma eq_byte a b : I32.eq (byte_word a) (byte_word b) = Byte.eqb a b.
Proof.
  assert (forall x, I32.unsigned (byte_word x) = Z.of_N (Byte.to_N x)) as Hu.
  { intro x. unfold byte_word. apply I32.unsigned_repr.
    pose proof (Byte.to_N_bounded x).
    assert (I32.max_unsigned = 4294967295%Z) as -> by reflexivity. lia. }
  unfold I32.eq. rewrite !Hu.
  destruct (Byte.eqb a b) eqn:E.
  - apply byte_dec_bl in E. subst. destruct (Coqlib.zeq _ _); [reflexivity | congruence].
  - destruct (Coqlib.zeq _ _) as [Heq | _]; [| reflexivity].
    apply N2Z.inj in Heq.
    assert (Byte.of_N (Byte.to_N a) = Byte.of_N (Byte.to_N b)) as H by now rewrite Heq.
    rewrite !Byte.of_to_N in H. injection H as ->.
    rewrite (byte_dec_lb eq_refl) in E. discriminate.
Qed.

Lemma byte_not_eof b :
  wasm_bool (app_relop (Relop_i ROI_eq) (VAL_int32 (byte_word b)) (VAL_int32 (I32.repr (-1))))
  = I32.zero.
Proof. destruct b; vm_compute; reflexivity. Qed.

Lemma byte_in_range b :
  wasm_bool (app_relop (Relop_i (ROI_gt SX_U)) (VAL_int32 (byte_word b)) (VAL_int32 (I32.repr 255)))
  = I32.zero.
Proof. destruct b; vm_compute; reflexivity. Qed.

Lemma byte_is_lf b :
  app_relop (Relop_i ROI_eq) (VAL_int32 (byte_word b)) (VAL_int32 (I32.repr 10))
  = Byte.eqb b Byte.x0a.
Proof. destruct b; vm_compute; reflexivity. Qed.

Lemma lf_word : I32.repr 10 = byte_word Byte.x0a.
Proof. reflexivity. Qed.

Lemma uint_cnt n : small n -> Wasm_int.N_of_uint i32m (cnt n) = N.of_nat n.
Proof.
  intro Hn. change (Wasm_int.N_of_uint i32m (cnt n)) with (Z.to_N (I32.unsigned (cnt n))).
  rewrite unsigned_cnt by exact Hn.
  apply N2Z.inj. rewrite Z2N.id by lia. now rewrite nat_N_Z.
Qed.

(* The byte that i32.store8 writes for b, and the value i32.load8_u reads
   back from it. *)
Definition enc (b : Byte.byte) := List.hd Integers.Byte.zero (serialise_i32 (byte_word b)).

Lemma store_bytes b :
  bytes.bytes_takefill Integers.Byte.zero 1 (serialise_num (VAL_int32 (byte_word b))) = [enc b].
Proof. destruct b; vm_compute; reflexivity. Qed.

Lemma load_value b :
  wasm_deserialise (sign_extend_bytes SX_U 4 [enc b]) T_i32 = VAL_int32 (byte_word b).
Proof. destruct b; vm_compute; reflexivity. Qed.

(** * Facts about the specification *)

(* `prefixb C P`: the current line C is a prefix of the previous line P. *)
Fixpoint prefixb (C P : list Byte.byte) : bool :=
  match C, P with
  | [], _ => true
  | c :: C', p :: P' => Byte.eqb p c && prefixb C' P'
  | _ :: _, [] => false
  end.

Lemma prefixb_snoc C P b :
  prefixb (C ++ [b]) P =
  prefixb C P && match nth_error P (List.length C) with
                 | Some p => Byte.eqb p b
                 | None => false
                 end.
Proof.
  revert P; induction C as [| c C IH]; intros [| p P]; simpl; try reflexivity.
  - now rewrite andb_true_r.
  - rewrite IH. now rewrite andb_assoc.
Qed.

Lemma prefixb_equal C P :
  prefixb C P && Nat.eqb (List.length C) (List.length P) = equal_line P C.
Proof.
  revert P; induction C as [| c C IH]; intros [| p P]; simpl; try reflexivity.
  destruct (Byte.eqb p c); simpl; [apply IH | reflexivity].
Qed.

(* What remains to be written from a state of the main loop: `prev` is the
   previous line, if any, and C is the current line so far. *)
Definition pending prev C input := unlines (distinct_runs prev (split_lines C input)).
Definition repeats prev (C : list Byte.byte) :=
  match prev with Some P => equal_line P C | None => false end.
Definition line_out (repeat : bool) C := if repeat then [] else C ++ [Byte.x0a].

Lemma pending_byte prev C b rest :
  Byte.eqb b Byte.x0a = false -> pending prev C (b :: rest) = pending prev (C ++ [b]) rest.
Proof. intro H. unfold pending. simpl. now rewrite H. Qed.

Lemma pending_lf prev C rest :
  pending prev C (Byte.x0a :: rest) = line_out (repeats prev C) C ++ pending (Some C) [] rest.
Proof.
  unfold pending, line_out, repeats. simpl.
  destruct prev as [P |]; [destruct (equal_line P C) |]; reflexivity.
Qed.

Lemma pending_eof prev C :
  pending prev C [] = match C with [] => [] | _ => line_out (repeats prev C) C end.
Proof.
  destruct C as [| c C]; [reflexivity |].
  unfold pending, line_out, repeats, unlines. simpl.
  destruct prev as [P |]; [destruct (equal_line P (c :: C)) |]; simpl;
    rewrite ?List.app_nil_r; reflexivity.
Qed.

Lemma split_head C rest :
  C <> [] -> exists l L, split_lines C rest = l :: L /\ List.length C <= List.length l.
Proof.
  revert C; induction rest as [| b rest IH]; intros C HC.
  - destruct C as [| c C]; [contradiction |]. exists (c :: C), []. split; [reflexivity | lia].
  - simpl. destruct (Byte.eqb b Byte.x0a).
    + exists C, (split_lines [] rest). split; [reflexivity | lia].
    + destruct (IH (C ++ [b])) as [l [L [E Hl]]]; [destruct C; discriminate |].
      exists l, L. split; [exact E |]. rewrite List.length_app in Hl. simpl in Hl. lia.
Qed.

Lemma current_small C input :
  Forall (fun l => List.length l < line_bound) (split_lines C input) ->
  List.length C < line_bound.
Proof.
  intro H. destruct C as [| c C].
  - pose proof bound_value. simpl. lia.
  - destruct (split_head (c :: C) input) as [l [L [E Hl]]]; [discriminate |].
    rewrite E in H. inversion H. lia.
Qed.

(** * Memory facts *)

Section Memory.
Context {bum : BlockUpdateMemory}.

Lemma same_length (m1 m2 : mem_t) :
  (forall i, mem_lookup i m1 = None <-> mem_lookup i m2 = None) ->
  memory.mem_length m1 = memory.mem_length m2.
Proof.
  intro H.
  destruct (N.lt_trichotomy (memory.mem_length m1) (memory.mem_length m2)) as [Hlt | [Heq | Hgt]];
    [exfalso | exact Heq | exfalso].
  - apply (mem_lookup_ib Hlt). apply H. apply mem_lookup_oob. lia.
  - apply (mem_lookup_ib Hgt). apply H. apply mem_lookup_oob. lia.
Qed.

Lemma write_one mi n x :
  (n + 1 <= operations.mem_length mi)%N ->
  exists mi', write_bytes_meminst mi n [x] = Some mi' /\
    meminst_type mi' = meminst_type mi /\
    operations.mem_length mi' = operations.mem_length mi /\
    mem_lookup n (meminst_data mi') = Some x /\
    (forall i, i <> n -> mem_lookup i (meminst_data mi') = mem_lookup i (meminst_data mi)).
Proof.
  intro Hn. unfold write_bytes_meminst, write_bytes, write_bytes_gen.
  match goal with |- context [mem_update_gen ?a ?l ?g ?d] =>
    destruct (mem_update_gen a l g d) as [d' |] eqn:E end.
  2: { exfalso. eapply mem_update_gen_ib; [| exact E]. exact Hn. }
  assert (Hat : mem_lookup n d' = Some x).
  { pose proof (mem_update_gen_lookup (i := 0%N) E) as H.
    rewrite N.add_0_r in H. apply H. simpl. lia. }
  assert (Hother : forall i, i <> n -> mem_lookup i d' = mem_lookup i (meminst_data mi)).
  { intros i Hi. destruct (N.lt_ge_cases i n) as [Hlt | Hge].
    - exact (mem_update_gen_lookup_lt E Hlt).
    - apply (mem_update_gen_lookup_ge E). simpl. lia. }
  exists (Build_meminst (meminst_type mi) d').
  split; [reflexivity |]. split; [reflexivity |]. split; [| split; [exact Hat | exact Hother]].
  unfold operations.mem_length. simpl. apply same_length. intro i. unfold operations.mem_length in Hn. cbv [memory_from_bum] in *.
  destruct (N.eq_dec i n) as [-> | Hi].
  - rewrite Hat. split; intro H; [discriminate | exfalso].
    eapply mem_lookup_ib; [| exact H]. cbv [memory_from_bum] in *. lia.
  - now rewrite Hother.
Qed.

Lemma read_one mi n :
  (n + 1 <= operations.mem_length mi)%N ->
  exists x, mem_lookup n (meminst_data mi) = Some x /\ load mi n 0%N 1%N = Some [x].
Proof.
  intro Hn. destruct (mem_lookup n (meminst_data mi)) as [x |] eqn:E.
  2: { exfalso. eapply mem_lookup_ib; [| exact E]. unfold operations.mem_length in Hn. lia. }
  exists x. split; [reflexivity |].
  unfold load. replace (n + (0 + 1))%N with (n + 1)%N by lia.
  rewrite (proj2 (N.leb_le _ _) Hn).
  unfold read_bytes. cbn. rewrite !N.add_0_r, E. reflexivity.
Qed.

End Memory.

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

Lemma and_rule q f stack a b rest :
  reduce_trans (at_code q f (run_code (num (wasm_bool b) :: num (wasm_bool a) :: stack)
                                      (binop BOI_and :: rest)))
    (at_code q f (run_code (num (wasm_bool (a && b)) :: stack) rest)).
Proof. apply binop_rule. now rewrite <- and_bool. Qed.

Lemma eqz_rule q f stack a rest :
  reduce_trans (at_code q f (run_code (num (wasm_bool a) :: stack) (BI_testop T_i32 TO_eqz :: rest)))
    (at_code q f (run_code (num (wasm_bool (negb a)) :: stack) rest)).
Proof.
  apply (local_step q f stack [num (wasm_bool a)] [BI_testop T_i32 TO_eqz] rest q f [_]).
  rewrite <- eqz_bool. apply r_simple, rs_testop_i32.
Qed.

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

(** * Loads and stores *)

Definition loadw (x : Integers.byte) :=
  I32.repr (common.Memdata.decode_int (sign_extend_bytes SX_U 4 [x])).

Lemma loadw_enc b : loadw (enc b) = byte_word b.
Proof.
  pose proof (load_value b) as H.
  exact (f_equal (fun v => match v with VAL_int32 i => i | _ => I32.zero end) H).
Qed.

Lemma relop_eq a b : app_relop (Relop_i ROI_eq) (VAL_int32 a) (VAL_int32 b) = I32.eq a b.
Proof. reflexivity. Qed.

Lemma relop_lt a b : app_relop (Relop_i (ROI_lt SX_S)) (VAL_int32 a) (VAL_int32 b) = I32.lt a b.
Proof. reflexivity. Qed.

Lemma eof_true :
  wasm_bool (app_relop (Relop_i ROI_eq) (VAL_int32 (I32.repr (-1))) (VAL_int32 (I32.repr (-1))))
  = I32.one.
Proof. vm_compute. reflexivity. Qed.

(** * The host and the two instances *)

Context (stdin stdout : host_state -> list Byte.byte) (ready : machine -> Prop).
Context (root_inst uniq_inst : moduleinst)
        (adapter_read adapter_write root_read root_write entry : funcaddr) (ma : memaddr).
Hypothesis host_model : stdio_host stdin stdout ready adapter_read adapter_write (inst_mems uniq_inst).
Hypothesis ready_linked : forall q, ready q ->
  linked (snd q) root_module root_inst (root_imports adapter_read adapter_write) /\
  linked (snd q) uniq_module uniq_inst (uniq_imports root_read root_write).
Hypothesis root_read_export : exported root_module root_inst "read_byte" root_read.
Hypothesis root_write_export : exported root_module root_inst "write_byte" root_write.
Hypothesis uniq_export : exported uniq_module uniq_inst "uniq" entry.
Hypothesis uniq_mem : inst_mems uniq_inst = [ma].

Lemma root_facts q : ready q ->
  lookup_N (inst_funcs root_inst) 0%N = Some adapter_read /\
  lookup_N (inst_funcs root_inst) 1%N = Some adapter_write /\
  lookup_N (s_funcs (snd q)) root_read = Some (FC_func_native read_type root_inst read_code) /\
  lookup_N (s_funcs (snd q)) root_write = Some (FC_func_native write_type root_inst write_code).
Proof.
  intro Hready.
  destruct (proj1 (ready_linked q Hready)) as [_ [[imports [own [Hfuncs [Himports Hown]]]] _]].
  pose proof (Forall2_length Himports) as Hlen; simpl in Hlen.
  destruct root_read_export as [ir [Hir Hlr]].
  destruct root_write_export as [iw [Hiw Hlw]].
  simpl in Hir, Hiw.
  destruct Hir as [Hir | [Hir | [Hir | [Hir | []]]]]; injection Hir; intros; subst ir; try discriminate.
  destruct Hiw as [Hiw | [Hiw | [Hiw | [Hiw | []]]]]; injection Hiw; intros; subst iw; try discriminate.
  rewrite Hfuncs in Hlr, Hlw |- *.
  destruct (forall2_left _ _ _ 0 _ Himports eq_refl) as [a0 [Ha0 [_ Hres0]]].
  destruct (forall2_left _ _ _ 1 _ Himports eq_refl) as [a1 [Ha1 [_ Hres1]]].
  simpl in Hres0, Hres1.
  rewrite (proj1 (Hres0 eq_refl) eq_refl) in Ha0.
  rewrite (proj2 (Hres1 eq_refl) eq_refl) in Ha1.
  split; [apply (lookup_import _ _ 0); exact Ha0 |].
  split; [apply (lookup_import _ _ 1); exact Ha1 |].
  change 4%N with (N.of_nat (4 + 0)) in Hlr.
  change 5%N with (N.of_nat (4 + 1)) in Hlw.
  apply (lookup_own _ _ 4 0) in Hlr; [| exact (eq_sym Hlen)].
  apply (lookup_own _ _ 4 1) in Hlw; [| exact (eq_sym Hlen)].
  destruct (forall2_right _ _ _ 0 _ Hown Hlr) as [func [Hfunc [type [Htype Hstore]]]].
  injection Hfunc as <-. injection Htype as <-.
  destruct (forall2_right _ _ _ 1 _ Hown Hlw) as [func' [Hfunc' [type' [Htype' Hstore']]]].
  injection Hfunc' as <-. injection Htype' as <-.
  split; [exact Hstore | exact Hstore'].
Qed.

Lemma uniq_resolves q : ready q ->
  lookup_N (inst_funcs uniq_inst) 0%N = Some root_read /\
  lookup_N (inst_funcs uniq_inst) 1%N = Some root_write.
Proof.
  intro Hready.
  destruct (proj2 (ready_linked q Hready)) as [_ [[imports [own [Hfuncs [Himports _]]]] _]].
  rewrite Hfuncs.
  destruct (forall2_left _ _ _ 0 _ Himports eq_refl) as [a0 [Ha0 [_ Hres0]]].
  destruct (forall2_left _ _ _ 1 _ Himports eq_refl) as [a1 [Ha1 [_ Hres1]]].
  simpl in Hres0, Hres1.
  rewrite (proj1 (Hres0 eq_refl) eq_refl) in Ha0.
  rewrite (proj2 (Hres1 eq_refl) eq_refl) in Ha1.
  split; [apply (lookup_import _ _ 0); exact Ha0 | apply (lookup_import _ _ 1); exact Ha1].
Qed.

Lemma uniq_own q k func type : ready q ->
  nth_error (mod_funcs uniq_module) k = Some func ->
  lookup_N (mod_types uniq_module) (modfunc_type func) = Some type ->
  exists a, lookup_N (inst_funcs uniq_inst) (N.of_nat (3 + k)) = Some a /\
    lookup_N (s_funcs (snd q)) a = Some (FC_func_native type uniq_inst func).
Proof.
  intros Hready Hfunc Htype.
  destruct (proj2 (ready_linked q Hready)) as [_ [[imports [own [Hfuncs [Himports Hown]]]] _]].
  pose proof (Forall2_length Himports) as Hlen.
  change (3 = List.length imports) in Hlen.
  destruct (forall2_left _ _ _ k _ Hown Hfunc) as [a [Ha [type' [Htype' Hstore]]]].
  rewrite Htype in Htype'. injection Htype' as <-.
  exists a. split; [| exact Hstore].
  rewrite Hfuncs. unfold lookup_N. rewrite Nat2N.id, nth_error_app2 by (rewrite <- Hlen; lia).
  now rewrite <- Hlen, (Nat.add_comm 3 k), Nat.add_sub.
Qed.

Lemma mem_facts q : ready q ->
  exists mi, lookup_N (s_mems (snd q)) ma = Some mi /\
    (1048576 <= operations.mem_length mi)%N.
Proof.
  intro Hready.
  destruct (proj2 (ready_linked q Hready)) as [_ [_ Hmems]].
  rewrite uniq_mem in Hmems. inversion Hmems as [| m a ms ms' [data [Hdata Hsize]]]; subst.
  exists data. split; [exact Hdata |]. exact Hsize.
Qed.

Lemma mem_size q mi : ready q -> lookup_N (s_mems (snd q)) ma = Some mi ->
  (1048576 <= operations.mem_length mi)%N.
Proof.
  intros Hready Hmi. destruct (mem_facts q Hready) as [mi' [Hmi' Hsize]].
  rewrite Hmi in Hmi'. injection Hmi' as <-. exact Hsize.
Qed.

Lemma keeps_trans s0 s1 s2 : keeps [ma] s0 s1 -> keeps [ma] s1 s2 -> keeps [ma] s0 s2.
Proof. intros H1 H2 a Ha. rewrite H2 by exact Ha. now apply H1. Qed.

Lemma keeps_refl s : keeps [ma] s s.
Proof. intros a _. reflexivity. Qed.

Lemma load8_rule q f stack n mi x rest :
  f_inst f = uniq_inst -> lookup_N (s_mems (snd q)) ma = Some mi -> small n ->
  mem_lookup (N.of_nat n) (meminst_data mi) = Some x ->
  (N.of_nat n + 1 <= operations.mem_length mi)%N ->
  reduce_trans (at_code q f (run_code (num (cnt n) :: stack) (load8 :: rest)))
    (at_code q f (run_code (num (loadw x) :: stack) rest)).
Proof.
  intros Hinst Hmi Hn Hx Hlen.
  destruct (read_one mi (N.of_nat n) Hlen) as [x' [Hx' Hload]].
  rewrite Hx in Hx'. injection Hx' as <-.
  apply (local_step q f stack [num (cnt n)] [load8] rest q f [num (loadw x)]).
  change (num (loadw x)) with
    (VAL_num (wasm_deserialise (sign_extend_bytes SX_U 4 [x]) T_i32)).
  eapply r_load_packed_success.
  - unfold smem. rewrite Hinst, uniq_mem. exact Hmi.
  - unfold load_packed. rewrite uint_cnt by exact Hn. cbn [at0 memarg_offset tp_length].
    rewrite Hload. reflexivity.
Qed.

Lemma store8_rule q f stack n b mi rest :
  f_inst f = uniq_inst -> ready q -> lookup_N (s_mems (snd q)) ma = Some mi -> small n ->
  (N.of_nat n + 1 <= operations.mem_length mi)%N ->
  exists s' mi', ready (fst q, s') /\ lookup_N (s_mems s') ma = Some mi' /\
    mem_lookup (N.of_nat n) (meminst_data mi') = Some (enc b) /\
    (forall i, i <> N.of_nat n ->
       mem_lookup i (meminst_data mi') = mem_lookup i (meminst_data mi)) /\
    reduce_trans (at_code q f (run_code (num (byte_word b) :: num (cnt n) :: stack) (store8 :: rest)))
      (at_code (fst q, s') f (run_code stack rest)).
Proof.
  intros Hinst Hready Hmi Hn Hlen.
  destruct (write_one mi (N.of_nat n) (enc b) Hlen) as [mi' [Hw [Htype [Hlen' [Hat Hother]]]]].
  set (ms := seq.set_nth mi' (s_mems (snd q)) (N.to_nat ma) mi').
  assert (Hlt : N.to_nat ma < List.length (s_mems (snd q))).
  { apply nth_error_Some. unfold lookup_N in Hmi. congruence. }
  exists (upd_s_mem (snd q) ms), mi'.
  split.
  { destruct host_model as [Hclosed _].
    apply (Hclosed (fst q) (snd q)); [now destruct q |].
    exists ms. split; [reflexivity |]. split; [apply set_nth_length; exact Hlt |].
    intros a old new Hold Hnew. unfold lookup_N in Hnew, Hold.
    unfold ms in Hnew. rewrite set_nth_lookup in Hnew by exact Hlt.
    destruct (Nat.eqb_spec (N.to_nat a) (N.to_nat ma)) as [Ha | Ha].
    - right. apply N2Nat.inj in Ha. subst a. rewrite uniq_mem.
      injection Hnew as <-. unfold lookup_N in Hmi. rewrite Hmi in Hold. injection Hold as <-.
      split; [left; reflexivity | split; [exact Htype | exact Hlen']].
    - left. congruence. }
  split.
  { unfold lookup_N. simpl. unfold ms. rewrite set_nth_lookup by exact Hlt.
    now rewrite Nat.eqb_refl. }
  split; [exact Hat |]. split; [exact Hother |].
  apply (local_step q f stack [num (byte_word b); num (cnt n)] [store8] rest
           (fst q, upd_s_mem (snd q) ms) f []).
  simpl fst. simpl snd.
  eapply r_store_packed_success; [| reflexivity].
  unfold smem_store_packed. rewrite Hinst, uniq_mem.
  change (lookup_N [ma] 0%N) with (Some ma). cbv beta iota. rewrite Hmi. unfold store_packed, store. rewrite uint_cnt by exact Hn.
  cbn [at0 memarg_offset tp_length]. rewrite N.add_0_r.
  replace (N.leb _ _) with true by (symmetry; apply N.leb_le; simpl; lia).
  rewrite store_bytes.
  match goal with |- match ?e with _ => _ end = _ => replace e with (Some mi') by (symmetry; exact Hw) end.
  reflexivity.
Qed.

(** * Calls *)

Lemma read_call q f stack rest :
  ready q -> f_inst f = uniq_inst ->
  exists q', ready q' /\ stdin (fst q') = tl (stdin (fst q)) /\
    stdout (fst q') = stdout (fst q) /\ keeps [ma] (snd q) (snd q') /\
    reduce_trans (at_code q f (run_code stack (BI_call 0%N :: rest)))
      (at_code q' f (run_code (num (I32.repr (next_read (stdin (fst q)))) :: stack) rest)).
Proof.
  intros Hready Hinst.
  destruct (root_facts q Hready) as [Hr0 [_ [Hread _]]].
  destruct (uniq_resolves q Hready) as [Hu0 _].
  destruct host_model as [_ [Hreads _]].
  destruct (Hreads q Hready) as [q' [Hready' [Hin [Hout [Hkeep Hrun]]]]].
  rewrite uniq_mem in Hkeep.
  exists q'. do 4 (split; [assumption |]).
  apply (call_rule q q' f stack 0%N root_read [] [num (I32.repr (next_read (stdin (fst q))))] rest).
  - rewrite Hinst. exact Hu0.
  - apply (invoke_native q q' f root_read root_inst 0%N [] [BI_call 0%N] [] [i32_type] [] []
             [num (I32.repr (next_read (stdin (fst q))))] (Build_frame [] root_inst));
      try reflexivity; try exact Hread.
    eapply step_then.
    + apply r_call. exact Hr0.
    + apply (Hrun (Build_frame [] root_inst)).
Qed.

Lemma write_call q f b stack rest :
  ready q -> f_inst f = uniq_inst ->
  exists q', ready q' /\ stdin (fst q') = stdin (fst q) /\
    stdout (fst q') = stdout (fst q) ++ [b] /\ keeps [ma] (snd q) (snd q') /\
    reduce_trans (at_code q f (run_code (num (byte_word b) :: stack) (BI_call 1%N :: rest)))
      (at_code q' f (run_code (num (I32.repr 0) :: stack) rest)).
Proof.
  intros Hready Hinst.
  destruct (root_facts q Hready) as [_ [Hr1 [_ Hwrite]]].
  destruct (uniq_resolves q Hready) as [_ Hu1].
  destruct host_model as [_ [_ Hwrites]].
  destruct (Hwrites q b Hready) as [q' [Hready' [Hin [Hout [Hkeep Hrun]]]]].
  rewrite uniq_mem in Hkeep.
  exists q'. do 4 (split; [assumption |]).
  apply (call_rule q q' f stack 1%N root_write [num (byte_word b)] [num (I32.repr 0)] rest).
  - rewrite Hinst. exact Hu1.
  - apply (invoke_native q q' f root_write root_inst 1%N [] [BI_local_get 0%N; BI_call 1%N]
             [i32_type] [i32_type] [num (byte_word b)] [] [num (I32.repr 0)]
             (Build_frame [num (byte_word b)] root_inst));
      try reflexivity; try exact Hwrite.
    apply body_start.
    eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
    apply (call_rule q q' _ [] 1%N adapter_write [num (byte_word b)] [num (I32.repr 0)] []).
    + exact Hr1.
    + apply (Hrun (Build_frame [num (byte_word b)] root_inst)).
Qed.

Lemma emit_call q f b stack rest :
  ready q -> f_inst f = uniq_inst ->
  exists q', ready q' /\ stdin (fst q') = stdin (fst q) /\
    stdout (fst q') = stdout (fst q) ++ [b] /\ keeps [ma] (snd q) (snd q') /\
    reduce_trans (at_code q f (run_code (num (byte_word b) :: stack) (BI_call 3%N :: rest)))
      (at_code q' f (run_code stack rest)).
Proof.
  intros Hready Hinst.
  destruct (uniq_own q 0 emit_code one_type Hready eq_refl eq_refl) as [a [Ha Hfunc]].
  set (g := Build_frame [num (byte_word b)] uniq_inst).
  destruct (write_call q g b [] [BI_if empty_block [BI_call 2%N; BI_unreachable] []] Hready eq_refl)
    as [q' [Hready' [Hin [Hout [Hkeep Hrun]]]]].
  exists q'. do 4 (split; [assumption |]).
  apply (call_rule q q' f stack 3%N a [num (byte_word b)] [] rest).
  - rewrite Hinst. exact Ha.
  - apply (invoke_native q q' f a uniq_inst 3%N []
             [BI_local_get 0%N; BI_call 1%N; BI_if empty_block [BI_call 2%N; BI_unreachable] []]
             [i32_type] [] [num (byte_word b)] [] [] g);
      try reflexivity; try exact Hfunc.
    apply body_start.
    eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
    eapply rt_trans; [exact Hrun |].
    eapply rt_trans; [apply if_false_rule |].
    apply block_rule. apply rt_refl.
Qed.

(* The flush loop writes the first `len` bytes of the buffer. *)
Definition ftail := to_e_list flush_tail.
Definition fexit_hole : lholed 1 := LH_rec [] 0 [] (LH_base [] []) ftail.
Definition floop_hole : lholed 2 :=
  LH_rec [] 0 [] (LH_rec [] 0 [AI_basic flush_loop] (LH_base [] []) []) ftail.
Definition enter_floop := lfill fexit_hole [AI_basic flush_loop].
Definition in_floop es := lfill floop_hole es.

Lemma funroll q f :
  reduce_trans (at_code q f enter_floop) (at_code q f (in_floop (run_code [] flush_loop_body))).
Proof.
  apply rt_step.
  eapply r_label with (lh := fexit_hole) (es := [AI_basic flush_loop]).
  - eapply r_loop with (vs := []) (t1s := []) (t2s := []); reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma frepeat q f :
  reduce_trans (at_code q f (in_floop (run_code [] [BI_br 0%N]))) (at_code q f enter_floop).
Proof.
  apply rt_step.
  eapply r_label with (lh := fexit_hole).
  - apply r_simple.
    eapply rs_br with (vs := []) (lh := LH_base [] []) (i := 0); reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma fexit q f rest :
  reduce_trans (at_code q f (in_floop (run_code [] (BI_br 1%N :: rest)))) (at_code q f ftail).
Proof.
  apply rt_step.
  eapply r_label with (lh := LH_base [] ftail).
  - apply r_simple.
    eapply rs_br with (vs := []) (i := 1)
      (lh := LH_rec [] 0 [AI_basic flush_loop] (LH_base [] (to_e_list rest ++ [])) []);
      reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Definition fframe (C : list Byte.byte) i :=
  Build_frame [num (cnt (List.length C)); num (cnt i)] uniq_inst.
Definition stored mi (C : list Byte.byte) :=
  forall j c, nth_error C j = Some c -> mem_lookup (N.of_nat j) (meminst_data mi) = Some (enc c).

Lemma flush_loop_runs C mi :
  List.length C < line_bound -> stored mi C ->
  forall k i q, i + k = List.length C -> ready q -> lookup_N (s_mems (snd q)) ma = Some mi ->
  exists q', ready q' /\ stdin (fst q') = stdin (fst q) /\
    stdout (fst q') = stdout (fst q) ++ List.skipn i C /\ keeps [ma] (snd q) (snd q') /\
    reduce_trans (at_code q (fframe C i) enter_floop)
      (at_code q' (fframe C (List.length C)) ftail).
Proof.
  intros Hbound Hstored k. pose proof bound_value as Hbv.
  assert (HsC : small (List.length C)) by (unfold small; lia).
  induction k as [| k IH]; intros i q Hk Hready Hmi.
  - rewrite Nat.add_0_r in Hk. subst i.
    exists q. split; [assumption |]. split; [reflexivity |].
    split; [rewrite List.skipn_all; symmetry; apply List.app_nil_r |].
    split; [apply keeps_refl |].
    eapply rt_trans; [apply funroll |]. eapply rt_trans; [| apply fexit].
    apply lift_hole. unfold flush_loop_body, relop.
    eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
    eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
    eapply rt_trans; [apply relop_rule |].
    rewrite relop_eq, eq_cnt, Nat.eqb_refl by exact HsC.
    apply br_if_true_rule.
  - assert (Hi : i < List.length C) by lia.
    assert (Hsi : small i) by (unfold small; lia).
    destruct (nth_error C i) as [c |] eqn:Hc; [| apply nth_error_None in Hc; lia].
    pose proof (mem_size q mi Hready Hmi) as Hsize.
    destruct (emit_call q (fframe C i) c []
                [BI_local_get 1%N; literal 1; binop BOI_add; BI_local_set 1%N; BI_br 0%N]
                Hready eq_refl) as [q1 [Hready1 [Hin1 [Hout1 [Hkeep1 Hrun1]]]]].
    assert (Hmi1 : lookup_N (s_mems (snd q1)) ma = Some mi)
      by (rewrite (Hkeep1 ma (or_introl eq_refl)); exact Hmi).
    destruct (IH (S i) q1 ltac:(lia) Hready1 Hmi1) as [q2 [Hready2 [Hin2 [Hout2 [Hkeep2 Hrun2]]]]].
    exists q2. split; [assumption |]. split; [congruence |].
    split; [rewrite Hout2, Hout1, (skipn_nth C i c Hc), <- List.app_assoc; reflexivity |].
    split; [eapply keeps_trans; eassumption |].
    eapply rt_trans; [apply funroll |]. eapply rt_trans; [| exact Hrun2].
    eapply rt_trans; [| apply frepeat].
    apply lift_hole. unfold flush_loop_body, relop, binop, literal.
    eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
    eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
    eapply rt_trans; [apply relop_rule |].
    rewrite relop_eq, eq_cnt by assumption.
    replace (Nat.eqb i (List.length C)) with false by (symmetry; apply Nat.eqb_neq; lia).
    eapply rt_trans; [apply br_if_false_rule |].
    eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
    eapply rt_trans; [apply (load8_rule q (fframe C i) [] i mi (enc c)); try reflexivity; try assumption |].
    { apply Hstored. exact Hc. }
    { lia. }
    rewrite loadw_enc.
    eapply rt_trans; [exact Hrun1 |].
    eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
    eapply rt_trans; [apply const_rule |].
    eapply rt_trans; [apply add_rule |].
    change (I32.repr 1) with I32.one. rewrite cnt_succ.
    eapply rt_trans; [apply set_rule with (j := 1%N)
      (locs := [num (cnt (List.length C)); num (cnt (S i))]); [simpl; lia | reflexivity] |].
    apply rt_refl.
Qed.

Lemma flush_call q f C mi stack rest :
  ready q -> f_inst f = uniq_inst -> lookup_N (s_mems (snd q)) ma = Some mi ->
  stored mi C -> List.length C < line_bound ->
  exists q', ready q' /\ stdin (fst q') = stdin (fst q) /\
    stdout (fst q') = stdout (fst q) ++ C ++ [Byte.x0a] /\ keeps [ma] (snd q) (snd q') /\
    reduce_trans
      (at_code q f (run_code (num (cnt (List.length C)) :: stack) (BI_call 4%N :: rest)))
      (at_code q' f (run_code stack rest)).
Proof.
  intros Hready Hinst Hmi Hstored Hbound.
  destruct (uniq_own q 1 flush_code one_type Hready eq_refl eq_refl) as [a [Ha Hfunc]].
  destruct (flush_loop_runs C mi Hbound Hstored (List.length C) 0 q eq_refl Hready Hmi)
    as [q1 [Hready1 [Hin1 [Hout1 [Hkeep1 Hrun1]]]]].
  destruct (emit_call q1 (fframe C (List.length C)) Byte.x0a [] [] Hready1 eq_refl)
    as [q2 [Hready2 [Hin2 [Hout2 [Hkeep2 Hrun2]]]]].
  exists q2. split; [assumption |]. split; [congruence |].
  split; [rewrite Hout2, Hout1; simpl List.skipn; now rewrite <- List.app_assoc |].
  split; [eapply keeps_trans; eassumption |].
  apply (call_rule q q2 f stack 4%N a [num (cnt (List.length C))] [] rest);
    [rewrite Hinst; exact Ha |].
  apply (invoke_native q q2 f a uniq_inst 3%N [i32_type]
           (BI_block empty_block [flush_loop] :: flush_tail) [i32_type] []
           [num (cnt (List.length C))] [num (cnt 0)] [] (fframe C (List.length C)));
    try reflexivity; [exact Hfunc |].
  eapply step_then.
  { eapply r_label with (lh := LH_base [] ftail).
    - eapply r_block with (tb := empty_block) (vs := []) (t1s := []) (t2s := []); reflexivity.
    - reflexivity.
    - reflexivity. }
  eapply rt_trans; [exact Hrun1 |].
  exact Hrun2.
Qed.

Lemma end_line_call q f C mi rep stack rest :
  ready q -> f_inst f = uniq_inst -> lookup_N (s_mems (snd q)) ma = Some mi ->
  stored mi C -> List.length C < line_bound ->
  exists q', ready q' /\ stdin (fst q') = stdin (fst q) /\
    stdout (fst q') = stdout (fst q) ++ line_out rep C /\ keeps [ma] (snd q) (snd q') /\
    reduce_trans
      (at_code q f (run_code (num (wasm_bool rep) :: num (cnt (List.length C)) :: stack)
                             (BI_call 5%N :: rest)))
      (at_code q' f (run_code stack rest)).
Proof.
  intros Hready Hinst Hmi Hstored Hbound.
  destruct (uniq_own q 2 end_line_code two_type Hready eq_refl eq_refl) as [a [Ha Hfunc]].
  set (g := Build_frame [num (cnt (List.length C)); num (wasm_bool rep)] uniq_inst).
  assert (Hbody : exists q', ready q' /\ stdin (fst q') = stdin (fst q) /\
    stdout (fst q') = stdout (fst q) ++ line_out rep C /\ keeps [ma] (snd q) (snd q') /\
    reduce_trans (at_code q g (run_code [num (wasm_bool (negb rep))]
                     [BI_if empty_block [BI_local_get 0%N; BI_call 4%N] []]))
                 (at_code q' g [])).
  { destruct rep; simpl negb.
    - exists q. split; [assumption |]. split; [reflexivity |].
      split; [simpl; symmetry; apply List.app_nil_r |]. split; [apply keeps_refl |].
      eapply rt_trans; [apply if_false_rule |].
      apply block_rule. apply rt_refl.
    - destruct (flush_call q g C mi [] [] Hready eq_refl Hmi Hstored Hbound)
        as [q' [Hready' [Hin [Hout [Hkeep Hrun]]]]].
      exists q'. do 4 (split; [assumption |]).
      eapply rt_trans; [apply if_true_rule; exact bool_nonzero |].
      apply block_rule. apply body_start.
      eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
      exact Hrun. }
  destruct Hbody as [q' [Hready' [Hin [Hout [Hkeep Hrun]]]]].
  exists q'. do 4 (split; [assumption |]).
  apply (call_rule q q' f stack 5%N a [num (cnt (List.length C)); num (wasm_bool rep)] [] rest);
    [rewrite Hinst; exact Ha |].
  apply (invoke_native q q' f a uniq_inst 4%N []
           [BI_local_get 1%N; BI_testop T_i32 TO_eqz;
            BI_if empty_block [BI_local_get 0%N; BI_call 4%N] []]
           [i32_type; i32_type] [] [num (cnt (List.length C)); num (wasm_bool rep)] [] [] g);
    try reflexivity; [exact Hfunc |].
  apply body_start.
  eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
  eapply rt_trans; [apply eqz_rule |].
  exact Hrun.
Qed.

(** * The main loop *)

Definition prev_word (prev : option (list Byte.byte)) :=
  match prev with Some P => cnt (List.length P) | None => I32.repr (-1) end.
Definition prev_line (prev : option (list Byte.byte)) :=
  match prev with Some P => P | None => [] end.
Definition mframe v (C : list Byte.byte) prev sm :=
  Build_frame [v; num (cnt (List.length C)); num (prev_word prev); num (wasm_bool sm)] uniq_inst.

(* The buffer holds the current line C, and past it the rest of the
   previous line P. *)
Definition agrees mi (C P : list Byte.byte) :=
  forall i b, nth_error C i = Some b \/ (List.length C <= i /\ nth_error P i = Some b) ->
    mem_lookup (N.of_nat i) (meminst_data mi) = Some (enc b).

Definition invariant q C prev sm :=
  ready q /\
  (exists mi, lookup_N (s_mems (snd q)) ma = Some mi /\ agrees mi C (prev_line prev)) /\
  match prev with
  | Some P => sm = prefixb C P /\ List.length P < line_bound
  | None => True
  end.

Lemma agrees_stored mi C P : agrees mi C P -> stored mi C.
Proof. intros H j c Hc. apply H. left. exact Hc. Qed.

Lemma agrees_lf mi C P : agrees mi C P -> agrees mi [] C.
Proof.
  intros H i b [Hi | [_ Hi]]; [destruct i; discriminate | apply H; left; exact Hi].
Qed.

Lemma agrees_store mi mi' C P b :
  agrees mi C P ->
  mem_lookup (N.of_nat (List.length C)) (meminst_data mi') = Some (enc b) ->
  (forall i, i <> N.of_nat (List.length C) ->
     mem_lookup i (meminst_data mi') = mem_lookup i (meminst_data mi)) ->
  agrees mi' (C ++ [b]) P.
Proof.
  intros H Hat Hother i c Hi.
  rewrite List.length_app in Hi. simpl List.length in Hi.
  destruct (Nat.eq_dec i (List.length C)) as [-> | Hne].
  - rewrite Hat. destruct Hi as [Hi | [Hi _]]; [| lia].
    rewrite List.nth_error_app2, Nat.sub_diag in Hi by lia. simpl in Hi. congruence.
  - rewrite Hother by (intro E; apply Nat2N.inj in E; contradiction).
    apply H. destruct Hi as [Hi | [Hle Hi]].
    + destruct (Nat.lt_ge_cases i (List.length C)) as [Hlt | Hge].
      * left. rewrite List.nth_error_app1 in Hi by exact Hlt. exact Hi.
      * rewrite List.nth_error_app2 in Hi by exact Hge.
        destruct (i - List.length C) as [| [| k]] eqn:E; [lia | discriminate | discriminate].
    + right. split; [lia | exact Hi].
Qed.

Lemma invariant_keeps q q' C prev sm :
  invariant q C prev sm -> ready q' -> keeps [ma] (snd q) (snd q') -> invariant q' C prev sm.
Proof.
  intros [_ [[mi [Hmi Hag]] Hprev]] Hready' Hkeep.
  split; [exact Hready' |]. split; [| exact Hprev].
  exists mi. split; [rewrite (Hkeep ma (or_introl eq_refl)); exact Hmi | exact Hag].
Qed.

Lemma rep_value C prev sm :
  List.length C < line_bound ->
  match prev with Some P => sm = prefixb C P /\ List.length P < line_bound | None => True end ->
  sm && I32.eq (cnt (List.length C)) (prev_word prev) = repeats prev C.
Proof.
  intros HC Hprev. destruct prev as [P |]; simpl.
  - destruct Hprev as [-> HP]. rewrite eq_cnt by (apply small_bound; assumption).
    apply prefixb_equal.
  - rewrite eq_cnt_none by (apply small_bound; assumption). apply andb_false_r.
Qed.

Lemma end_call_runs q v C prev sm rest :
  invariant q C prev sm -> List.length C < line_bound ->
  exists q', ready q' /\ stdin (fst q') = stdin (fst q) /\
    stdout (fst q') = stdout (fst q) ++ line_out (repeats prev C) C /\
    keeps [ma] (snd q) (snd q') /\
    reduce_trans (at_code q (mframe v C prev sm) (run_code [] (end_call ++ rest)))
      (at_code q' (mframe v C prev sm) (run_code [] rest)).
Proof.
  intros [Hready [[mi [Hmi Hag]] Hprev]] HC.
  destruct (end_line_call q (mframe v C prev sm) C mi (repeats prev C) [] rest Hready eq_refl Hmi
              (agrees_stored _ _ _ Hag) HC) as [q' [Hready' [Hin [Hout [Hkeep Hrun]]]]].
  exists q'. do 4 (split; [assumption |]).
  unfold end_call, relop, binop. cbn [List.app].
  eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
  eapply rt_trans; [apply get_rule with (j := 3%N); reflexivity |].
  eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
  eapply rt_trans; [apply get_rule with (j := 2%N); reflexivity |].
  eapply rt_trans; [apply relop_rule |]. rewrite relop_eq.
  eapply rt_trans; [apply and_rule |].
  rewrite (rep_value C prev sm HC Hprev).
  exact Hrun.
Qed.

Definition tail_code := to_e_list main_tail.
Definition eof_hole : lholed 1 :=
  LH_rec [] 0 [] (LH_base [] [AI_basic BI_unreachable]) tail_code.
Definition error_hole : lholed 2 :=
  LH_rec [] 0 [] (LH_rec [] 0 [] (LH_base [] []) [AI_basic BI_unreachable]) tail_code.
Definition loop_hole : lholed 3 :=
  LH_rec [] 0 []
    (LH_rec [] 0 [] (LH_rec [] 0 [AI_basic main_loop] (LH_base [] []) [])
       [AI_basic BI_unreachable])
    tail_code.
Definition enter_loop := lfill error_hole [AI_basic main_loop].
Definition in_loop es := lfill loop_hole es.

Lemma unroll q f :
  reduce_trans (at_code q f enter_loop) (at_code q f (in_loop (run_code [] main_loop_body))).
Proof.
  apply rt_step.
  eapply r_label with (lh := error_hole) (es := [AI_basic main_loop]).
  - eapply r_loop with (vs := []) (t1s := []) (t2s := []); reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma repeat_loop q f :
  reduce_trans (at_code q f (in_loop (run_code [] [BI_br 0%N]))) (at_code q f enter_loop).
Proof.
  apply rt_step.
  eapply r_label with (lh := error_hole).
  - apply r_simple.
    eapply rs_br with (vs := []) (lh := LH_base [] []) (i := 0); reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma exit_loop q f rest :
  reduce_trans (at_code q f (in_loop (run_code [] (BI_br 2%N :: rest)))) (at_code q f tail_code).
Proof.
  apply rt_step.
  eapply r_label with (lh := LH_base [] tail_code).
  - apply r_simple.
    eapply rs_br with (vs := []) (i := 2)
      (lh := LH_rec [] 0 [] (LH_rec [] 0 [AI_basic main_loop] (LH_base [] (to_e_list rest ++ [])) [])
               [AI_basic BI_unreachable]); reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Definition after_read := List.tl main_loop_body.

Lemma byte_iter q v C prev sm b rest :
  invariant q C prev sm -> stdin (fst q) = b :: rest -> Byte.eqb b Byte.x0a = false ->
  List.length (C ++ [b]) < line_bound ->
  exists q' sm', invariant q' (C ++ [b]) prev sm' /\ stdin (fst q') = rest /\
    stdout (fst q') = stdout (fst q) /\
    reduce_trans (at_code q (mframe v C prev sm) enter_loop)
      (at_code q' (mframe (num (byte_word b)) (C ++ [b]) prev sm') enter_loop).
Proof.
  intros [Hready [[mi [Hmi Hag]] Hprev]] Hin Hlf Hbound.
  assert (Hlen : List.length (C ++ [b]) = S (List.length C))
    by (rewrite List.length_app; simpl; lia).
  rewrite Hlen in Hbound.
  assert (HsC : small (List.length C)) by (apply small_bound; lia).
  destruct (read_call q (mframe v C prev sm) [] after_read Hready eq_refl)
    as [q1 [Hready1 [Hin1 [Hout1 [Hkeep1 Hrun1]]]]].
  rewrite Hin in Hrun1, Hin1.
  change (I32.repr (next_read (b :: rest))) with (byte_word b) in Hrun1.
  assert (Hmi1 : lookup_N (s_mems (snd q1)) ma = Some mi)
    by (rewrite (Hkeep1 ma (or_introl eq_refl)); exact Hmi).
  pose proof (mem_size q1 mi Hready1 Hmi1) as Hsize.
  pose proof bound_value as Hbv.
  assert (Hroom : (N.of_nat (List.length C) + 1 <= operations.mem_length mi)%N)
    by (unfold line_bound in *; lia).
  destruct (read_one mi (N.of_nat (List.length C)) Hroom) as [x [Hx _]].
  set (sm' := (sm && I32.lt (cnt (List.length C)) (prev_word prev))
              && I32.eq (loadw x) (byte_word b)).
  destruct (store8_rule q1 (mframe (num (byte_word b)) C prev sm') [] (List.length C) b mi
              [BI_local_get 1%N; literal 1; binop BOI_add; BI_local_set 1%N]
              eq_refl Hready1 Hmi1 HsC Hroom)
    as [s2 [mi2 [Hready2 [Hmi2 [Hat2 [Hother2 Hrun2]]]]]].
  exists (fst q1, s2), sm'.
  split.
  { split; [exact Hready2 |]. split.
    - exists mi2. split; [exact Hmi2 |]. eapply agrees_store; eassumption.
    - destruct prev as [P |]; [| exact I].
      destruct Hprev as [Hsm HP]. split; [| exact HP].
      unfold sm'. simpl prev_word. rewrite lt_cnt by (try exact HsC; apply small_bound; exact HP).
      rewrite prefixb_snoc, <- Hsm.
      destruct (Nat.ltb_spec (List.length C) (List.length P)) as [Hlt | Hge].
      + destruct (nth_error P (List.length C)) as [p |] eqn:Hp;
          [| apply nth_error_None in Hp; lia].
        assert (Hxp : x = enc p).
        { assert (Hm := Hag (List.length C) p (or_intror (conj (le_n _) Hp))).
          rewrite Hx in Hm. injection Hm as ->. reflexivity. }
        rewrite Hxp, loadw_enc, eq_byte, andb_true_r. reflexivity.
      + replace (nth_error P (List.length C)) with (@None Byte.byte)
          by (symmetry; apply nth_error_None; exact Hge).
        destruct sm; reflexivity. }
  split; [simpl; exact Hin1 |]. split; [simpl; exact Hout1 |].
  eapply rt_trans; [apply unroll |].
  eapply rt_trans; [| apply repeat_loop].
  apply lift_hole.
  eapply rt_trans; [exact Hrun1 |].
  unfold after_read, main_loop_body. cbn [List.tl].
  unfold literal, relop, binop.
  eapply rt_trans; [apply set_rule with (j := 0%N)
    (locs := [num (byte_word b); num (cnt (List.length C)); num (prev_word prev); num (wasm_bool sm)]);
    [simpl; lia | reflexivity] |].
  eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [apply relop_rule |]. rewrite byte_not_eof.
  eapply rt_trans; [apply br_if_false_rule |].
  eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [apply relop_rule |]. rewrite byte_in_range.
  eapply rt_trans; [apply br_if_false_rule |].
  eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [apply relop_rule |]. rewrite byte_is_lf, Hlf.
  eapply rt_trans; [apply if_false_rule |].
  apply block_rule. apply body_start. unfold byte_branch, literal, relop, binop.
  eapply rt_trans; [apply get_rule with (j := 3%N); reflexivity |].
  eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
  eapply rt_trans; [apply get_rule with (j := 2%N); reflexivity |].
  eapply rt_trans; [apply relop_rule |]. rewrite relop_lt.
  eapply rt_trans; [apply and_rule |].
  eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
  eapply rt_trans; [apply (load8_rule q1 _ _ (List.length C) mi x); try reflexivity; assumption |].
  eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
  eapply rt_trans; [apply relop_rule |]. rewrite relop_eq.
  eapply rt_trans; [apply and_rule |].
  eapply rt_trans; [apply set_rule with (j := 3%N)
    (locs := [num (byte_word b); num (cnt (List.length C)); num (prev_word prev); num (wasm_bool sm')]);
    [simpl; lia | reflexivity] |].
  eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
  eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
  eapply rt_trans; [exact Hrun2 |].
  eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [apply add_rule |].
  change (I32.repr 1) with I32.one. rewrite cnt_succ.
  unfold mframe. rewrite Hlen.
  eapply rt_trans; [apply set_rule with (j := 1%N)
    (locs := [num (byte_word b); num (cnt (S (List.length C))); num (prev_word prev); num (wasm_bool sm')]);
    [simpl; lia | reflexivity] |].
  apply rt_refl.
Qed.

Lemma lf_iter q v C prev sm rest :
  invariant q C prev sm -> stdin (fst q) = Byte.x0a :: rest -> List.length C < line_bound ->
  exists q', invariant q' [] (Some C) true /\ stdin (fst q') = rest /\
    stdout (fst q') = stdout (fst q) ++ line_out (repeats prev C) C /\
    reduce_trans (at_code q (mframe v C prev sm) enter_loop)
      (at_code q' (mframe (num (byte_word Byte.x0a)) [] (Some C) true) enter_loop).
Proof.
  intros Hinv Hin HC.
  pose proof Hinv as [Hready [[mi [Hmi Hag]] Hprev]].
  destruct (read_call q (mframe v C prev sm) [] after_read Hready eq_refl)
    as [q1 [Hready1 [Hin1 [Hout1 [Hkeep1 Hrun1]]]]].
  rewrite Hin in Hrun1, Hin1.
  change (I32.repr (next_read (Byte.x0a :: rest))) with (byte_word Byte.x0a) in Hrun1.
  assert (Hinv1 : invariant q1 C prev sm) by (eapply invariant_keeps; eassumption).
  destruct (end_call_runs q1 (num (byte_word Byte.x0a)) C prev sm
              [BI_local_get 1%N; BI_local_set 2%N; literal 0; BI_local_set 1%N;
               literal 1; BI_local_set 3%N] Hinv1 HC)
    as [q2 [Hready2 [Hin2 [Hout2 [Hkeep2 Hrun2]]]]].
  exists q2.
  split.
  { split; [exact Hready2 |]. split.
    - exists mi. split.
      + rewrite (Hkeep2 ma (or_introl eq_refl)), (Hkeep1 ma (or_introl eq_refl)). exact Hmi.
      + eapply agrees_lf. exact Hag.
    - split; [reflexivity | exact HC]. }
  split; [rewrite Hin2, Hin1; reflexivity |]. split; [congruence |].
  eapply rt_trans; [apply unroll |].
  eapply rt_trans; [| apply repeat_loop].
  apply lift_hole.
  eapply rt_trans; [exact Hrun1 |].
  unfold after_read, main_loop_body. cbn [List.tl].
  unfold literal, relop, binop.
  eapply rt_trans; [apply set_rule with (j := 0%N)
    (locs := [num (byte_word Byte.x0a); num (cnt (List.length C)); num (prev_word prev);
              num (wasm_bool sm)]);
    [simpl; lia | reflexivity] |].
  eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [apply relop_rule |]. rewrite byte_not_eof.
  eapply rt_trans; [apply br_if_false_rule |].
  eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [apply relop_rule |]. rewrite byte_in_range.
  eapply rt_trans; [apply br_if_false_rule |].
  eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [apply relop_rule |]. rewrite byte_is_lf.
  eapply rt_trans; [apply if_true_rule; exact bool_nonzero |].
  apply block_rule. apply body_start.
  eapply rt_trans; [exact Hrun2 |].
  unfold literal.
  eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
  eapply rt_trans; [apply set_rule with (j := 2%N)
    (locs := [num (byte_word Byte.x0a); num (cnt (List.length C)); num (cnt (List.length C));
              num (wasm_bool sm)]);
    [simpl; lia | reflexivity] |].
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [apply set_rule with (j := 1%N)
    (locs := [num (byte_word Byte.x0a); num (cnt 0); num (cnt (List.length C));
              num (wasm_bool sm)]);
    [simpl; lia | reflexivity] |].
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [apply set_rule with (j := 3%N)
    (locs := [num (byte_word Byte.x0a); num (cnt 0); num (cnt (List.length C));
              num (wasm_bool true)]);
    [simpl; lia | reflexivity] |].
  apply rt_refl.
Qed.

Lemma eof_iter q v C prev sm :
  invariant q C prev sm -> stdin (fst q) = [] -> List.length C < line_bound ->
  exists q' f', stdin (fst q') = [] /\ stdout (fst q') = stdout (fst q) ++ pending prev C [] /\
    reduce_trans (at_code q (mframe v C prev sm) enter_loop) (at_code q' f' []).
Proof.
  intros Hinv Hin HC.
  pose proof (proj1 Hinv) as Hready.
  destruct (read_call q (mframe v C prev sm) [] after_read Hready eq_refl)
    as [q1 [Hready1 [Hin1 [Hout1 [Hkeep1 Hrun1]]]]].
  rewrite Hin in Hrun1, Hin1.
  change (I32.repr (next_read [])) with (I32.repr (-1)) in Hrun1.
  assert (Hinv1 : invariant q1 C prev sm) by (eapply invariant_keeps; eassumption).
  set (f1 := mframe (num (I32.repr (-1))) C prev sm).
  assert (Hexit : reduce_trans (at_code q (mframe v C prev sm) enter_loop) (at_code q1 f1 tail_code)).
  { eapply rt_trans; [apply unroll |].
    eapply rt_trans; [| apply exit_loop].
    apply lift_hole.
    eapply rt_trans; [exact Hrun1 |].
    unfold after_read, main_loop_body. cbn [List.tl].
    unfold literal, relop, binop.
    eapply rt_trans; [apply set_rule with (j := 0%N)
      (locs := [num (I32.repr (-1)); num (cnt (List.length C)); num (prev_word prev);
                num (wasm_bool sm)]);
      [simpl; lia | reflexivity] |].
    eapply rt_trans; [apply get_rule with (j := 0%N); reflexivity |].
    eapply rt_trans; [apply const_rule |].
    eapply rt_trans; [apply relop_rule |]. rewrite eof_true.
    eapply rt_trans; [apply br_if_true_rule |].
    apply rt_refl. }
  destruct C as [| c C'].
  - exists q1, f1. split; [simpl in Hin1; exact Hin1 |].
    split; [rewrite pending_eof, Hout1; symmetry; apply List.app_nil_r |].
    eapply rt_trans; [exact Hexit |].
    unfold tail_code. apply body_start. unfold main_tail.
    eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
    eapply rt_trans; [apply if_false_rule |].
    apply block_rule. apply rt_refl.
  - destruct (end_call_runs q1 (num (I32.repr (-1))) (c :: C') prev sm [] Hinv1 HC)
      as [q2 [Hready2 [Hin2 [Hout2 [Hkeep2 Hrun2]]]]].
    exists q2, f1. split; [rewrite Hin2, Hin1; reflexivity |].
    split; [rewrite pending_eof, Hout2, Hout1; reflexivity |].
    eapply rt_trans; [exact Hexit |].
    unfold tail_code. apply body_start. unfold main_tail.
    eapply rt_trans; [apply get_rule with (j := 1%N); reflexivity |].
    eapply rt_trans; [apply if_true_rule; apply cnt_nonzero;
                      [apply small_bound; exact HC | simpl; lia] |].
    apply block_rule. apply body_start.
    eapply rt_trans; [exact Hrun2 |].
    apply rt_refl.
Qed.

Lemma loop_runs : forall input C prev sm q v,
  invariant q C prev sm -> stdin (fst q) = input ->
  Forall (fun l => List.length l < line_bound) (split_lines C input) ->
  exists q' f', stdin (fst q') = [] /\ stdout (fst q') = stdout (fst q) ++ pending prev C input /\
    reduce_trans (at_code q (mframe v C prev sm) enter_loop) (at_code q' f' []).
Proof.
  induction input as [| b rest IH]; intros C prev sm q v Hinv Hin Hlines.
  - exact (eof_iter q v C prev sm Hinv Hin (current_small C [] Hlines)).
  - destruct (Byte.eqb b Byte.x0a) eqn:Hlf.
    + apply byte_dec_bl in Hlf. subst b.
      simpl in Hlines. inversion Hlines as [| ? ? HC Hrest]; subst.
      destruct (lf_iter q v C prev sm rest Hinv Hin HC) as [q1 [Hinv1 [Hin1 [Hout1 Hrun1]]]].
      destruct (IH [] (Some C) true q1 (num (byte_word Byte.x0a)) Hinv1 Hin1 Hrest) as [q2 [f2 [Hin2 [Hout2 Hrun2]]]].
      exists q2, f2. split; [exact Hin2 |]. split.
      * rewrite Hout2, Hout1, pending_lf, List.app_assoc. reflexivity.
      * eapply rt_trans; eassumption.
    + assert (Hlines' : Forall (fun l => List.length l < line_bound) (split_lines (C ++ [b]) rest)).
      { cbn [split_lines] in Hlines. rewrite Hlf in Hlines. exact Hlines. }
      destruct (byte_iter q v C prev sm b rest Hinv Hin Hlf (current_small _ _ Hlines'))
        as [q1 [sm1 [Hinv1 [Hin1 [Hout1 Hrun1]]]]].
      destruct (IH (C ++ [b]) prev sm1 q1 (num (byte_word b)) Hinv1 Hin1 Hlines') as [q2 [f2 [Hin2 [Hout2 Hrun2]]]].
      exists q2, f2. split; [exact Hin2 |]. split.
      * rewrite Hout2, Hout1, pending_byte by exact Hlf. reflexivity.
      * eapply rt_trans; eassumption.
Qed.

Theorem uniq_dedups q f :
  ready q -> Forall (fun line => List.length line < line_bound) (lines (stdin (fst q))) ->
  exists q', stdin (fst q') = [] /\
    stdout (fst q') = stdout (fst q) ++ uniq_output (stdin (fst q)) /\
    reduce_trans (fst q, snd q, f, invocation entry []) (fst q', snd q', f, []).
Proof.
  intros Hready Hlines.
  destruct (uniq_own q 3 uniq_code void_type Hready eq_refl eq_refl) as [a [Ha Hfunc]].
  assert (a = entry) as <-.
  { destruct uniq_export as [i [Hi Hli]]. simpl in Hi.
    destruct Hi as [Hi | [Hi | []]]; injection Hi; intros; subst; try discriminate.
    change (N.of_nat (3 + 3)) with 6%N in Ha. congruence. }
  destruct (mem_facts q Hready) as [mi [Hmi _]].
  assert (Hinv : invariant q [] None true).
  { split; [exact Hready |]. split; [| exact I].
    exists mi. split; [exact Hmi |]. intros i b [Hi | [_ Hi]]; destruct i; discriminate. }
  destruct (loop_runs (stdin (fst q)) [] None true q (num I32.zero) Hinv eq_refl Hlines)
    as [q' [f' [Hin' [Hout' Hrun]]]].
  exists q'. split; [exact Hin' |]. split; [exact Hout' |].
  apply (invoke_native q q' f a uniq_inst 2%N [i32_type; i32_type; i32_type; i32_type]
           ([literal (-1); BI_local_set 2%N; literal 1; BI_local_set 3%N;
             BI_block empty_block [BI_block empty_block [main_loop]; BI_unreachable]] ++ main_tail)
           [] [] [] [num I32.zero; num I32.zero; num I32.zero; num I32.zero] [] f');
    try reflexivity; [exact Hfunc |].
  apply body_start. cbn [List.app]. unfold literal.
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [apply set_rule with (j := 2%N)
    (locs := [num I32.zero; num I32.zero; num (I32.repr (-1)); num I32.zero]);
    [simpl; lia | reflexivity] |].
  eapply rt_trans; [apply const_rule |].
  eapply rt_trans; [apply set_rule with (j := 3%N)
    (locs := [num I32.zero; num (cnt 0); num (I32.repr (-1)); num (wasm_bool true)]);
    [simpl; lia | reflexivity] |].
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
  exact Hrun.
Qed.

End Execution.

(** * Non-vacuity: a concrete store links both modules *)

Section Store.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}.

Definition root_inst0 :=
  Build_moduleinst [read_type; write_type; arg_byte_type]
    [0%N; 1%N; 2%N; 3%N; 4%N; 5%N; 6%N; 7%N] [] [] [] [] [] [].
Definition uniq_inst0 :=
  Build_moduleinst (mod_types uniq_module) [4%N; 5%N; 12%N; 8%N; 9%N; 10%N; 11%N]
    [] [0%N] [] [] [] [].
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
     FC_func_native one_type uniq_inst0 emit_code;
     FC_func_native one_type uniq_inst0 flush_code;
     FC_func_native two_type uniq_inst0 end_line_code;
     FC_func_native void_type uniq_inst0 uniq_code;
     FC_func_native void_type uniq_inst0 (Build_module_func 2%N [] [])]
    [] [Build_meminst (Build_limits 16%N None) (mem_make (16 * 65536)%N)] [] [] [].

Lemma artifacts_linkable : @linkable hfc memory root_module uniq_module.
Proof.
  exists store0, root_inst0, uniq_inst0, 0%N, 1%N, 4%N, 5%N, 11%N.
  split; [| split; [| split; [| split]]].
  - split; [reflexivity |]. split.
    + exists [0%N; 1%N; 2%N; 3%N], [4%N; 5%N; 6%N; 7%N]. split; [reflexivity |]. split.
      * cbn [root_module mod_imports].
        repeat (apply Forall2_cons; [split | ]).
        { exists 0%N, read_type, (FC_func_native read_type root_inst0 read_code).
          repeat split; reflexivity. }
        { unfold root_imports; intros Hm; try discriminate Hm;
          split; intros Hn; first [reflexivity | discriminate Hn]. }
        { exists 1%N, write_type, (FC_func_native write_type root_inst0 write_code).
          repeat split; reflexivity. }
        { unfold root_imports; intros Hm; try discriminate Hm;
          split; intros Hn; first [reflexivity | discriminate Hn]. }
        { exists 0%N, read_type, (FC_func_native read_type root_inst0 count_args_code).
          repeat split; reflexivity. }
        { unfold root_imports; intros Hm; try discriminate Hm;
          split; intros Hn; first [reflexivity | discriminate Hn]. }
        { exists 2%N, arg_byte_type, (FC_func_native arg_byte_type root_inst0 arg_byte_code).
          repeat split; reflexivity. }
        { unfold root_imports; intros Hm; try discriminate Hm;
          split; intros Hn; first [reflexivity | discriminate Hn]. }
        apply Forall2_nil.
      * repeat (constructor; [eexists; split; reflexivity |]). constructor.
    + constructor.
  - split; [reflexivity |]. split.
    + exists [4%N; 5%N; 12%N], [8%N; 9%N; 10%N; 11%N]. split; [reflexivity |]. split.
      * cbn [uniq_module mod_imports].
        repeat (apply Forall2_cons; [split | ]).
        { exists 0%N, read_type, (FC_func_native read_type root_inst0 read_code).
          repeat split; reflexivity. }
        { unfold uniq_imports; intros Hm; try discriminate Hm;
          split; intros Hn; first [reflexivity | discriminate Hn]. }
        { exists 1%N, write_type, (FC_func_native write_type root_inst0 write_code).
          repeat split; reflexivity. }
        { unfold uniq_imports; intros Hm; try discriminate Hm;
          split; intros Hn; first [reflexivity | discriminate Hn]. }
        { exists 2%N, void_type, (FC_func_native void_type uniq_inst0 (Build_module_func 2%N [] [])).
          repeat split; reflexivity. }
        { unfold uniq_imports; intros Hm; try discriminate Hm;
          split; intros Hn; first [reflexivity | discriminate Hn]. }
        apply Forall2_nil.
      * repeat (constructor; [eexists; split; reflexivity |]). constructor.
    + constructor; [| constructor].
      eexists. split; [reflexivity |].
      unfold operations.mem_length. simpl. rewrite mem_make_length.
      vm_compute. discriminate.
  - exists 4%N. split; [left; reflexivity | reflexivity].
  - exists 5%N. split; [right; left; reflexivity | reflexivity].
  - exists 6%N. split; [left; reflexivity | reflexivity].
Qed.

End Store.

Theorem artifact_accepted : UniqContract.accepted root_bytes uniq_bytes.
Proof.
  exists root_module, uniq_module.
  split; [exact root_decodes |]. split; [exact uniq_decodes |].
  intros hfc memory runtime. split; [apply artifacts_linkable |].
  intros stdin stdout ready root_inst uniq_inst adapter_read adapter_write root_read root_write
    entry Hhost Hlinked Hroot_r Hroot_w Huniq q f Hready Hlines.
  assert (exists ma, inst_mems uniq_inst = [ma]) as [ma Hma].
  { destruct (proj2 (Hlinked q Hready)) as [_ [_ Hmems]]. simpl in Hmems.
    destruct (inst_mems uniq_inst) as [| ma [| ? ?]];
      inversion Hmems as [| ? ? ? ? _ Hrest]; subst.
    - exists ma. reflexivity.
    - inversion Hrest. }
  exact (uniq_dedups stdin stdout ready root_inst uniq_inst adapter_read adapter_write
           root_read root_write entry ma Hhost Hlinked Hroot_r Hroot_w Huniq Hma q f Hready Hlines).
Qed.

Print Assumptions artifact_accepted.
