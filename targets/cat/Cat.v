From Stdlib Require Import List NArith ZArith Lia Strings.Byte Strings.String
  Relations.Relation_Operators.
From Wasm Require Import binary_format_parser opsem.
From RootIO Require Import ArtifactBytes Steps Root.
From Specs Require Import RootContract CatContract.

Import ListNotations RootContract.
Local Open Scope string_scope.
Local Open Scope list_scope.

Module I32 := Wasm_int.Int32.
Definition literal n := BI_const_num (VAL_int32 (I32.repr n)).
Definition get_byte := BI_local_get 0%N.
Definition set_byte := BI_local_set 0%N.
Definition compare_i32 op := BI_relop T_i32 (Relop_i op).
Definition empty_block := BT_valtype None.
Definition result_block := BT_valtype (Some word_type).

Definition after_write := [BI_br_if 1%N; BI_drop; BI_br 0%N].
Definition write_path := [literal 1; get_byte; BI_call 1%N] ++ after_write.
Definition classify_path :=
  [get_byte; literal (-1); compare_i32 ROI_ne;
   get_byte; literal 255; compare_i32 (ROI_gt SX_U); BI_br_if 1%N; BI_drop] ++ write_path.
Definition loop_body := [BI_call 0%N; set_byte] ++ classify_path.
Definition copy_loop := BI_loop empty_block loop_body.
Definition copy_body := [BI_block result_block [copy_loop; BI_unreachable]].
Definition copy_code := Build_module_func 0%N [word_type] copy_body.
Definition start_type := Tf [] [].
(* _start. Passes copy's status to root.exit. *)
Definition start_code := Build_module_func 3%N [] [BI_call 3%N; BI_call 2%N].
Definition cat_module :=
  Build_module [read_type; write_type; exit_type; start_type] [copy_code; start_code]
    [] [] [] [] [] None
    [Build_module_import (byte_name "root") (byte_name "read_byte") (MID_func 0%N);
     Build_module_import (byte_name "root") (byte_name "write_byte") (MID_func 1%N);
     Build_module_import (byte_name "root") (byte_name "exit") (MID_func 2%N)]
    [Build_module_export (byte_name "copy") (MED_func 3%N);
     Build_module_export (byte_name "_start") (MED_func 4%N)].

Lemma cat_decodes : run_parse_module cat_bytes = Some cat_module.
Proof. vm_compute. reflexivity. Qed.

Notation ReadByte := RootContract.NextByte.
Notation EndOfInput := RootContract.EndOfInput.
Notation ReadError := RootContract.ReadError.
Definition byte_word b := I32.repr (Z.of_N (Byte.to_N b)).
Definition read_word r := I32.repr (RootContract.read_result r).
Definition status_word (failed : bool) := if failed then I32.one else I32.zero.
Definition write_word failed := I32.repr (RootContract.write_result (negb failed)).
Definition admin_word n := v_to_e (word n).
Definition slot inst n := Build_frame [word n] inst.

Lemma write_word_status failed : write_word failed = status_word failed.
Proof. destruct failed; reflexivity. Qed.

Lemma read_ne_eof r :
  app_relop (Relop_i ROI_ne) (VAL_int32 (read_word r)) (VAL_int32 (I32.repr (-1))) =
  match r with EndOfInput => false | _ => true end.
Proof. destruct r as [b | |]; [destruct b | |]; reflexivity. Qed.

Lemma read_gt_byte r :
  app_relop (Relop_i (ROI_gt SX_U)) (VAL_int32 (read_word r)) (VAL_int32 (I32.repr 255)) =
  match r with ReadByte _ => false | _ => true end.
Proof. destruct r as [b | |]; [destruct b | |]; reflexivity. Qed.

(* Inverting `linked` and `exported` for the decoded module. *)
Section Linking.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}.

Lemma cat_linked_shape (s : store_record) inst root_read root_write :
  linked s cat_module inst (cat_imports root_read root_write) ->
  exists exit copy start,
    inst_funcs inst = [root_read; root_write; exit; copy; start] /\
    lookup_N (s_funcs s) copy = Some (FC_func_native read_type inst copy_code).
Proof.
  intros [_ [imports [own [Hfuncs [Himports Hown]]]]].
  cbn [mod_imports mod_funcs cat_module] in Himports, Hown.
  invert_forall2.
  cbn [imp_module imp_name] in *.
  match goal with
  | H1 : (exists _, _) /\ cat_imports _ _ _ (byte_name "read_byte") ?a,
    H2 : (exists _, _) /\ cat_imports _ _ _ (byte_name "write_byte") ?b |- _ =>
      destruct H1 as [_ H1]; destruct H2 as [_ H2];
      pose proof (proj1 (H1 eq_refl) eq_refl); pose proof (proj2 (H2 eq_refl) eq_refl); subst a b
  end.
  match goal with
  | H1 : exists _, _ /\ lookup_N _ ?c = Some (FC_func_native _ _ copy_code),
    H2 : exists _, _ /\ lookup_N _ ?t = Some (FC_func_native _ _ start_code),
    H3 : (exists _, _) /\ cat_imports _ _ _ (byte_name "exit") ?x |- _ =>
      destruct H1 as [t1 [Ht1 Hc]]; cbn in Ht1; injection Ht1 as <-;
      exists x, c, t; split; assumption
  end.
Qed.

Lemma cat_export_copy inst entry :
  exported cat_module inst "copy" entry ->
  lookup_N (inst_funcs inst) 3%N = Some entry.
Proof.
  intros [index [Hin Hlookup]].
  destruct Hin as [Heq | [Heq | []]].
  - injection Heq as <-. exact Hlookup.
  - vm_compute in Heq. discriminate.
Qed.

Lemma cat_export_start inst entry :
  exported cat_module inst "_start" entry ->
  lookup_N (inst_funcs inst) 4%N = Some entry.
Proof.
  intros [index [Hin Hlookup]].
  destruct Hin as [Heq | [Heq | []]].
  - vm_compute in Heq. discriminate.
  - injection Heq as <-. exact Hlookup.
Qed.

(* With cat.exit's linking, cat's exit import is root's exit and `_start`
   holds start_code. *)
Lemma cat_exit_shape (s : store_record) inst root_read root_write root_exit :
  linked s cat_module inst (cat_exit_imports root_read root_write root_exit) ->
  exists copy start,
    inst_funcs inst = [root_read; root_write; root_exit; copy; start] /\
    lookup_N (s_funcs s) start = Some (FC_func_native start_type inst start_code).
Proof.
  intros [_ [imports [own [Hfuncs [Himports Hown]]]]].
  cbn [mod_imports mod_funcs cat_module] in Himports, Hown.
  invert_forall2.
  cbn [imp_module imp_name] in *.
  match goal with
  | H1 : (exists _, _) /\ cat_exit_imports _ _ _ _ (byte_name "read_byte") ?a,
    H2 : (exists _, _) /\ cat_exit_imports _ _ _ _ (byte_name "write_byte") ?b,
    H3 : (exists _, _) /\ cat_exit_imports _ _ _ _ (byte_name "exit") ?e |- _ =>
      destruct H1 as [_ [H1 _]]; destruct H2 as [_ [H2 _]]; destruct H3 as [_ [_ H3]];
      pose proof (proj1 (H1 eq_refl) eq_refl); pose proof (proj2 (H2 eq_refl) eq_refl);
      pose proof (H3 eq_refl eq_refl); subst a b e
  end.
  match goal with
  | H1 : exists _, _ /\ lookup_N _ ?c = Some (FC_func_native _ _ copy_code),
    H2 : exists _, _ /\ lookup_N _ ?t = Some (FC_func_native _ _ start_code) |- _ =>
      destruct H2 as [t2 [Ht2 Hs]]; cbn in Ht2; injection Ht2 as <-;
      exists c, t; split; [exact Hfuncs | exact Hs]
  end.
Qed.

(* root's witness store from Root.v, extended with cat's functions at
   witness_at 0 and 1. cat's exit import is root's exit. *)
Definition witness_cat_inst :=
  Build_moduleinst [read_type; write_type; exit_type; start_type]
    [witness_read; witness_write; witness_exit; witness_at 0; witness_at 1]
    [] [] [] [] [] [].

Definition witness_cat_store : store_record :=
  witness_store_with
    [FC_func_native read_type witness_cat_inst copy_code;
     FC_func_native start_type witness_cat_inst start_code].

Lemma cat_is_linkable : cat_linkable root_module cat_module.
Proof.
  destruct witness_exports as [Hread [Hwrite _]].
  exists witness_cat_store, witness_inst, witness_cat_inst,
    witness_adapter_read, witness_adapter_write, witness_read, witness_write, (witness_at 0).
  split.
  - eapply linked_weaken; [| apply witness_linked].
    intros module_name import_name address [Hrw _]. exact Hrw.
  - split; [| split; [exact Hread | split; [exact Hwrite |]]].
    + split; [reflexivity |].
      exists [witness_read; witness_write; witness_exit], [witness_at 0; witness_at 1]. split; [reflexivity |]. split.
      * apply Forall2_cons;
          [split; [eexists; reflexivity | intros _; split; intro Hname;
            [reflexivity | vm_compute in Hname; discriminate]] |].
        apply Forall2_cons;
          [split; [eexists; reflexivity | intros _; split; intro Hname;
            [vm_compute in Hname; discriminate | reflexivity]] |].
        apply Forall2_cons;
          [split; [eexists; reflexivity | intros _; split; intro Hname;
            vm_compute in Hname; discriminate] |].
        apply Forall2_nil.
      * apply Forall2_cons; [eexists; split; reflexivity |].
        apply Forall2_cons; [eexists; split; reflexivity | apply Forall2_nil].
    + exists 3%N. split; [left; reflexivity | reflexivity].
Qed.

Lemma cat_is_exit_linkable : cat_exit_linkable root_module cat_module.
Proof.
  destruct witness_exports as [Hread [Hwrite _]].
  exists witness_cat_store, witness_inst, witness_cat_inst,
    witness_adapter_read, witness_adapter_write, witness_read, witness_write, witness_exit,
    (witness_at 1).
  split.
  - eapply linked_weaken; [| apply witness_linked].
    intros module_name import_name address [Hrw _]. exact Hrw.
  - split; [| split; [exact Hread | split; [exact Hwrite |
      split; [exact witness_exit_export |]]]].
    + split; [reflexivity |].
      exists [witness_read; witness_write; witness_exit], [witness_at 0; witness_at 1].
      split; [reflexivity |]. split.
      * repeat apply Forall2_cons; try apply Forall2_nil;
          (split; [eexists; reflexivity |]); split.
        1-6: intros _; repeat split; intro Hname;
          solve [reflexivity | vm_compute in Hname; discriminate].
      * apply Forall2_cons; [eexists; split; reflexivity |].
        apply Forall2_cons; [eexists; split; reflexivity | apply Forall2_nil].
    + exists 4%N. split; [right; left; reflexivity | reflexivity].
Qed.

End Linking.

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Lemma get_step q inst n prefix tail :
  reduce (fst q) (snd q) (slot inst n) (v_to_e_list prefix ++ AI_basic get_byte :: tail)
    (fst q) (snd q) (slot inst n) (v_to_e_list prefix ++ admin_word n :: tail).
Proof. apply local_get_step. reflexivity. Qed.

Lemma set_step q inst old n tail :
  reduce (fst q) (snd q) (slot inst old) (admin_word n :: AI_basic set_byte :: tail)
    (fst q) (snd q) (slot inst n) tail.
Proof.
  apply (local_set_step q (slot inst old) (slot inst n) 0%N (word n) (word old) [] tail);
    [reflexivity | cbn; lia | reflexivity].
Qed.

Lemma compare_step q f prefix a b op test tail :
  app_relop (Relop_i op) (VAL_int32 a) (VAL_int32 b) = test ->
  reduce (fst q) (snd q) f
    (v_to_e_list prefix ++ admin_word a :: admin_word b :: AI_basic (compare_i32 op) :: tail)
    (fst q) (snd q) f (v_to_e_list prefix ++ admin_word (wasm_bool test) :: tail).
Proof. apply relop_i32_step. Qed.

Lemma branch_true q f n status index tail :
  n <> I32.zero ->
  reduce (fst q) (snd q) f (admin_word status :: admin_word n :: AI_basic (BI_br_if index) :: tail)
    (fst q) (snd q) f (admin_word status :: AI_basic (BI_br index) :: tail).
Proof. apply (br_if_true_step q f [word status]). Qed.

Lemma branch_false_drop q f status index tail :
  reduce_trans (at_code q f (admin_word status :: admin_word I32.zero :: AI_basic (BI_br_if index) ::
    AI_basic BI_drop :: tail)) (at_code q f tail).
Proof.
  eapply step_then; [apply (br_if_false_step q f [word status]) |].
  apply one_step, (drop_step q f [] (word status)).
Qed.

Lemma call_one q q' f index address prefix args result tail :
  lookup_N (inst_funcs (f_inst f)) index = Some address ->
  reduce_trans (at_code q f (invocation address args))
               (at_code q' f [admin_word result]) ->
  reduce_trans (at_code q f (v_to_e_list prefix ++ v_to_e_list args ++ AI_basic (BI_call index) :: tail))
               (at_code q' f (v_to_e_list prefix ++ admin_word result :: tail)).
Proof. intros Hlink Hcall. exact (prefix_call q q' f index address prefix args [word result] tail Hlink Hcall). Qed.

Definition instr := AI_basic.
Definition loop_label body := AI_label 0 [instr copy_loop] body.
Definition done_label body := AI_label 1 [] (body ++ [instr BI_unreachable]).
Definition in_loop body := [done_label [loop_label body]].
Definition enter_loop := [done_label [instr copy_loop]].

Lemma lift_loop q f es q' f' es' :
  reduce_trans (at_code q f es) (at_code q' f' es') ->
  reduce_trans (at_code q f (in_loop es)) (at_code q' f' (in_loop es')).
Proof.
  apply (lift_run (LH_rec [] 1 [] (LH_rec [] 0 [instr copy_loop] (LH_base [] []) [instr BI_unreachable]) []) in_loop).
  intro body. simpl. now rewrite List.app_nil_r.
Qed.

Lemma unroll q f :
  reduce_trans (at_code q f enter_loop) (at_code q f (in_loop (to_e_list loop_body))).
Proof.
  apply (lift_run (LH_rec [] 1 [] (LH_base [] [instr BI_unreachable]) [])
    (fun code => [done_label code])).
  - intro code. unfold done_label. simpl. now rewrite ?List.app_nil_r.
  - apply one_step.
    eapply r_loop with (vs := []) (t1s := []) (t2s := []); reflexivity.
Qed.

Lemma repeat_loop q f :
  reduce_trans (at_code q f (in_loop [instr (BI_br 0%N)])) (at_code q f enter_loop).
Proof.
  apply (lift_run (LH_rec [] 1 [] (LH_base [] [instr BI_unreachable]) [])
    (fun code => [done_label code])).
  - intro code. unfold done_label. simpl. now rewrite ?List.app_nil_r.
  - apply one_step, r_simple.
    eapply rs_br with (vs := []) (lh := LH_base [] []); reflexivity.
Qed.

Lemma exit_loop q f status tail :
  reduce_trans (at_code q f (in_loop (admin_word status :: instr (BI_br 1%N) :: tail)))
               (at_code q f [admin_word status]).
Proof.
  apply one_step, r_simple.
  eapply rs_br with (vs := [admin_word status])
    (lh := LH_rec [] 0 [instr copy_loop] (LH_base [] tail) [instr BI_unreachable]).
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Definition read_status r := match r with EndOfInput => false | _ => true end.
Definition read_stops r := match r with ReadByte _ => false | _ => true end.
Definition after_classify := [BI_br_if 1%N; BI_drop] ++ write_path.

Lemma classify_read q inst r :
  reduce_trans (at_code q (slot inst (read_word r)) (to_e_list classify_path))
    (at_code q (slot inst (read_word r))
      (admin_word (status_word (read_status r)) ::
       admin_word (status_word (read_stops r)) :: to_e_list after_classify)).
Proof.
  cbn [classify_path to_e_list List.map List.app].
  eapply step_then.
  - apply (get_step q inst (read_word r) []).
  - eapply step_then.
    + apply (compare_step q (slot inst (read_word r)) []), read_ne_eof.
    + eapply step_then.
      * apply (get_step q inst (read_word r) [word (status_word (read_status r))]).
      * apply one_step.
        apply (compare_step q (slot inst (read_word r)) [word (status_word (read_status r))]),
          read_gt_byte.
Qed.

Section Linked.
Context (cat_inst root_inst : moduleinst).
Context (root_read root_write adapter_read adapter_write : funcaddr).
Context (cat_read_link : lookup_N (inst_funcs cat_inst) 0%N = Some root_read).
Context (cat_write_link : lookup_N (inst_funcs cat_inst) 1%N = Some root_write).
Context (root_read_export : exported root_module root_inst "read_byte" root_read).
Context (root_write_export : exported root_module root_inst "write_byte" root_write).
Context (stdin stdout : host_state -> list Byte.byte).

Definition good :=
  cat_linked root_module cat_module root_inst cat_inst
    adapter_read adapter_write root_read root_write.

Definition read_event q r q' : Prop :=
  good q /\ read_call stdin stdout adapter_read q r q'.

Definition write_event q b failed q' : Prop :=
  good q /\ write_call stdin stdout adapter_write q b (negb failed) q'.

Lemma call_root_read q r q' f :
  read_event q r q' ->
  reduce_trans (at_code q f (invocation root_read []))
               (at_code q' f [admin_word (read_word r)]).
Proof.
  intros [[Hroot _] [Hcall _]].
  exact (root_read_forwards (snd q) root_inst adapter_read adapter_write root_read
    Hroot root_read_export (fst q) (fst q') (snd q') (read_word r) Hcall f).
Qed.

Lemma call_root_write q b failed q' f :
  write_event q b failed q' ->
  reduce_trans (at_code q f (invocation root_write [word (byte_word b)]))
               (at_code q' f [admin_word (status_word failed)]).
Proof.
  intros [[Hroot _] [Hcall _]].
  rewrite <- write_word_status.
  exact (root_write_forwards (snd q) root_inst adapter_read adapter_write root_write
    Hroot root_write_export (fst q) (fst q') (snd q') (byte_word b) (write_word failed) Hcall f).
Qed.

Lemma read_iteration q q' old r :
  read_event q r q' ->
  reduce_trans (at_code q (slot cat_inst old) enter_loop)
    (at_code q' (slot cat_inst (read_word r))
      (in_loop (admin_word (status_word (read_status r)) ::
                admin_word (status_word (read_stops r)) :: to_e_list after_classify))).
Proof.
  intro Hread. eapply rt_trans; [apply unroll |].
  apply lift_loop.
  eapply rt_trans.
  - apply (call_one q q' (slot cat_inst old) 0%N root_read [] []).
    + exact cat_read_link.
    + apply call_root_read; exact Hread.
  - eapply step_then; [apply set_step | apply classify_read].
Qed.

Lemma write_iteration q mid next old b failed :
  read_event q (ReadByte b) mid ->
  write_event mid b failed next ->
  reduce_trans (at_code q (slot cat_inst old) enter_loop)
    (at_code next (slot cat_inst (byte_word b))
      (in_loop (admin_word I32.one :: admin_word (status_word failed) :: to_e_list after_write))).
Proof.
  intros Hread Hwrite. eapply rt_trans; [eapply read_iteration; exact Hread |].
  apply lift_loop.
  eapply rt_trans.
  - apply branch_false_drop.
  - eapply step_then.
    + apply (get_step mid cat_inst (byte_word b) [word I32.one]).
    + apply (call_one mid next (slot cat_inst (byte_word b)) 1%N root_write
        [word I32.one] [word (byte_word b)]).
      * exact cat_write_link.
      * apply call_root_write; exact Hwrite.
Qed.

Lemma finish_branch q f status tail :
  reduce_trans (at_code q f (in_loop (admin_word status :: admin_word I32.one ::
                                      instr (BI_br_if 1%N) :: tail)))
               (at_code q f [admin_word status]).
Proof.
  eapply rt_trans; [apply lift_loop, one_step, branch_true | apply exit_loop].
  discriminate.
Qed.

(* A host trace with the copied bytes and failure flag it determines. *)
Inductive transfer : machine -> list RootContract.read_event -> list bool ->
    list Byte.byte -> bool -> machine -> Prop :=
| TransferEnd q q' reads writes :
    read_event q EndOfInput q' -> transfer q (EndOfInput :: reads) writes [] false q'
| TransferReadError q q' reads writes :
    read_event q ReadError q' -> transfer q (ReadError :: reads) writes [] true q'
| TransferWriteError q mid q' b reads writes :
    read_event q (ReadByte b) mid -> write_event mid b true q' ->
    transfer q (ReadByte b :: reads) (false :: writes) [] true q'
| TransferByte q mid next q' b reads writes rest failed :
    read_event q (ReadByte b) mid -> write_event mid b false next ->
    transfer next reads writes rest failed q' ->
    transfer q (ReadByte b :: reads) (true :: writes) (b :: rest) failed q'.

Lemma serves_transfer q reads writes q' :
  serves stdin stdout adapter_read adapter_write good q reads writes q' ->
  exists copied failed, transfer q reads writes copied failed q'.
Proof.
  intro Hserves; induction Hserves as
    [q q' reads writes Hgood Hread | q q' reads writes Hgood Hread |
     q mid q' b reads writes Hgood Hread Hmid Hwrite |
     q mid next q' b reads writes Hgood Hread Hmid Hwrite Hrest IH].
  - exists [], false. apply TransferEnd. split; assumption.
  - exists [], true. apply TransferReadError. split; assumption.
  - exists [], true. apply TransferWriteError with (mid := mid); split; assumption.
  - destruct IH as [copied [failed Htransfer]].
    exists (b :: copied), failed.
    eapply TransferByte with (mid := mid) (next := next); [split | split | exact Htransfer];
      assumption.
Qed.

Definition copy_outcome (failed : bool) copied :=
  if failed then CatContract.Failed copied else CatContract.Copied copied.

Lemma transfer_matches_contract q reads writes copied failed q' :
  transfer q reads writes copied failed q' ->
  CatContract.copy_spec reads writes = Some (copy_outcome failed copied).
Proof.
  intro Htransfer; induction Htransfer; simpl; try reflexivity.
  rewrite IHHtransfer. destruct failed; reflexivity.
Qed.

Lemma transfer_exec q reads writes copied failed q' :
  transfer q reads writes copied failed q' ->
  forall old, exists last,
    reduce_trans (at_code q (slot cat_inst old) enter_loop)
                 (at_code q' (slot cat_inst last) [admin_word (status_word failed)]).
Proof.
  intro Htransfer; induction Htransfer as
    [q q' reads writes Hread | q q' reads writes Hread |
     q mid q' b reads writes Hread Hwrite |
     q mid next q' b reads writes rest failed Hread Hwrite Hrest IH]; intro old.
  - exists (read_word EndOfInput).
    eapply rt_trans; [eapply read_iteration; exact Hread | apply finish_branch].
  - exists (read_word ReadError).
    eapply rt_trans; [eapply read_iteration; exact Hread | apply finish_branch].
  - exists (byte_word b).
    eapply rt_trans; [eapply write_iteration; eassumption | apply finish_branch].
  - destruct (IH (byte_word b)) as [last Hrun]. exists last.
    eapply rt_trans; [eapply write_iteration; eassumption |].
    eapply rt_trans; [apply lift_loop, branch_false_drop |].
    eapply rt_trans; [apply repeat_loop | exact Hrun].
Qed.

Lemma transfer_streams q reads writes copied failed q' :
  transfer q reads writes copied failed q' ->
  stdout (fst q') = stdout (fst q) ++ copied /\
  (exists rest, stdin (fst q) = copied ++ rest) /\
  (failed = false -> stdin (fst q) = copied /\ stdin (fst q') = []).
Proof.
  intro Htransfer; induction Htransfer as
    [q q' reads writes Hread | q q' reads writes Hread |
     q mid q' b reads writes Hread Hwrite |
     q mid next q' b reads writes copied failed Hread Hwrite Hrest IH].
  - destruct Hread as [_ [_ [Hout [Hin Hin']]]].
    rewrite List.app_nil_r. repeat split; try assumption. now exists [].
  - destruct Hread as [_ [_ [Hout Hin]]].
    rewrite List.app_nil_r. split; [exact Hout |].
    split; [now exists (stdin (fst q)) | discriminate].
  - destruct Hread as [_ [_ [Hout Hin]]], Hwrite as [_ [_ [Hmid Hout']]].
    cbn in Hout'. rewrite List.app_nil_r in Hout' |- *. split; [congruence |].
    split; [now exists (stdin (fst q)) | discriminate].
  - destruct Hread as [_ [_ [Hout Hin]]], Hwrite as [_ [_ [Hin' Hout']]].
    cbn in Hout'.
    destruct IH as [Hcopied [[rest Hrest'] Hsuccess]].
    split.
    + rewrite Hcopied, Hout', Hout, <- List.app_assoc. reflexivity.
    + split.
      * exists rest. now rewrite Hin, <- Hin', Hrest'.
      * intro Hsuccess'. destruct (Hsuccess Hsuccess') as [Hinput Hempty].
        split; [now rewrite Hin, <- Hin', Hinput | exact Hempty].
Qed.

Lemma call_copy q caller entry reads writes copied failed q' :
  lookup_N (s_funcs (snd q)) entry = Some (FC_func_native read_type cat_inst copy_code) ->
  transfer q reads writes copied failed q' ->
  reduce_trans (at_code q caller (invocation entry []))
               (at_code q' caller [admin_word (status_word failed)]).
Proof.
  intros Hentry Htransfer.
  destruct (transfer_exec _ _ _ _ _ _ Htransfer I32.zero) as [last Hloop].
  apply (invoke_native (fst q) (snd q) (fst q') (snd q') caller cat_inst entry 0%N
    [] [word_type] [word_type] [word I32.zero] copy_body [] [word (status_word failed)]
    (slot cat_inst last)); try reflexivity; [exact Hentry |].
  eapply step_then; [| exact Hloop].
  eapply r_block with (vs := []) (t1s := []) (t2s := [word_type]); reflexivity.
Qed.

Lemma copy_trace q entry reads writes q' :
  lookup_N (s_funcs (snd q)) entry = Some (FC_func_native read_type cat_inst copy_code) ->
  serves stdin stdout adapter_read adapter_write good q reads writes q' ->
  exists outcome,
    copy_spec reads writes = Some outcome /\
    (forall caller,
       reduce_trans (fst q, snd q, caller, invocation entry [])
                    (fst q', snd q', caller, [v_to_e (CatContract.i32 (status outcome))])) /\
    stdout (fst q') = stdout (fst q) ++ written outcome /\
    (exists rest, stdin (fst q) = written outcome ++ rest) /\
    match outcome with
    | Copied copied => stdin (fst q) = copied /\ stdin (fst q') = []
    | Failed _ => True
    end.
Proof.
  intros Hentry Hserves.
  destruct (serves_transfer _ _ _ _ Hserves) as [copied [failed Htransfer]].
  exists (copy_outcome failed copied).
  split; [eapply transfer_matches_contract; exact Htransfer |].
  destruct (transfer_streams _ _ _ _ _ _ Htransfer) as [Hout [Hprefix Hsuccess]].
  split.
  - intro caller. pose proof (call_copy q caller entry _ _ _ _ _ Hentry Htransfer) as Hrun.
    destruct failed; exact Hrun.
  - destruct failed; cbn [copy_outcome written].
    + split; [exact Hout | split; [exact Hprefix | exact I]].
    + split; [exact Hout | split; [exact Hprefix | exact (Hsuccess eq_refl)]].
Qed.

Section Progress.
Context (ready : machine -> Prop).
Hypothesis read_ready : forall q, ready q ->
  exists q', ready q' /\ read_event q
    (match stdin (fst q) with [] => EndOfInput | b :: _ => ReadByte b end) q'.
Hypothesis write_ready : forall q b, ready q ->
  exists q', ready q' /\ write_event q b false q'.

Lemma finite_transfer input q :
  ready q -> stdin (fst q) = input ->
  exists reads writes q', transfer q reads writes input false q'.
Proof.
  revert q. induction input as [| b rest IH]; intros q Hready Hinput.
  - destruct (read_ready q Hready) as [q' [_ Hread]].
    rewrite Hinput in Hread. exists [EndOfInput], [], q'. now apply TransferEnd.
  - destruct (read_ready q Hready) as [mid [Hmid Hread]].
    rewrite Hinput in Hread.
    destruct (write_ready mid b Hmid) as [next [Hnext Hwrite]].
    pose proof Hread as [_ [_ [_ Hremaining]]].
    pose proof Hwrite as [_ [_ [Hunchanged _]]].
    assert (Hrest : stdin (fst next) = rest) by congruence.
    destruct (IH next Hnext Hrest) as [reads [writes [q' Htransfer]]].
    exists (ReadByte b :: reads), (true :: writes), q'. eapply TransferByte; eassumption.
Qed.

Lemma copy_finite q entry :
  lookup_N (s_funcs (snd q)) entry = Some (FC_func_native read_type cat_inst copy_code) ->
  ready q ->
  exists q',
    (forall caller,
       reduce_trans (fst q, snd q, caller, invocation entry [])
                    (fst q', snd q', caller, [v_to_e (CatContract.i32 0)])) /\
    stdout (fst q') = stdout (fst q) ++ stdin (fst q) /\ stdin (fst q') = [].
Proof.
  intros Hentry Hready.
  destruct (finite_transfer _ q Hready eq_refl) as [reads [writes [q' Htransfer]]].
  destruct (transfer_streams _ _ _ _ _ _ Htransfer) as [Hout [_ Hsuccess]].
  exists q'. split; [| split; [exact Hout | exact (proj2 (Hsuccess eq_refl))]].
  intro caller. exact (call_copy q caller entry _ _ _ _ _ Hentry Htransfer).
Qed.

End Progress.
End Linked.

Lemma serves_good stdin stdout adapter_read adapter_write good q reads writes q' :
  serves stdin stdout adapter_read adapter_write good q reads writes q' -> good q.
Proof. intro Hserves; destruct Hserves; assumption. Qed.

(* Everything the statement needs about the linked cat instance, from one
   linked state and the copy export. *)
Lemma cat_links (s : store_record) cat_inst root_read root_write entry :
  linked s cat_module cat_inst (cat_imports root_read root_write) ->
  exported cat_module cat_inst "copy" entry ->
  lookup_N (inst_funcs cat_inst) 0%N = Some root_read /\
  lookup_N (inst_funcs cat_inst) 1%N = Some root_write /\
  lookup_N (s_funcs s) entry = Some (FC_func_native read_type cat_inst copy_code).
Proof.
  intros Hlinked Hexport.
  destruct (cat_linked_shape s cat_inst root_read root_write Hlinked)
    as [exit [copy [start [Hfuncs Hcopy]]]].
  pose proof (cat_export_copy cat_inst entry Hexport) as Hentry.
  rewrite Hfuncs in Hentry |- *. injection Hentry as <-.
  split; [reflexivity | split; [reflexivity | exact Hcopy]].
Qed.

Lemma cat_copies_traces : copies_traces root_module cat_module.
Proof.
  intros stdin stdout root_inst cat_inst adapter_read adapter_write root_read root_write entry
    Hread_export Hwrite_export Hcopy_export q reads writes q' Hserves.
  destruct (serves_good _ _ _ _ _ _ _ _ _ Hserves) as [_ Hcat].
  destruct (cat_links _ _ _ _ _ Hcat Hcopy_export) as [Hlink_read [Hlink_write Hentry]].
  eapply copy_trace with (root_inst := root_inst) (adapter_read := adapter_read)
    (adapter_write := adapter_write); eassumption.
Qed.

Lemma cat_copies_stdin : copies_stdin root_module cat_module.
Proof.
  intros stdin stdout ready root_inst cat_inst adapter_read adapter_write root_read root_write
    entry Hread_export Hwrite_export Hcopy_export Hgood Hread_ready Hwrite_ready q Hready.
  destruct (Hgood q Hready) as [_ Hcat].
  destruct (cat_links _ _ _ _ _ Hcat Hcopy_export) as [Hlink_read [Hlink_write Hentry]].
  eapply copy_finite with (root_inst := root_inst) (adapter_read := adapter_read)
    (adapter_write := adapter_write) (ready := ready); try eassumption.
  - intros q0 Hready0. destruct (Hread_ready q0 Hready0) as [q1 [Hready1 Hcall]].
    exists q1. split; [exact Hready1 | split; [apply Hgood; exact Hready0 | exact Hcall]].
  - intros q0 b Hready0. destruct (Hwrite_ready q0 b Hready0) as [q1 [Hready1 Hcall]].
    exists q1. split; [exact Hready1 | split; [apply Hgood; exact Hready0 | exact Hcall]].
Qed.

End Execution.

Theorem copy_accepted : CatContract.copy root_bytes cat_bytes.
Proof.
  exists root_module, cat_module.
  split; [exact root_decodes |]. split; [exact cat_decodes |].
  intros hfc memory runtime.
  split; [apply cat_is_linkable |].
  split; [apply cat_copies_traces | apply cat_copies_stdin].
Qed.

Print Assumptions copy_accepted.

(** * cat.exit *)

(* A trace served under a stronger invariant is served under a weaker one. *)
Lemma serves_weaken {hfc : host_function_class} {memory : BlockUpdateMemory}
    {runtime : @host hfc memory} stdin stdout adapter_read adapter_write
    (good good' : machine -> Prop) q reads writes q' :
  (forall q0, good q0 -> good' q0) ->
  serves stdin stdout adapter_read adapter_write good q reads writes q' ->
  serves stdin stdout adapter_read adapter_write good' q reads writes q'.
Proof.
  intros Hgood Hserves. induction Hserves.
  - eapply serves_end; eauto.
  - eapply serves_read_error; eauto.
  - eapply serves_write_error; eauto.
  - eapply serves_byte; eauto.
Qed.

Lemma cat_exit_proof {hfc : host_function_class} {memory : BlockUpdateMemory}
    (runtime : @host hfc memory) :
  @exits_with_status hfc memory runtime root_module cat_module.
Proof.
  intros stdin stdout root_inst cat_inst adapter_read adapter_write root_read root_write root_exit
    entry Hread_export Hwrite_export Hexit_export Hstart_export q reads writes mid Hserves.
  destruct (serves_good _ _ _ _ _ _ _ _ _ Hserves) as [_ Hcat].
  destruct (cat_exit_shape _ _ _ _ _ Hcat) as [copy [start [Hfuncs Hstart]]].
  pose proof (cat_export_start _ _ Hstart_export) as Hentry.
  rewrite Hfuncs in Hentry. cbn in Hentry. injection Hentry as Hentry. subst entry.
  (* cat.exit's linking includes cat.copy's linking, so the copy trace applies. *)
  assert (Hcopy_export : exported cat_module cat_inst "copy" copy)
    by (exists 3%N; split; [left; reflexivity | rewrite Hfuncs; reflexivity]).
  assert (Hcopy_serves : serves stdin stdout adapter_read adapter_write
    (cat_linked root_module cat_module root_inst cat_inst
       adapter_read adapter_write root_read root_write) q reads writes mid).
  { eapply serves_weaken; [| exact Hserves].
    intros q0 [Hroot Hcat0]. split; [exact Hroot |].
    eapply linked_weaken; [| exact Hcat0]. intros ? ? ? H. exact (proj1 H). }
  destruct (cat_copies_traces _ _ _ _ _ _ _ _ _ Hread_export Hwrite_export Hcopy_export
    q reads writes mid Hcopy_serves) as [outcome [Hspec [Hcall _]]].
  exists outcome. split; [exact Hspec |].
  intros q' final Hend Hexit caller.
  exact (launch _ _ _ _ _ _ caller cat_inst start copy root_exit 3%N 3%N 2%N
    (i32 (status outcome)) final Hstart
    ltac:(rewrite Hfuncs; reflexivity) ltac:(rewrite Hfuncs; reflexivity) Hcall Hend Hexit).
Qed.

Theorem exit_status_accepted : CatContract.exit_status root_bytes cat_bytes.
Proof.
  exists root_module, cat_module.
  split; [exact root_decodes |]. split; [exact cat_decodes |].
  intros hfc memory runtime.
  split; [apply cat_is_exit_linkable | exact (cat_exit_proof runtime)].
Qed.

Print Assumptions exit_status_accepted.
