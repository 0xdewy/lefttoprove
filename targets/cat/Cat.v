From Stdlib Require Import List NArith ZArith Lia Strings.Byte Strings.String
  Relations.Relation_Operators.
From Wasm Require Import binary_format_parser opsem.
From RootIO Require Import ArtifactBytes Root.
From Specs Require Import RootContract CatContract.

Import ListNotations.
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
Definition copy_code :=
  Build_module_func 0%N [word_type] [BI_block result_block [copy_loop; BI_unreachable]].
Definition start_type := Tf [] [].
Definition start_code :=
  Build_module_func 2%N [] [BI_call 3%N; BI_if empty_block [BI_call 2%N; BI_unreachable] []].
Definition cat_module :=
  Build_module [read_type; write_type; start_type] [copy_code; start_code]
    [] [] [] [] [] None
    [Build_module_import (byte_name "root") (byte_name "read_byte") (MID_func 0%N);
     Build_module_import (byte_name "root") (byte_name "write_byte") (MID_func 1%N);
     Build_module_import (byte_name "root_host") (byte_name "fail") (MID_func 2%N)]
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

Section Execution.
Context {hfc : host_function_class} {memory : BlockUpdateMemory}
        {runtime : @host hfc memory}.

Definition machine := (host_state * store_record)%type.
Definition config := (host_state * store_record * frame * list administrative_instruction)%type.
Definition at_code (q : machine) f es : config := (fst q, snd q, f, es).

Lemma one_step q f es q' f' es' :
  reduce (fst q) (snd q) f es (fst q') (snd q') f' es' ->
  reduce_trans (at_code q f es) (at_code q' f' es').
Proof. intro Hstep; apply rt_step; exact Hstep. Qed.

Lemma step_then q f es q' f' es' finish :
  reduce (fst q) (snd q) f es (fst q') (snd q') f' es' ->
  reduce_trans (at_code q' f' es') finish ->
  reduce_trans (at_code q f es) finish.
Proof. intros Hstep Hrun. eapply rt_trans; [apply one_step; exact Hstep | exact Hrun]. Qed.

Lemma lift_run {n} (hole : lholed n) (ctx : list administrative_instruction -> list administrative_instruction) q f es q' f' es' :
  (forall body, lfill hole body = ctx body) ->
  reduce_trans (at_code q f es) (at_code q' f' es') ->
  reduce_trans (at_code q f (ctx es)) (at_code q' f' (ctx es')).
Proof.
  intros Hfill Hrun.
  set (lift := fun (c : config) =>
    let '(hs, s, frame, code) := c in (hs, s, frame, ctx code)).
  change (reduce_trans (lift (at_code q f es)) (lift (at_code q' f' es'))).
  induction Hrun.
  - apply rt_step.
    destruct x as [[[hs s] f0] body], y as [[[hs' s'] f1] body']; simpl in *.
    eapply r_label; [exact H | apply Hfill | apply Hfill].
  - apply rt_refl.
  - eapply rt_trans; eauto.
Qed.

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

Lemma prefix_call q q' f index address prefix args result tail :
  lookup_N (inst_funcs (f_inst f)) index = Some address ->
  reduce_trans (at_code q f (invocation address args))
               (at_code q' f [admin_word result]) ->
  reduce_trans (at_code q f (v_to_e_list prefix ++ v_to_e_list args ++ instr (BI_call index) :: tail))
               (at_code q' f (v_to_e_list prefix ++ admin_word result :: tail)).
Proof.
  intros Hlink Hcall.
  replace (v_to_e_list prefix ++ v_to_e_list args ++ instr (BI_call index) :: tail)
    with (v_to_e_list prefix ++ (v_to_e_list args ++ [instr (BI_call index)]) ++ tail)
    by now rewrite <- List.app_assoc.
  apply (lift_run (LH_base prefix tail) (fun body => v_to_e_list prefix ++ body ++ tail)
    q f (v_to_e_list args ++ [instr (BI_call index)]) q' f [admin_word result]).
  - reflexivity.
  - eapply step_then; [apply call_import; exact Hlink | exact Hcall].
Qed.

Lemma get_step q inst n prefix tail :
  reduce (fst q) (snd q) (slot inst n) (v_to_e_list prefix ++ instr get_byte :: tail)
    (fst q) (snd q) (slot inst n) (v_to_e_list prefix ++ admin_word n :: tail).
Proof.
  eapply r_label with (lh := LH_base prefix tail)
    (es := [instr get_byte]) (es' := [admin_word n]).
  - apply r_local_get. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma set_step q inst old n tail :
  reduce (fst q) (snd q) (slot inst old) (admin_word n :: instr set_byte :: tail)
    (fst q) (snd q) (slot inst n) tail.
Proof.
  eapply r_label with (lh := LH_base [] tail)
    (es := [admin_word n; instr set_byte]) (es' := []).
  - eapply r_local_set with (vd := word old); reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma compare_step q f prefix a b op test tail :
  app_relop (Relop_i op) (VAL_int32 a) (VAL_int32 b) = test ->
  reduce (fst q) (snd q) f
    (v_to_e_list prefix ++ admin_word a :: admin_word b :: instr (compare_i32 op) :: tail)
    (fst q) (snd q) f (v_to_e_list prefix ++ admin_word (wasm_bool test) :: tail).
Proof.
  intro Htest. subst test.
  eapply r_label with (lh := LH_base prefix tail)
    (es := [admin_word a; admin_word b; instr (compare_i32 op)])
    (es' := [admin_word (wasm_bool (app_relop (Relop_i op) (VAL_int32 a) (VAL_int32 b)))]).
  - apply r_simple, rs_relop. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma branch_true q f n status index tail :
  n <> I32.zero ->
  reduce (fst q) (snd q) f (admin_word status :: admin_word n :: instr (BI_br_if index) :: tail)
    (fst q) (snd q) f (admin_word status :: instr (BI_br index) :: tail).
Proof.
  intro Hn.
  eapply r_label with (lh := LH_base [word status] tail)
    (es := [admin_word n; instr (BI_br_if index)]) (es' := [instr (BI_br index)]).
  - apply r_simple, rs_br_if_true. exact Hn.
  - reflexivity.
  - reflexivity.
Qed.

Lemma branch_false_drop q f status index tail :
  reduce_trans (at_code q f (admin_word status :: admin_word I32.zero :: instr (BI_br_if index) ::
    instr BI_drop :: tail)) (at_code q f tail).
Proof.
  eapply step_then.
  - eapply r_label with (lh := LH_base [word status] (instr BI_drop :: tail))
      (es := [admin_word I32.zero; instr (BI_br_if index)]) (es' := []).
    + apply r_simple, rs_br_if_false. reflexivity.
    + reflexivity.
    + reflexivity.
  - apply one_step.
    eapply r_label with (lh := LH_base [] tail) (es := [admin_word status; instr BI_drop]) (es' := []).
    + apply r_simple, rs_drop.
    + reflexivity.
    + reflexivity.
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

Context (cat_inst root_inst : moduleinst).
Context (root_read root_write adapter_read adapter_write : funcaddr).
Context (cat_read_link : lookup_N (inst_funcs cat_inst) 0%N = Some root_read).
Context (cat_write_link : lookup_N (inst_funcs cat_inst) 1%N = Some root_write).

Record root_linked (q : machine) : Prop := {
  root_read_import : lookup_N (inst_funcs root_inst) 0%N = Some adapter_read;
  root_write_import : lookup_N (inst_funcs root_inst) 1%N = Some adapter_write;
  root_read_export : linked_export root_inst "read_byte" 2%N root_read;
  root_write_export : linked_export root_inst "write_byte" 3%N root_write;
  root_read_entry : lookup_N (s_funcs (snd q)) root_read =
    Some (FC_func_native read_type root_inst read_code);
  root_write_entry : lookup_N (s_funcs (snd q)) root_write =
    Some (FC_func_native write_type root_inst write_code);
}.

Context (stdin stdout : host_state -> list Byte.byte).

Definition read_event q r q' : Prop :=
  root_linked q /\
  reduce_trans (at_code q (Build_frame [] root_inst) (invocation adapter_read []))
               (at_code q' (Build_frame [] root_inst) [admin_word (read_word r)]) /\
  stdout (fst q') = stdout (fst q) /\
  match r with
  | ReadByte b => stdin (fst q) = b :: stdin (fst q')
  | EndOfInput => stdin (fst q) = [] /\ stdin (fst q') = []
  | ReadError => stdin (fst q') = stdin (fst q)
  end.

Definition write_event q b failed q' : Prop :=
  root_linked q /\
  reduce_trans (at_code q (slot root_inst (byte_word b)) (invocation adapter_write [word (byte_word b)]))
               (at_code q' (slot root_inst (byte_word b)) [admin_word (write_word failed)]) /\
  stdin (fst q') = stdin (fst q) /\
  stdout (fst q') = stdout (fst q) ++ (if failed then [] else [b]).

Lemma call_root_read q r q' f :
  read_event q r q' ->
  reduce_trans (at_code q f (invocation root_read []))
               (at_code q' f [admin_word (read_word r)]).
Proof.
  intros [Hlink [Hcall _]].
  destruct (@artifact_forwards_io hfc memory runtime) as [m [_ [-> [Hread _]]]].
  apply (Hread f root_inst adapter_read root_read
    (root_read_import q Hlink) (root_read_export q Hlink) q tt q' (read_word r)).
  split; [apply Hlink | exact Hcall].
Qed.

Lemma call_root_write q b failed q' f :
  write_event q b failed q' ->
  reduce_trans (at_code q f (invocation root_write [word (byte_word b)]))
               (at_code q' f [admin_word (status_word failed)]).
Proof.
  intros [Hlink [Hcall _]].
  destruct (@artifact_forwards_io hfc memory runtime) as [m [_ [-> [_ Hwrite]]]].
  rewrite write_word_status in Hcall.
  apply (Hwrite f root_inst adapter_write root_write
    (root_write_import q Hlink) (root_write_export q Hlink) q (byte_word b) q' (status_word failed)).
  split; [apply Hlink | exact Hcall].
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
  - apply (prefix_call q q' (slot cat_inst old) 0%N root_read [] []).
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
    + apply (prefix_call mid next (slot cat_inst (byte_word b)) 1%N root_write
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
    rewrite List.app_nil_r in Hout' |- *. split; [congruence |].
    split; [now exists (stdin (fst q)) | discriminate].
  - destruct Hread as [_ [_ [Hout Hin]]], Hwrite as [_ [_ [Hin' Hout']]].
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
  assert (Hbody : reduce_trans (at_code q (slot cat_inst I32.zero)
      (to_e_list (modfunc_body copy_code)))
      (at_code q' (slot cat_inst last) [admin_word (status_word failed)])).
  {
    eapply step_then; [| exact Hloop].
    eapply r_block with (vs := []) (t1s := []) (t2s := [word_type]); reflexivity.
  }
  eapply step_then with (es' := [AI_frame 1 (slot cat_inst I32.zero)
      [AI_label 1 [] (to_e_list (modfunc_body copy_code))]]).
  - eapply r_invoke_native with (cl := FC_func_native read_type cat_inst copy_code)
      (x := 0%N) (ts := [word_type]) (es := modfunc_body copy_code)
      (ts1 := []) (ts2 := [word_type]) (vs := [])
      (n := 0%nat) (m := 1%nat) (k := 1%nat) (defaults := [word I32.zero]);
      try reflexivity; exact Hentry.
  - eapply rt_trans; [exact (lift_into_wrapper caller _ _ Hbody) |].
    eapply step_then with (es' := [AI_frame 1 (slot cat_inst last)
      [admin_word (status_word failed)]]).
    + apply r_frame, r_simple, rs_label_const. reflexivity.
    + apply one_step, r_simple, rs_local_const; reflexivity.
Qed.

Theorem artifact_copy_trace :
  run_parse_module artifact_bytes = Some root_module /\
  run_parse_module cat_bytes = Some cat_module /\
  forall q caller entry reads writes copied failed q',
    linked_export cat_inst "copy" 3%N entry ->
    lookup_N (s_funcs (snd q)) entry =
      Some (FC_func_native read_type cat_inst (List.nth 0 (mod_funcs cat_module) copy_code)) ->
    transfer q reads writes copied failed q' ->
    CatContract.copy_spec reads writes = Some (copy_outcome failed copied) /\
    reduce_trans (at_code q caller (invocation entry []))
                 (at_code q' caller [admin_word (status_word failed)]) /\
    stdout (fst q') = stdout (fst q) ++ copied /\
    (exists rest, stdin (fst q) = copied ++ rest) /\
    (failed = false -> stdin (fst q) = copied /\ stdin (fst q') = []).
Proof.
  split; [apply root_decodes |]. split; [apply cat_decodes |].
  intros q caller entry reads writes copied failed q' _ Hentry Htransfer.
  split; [eapply transfer_matches_contract; eassumption |].
  split; [eapply call_copy; eassumption | eapply transfer_streams; eassumption].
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

Theorem artifact_copies_finite_stdin q caller entry :
  linked_export cat_inst "copy" 3%N entry ->
  lookup_N (s_funcs (snd q)) entry =
    Some (FC_func_native read_type cat_inst (List.nth 0 (mod_funcs cat_module) copy_code)) ->
  ready q ->
  exists q',
    run_parse_module artifact_bytes = Some root_module /\
    run_parse_module cat_bytes = Some cat_module /\
    reduce_trans (at_code q caller (invocation entry []))
                 (at_code q' caller [admin_word I32.zero]) /\
    stdout (fst q') = stdout (fst q) ++ stdin (fst q) /\ stdin (fst q') = [].
Proof.
  intros Hexport Hentry Hready.
  destruct (finite_transfer _ q Hready eq_refl) as [reads [writes [q' Htransfer]]].
  destruct artifact_copy_trace as [Hroot [Hcat Hcopy]].
  destruct (Hcopy q caller entry reads writes (stdin (fst q)) false q' Hexport Hentry Htransfer)
    as [_ [Hrun [Hout [_ Hsuccess]]]].
  destruct (Hsuccess eq_refl) as [_ Hempty].
  exists q'. repeat split; assumption.
Qed.

End Progress.

Section ScriptedAdapter.
Context (prepare : list RootContract.read_event -> list bool -> machine).
Context (caller : frame) (entry : funcaddr).
Hypothesis copy_export : linked_export cat_inst "copy" 3%N entry.
Hypothesis copy_entry : forall reads writes,
  lookup_N (s_funcs (snd (prepare reads writes))) entry =
    Some (FC_func_native read_type cat_inst (List.nth 0 (mod_funcs cat_module) copy_code)).

(* A scripted adapter must complete its individual calls for every complete
   script. A transfer records those calls without presupposing a cat run. *)
Hypothesis adapter_covers : forall reads writes outcome,
  CatContract.copy_spec reads writes = Some outcome ->
  exists q' copied failed, transfer (prepare reads writes) reads writes copied failed q'.

Definition replayed_copy reads writes outcome :=
  exists q' copied failed,
    transfer (prepare reads writes) reads writes copied failed q' /\
    reduce_trans (at_code (prepare reads writes) caller (invocation entry []))
                 (at_code q' caller [admin_word (status_word failed)]) /\
    outcome = copy_outcome failed copied.

Theorem artifact_implements_copy : CatContract.implements_copy replayed_copy.
Proof.
  intros reads writes outcome _; split.
  - intros [q' [copied [failed [Htransfer [_ ->]]]]].
    eapply transfer_matches_contract; exact Htransfer.
  - intro Hspec.
    destruct (adapter_covers reads writes outcome Hspec) as [q' [copied [failed Htransfer]]].
    destruct artifact_copy_trace as [_ [_ Hcopy]].
    destruct (Hcopy (prepare reads writes) caller entry reads writes copied failed q'
      copy_export (copy_entry reads writes) Htransfer) as [Houtcome [Hrun _]].
    exists q', copied, failed. repeat split; try assumption. congruence.
Qed.

End ScriptedAdapter.

End Execution.

Print Assumptions artifact_copy_trace.
Print Assumptions artifact_copies_finite_stdin.
Print Assumptions artifact_implements_copy.
