(** * Execution of the epilogue graph of the ordered tile candidate (KCert #1700).

    The structured code [ots_s_ep_code] of one output computes the words of
    [ote_eval]: each result identity holds the binding of the matching graph
    value, and the last one holds [ote_word]. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue
  FloatingOps FloatingMode FloatingCompute FloatingConversions FloatingArithmeticTotality
  ExecutionOutcome RuntimeTypes RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext ThreadStep AccessEvents Trace OrderedTileGemm.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps.
From Kcert.Spec.machine Require Import OrderedTileConv.
From Kcert.Analyses.ordered_conv Require Import ConvShape.
From Kcert.Forms.ordered_tile_sync Require Import OtsEpGraph OtsNormalized OtsLayout OtsStructured OtsPhaseSteps.
Import ListNotations.
Open Scope Z_scope.

Lemma list_last_nth : forall (A : Type) (l : list A) d1 d2, l <> [] -> last l d1 = nth (List.length l - 1) l d2.
Proof.
  intros A l d1 d2; induction l as [|a l IH]; intros H; [congruence|].
  destruct l as [|b l]; [reflexivity|].
  specialize (IH ltac:(discriminate)); cbn [List.length] in IH |- *.
  replace (S (S (List.length l)) - 1)%nat with (S (List.length l)) by lia.
  replace (S (List.length l) - 1)%nat with (List.length l) in IH by lia.
  exact IH.
Qed.

Lemma ote_raw_ok : forall w, ote_raw_okb w = true -> raw_ok w.
Proof. intros w H; unfold ote_raw_okb in H; apply andb_true_iff in H as [A B]; apply Z.leb_le in A; apply Z.ltb_lt in B; unfold raw_ok; lia. Qed.

Lemma run_events_repeat_none : forall n, run_events (repeat (@None byte_access_event) n) = [].
Proof. induction n as [|n IH]; [reflexivity | exact IH]. Qed.

(** The number of literals the epilogue binds. *)
Definition ots_nlits (plan : ots_plan) : nat :=
  match ots_ep_on plan with None => 0 | Some (ep, _) => List.length (ote_lits ep) end.

Lemma ots_conv_channels_pos : forall plan cs, ots_layout_ok plan -> ots_conv plan = Some cs -> (0 < oc_out_channels cs)%nat.
Proof. intros plan cs L C; unfold ots_layout_ok in L; rewrite C in L; exact (ocs_oc _ (oco_facts _ _ L)). Qed.

Lemma ots_conv_channels_bound : forall plan cs, ots_layout_ok plan -> ots_conv plan = Some cs -> Z.of_nat (oc_out_channels cs) < 2^62.
Proof. intros plan cs L C; unfold ots_layout_ok in L; rewrite C in L; pose proof (oco_rows _ _ L); lia. Qed.

(** The runtime binding of a graph value. *)
Definition ote_binding (v : ote_value) : runtime_binding :=
  match v with OvWord w => fb w | OvFlag b => ScalarBinding (Bits (Integer W1) (flag_value b)) end.

Definition ote_value_ok (v : ote_value) : Prop :=
  match v with OvWord w => raw_ok w | OvFlag _ => True end.

Lemma ote_step_word : forall acc bias lits temps op,
  ote_word_op op = true -> exists w, ote_step acc bias lits temps op = OvWord w.
Proof. intros acc bias lits temps [c a b|a b c|p a b|c a b] H; cbn in H; try discriminate; eexists; reflexivity. Qed.

Lemma ote_step_flag : forall acc bias lits temps op,
  ote_word_op op = false -> exists b, ote_step acc bias lits temps op = OvFlag b.
Proof. intros acc bias lits temps [c a b|a b c|p a b|c a b] H; cbn in H; try discriminate; eexists; reflexivity. Qed.

(** The value at a checked position of a graph prefix has the kind of its operation. *)
Lemma ote_eval_kind : forall acc bias lits pre m d,
  (m < List.length pre)%nat ->
  (ote_word_op (nth m pre d) = true -> exists w, nth m (ote_eval acc bias lits [] pre) (OvWord 0) = OvWord w) /\
  (ote_word_op (nth m pre d) = false -> exists b, nth m (ote_eval acc bias lits [] pre) (OvWord 0) = OvFlag b).
Proof.
  intros acc bias lits pre m d Hm.
  rewrite (ote_eval_nth acc bias lits pre m Hm).
  rewrite (nth_indep pre d (OteSelect 0 OteAcc OteAcc) Hm).
  split; [apply ote_step_word | apply ote_step_flag].
Qed.

Lemma ote_compare_eval : forall p x y,
  raw_ok x -> raw_ok y ->
  eval_floating Index64 (FloatCompare Binary32 p) [fb x; fb y] =
    Returned (ScalarBinding (Bits (Integer W1) (flag_value (ote_compare p x y)))).
Proof.
  intros p x y Hx Hy.
  destruct (floating_compute_compare_total Binary32 p x y (raw_ok_valid x Hx) (raw_ok_valid y Hy)) as [r Hr].
  apply eval_floating_checked_payload; try reflexivity.
  - cbn [runtime_arguments_check floating_operation_operands]; change (FloatingType Binary32) with ots_f32_rt;
      rewrite !f32_check by assumption; reflexivity.
  - unfold fb; cbn [eval_floating_payload]; rewrite Hr; unfold ote_compare; rewrite Hr; destruct r; reflexivity.
  - unfold ote_compare; rewrite Hr; destruct r; reflexivity.
Qed.

Lemma ote_select_eval : forall (b : bool) x y,
  raw_ok x -> raw_ok y ->
  eval_floating Index64 (FloatSelect Binary32) [ScalarBinding (Bits (Integer W1) (flag_value b)); fb x; fb y] =
    Returned (fb (if b then x else y)).
Proof.
  intros b x y Hx Hy.
  rewrite floating_select_exact.
  - destruct b; reflexivity.
  - cbn [runtime_arguments_check floating_operation_operands]; change (FloatingType Binary32) with ots_f32_rt;
      rewrite !f32_check by assumption; destruct b; reflexivity.
  - change (FloatingType Binary32) with ots_f32_rt; destruct b; cbn [flag_value Z.eqb]; apply f32_check; assumption.
Qed.

(** The environment of output [(i, j)] while its graph runs: the accumulator,
    the view word, the literals and the values computed so far. *)
Definition ote_env_ok (plan : ots_plan) (i j : nat) (acc bias : Z) (lits : list Z)
    (temps : list ote_value) (env : runtime_environment) : Prop :=
  env (id_tail_res_acc (i * gt_tn (ots_tile plan) + j)) = f32_val acc /\ raw_ok acc /\
  env (id_e_row_base i + 7)%nat = f32_val bias /\ raw_ok bias /\
  (forall k, (k < List.length lits)%nat -> env (id_e_lit k) = f32_val (nth k lits 0) /\ raw_ok (nth k lits 0)) /\
  (forall m, (m < List.length temps)%nat ->
     env (id_e_ep i j m) = Some (ote_binding (nth m temps (OvWord 0))) /\ ote_value_ok (nth m temps (OvWord 0))).

Lemma ote_arg_run : forall plan i j acc bias lits pre o env,
  ote_operand_okb (List.length lits) pre o = true ->
  ote_env_ok plan i j acc bias lits (ote_eval acc bias lits [] pre) env ->
  env (ots_ep_arg plan i j o) = Some (fb (ote_arg acc bias lits (ote_eval acc bias lits [] pre) o)) /\
  raw_ok (ote_arg acc bias lits (ote_eval acc bias lits [] pre) o).
Proof.
  intros plan i j acc bias lits pre o env Ok [Hacc [Hacc_ok [Hb [Hb_ok [Hl Ht]]]]].
  destruct o as [| |k|m]; cbn [ots_ep_arg ote_arg ote_operand_okb] in *.
  - split; [exact Hacc | exact Hacc_ok].
  - split; [exact Hb | exact Hb_ok].
  - apply Nat.ltb_lt in Ok; exact (Hl k Ok).
  - apply andb_true_iff in Ok as [Lt W]; apply Nat.ltb_lt in Lt.
    destruct (proj1 (ote_eval_kind acc bias lits pre m _ Lt) W) as [w Hw].
    destruct (Ht m ltac:(rewrite ote_eval_length; cbn [List.length]; lia)) as [E R].
    rewrite Hw in E, R |- *; cbn [ote_binding ote_value_word ote_value_ok] in *.
    split; [exact E | exact R].
Qed.

Section Run.
Variable cfg : byte_memory_config.
Variable limits : launch_limits.
Variable launch : launch_context.
Local Notation context := (PhysicalContext limits launch).
Hypothesis checked : check_execution_context Index64 context = Returned tt.

(** One graph operation: its instruction binds the next graph value. *)
Lemma ots_ep_instruction_run : forall plan i j acc bias lits pre op env memory expected types rest,
  ote_op_okb (List.length lits) pre op = true ->
  ote_env_ok plan i j acc bias lits (ote_eval acc bias lits [] pre) env ->
  env (id_e_ep i j (List.length pre)) = None ->
  let v := ote_step acc bias lits (ote_eval acc bias lits [] pre) op in
  segment_run Index64 cfg context expected types
    (RegionDo (ots_s_ep_instruction plan i j (List.length pre) op) rest) env memory
    [None] rest (extend env (id_e_ep i j (List.length pre)) (ote_binding v)) memory /\
  ote_value_ok v.
Proof.
  intros plan i j acc bias lits pre op env memory expected types rest Ok Henv Hfresh v.
  set (temps := ote_eval acc bias lits [] pre) in *.
  destruct op as [code a b|a b c|p a b|cnd a b]; cbn [ote_op_okb] in Ok; unfold v; cbn [ote_step ots_s_ep_instruction].
  - apply andb_true_iff in Ok as [Oa Ob].
    destruct (ote_arg_run plan i j acc bias lits pre a env Oa Henv) as [La Ra].
    destruct (ote_arg_run plan i j acc bias lits pre b env Ob Henv) as [Lb Rb].
    fold temps in La, Ra, Lb, Rb.
    destruct (gt_binary_word_eval code _ _ Ra Rb) as [Rv Ev].
    split; [|exact Rv].
    eapply segment_floating_step; [exact checked | cbn [lookup_bindings]; rewrite La, Lb; reflexivity | exact Ev | apply bind_fresh_extend, Hfresh].
  - apply andb_true_iff in Ok as [Oab Oc]; apply andb_true_iff in Oab as [Oa Ob].
    destruct (ote_arg_run plan i j acc bias lits pre a env Oa Henv) as [La Ra].
    destruct (ote_arg_run plan i j acc bias lits pre b env Ob Henv) as [Lb Rb].
    destruct (ote_arg_run plan i j acc bias lits pre c env Oc Henv) as [Lc Rc].
    fold temps in La, Ra, Lb, Rb, Lc, Rc.
    destruct (gt_fma_word_eval _ _ _ Ra Rb Rc) as [Rv Ev].
    split; [|exact Rv].
    eapply segment_floating_step; [exact checked | cbn [lookup_bindings]; rewrite La, Lb, Lc; reflexivity | exact Ev | apply bind_fresh_extend, Hfresh].
  - apply andb_true_iff in Ok as [Oa Ob].
    destruct (ote_arg_run plan i j acc bias lits pre a env Oa Henv) as [La Ra].
    destruct (ote_arg_run plan i j acc bias lits pre b env Ob Henv) as [Lb Rb].
    fold temps in La, Ra, Lb, Rb.
    split; [|exact I].
    eapply segment_floating_step; [exact checked | cbn [lookup_bindings]; rewrite La, Lb; reflexivity | apply ote_compare_eval; assumption | apply bind_fresh_extend, Hfresh].
  - apply andb_true_iff in Ok as [Ocab Ob]; apply andb_true_iff in Ocab as [Oca Oa]; apply andb_true_iff in Oca as [Lt Cond].
    apply Nat.ltb_lt in Lt; apply negb_true_iff in Cond.
    destruct (ote_arg_run plan i j acc bias lits pre a env Oa Henv) as [La Ra].
    destruct (ote_arg_run plan i j acc bias lits pre b env Ob Henv) as [Lb Rb].
    fold temps in La, Ra, Lb, Rb.
    destruct (proj2 (ote_eval_kind acc bias lits pre cnd _ Lt) Cond) as [flag Hflag]; fold temps in Hflag.
    destruct Henv as [_ [_ [_ [_ [_ Ht]]]]].
    destruct (Ht cnd ltac:(unfold temps; rewrite ote_eval_length; cbn [List.length]; lia)) as [Ec _].
    rewrite Hflag in Ec |- *; cbn [ote_binding ote_value_flag] in Ec |- *.
    split; [|destruct flag; assumption].
    eapply segment_floating_step; [exact checked | cbn [lookup_bindings]; rewrite Ec, La, Lb; reflexivity | apply ote_select_eval; assumption | apply bind_fresh_extend, Hfresh].
Qed.

(** The graph code of output [(i, j)] from a checked prefix [pre]. *)
Lemma ots_ep_code_run : forall plan i j acc bias lits ops pre env memory expected types,
  ote_graph_okb (List.length lits) pre ops = true ->
  (List.length pre + List.length ops <= 16)%nat -> (j < 32)%nat ->
  (i * gt_tn (ots_tile plan) + j < 2048)%nat -> (List.length lits <= 16)%nat ->
  ote_env_ok plan i j acc bias lits (ote_eval acc bias lits [] pre) env ->
  (forall m, (List.length pre <= m < 16)%nat -> env (id_e_ep i j m) = None) ->
  exists env',
    code_run Index64 cfg context expected types (ots_s_ep_code plan i j (List.length pre) ops) env memory
      (repeat None (List.length ops)) env' memory /\
    ote_env_ok plan i j acc bias lits (ote_eval acc bias lits [] (pre ++ ops)) env' /\
    (forall id, (forall m, (List.length pre <= m < 16)%nat -> id <> id_e_ep i j m) -> env' id = env id).
Proof.
  intros plan i j acc bias lits ops; induction ops as [|op rest IH];
    intros pre env memory expected types Ok Len Hj Hq Hnl Henv Hfresh.
  - exists env; split; [apply code_run_nil|]; split; [rewrite app_nil_r; exact Henv | intros; reflexivity].
  - cbn [ote_graph_okb] in Ok; apply andb_true_iff in Ok as [OpOk RestOk]; cbn [List.length] in Len.
    set (res := id_e_ep i j (List.length pre)).
    assert (Hres : env res = None) by (apply Hfresh; lia).
    set (temps := ote_eval acc bias lits [] pre) in *.
    set (v := ote_step acc bias lits temps op).
    assert (Hstep := fun rest' => ots_ep_instruction_run plan i j acc bias lits pre op env memory expected types rest' OpOk Henv Hres).
    cbv zeta in Hstep; fold temps v in Hstep.
    set (env1 := extend env res (ote_binding v)).
    assert (Htemps : ote_eval acc bias lits [] (pre ++ [op]) = temps ++ [v])
      by (rewrite ote_eval_app; reflexivity).
    assert (Hlen : List.length temps = List.length pre) by (unfold temps; rewrite ote_eval_length; reflexivity).
    assert (Hne : forall m, (m < 16)%nat -> m <> List.length pre -> id_e_ep i j m <> res).
    { intros m Hm Hneq E; unfold res, id_e_ep in E; lia. }
    destruct Henv as [Hacc [Hacc_ok [Hb [Hb_ok [Hl Ht]]]]].
    destruct (IH (pre ++ [op]) env1 memory expected types RestOk ltac:(rewrite length_app; cbn [List.length]; lia) Hj Hq Hnl)
      as [env' [Hrun [Henv' Hkeep]]].
    + rewrite Htemps; refine (conj _ (conj Hacc_ok (conj _ (conj Hb_ok (conj _ _))))).
      * unfold env1; rewrite extend_other by (unfold res, id_e_ep, id_tail_res_acc; lia); exact Hacc.
      * unfold env1; rewrite extend_other by (unfold res, id_e_ep, id_e_row_base; lia); exact Hb.
      * intros k Hk; unfold env1; rewrite extend_other by (unfold res, id_e_ep, id_e_lit; lia); apply Hl, Hk.
      * intros m Hm; rewrite length_app in Hm; cbn [List.length] in Hm; unfold env1.
        destruct (Nat.eq_dec m (List.length pre)) as [-> | Hneq].
        -- fold res; rewrite extend_same, app_nth2, Hlen, Nat.sub_diag by lia; cbn [nth].
           split; [reflexivity | exact (proj2 (Hstep (RegionEnd YieldExit [])))].
        -- rewrite extend_other by (apply Hne; lia); rewrite app_nth1 by lia; apply Ht; lia.
    + intros m Hm; rewrite length_app in Hm; cbn [List.length] in Hm; unfold env1.
      rewrite extend_other by (apply Hne; lia); apply Hfresh; lia.
    + rewrite length_app in Hrun; cbn [List.length] in Hrun; rewrite Nat.add_1_r in Hrun.
      exists env'; split; [|split].
      * cbn [ots_s_ep_code List.length repeat].
        change (None :: repeat None (List.length rest)) with ([@None byte_access_event] ++ repeat None (List.length rest)).
        eapply code_run_cons; [intros rest'; exact (proj1 (Hstep rest')) | exact Hrun].
      * rewrite <- app_assoc in Henv'; exact Henv'.
      * intros id Hid; rewrite Hkeep by (intros m Hm; apply Hid; rewrite length_app in Hm; cbn [List.length] in Hm; lia).
        unfold env1; apply extend_other; apply Hid; lia.
Qed.

(** The literals of the epilogue. *)
Lemma ots_lits_run : forall (g : nat -> Z) m n env memory expected types,
  (n + m <= 16)%nat ->
  (forall k, (n <= k < n + m)%nat -> raw_ok (g k)) ->
  (forall k, (n <= k < 16)%nat -> env (id_e_lit k) = None) ->
  exists env',
    code_run Index64 cfg context expected types (map (fun k => ots_s_const_f32 (id_e_lit k) (g k)) (seq n m)) env memory
      (repeat None m) env' memory /\
    (forall k, (n <= k < n + m)%nat -> env' (id_e_lit k) = f32_val (g k)) /\
    (forall id, (id < id_e_lit n \/ id_e_lit (n + m) <= id)%nat -> env' id = env id).
Proof.
  intros g m; induction m as [|m IH]; intros n env memory expected types Hle Hok Hfresh.
  - exists env; split; [apply code_run_nil|]; split; [intros; lia | intros; reflexivity].
  - set (env1 := extend env (id_e_lit n) (fb (g n))).
    destruct (IH (S n) env1 memory expected types) as [env' [R [T F]]].
    + lia.
    + intros k Hk; apply Hok; lia.
    + intros k Hk; unfold env1; rewrite extend_other by (unfold id_e_lit; lia); apply Hfresh; lia.
    + exists env'; split; [|split].
      * cbn [seq map repeat].
        change (None :: repeat None m) with ([@None byte_access_event] ++ repeat None m).
        eapply code_run_cons; [intros rest; apply segment_const_f32; [exact checked | apply Hok; lia | apply Hfresh; lia] | exact R].
      * intros k Hk; destruct (Nat.eq_dec k n) as [-> | Hne].
        -- rewrite F by (unfold id_e_lit; lia); unfold env1; apply extend_same.
        -- apply T; lia.
      * intros id Hid; rewrite F by (unfold id_e_lit in *; lia); unfold env1; apply extend_other; unfold id_e_lit in *; lia.
Qed.

End Run.

(** The last value of a checked graph is its published word. *)
Lemma ote_word_last : forall ep acc bias,
  (0 < List.length (ote_graph ep))%nat ->
  ote_word_op (last (ote_graph ep) (OteCompare FloatAlwaysFalse OteAcc OteAcc)) = true ->
  nth (List.length (ote_graph ep) - 1) (ote_eval acc bias (ote_lits ep) [] (ote_graph ep)) (OvWord 0) =
    OvWord (ote_word ep acc bias).
Proof.
  intros ep acc bias Hpos Hlast.
  assert (Hne : ote_graph ep <> []) by (intros E; rewrite E in Hpos; cbn in Hpos; lia).
  pose proof (ote_eval_kind acc bias (ote_lits ep) (ote_graph ep) (List.length (ote_graph ep) - 1)
    (OteCompare FloatAlwaysFalse OteAcc OteAcc) ltac:(lia)) as [Kw _].
  rewrite ots_last_nth in Kw by exact Hne.
  destruct (Kw Hlast) as [w Hw]; rewrite Hw.
  unfold ote_word.
  assert (Hlen : List.length (ote_eval acc bias (ote_lits ep) [] (ote_graph ep)) = List.length (ote_graph ep))
    by (rewrite ote_eval_length; reflexivity).
  assert (Hne' : ote_eval acc bias (ote_lits ep) [] (ote_graph ep) <> []) by (intros E; rewrite E in Hlen; cbn in Hlen; lia).
  rewrite (list_last_nth _ _ (OvWord acc) (OvWord 0) Hne'), Hlen, Hw; reflexivity.
Qed.
