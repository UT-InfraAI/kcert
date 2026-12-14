(** * Sub-phase 2 of a phase launch of the persistent RNN kernel as one thread's run (milestone 7, LSTM)

    [seg2_phase_run]: after the first block barrier ([step_at (S (length s_phase1))]), from any memory [M] in
    which its [hs] (read) and [part] (write) views are ready, a thread of the dot role runs its [BR]
    split-K chains, k-ascending, row-inner ([acc_{k+1} = fma(w_k, hs[hbase_b + k], acc_k)] from +0, the
    words [hs] holds in [M] being [ld 1 id_hs]), then stores each row's chain [s_chain b KS] to
    [part[pidx_b]]; a thread of no dot role does nothing. It stops at the second block barrier
    ([step_at (S (length s_phase1) + 1)]) with its environment unchanged (the chain ids are local to the
    guarded block), memory [apply_writes M seg2_events] and events exactly [seg2_events]. *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingCompute FloatingOps
  ExecutionOutcome RuntimeTypes RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace OrderedTileGemm.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps ViewAccess WordMemory.
From Kcert.Analyses Require Import grid.GridStructure grid.GridPhases.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnRun1 RnnIndex RnnEnv RnnPrologue RnnPrologue2 RnnSeg1.
Import ListNotations.
Open Scope Z_scope.

(** ** Chain ids and words *)
Lemma row_index_inj : forall KS b k b' k', (k <= KS)%nat -> (k' <= KS)%nat ->
  (b * (KS + 1) + k = b' * (KS + 1) + k')%nat -> b = b' /\ k = k'.
Proof.
  intros KS b k b' k' Hk Hk' Same.
  assert (Q : b = ((b' * (KS + 1) + k') / (KS + 1))%nat) by (rewrite <- Same; apply Nat.div_unique with k; lia).
  assert (Q' : b' = ((b' * (KS + 1) + k') / (KS + 1))%nat) by (apply Nat.div_unique with k'; lia).
  split; [congruence|]; subst; nia.
Qed.
Lemma fam_row_neq : forall KS f b k f' b' k', (f < 128)%nat -> (f' < 128)%nat -> (k <= KS)%nat -> (k' <= KS)%nat ->
  (f <> f' \/ b <> b' \/ k <> k')%nat -> fam f (b * (KS + 1) + k) <> fam f' (b' * (KS + 1) + k').
Proof.
  intros KS f b k f' b' k' Hf Hf' Hk Hk' Diff Same; unfold fam in Same.
  destruct (tagged_inj _ _ _ _ Hf Hf' Same) as [Ef Ei]; destruct (row_index_inj KS b k b' k' Hk Hk' Ei); lia.
Qed.

Lemma fma_word_valid : forall a b c, floating_raw_valid Binary32 (gt_fma_word a b c).
Proof.
  intros a b c; unfold gt_fma_word.
  destruct (floating_compute_fma Binary32 NearestEven a b c) eqn:E; [eapply floating_compute_fma_valid; exact E|].
  unfold floating_raw_valid; cbn; lia.
Qed.

Section Chain.
Variable dims : rnn_dims.
Variables (tid blk : Z) (G : nat) (ld : nat -> nat -> Z -> runtime_binding).
Lemma chain_zero : forall b, s_chain dims tid blk ld b 0 = 0.
Proof. reflexivity. Qed.
Lemma chain_succ : forall b k, s_chain dims tid blk ld b (S k) =
  gt_fma_word (bword (v_w dims tid blk ld k)) (bword (s_hval dims tid ld b k)) (s_chain dims tid blk ld b k).
Proof. intros b k; unfold s_chain; rewrite seq_S, fold_left_app; reflexivity. Qed.
Lemma chain_valid : forall b n, floating_raw_valid Binary32 (s_chain dims tid blk ld b n).
Proof.
  intros b [|n]; [rewrite chain_zero; unfold floating_raw_valid; cbn; lia|rewrite chain_succ; apply fma_word_valid].
Qed.
End Chain.

(** ** Sub-phase 2 *)
Section Seg2.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_geometry_ok dims.
Variables (cfg : byte_memory_config) (limits : launch_limits) (launch : launch_context).
Local Notation context := (PhysicalContext limits launch).
Hypothesis checked : check_execution_context Index64 context = Returned tt.
Local Notation tid := (gpu_identity_value launch GpuThreadId AxisX).
Local Notation blk := (gpu_identity_value launch GpuBlockId AxisX).
Hypothesis Tid : 0 <= tid < z (rd_threads dims).
Hypothesis Blk : 0 <= blk < 2 * z (rd_hidden dims / rd_units dims).
Variable ld : nat -> nat -> Z -> runtime_binding.
Variable env0 : runtime_environment.
Hypothesis Fresh0 : launch_fresh env0.
Variable G : nat.
Local Notation V := (seg_value dims tid blk G ld).
Local Notation E := (senv V env0).
Local Notation owner := (execution_access_context context).
Local Notation KS := (r_ks dims).
Local Notation BR := (r_br dims).

(** The W_hh words of the prologue, and the views of sub-phase 2 in the frozen memory [M]. *)
Variable bytesW : Z -> list Z.
Hypothesis LdW : forall pos, ld 0%nat id_whh pos = flat_load_binding Index64 cfg (bytesW pos).
Variable M : byte_memory.
Variables (dhs dpart : memref_descriptor) (ehs epart : Z) (domhs dompart : memory_domain) (basehs basepart : Z).
Variable bytesHS : Z -> list Z.
Hypothesis ViewHS : env0 id_hs = Some (FloatingMemrefBinding Binary32 dhs).
Hypothesis ReadyHS : view_at Index64 cfg owner ReadAccess M dhs ehs domhs basehs.
Hypothesis WordHS : v_dot dims tid = true -> forall b k, (b < BR)%nat -> (k < KS)%nat ->
  word_at M (view_allocation dhs) (s_hpos dims tid b k) (bytesHS (s_hpos dims tid b k)).
Hypothesis LdHS : forall pos, ld 1%nat id_hs pos = flat_load_binding Index64 cfg (bytesHS pos).
Hypothesis RangeHS : v_dot dims tid = true -> forall b k, (b < BR)%nat -> (k < KS)%nat -> 0 <= s_hpos dims tid b k < ehs.
Hypothesis ViewPART : env0 id_part = Some (FloatingMemrefBinding Binary32 dpart).
Hypothesis ReadyPART : view_at Index64 cfg owner WriteAccess M dpart epart dompart basepart.
Hypothesis RangePART : v_dot dims tid = true -> forall b, (b < BR)%nat -> 0 <= v_pidx dims tid b < epart.

(** The events of sub-phase 2. *)
Definition hs_read (pos : Z) :=
  word_event owner ReadAccess (view_allocation dhs) domhs basehs pos (flat_load_value Index64 cfg (bytesHS pos)) (bytesHS pos).
Definition part_write (pos raw : Z) :=
  word_event owner WriteAccess (view_allocation dpart) dompart basepart pos (Bits (Integer W32) raw) (flat_store_bytes cfg raw).
Definition chain_events := flat_map (fun k => flat_map (fun b => [hs_read (s_hpos dims tid b k)]) (row_list dims)) (ks_list dims).
Definition part_events := flat_map (fun b => [part_write (v_pidx dims tid b) (s_chain dims tid blk ld b KS)]) (row_list dims).
Definition seg2_events := if v_dot dims tid then chain_events ++ part_events else [].

(** The ids the chains bind (local to the guarded block). *)
Definition chain_row_ids (k b : nat) := [r_hidx dims b k; r_hval dims b k; r_acc dims b (S k)].
Definition chain_ids (k : nat) := flat_map (chain_row_ids k) (row_list dims).
Definition cls_chain (t n : nat) : Prop := (60 <= t <= 62)%nat.

Ltac vsimpl := unfold_names; unfold r_hidx, r_hval, r_acc; cbn [Nat.eqb];
  repeat first [rewrite seg_lane_eq by lia|rewrite seg_lane_pro by lia|rewrite seg_row_eq by lia|rewrite seg_kid_seg by lia
    |rewrite seg_kid_pro by lia|rewrite seg_kc|rewrite seg_fam_pro by lia];
  cbn [seg_single seg_lane seg_row single_value const_value fam_value round_value lane_value].
Ltac inlist := first [left; reflexivity|right; inlist].
Ltac notin_hyp Hin :=
  match type of Hin with
  | In _ (_ ++ _) => apply in_app_or in Hin; destruct Hin as [Hin|Hin]; notin_hyp Hin
  | In _ [] => destruct Hin
  | In _ (flat_map _ _) => let y := fresh "y" in let Hy := fresh "Hy" in
      apply in_flat_map in Hin; destruct Hin as [y [Hy Hin]]; try apply in_seq in Hy; cbn beta in Hin; notin_hyp Hin
  | In _ (chain_ids _) => unfold chain_ids in Hin; notin_hyp Hin
  | In _ (chain_row_ids _ _) => unfold chain_row_ids, r_hidx, r_hval, r_acc in Hin; cbn [Nat.eqb] in Hin; notin_hyp Hin
  | In _ (_ :: _) => destruct Hin as [Hin|Hin];
      [first [unfold_ids_in Hin; lia|revert Hin; apply fam_row_neq; lia]|notin_hyp Hin]
  | In ?r ?ids => first
      [ match goal with Out : forall _ _, (_ < 128)%nat -> _ -> ~ In _ ids |- _ =>
          unfold fam in Hin; revert Hin; apply Out; [lia|unfold cls_chain; lia] end
      | match goal with Args : forall _, In _ ids -> _ |- _ => apply Args in Hin; unfold_ids_in Hin; lia end ]
  end.
Ltac notin := unfold r_hidx, r_hval, r_acc; cbn [Nat.eqb]; let Hin := fresh "Hin" in intro Hin; notin_hyp Hin.
Ltac fresh0 := unfold r_hidx, r_hval, r_acc; cbn [Nat.eqb]; first [apply kid_fresh|apply kc_fresh|apply fam_fresh; [|lia]]; exact Fresh0.
Ltac inb H := first [apply H|apply in_or_app; left; inb H].

Lemma w_word : forall k, word_like cfg (v_w dims tid blk ld k).
Proof. intros k; unfold v_w; destruct (v_dot dims tid); [left; unfold v_wl; rewrite LdW; eexists; reflexivity|right; reflexivity]. Qed.
Lemma hval_word : forall b k, word_like cfg (s_hval dims tid ld b k).
Proof. intros b k; left; unfold s_hval; rewrite LdHS; eexists; reflexivity. Qed.

Lemma acc_value : forall b k, (k <= KS)%nat -> V (r_acc dims b k) = wordb (s_chain dims tid blk ld b k).
Proof.
  intros b [|k] Hk; [vsimpl; reflexivity|].
  unfold r_acc; cbn [Nat.eqb]; rewrite seg_row_eq by lia; reflexivity.
Qed.

Lemma fma_step : forall b k, (k < KS)%nat ->
  eval_floating Index64 (FloatFMA Binary32 NearestEven) (map V [id_w k; r_hval dims b k; r_acc dims b k]) =
    Returned (V (r_acc dims b (S k))).
Proof.
  intros b k Hk; cbn [map]; rewrite !acc_value by lia.
  replace (V (id_w k)) with (v_w dims tid blk ld k) by (vsimpl; reflexivity).
  replace (V (r_hval dims b k)) with (s_hval dims tid ld b k) by (vsimpl; reflexivity).
  destruct (word_like_bword cfg _ (w_word k)) as [Ew [_ Vw]].
  destruct (word_like_bword cfg _ (hval_word b k)) as [Eh [_ Vh]].
  rewrite Ew, Eh; unfold wordb.
  destruct (floating_compute_fma_total Binary32 NearestEven _ _ _ Vw Vh (chain_valid dims tid blk ld b k)) as [res Res].
  rewrite (eval_floating_fma_bits Index64 _ _ _ _ _ res Vw Vh (chain_valid dims tid blk ld b k) Res).
  rewrite chain_succ; unfold gt_fma_word; rewrite Res; reflexivity.
Qed.

Section Runs.
Variable ids : list nat.
Hypothesis Ext : forall x, In x [id_dot; id_fzero] -> In x ids.
Hypothesis ExtRow : forall b, (b < BR)%nat -> In (id_hbase b) ids /\ In (id_pidx b) ids.
Hypothesis ExtK : forall k, (k < KS)%nat -> In (id_kk k) ids /\ In (id_w k) ids.
Hypothesis Out : forall t n, (t < 128)%nat -> cls_chain t n -> ~ In (t + 128 * n)%nat ids.
Hypothesis Args : forall x, In x ids -> (8 <= x /\ x <> id_hs /\ x <> id_part)%nat.
Hypothesis Dot : v_dot dims tid = true.

Lemma run_chain_step : forall k b, (k < KS)%nat -> (b < BR)%nat ->
  exists steps, code_run Index64 cfg context YieldExit [] (s_chain_step dims k b)
    (E ((ids ++ flat_map chain_ids (seq 0 k)) ++ flat_map (chain_row_ids k) (seq 0 b))) M steps
    (E (((ids ++ flat_map chain_ids (seq 0 k)) ++ flat_map (chain_row_ids k) (seq 0 b)) ++ chain_row_ids k b)) M /\
    run_events steps = [hs_read (s_hpos dims tid b k)].
Proof.
  intros k b Hk Hb.
  assert (Zb : z b < 2^12) by (pose proof (c_br dims Ok tid blk Tid Blk); unfold z in *; lia).
  pose proof (f_hbase dims Ok tid blk Tid Blk b Zb) as Hbase.
  assert (Zk : 0 <= z k < 2^12) by (pose proof (c_ks dims Ok tid blk Tid Blk); unfold z in *; lia).
  pose proof (RangeHS Dot b k Hb Hk) as Pos.
  unfold s_chain_step, chain_row_ids; eexists; split.
  - eapply run_cons_snoc; [eapply run_index_bin; [exact checked|inb (proj1 (ExtRow b Hb))|inb (proj1 (ExtK k Hk))
      |vsimpl; reflexivity|vsimpl; reflexivity|apply eval_index_add; rewrite ?modulus_value; lia|vsimpl; reflexivity|notin|fresh0]|].
    eapply run_cons_snoc; [eapply run_word_load; [exact checked|exact ReadyHS|exact Pos|notin|exact ViewHS
      |apply in_or_app; right; left; reflexivity|vsimpl; reflexivity|exact (WordHS Dot b k Hb Hk)|vsimpl; unfold s_hval; apply LdHS
      |notin|fresh0]|].
    eapply run_cons_snoc; [eapply run_floating; [exact checked| |apply fma_step; exact Hk|notin|fresh0]|apply run_nil_end].
    intros x Hx; destruct Hx as [<-|[<-|[<-|[]]]].
    + inb (proj2 (ExtK k Hk)).
    + apply in_or_app; right; left; reflexivity.
    + destruct k as [|k']; [cbn [r_acc Nat.eqb]; inb (Ext id_fzero ltac:(inlist))|].
      apply in_or_app; left; apply in_or_app; left; apply in_or_app; left; apply in_or_app; right.
      apply in_flat_map; exists k'; split; [apply in_seq; lia|]; unfold chain_ids; apply in_flat_map; exists b.
      split; [unfold row_list; apply in_seq; lia|unfold chain_row_ids; right; right; left; reflexivity].
  - reflexivity.
Qed.

Lemma run_chains : exists steps, code_run Index64 cfg context YieldExit []
    (flat_map (fun k => flat_map (s_chain_step dims k) (row_list dims)) (ks_list dims)) (E ids) M steps
    (E (ids ++ flat_map chain_ids (ks_list dims))) M /\ run_events steps = chain_events.
Proof.
  unfold ks_list, chain_events.
  apply (run_flat_seq_ev V Index64 cfg context YieldExit [] env0 (fun k => flat_map (s_chain_step dims k) (row_list dims)) chain_ids
    (fun k => flat_map (fun b => [hs_read (s_hpos dims tid b k)]) (row_list dims)) 0 KS ids M).
  intros k Hk; rewrite Nat.sub_0_r; unfold row_list, chain_ids at 2.
  apply (run_flat_seq_ev V Index64 cfg context YieldExit [] env0 (s_chain_step dims k) (chain_row_ids k)
    (fun b => [hs_read (s_hpos dims tid b k)]) 0 BR (ids ++ flat_map chain_ids (seq 0 k)) M).
  intros b Hb; rewrite Nat.sub_0_r; apply run_chain_step; lia.
Qed.

Lemma acc_last_in : forall b, (b < BR)%nat -> In (r_acc dims b KS) (ids ++ flat_map chain_ids (ks_list dims)).
Proof.
  intros b Hb; pose proof (c_ks dims Ok tid blk Tid Blk) as KSpos.
  replace (r_acc dims b KS) with (r_acc dims b (S (KS - 1))) by (f_equal; unfold z in *; lia).
  apply in_or_app; right; apply in_flat_map; exists (KS - 1)%nat; split; [unfold ks_list; apply in_seq; unfold z in *; lia|].
  unfold chain_ids; apply in_flat_map; exists b; split; [unfold row_list; apply in_seq; lia|right; right; left; reflexivity].
Qed.

Lemma run_parts : exists steps, code_run Index64 cfg context YieldExit []
    (map (fun b => StoreInstruction id_part (r_acc dims b KS) [id_pidx b]) (row_list dims))
    (E (ids ++ flat_map chain_ids (ks_list dims))) M steps (E (ids ++ flat_map chain_ids (ks_list dims)))
    (apply_writes M part_events) /\ run_events steps = part_events.
Proof.
  rewrite map_as_flat_map; unfold part_events, row_list.
  apply (run_seq_writes V Index64 cfg context YieldExit [] env0 (fun b => [StoreInstruction id_part (r_acc dims b KS) [id_pidx b]])
    (fun b => [part_write (v_pidx dims tid b) (s_chain dims tid blk ld b KS)]) 0 BR (ids ++ flat_map chain_ids (ks_list dims)) M).
  intros b Hb; rewrite Nat.sub_0_r, apply_writes_app.
  pose proof (chain_valid dims tid blk ld b KS) as Vc; unfold floating_raw_valid in Vc; change (floating_capacity Binary32) with (2^32) in Vc.
  eexists; split.
  - eapply run_word_store_ev; [exact checked|apply apply_writes_view; exact ReadyPART|exact (RangePART Dot b ltac:(lia))|exact Vc
      |unfold ks_list; notin|exact ViewPART|inb (proj2 (ExtRow b ltac:(lia)))|vsimpl; reflexivity|apply acc_last_in; lia
      |apply acc_value; lia].
  - reflexivity.
Qed.
End Runs.

Lemma seg2_memory : apply_writes M seg2_events = if v_dot dims tid then apply_writes M part_events else M.
Proof.
  unfold seg2_events; destruct (v_dot dims tid); [|reflexivity].
  rewrite apply_writes_app, (apply_writes_reads M chain_events); [reflexivity|].
  apply Forall_forall; intros e He; unfold chain_events in He; apply in_flat_map in He as [k [_ He]].
  apply in_flat_map in He as [b [_ [<-|[]]]]; reflexivity.
Qed.

Lemma step_at_phase2 : step_at (rnn_spec dims) (S (length (s_phase1 dims))) =
  fold_right RegionDo (step_at (rnn_spec dims) (S (length (s_phase1 dims)) + 1)) (s_phase2 dims).
Proof.
  unfold step_at; cbn [persistent_segment rnn_spec]; unfold r_segment; rewrite !skipn_app.
  rewrite (skipn_all2 (s_phase1 dims)) by lia; rewrite (skipn_all2 (s_phase1 dims)) by lia.
  replace (S (length (s_phase1 dims)) - length (s_phase1 dims))%nat with 1%nat by lia.
  replace (S (length (s_phase1 dims)) + 1 - length (s_phase1 dims))%nat with 2%nat by lia.
  reflexivity.
Qed.

(** Sub-phase 2 from the first to the second block barrier. *)
Theorem seg2_phase_run : forall ids,
  (forall x, In x [id_dot; id_fzero] -> In x ids) ->
  (forall b, (b < BR)%nat -> In (id_hbase b) ids /\ In (id_pidx b) ids) ->
  (forall k, (k < KS)%nat -> In (id_kk k) ids /\ In (id_w k) ids) ->
  (forall t n, (t < 128)%nat -> cls_chain t n -> ~ In (t + 128 * n)%nat ids) ->
  (forall x, In x ids -> (8 <= x /\ x <> id_hs /\ x <> id_part)%nat) ->
  exists steps, phase_run Index64 cfg context
    (ThreadRunning ReturnExit [] (step_at (rnn_spec dims) (S (length (s_phase1 dims)))) (E ids) FinishThread) M steps
    (ThreadRunning ReturnExit [] (step_at (rnn_spec dims) (S (length (s_phase1 dims)) + 1)) (E ids) FinishThread)
    (apply_writes M seg2_events) /\ run_events steps = seg2_events.
Proof.
  intros ids Ext ExtRow ExtK Out Args.
  assert (Code : exists steps, code_run Index64 cfg context ReturnExit [] (s_phase2 dims) (E ids) M steps (E ids)
    (apply_writes M seg2_events) /\ run_events steps = seg2_events).
  { pose proof (run_chains ids Ext ExtRow ExtK Out Args) as Chains; pose proof (run_parts ids ExtRow Args) as Parts.
    rewrite seg2_memory; unfold s_phase2, seg2_events; destruct (v_dot dims tid) eqn:Dot.
    - destruct (Chains eq_refl) as [s1 [R1 E1]].
      destruct (Parts eq_refl) as [s2 [R2 E2]].
      exists (None :: (s1 ++ s2) ++ [None]); split.
      + eapply run_guarded with (fc := true); [exact checked|apply Ext; inlist|vsimpl; rewrite Dot; reflexivity| |discriminate].
        intros _; exact (code_run_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 R2).
      + change (run_events ((s1 ++ s2) ++ [None]) = chain_events ++ part_events).
        rewrite !run_events_app, E1, E2; cbn [run_events flat_map observation_list]; rewrite app_nil_r; reflexivity.
    - exists [None; None]; split; [|reflexivity].
      eapply run_guarded with (fc := false) (steps := []) (local := E ids);
        [exact checked|apply Ext; inlist|vsimpl; rewrite Dot; reflexivity|discriminate|intros _; split; reflexivity]. }
  destruct Code as [steps [Run Events]]; exists steps; split; [|exact Events].
  rewrite step_at_phase2; exact (Run _ FinishThread).
Qed.
End Seg2.
