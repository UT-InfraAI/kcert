(** * srcA reduced to its memory facts (#1639 step 4, srcA part 3; mirror of PlanSrcB5).
    Witnesses for [PlanIterA2.gp_srcA] of a thread of block [b]: [local] (group [b]'s source environment after [X]),
    [Etop := E0], any [Reads]/[Wr]/[Dw], and [sig := gp_sigB ..] over phase A's body (PlanSrcB2: group [b]'s source
    phase-A states moved to the kernel thread context, on [fz] outside the caller allocations). [gp_srcA_reduce]
    proves [gp_srcA] from the source iterations (PlanSrcA1), the binding/allocation conjuncts (PlanSrcA2), the frame
    views, and the memory premises [rmem], [dup_readable] and the kept-intermediate words. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  StructuredIR RuntimeMemory.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext ThreadStep AccessEvents
  Trace Interleaving Barrier FixedViews.
From Kcert.Analyses.memory Require Import GlobalMemoryContext IndexProvenance.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.phases Require Import PhaseRun PlanBuild PhasePlan.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameIndexMemory SameGroupEffect SameGroupSlice SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect GroupContext.
From Kcert.Forms.row_scan_stage Require Import StagedInitial StagedViews.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Total Inject RunSpec PassCheck SourceFrames Frame PlanSrc
  PlanIterB2 PrefixX PlanSrcB2 PlanSrcB5 PlanIterA2 PlanSrcA1 PlanKernel.
Import ListNotations.
Open Scope Z_scope.

Section ReduceA.
Variables (settings:interleaving_settings) (memory:byte_memory) (plan:group_pipeline_plan) (rows:Z).
Variables (galloc:nat -> nat) (goff:nat -> Z) (wgalloc:Z -> nat -> nat) (serial_mid:Z -> byte_memory) (Rm:Z) (sfuel:nat).
Variables (scfg:byte_memory_config) (sctx:thread_execution_context) (E0:runtime_environment).
Local Notation cfg := (settings_memory settings).
Local Notation F := (gpp_F plan).
Local Notation D := (gpp_D plan).
Local Notation KA := (gpp_KA plan).
Local Notation ts := (gpp_ts plan).
Local Notation dups := (gpp_dupsA plan).
Local Notation bodyA := (gpp_bodyA plan).
Local Notation col thread := (gp_col_of plan (thread_block thread)).
Local Notation act thread := (gp_active_of plan (thread_block thread) rows).
Local Notation EA envP thread :=
  (gp_envA plan envP (thread_lane thread) (KA * col thread) (KA * col thread + KA) (act thread)).
Local Notation Ls local k := (gp_extend local (gkf_i1 F) (ScalarBinding (Bits Index k))).
Hypothesis H_cfg : cfg = scfg.
Hypothesis Sctx : check_execution_context Index64 sctx = Returned tt.
Hypothesis FreeA : gp_identity_freeb (gkf_body1 F) = true.

Theorem gp_srcA_reduce : forall thread envP fz local (states:nat -> byte_memory) (Reads Wr Dw:nat -> Prop),
  let b := thread_block thread in let r := gp_row_of plan b in let d := gp_col_of plan b in
  0 <= r < Rm -> check_execution_context Index64 (plan_context settings thread) = Returned tt ->
  memory_global_domains (states 0%nat) ->
  gp_src_local Index64 scfg sctx plan E0 b local -> local (gkf_i1 F) = None ->
  (forall k, (k < Z.to_nat KA)%nat ->
     eval_region_in_context sfuel Index64 scfg sctx YieldExit [] (gkf_body1 F) (Ls local (KA * d + Z.of_nat k))
       (states k) = Returned ([], states (S k)) /\
     existing_bindings_preserved E0 (Ls local (KA * d + Z.of_nat k)) /\
     existing_bindings_preserved local (Ls local (KA * d + Z.of_nat k)) /\
     affine_environment_models Index64 r (KA * d + Z.of_nat k) (gp_col_facts F) (Ls local (KA * d + Z.of_nat k)) /\
     sk_models Index64 Rm D r d (gpp_factsA plan) (Ls local (KA * d + Z.of_nat k))) ->
  frame_views local (gp_Sa states) (gkf_body1 F) ->
  let sig := gp_sigB scfg (plan_context settings thread) sfuel (gkf_body1 F) (gkf_i1 F) local (KA * d) states fz in
  ((forall v, gp_lvA plan v = true -> gr_in E0 Reads v) /\
  (forall v, gp_svA plan v = true -> gr_in E0 Wr v) /\
  (forall e, In e (gpp_entriesA plan) -> gr_entry_ok Index64 E0 (EA envP thread) Wr r d e) /\
  (forall e, In e dups -> gr_dup_ok Index64 (gp_svA plan) (EA envP thread) Wr r d Dw e) /\
  (forall id, Reads id -> ~ Dw id) /\
  (forall e, In e dups ->
    exists bT dT bW dW, E0 (ge_view e) = Some bT /\ runtime_view_layout bT = Some dT /\ view_strides dT = [1] /\
      ~ Dw (view_allocation dT) /\ EA envP thread (ge_wview e) = Some bW /\ runtime_view_layout bW = Some dW /\
      view_strides dW = [1]) /\
  NoDup (map ge_view dups) /\
  (forall e e' a a', In e dups -> In e' dups -> ge_view e <> ge_view e' ->
    (dup_alloc_T E0 e a -> dup_alloc_T E0 e' a' -> a <> a') /\
    (dup_alloc_W (EA envP thread) e a -> dup_alloc_W (EA envP thread) e' a' -> a <> a')) /\
  (forall v e a b0 dv, gp_svA plan v = true -> gr_dfind dups v = None -> In e dups ->
    E0 v = Some b0 -> runtime_view_layout b0 = Some dv -> dup_alloc_T E0 e a -> view_allocation dv <> a) /\
  (forall v b0 dv, gp_svA plan v = true -> E0 v = Some b0 -> runtime_view_layout b0 = Some dv -> ~ Dw (view_allocation dv)) /\
  (forall e m bT argsT v mT m' t, In e dups -> E0 (ge_view e) = Some bT ->
    eval_runtime_memref_store Index64 cfg (execution_access_context (plan_context settings thread)) m bT argsT v = Returned mT ->
    0 <= t < ge_sz e -> hdr_ok memory m' ->
    exists bW m'', EA envP thread (ge_wview e) = Some bW /\
      eval_runtime_memref_store Index64 cfg (execution_access_context (plan_context settings thread)) m' bW [Bits Index t] v =
        Returned m'')) ->
  (forall o m, (o < Z.to_nat KA)%nat -> memory_headers_equal memory m ->
     (forall A off, (forall v, In v ts -> A <> galloc v) -> (forall e, In e dups -> A <> wgalloc b (ge_wview e)) ->
        phase_cell m A off = phase_cell fz A off) ->
     rmem Index64 cfg (plan_context settings thread) (gpp_entriesA plan) E0 (EA envP thread) Reads r d (sig o) m) ->
  (forall m, memory_headers_equal memory m -> dup_readable dups E0 (EA envP thread) m) ->
  (forall o v a i, (o < Z.to_nat KA)%nat -> In v ts -> gp_store_affine (gp_col_facts F) bodyA v = Some a -> 0 <= i < 4 ->
     let c := goff v + affine_value a r (KA * d + Z.of_nat o) in
     phase_cell (serial_mid b) (galloc v) (4 * c + i) = phase_cell (sig (S o)) (galloc v) (4 * c + i) /\
     phase_cell (sig o) (galloc v) (4 * c + i) = phase_cell fz (galloc v) (4 * c + i)) ->
  (forall v, In v ts -> ~ Dw (galloc v)) ->
  (forall e, In e dups -> EA envP thread (ge_view e) = E0 (ge_view e)) ->
  gp_srcA settings memory plan rows galloc goff wgalloc serial_mid Rm sfuel scfg sctx E0 thread envP fz local E0
    Reads Wr Dw sig.
Proof.
  intros thread envP fz local states Reads Wr Dw b r d Rr Kctx G0 Src Ni Iter Views sig Static Rmem Readable Word TsDw Same.
  pose proof (gp_src_local_preserve _ _ _ _ _ _ Src) as P0.
  pose proof (gp_sigB_spec scfg sctx (plan_context settings thread) Sctx Kctx sfuel
    (gkf_body1 F) (gkf_i1 F) local (KA * d) (Z.to_nat KA) states fz FreeA
    (fun k Hk => proj1 (Iter k Hk)) (fun k Hk => proj1 (proj2 (proj2 (Iter k Hk)))) G0 Views (Z.to_nat KA) (Nat.le_refl _))
    as [_ [_ [_ [_ Runs]]]].
  assert (Shift : forall k, KA * d <= k < KA * d + KA -> (Z.to_nat (k - KA * d) < Z.to_nat KA)%nat /\
            KA * d + Z.of_nat (Z.to_nat (k - KA * d)) = k) by (intros k Hk; split; lia).
  unfold gp_srcA; cbv zeta; fold b r d.
  split; [exact Src|split; [exact Rr|]].
  destruct Static as [S3 [S4 [S5 [S6 [S7 [S8 [S9 [S10 [S11 [S12 S13]]]]]]]]]].
  do 11 (split; [assumption|]).
  split; [exact P0|split; [exact Ni|]].
  split; [intros k Hk; destruct (Shift k Hk) as [Lk Ek]; rewrite <- Ek;
    exact (proj2 (proj2 (proj2 (proj2 (Iter (Z.to_nat (k - KA * d)) Lk)))))|].
  split; [intros k Hk; destruct (Shift k Hk) as [Lk Ek]; rewrite <- Ek;
    exact (proj1 (proj2 (proj2 (proj2 (Iter (Z.to_nat (k - KA * d)) Lk)))))|].
  split; [intros o Ho; rewrite H_cfg; exact (Runs o Ho)|].
  split; [exact Rmem|split; [exact Readable|split; [exact Word|split; [exact TsDw|exact Same]]]].
Qed.
End ReduceA.
