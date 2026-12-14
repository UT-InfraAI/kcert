(** * Plan.v's section hypotheses as one proposition (#1639 part B, step 3b, stage item (3b)).
    [gp_plan_hyps] bundles exactly the hypotheses of [Plan.Section Plan]; [gp_hyps_valid], [gp_hyps_events] and
    [gp_hyps_final] are [gp_plan_valid], [gp_plan_events] and [gp_plan_final] under the bundle. Stage.v takes the
    bundle for the kernel's instantiation ([gp_kstart]/[gp_kready]/[gp_kowns], [gp_ksite]/[gp_kloops]); the plan
    agent's discharge files prove it. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier AccessEvents
  Trace Ordering MemoryEquivalence AddressBinding ReferenceVisibility PhaseAdmission.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PlanBuild PhaseViews PhaseInvariant.
From Kcert.Forms.row_scan_stage Require Import StagedInitial.
From Kcert.Forms.loop_map_group_pipeline Require Import Plan.
Import ListNotations.
Open Scope Z_scope.

Definition gp_plan_hyps (settings:interleaving_settings) (threads:list barrier_thread) (memory:byte_memory) (fuel:nat)
    (gp_readonly:nat -> Prop) (gp_owns:Z -> Z -> nat -> nat -> Z -> Prop)
    (gp_start:barrier_thread -> nat -> thread_control -> Prop) (gp_ready:N -> nat -> byte_memory -> Prop)
    (gp_site:nat -> N) (gp_loops:nat -> list Z) : Prop :=
  let iw:=launch_index_width (settings_limits settings) in let cfg:=settings_memory settings in
  (forall index thread,nth_error threads index=Some thread ->
    0<=thread_block thread /\ block_of_thread thread=Z.to_N (thread_block thread)) /\
  (forall first second left right,nth_error threads first=Some left -> nth_error threads second=Some right ->
    thread_block left=thread_block right -> thread_lane left=thread_lane right -> first=second) /\
  (forall thread,In thread threads ->
    check_bound_launch_context (settings_limits settings) (settings_shape settings) (thread_context (collective_thread thread))=Returned tt) /\
  (forall index thread,nth_error threads index=Some thread -> collective_wait thread=None /\ collective_generation thread=0%N) /\
  allocations_disjoint memory /\
  (forall b l p b' l' p' a c,gp_owns b l p a c -> gp_owns b' l' p' a c -> b=b' /\ l=l' /\ p=p') /\
  (forall a b l p c,gp_readonly a -> ~gp_owns b l p a c) /\
  (forall index thread,nth_error threads index=Some thread -> gp_start thread 0%nat (thread_state (collective_thread thread))) /\
  (forall index thread ph control,nth_error threads index=Some thread -> (ph<=2)%nat ->
    gp_start thread ph control -> phase_control_views descriptor_injective control) /\
  (forall index thread,nth_error threads index=Some thread -> gp_ready (block_of_thread thread) 0%nat memory) /\
  (forall index thread ph control fz,nth_error threads index=Some thread -> (ph<=2)%nat ->
    gp_start thread ph control -> gp_ready (block_of_thread thread) ph fz -> memory_headers_equal memory fz ->
    exists steps stop final,phase_run iw cfg (plan_context settings thread) control fz steps stop final /\
      at_stop stop=true /\ (length steps<=fuel)%nat /\ (forall e,In e (run_events steps) -> gp_event_ok gp_readonly gp_owns thread ph e) /\
      ((ph<2)%nat -> exists next,gp_barrier_stop gp_site gp_loops ph stop next /\ gp_start thread (S ph) next) /\
      (ph=2%nat -> stop=ThreadFinished)) /\
  (forall block ph fz fz' (start:nat->thread_control),(ph<=2)%nat ->
    (exists index thread,nth_error threads index=Some thread /\ block_of_thread thread=block) -> gp_ready block ph fz ->
    memory_headers_equal memory fz -> memory_headers_equal fz fz' ->
    (forall index thread,nth_error threads index=Some thread -> block_of_thread thread=block -> gp_start thread ph (start index)) ->
    (forall index thread steps stop final id offset,nth_error threads index=Some thread -> block_of_thread thread=block ->
      phase_run iw cfg (plan_context settings thread) (start index) fz steps stop final -> at_stop stop=true ->
      cell_writes id offset (run_events steps)<>[] -> phase_cell fz' id offset=phase_cell final id offset) ->
    (forall id offset,(forall index thread steps stop final,nth_error threads index=Some thread -> block_of_thread thread=block ->
      phase_run iw cfg (plan_context settings thread) (start index) fz steps stop final -> at_stop stop=true ->
      cell_writes id offset (run_events steps)=[]) -> phase_cell fz' id offset=phase_cell fz id offset) ->
    gp_ready block (S ph) fz').

Section Hyps.
Variables (settings:interleaving_settings) (threads:list barrier_thread) (memory:byte_memory) (fuel:nat).
Variables (gp_readonly:nat -> Prop) (gp_owns:Z -> Z -> nat -> nat -> Z -> Prop).
Variables (gp_start:barrier_thread -> nat -> thread_control -> Prop) (gp_ready:N -> nat -> byte_memory -> Prop).
Variables (gp_site:nat -> N) (gp_loops:nat -> list Z).
Hypothesis H:gp_plan_hyps settings threads memory fuel gp_readonly gp_owns gp_start gp_ready gp_site gp_loops.

Theorem gp_hyps_valid : phase_plan_valid settings threads memory (gp_plan settings threads memory fuel gp_site gp_loops).
Proof.
  destruct H as [h1 [h2 [h3 [h4 [h5 [h6 [h7 [h8 [h9 [h10 [h11 h12]]]]]]]]]]].
  exact (gp_plan_valid settings threads memory fuel h1 h2 h3 h4 h5 gp_readonly gp_owns h6 h7 gp_start gp_ready gp_site gp_loops
    h8 h9 h10 h11 h12).
Qed.

Theorem gp_hyps_events : forall index thread ph e,nth_error threads index=Some thread -> (ph<=2)%nat ->
  In e (run_events (plan_steps (gp_plan settings threads memory fuel gp_site gp_loops) index ph)) ->
  gp_event_ok gp_readonly gp_owns thread ph e.
Proof.
  destruct H as [h1 [h2 [h3 [h4 [h5 [h6 [h7 [h8 [h9 [h10 [h11 h12]]]]]]]]]]].
  intros index thread ph e Found Bound Member;eapply gp_plan_events;eassumption.
Qed.

Theorem gp_hyps_final : forall index thread,nth_error threads index=Some thread ->
  gp_ready (block_of_thread thread) 3%nat (frozen threads memory (gp_plan settings threads memory fuel gp_site gp_loops) (block_of_thread thread) 3%nat).
Proof.
  destruct H as [h1 [h2 [h3 [h4 [h5 [h6 [h7 [h8 [h9 [h10 [h11 h12]]]]]]]]]]].
  intros index thread Found;eapply gp_plan_final;eassumption.
Qed.
End Hyps.
