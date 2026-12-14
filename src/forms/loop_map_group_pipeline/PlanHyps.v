(** * Plan.v's hypotheses for the kernel instantiation (#1639 part B, step 3b; StageFinal's [plan_hyps]).
    Part 1, [Section Threads]: the per-thread and global hypotheses of PlanThread0's [Section Phase0] and
    PlanThread12's [Section Phases12] for the pool of an initialized invocation (Thread.v's context), with the
    workgroup copies at StageWorkgroup's [gp_kwgalloc] and [wgoff := 0]:
    [th_state], [th_views], [th_context], [th_range], [th_grid], [th_block], [th_cover], [th_w];
    globals [T_range], [D_pos], [grid_range], [total], [distinct], [copy_distinct], [sz_small], [expected_views],
    [loop_ids], [ez_head].
    Still open here (see STATUS "Pass agent: PlanHyps"): [th_env], [th_z], [th_phase_env] (needs gp_src_agree via
    PlanStart.gp_kstart'), [z_readonly], [entries_range], [cols_small] (needs a PassCheck conjunct), and the assembly of
    [gp_plan_hyps] with [start := gp_kstart'] (PlanStart.v not yet pushed). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref FiniteMemory KernelArguments LaunchContext CompactParticipants
  ThreadStep Interleaving Barrier Invocation StaticScratch StaticAttributions AttributedInvocation LaunchCoverage FixedViews.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch OwnedScratchConstruction.
From Kcert.Analyses.coalesce Require Import CoalescedPoolCorrespondence CoalescedPoolInitialization.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan WordMemory ViewAccess.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.row_scan_stage Require Import StagedInitial.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate RunSpec PassCheck Pool Thread Dense DenseTop Fresh
  StageWorkgroup.
Import ListNotations.
Open Scope Z_scope.

Section Threads.
Variable settings:interleaving_settings.
Local Notation limits:=(settings_limits settings).
Local Notation cfg:=(settings_memory settings).
Hypothesis width:launch_index_width limits=Index64.
Hypothesis alignment:config_alignment cfg Store32=4.
Variables (grid T:Z).
Hypothesis grid_positive:0<grid.
Hypothesis width_positive:0<T.
Hypothesis shape_is:settings_shape settings=gp_launch grid T.
Variable gplan:group_pipeline_plan.
Local Notation entries:=(gpp_entriesB gplan).
Hypothesis wviews_distinct:NoDup (map ge_wview entries).
Hypothesis sizes:forall e,In e entries -> 4*ge_sz e<2^63.
Variables (caller:list allocation_entry) (instances:list attribution_instance).
Variable declarations:list static_attribution.
Hypothesis declarations_is:declarations=gp_declarations gplan.
Variable realization:owned_scratch_realization settings declarations caller.
Variable wplan:owned_workgroup_plan settings declarations.
Hypothesis instances_is:instances=realized_owned_instances _ _ _ realization.
Variables (capabilities:barrier_capabilities) (body:structured_region) (params:list (nat*runtime_type))
  (values:list runtime_binding) (initial:barrier_state).
Hypothesis initialized:initialize_attributed_invocation settings capabilities body
  (materialize_participants (settings_shape settings) CompleteLaunchParticipants) params values caller
  declarations instances=Returned initial.
Local Notation memory:=(collective_memory initial).
Local Notation threads:=(collective_threads initial).
Local Notation env0 thread:=(coalesced_entry_environment thread).
Local Notation own thread:=(execution_access_context (plan_context settings thread)).

Variable Rm:Z.
Hypothesis grid_is:grid=Rm * gpp_D gplan.
Hypothesis body_is:body=gp_expected gplan T Index64.
Hypothesis valid:runtime_arguments_valid Index64 (map snd params) values.
Hypothesis flat:forall p,In p params -> gp_flat_typeb (snd p)=true.
Hypothesis ids:NoDup (gp_all_ids params gplan).

Local Notation order:=(gp_pool_order settings grid T shape_is caller instances declarations capabilities body params values initial
  initialized).

Lemma gp_env0_entry : forall index thread,nth_error threads index=Some thread ->
  exists arguments,attach_arguments params values=Returned arguments /\
    thread_state (collective_thread thread)=initial_thread_control body (env0 thread) /\
    (forall id,~In id (map ge_wview entries) -> env0 thread id=argument_environment arguments id) /\
    (forall e,In e entries -> exists instance,gp_copy_facts settings instances initial thread e (env0 thread) instance).
Proof.
  intros index thread Found.
  destruct (gp_thread_entry settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes
    caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized
    index thread Found) as [arguments [env [Attached [State [_ [_ [Frame Copies]]]]]]].
  assert (E:env0 thread=env) by (unfold coalesced_entry_environment;rewrite State;reflexivity).
  exists arguments;split;[exact Attached|split;[rewrite E;exact State|split;[rewrite E;exact Frame|rewrite E;exact Copies]]].
Qed.

Theorem gp_th_state : forall index thread,nth_error threads index=Some thread ->
  thread_state (collective_thread thread)=initial_thread_control (gp_expected gplan T Index64) (env0 thread).
Proof.
  intros index thread Found;destruct (gp_env0_entry index thread Found) as [_ [_ [State _]]];rewrite <-body_is;exact State.
Qed.

Theorem gp_th_views : forall index thread,nth_error threads index=Some thread -> environment_views gp_dense_view (env0 thread).
Proof.
  intros index thread Found;destruct (gp_env0_entry index thread Found) as [arguments [Attached [_ [Frame Copies]]]].
  apply gp_dense_env_views;intros id b d Eb Lb.
  refine (gp_entry_dense params gplan values arguments (env0 thread) valid Attached flat Frame _ id b d Eb Lb).
  intros e Ie;destruct (Copies e Ie) as [instance [_ [Bind _]]];exists (instance_reservation instance);exact Bind.
Qed.

Theorem gp_th_context : forall index thread,nth_error threads index=Some thread ->
  check_execution_context Index64 (plan_context settings thread)=Returned tt /\
  gpu_identity_value (thread_context (collective_thread thread)) GpuThreadId AxisX=thread_lane thread /\
  gpu_identity_value (thread_context (collective_thread thread)) GpuBlockId AxisX=thread_block thread.
Proof.
  intros index thread Found.
  assert (C:check_execution_context Index64 (plan_context settings thread)=Returned tt)
    by (eapply gp_thread_checked;eauto using nth_error_In).
  split;[exact C|split;reflexivity].
Qed.

Theorem gp_th_range : forall index thread,nth_error threads index=Some thread ->
  0<=thread_lane thread<T /\ 0<=thread_block thread<Rm * gpp_D gplan.
Proof.
  intros index thread Found;destruct (gp_pool_ranges grid T grid_positive width_positive threads order index thread Found)
    as [L [B _]];rewrite <-grid_is;split;assumption.
Qed.

Theorem gp_th_grid : forall index thread,nth_error threads index=Some thread -> thread_block thread<grid.
Proof.
  intros index thread Found;destruct (gp_pool_ranges grid T grid_positive width_positive threads order index thread Found)
    as [_ [B _]];lia.
Qed.

Theorem gp_th_block : forall index thread,nth_error threads index=Some thread ->
  block_of_thread thread=Z.to_N (thread_block thread).
Proof.
  intros index thread Found;exact (proj2 (proj2 (gp_pool_ranges grid T grid_positive width_positive threads order index thread Found))).
Qed.

Theorem gp_th_cover : forall index thread l,nth_error threads index=Some thread -> 0<=l<T ->
  exists index' thread',nth_error threads index'=Some thread' /\ thread_block thread'=thread_block thread /\
    thread_lane thread'=l.
Proof.
  intros index thread l Found Hl.
  destruct (gp_pool_ranges grid T grid_positive width_positive threads order index thread Found) as [_ [B _]].
  exact (gp_pool_cover grid T grid_positive width_positive threads order (thread_block thread) l B Hl).
Qed.

Variables (ez:gr_entry) (erest:list gr_entry).
Hypothesis ez_head:entries=ez :: erest.

Theorem gp_th_w : forall index thread,nth_error threads index=Some thread ->
  exists dW wdom wbase,env0 thread (ge_wview ez)=Some (FloatingMemrefBinding Binary32 dW) /\
    view_allocation dW=gp_kwgalloc initial (thread_block thread) (ge_wview ez) /\
    view_at Index64 cfg (own thread) WriteAccess memory dW (ge_sz ez) wdom wbase.
Proof.
  intros index thread Found.
  assert (Iez:In ez entries) by (rewrite ez_head;left;reflexivity).
  destruct (gp_env0_entry index thread Found) as [_ [_ [_ [_ Copies]]]].
  destruct (Copies ez Iez) as [instance [Lookup [Bind [_ [_ [Alloc View]]]]]].
  destruct (gp_kwgalloc_thread settings width alignment grid T grid_positive width_positive shape_is gplan wviews_distinct sizes
    caller instances declarations declarations_is realization wplan instances_is capabilities body params values initial initialized
    index thread ez Found Iez) as [instance' [Lookup' [W _]]].
  rewrite Lookup in Lookup';injection Lookup' as <-.
  do 3 eexists;split;[exact Bind|split;[rewrite Alloc,W;reflexivity|exact (View WriteAccess)]].
Qed.

(** Globals. *)
Theorem gp_loop_ids : gk_lo1 (gpp_next gplan) <> gk_hi1 (gpp_next gplan) /\ gk_lo2 (gpp_next gplan) <> gk_hi2 (gpp_next gplan).
Proof. unfold gk_lo1,gk_hi1,gk_lo2,gk_hi2;lia. Qed.

Theorem gp_distinct : NoDup (gp_prefix_ids gplan Index64).
Proof. exact (gp_prefix_distinct params gplan ids). Qed.

Theorem gp_sz_small : T<=1024 -> ge_sz ez + T<2^62.
Proof. intros TT;pose proof (sizes ez ltac:(rewrite ez_head;left;reflexivity));lia. Qed.
End Threads.
