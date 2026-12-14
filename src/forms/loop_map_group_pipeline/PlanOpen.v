(** * The pieces of [gp_plan_hyps] still open in PlanHyps2.gp_plan_hyps_closed, as definitions (#1639 step 3b;
    STATUS "PlanHyps agent"). Each is PlanHyps2's section hypothesis of the same name, word for word, so that
    ExtensionClosed.v can state them per instance and case. Owners: phase-A agent ([iterA], [ready_step1]),
    phase-B agent ([th_kernel], [srcB], [th_phase_envB], [th_phase_env] via gp_kstart''). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref FiniteMemory KernelArguments LaunchContext CompactParticipants
  ThreadStep Interleaving Barrier Invocation StaticScratch StaticAttributions AttributedInvocation LaunchCoverage FixedViews.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch OwnedScratchConstruction.
From Kcert.Analyses.coalesce Require Import CoalescedPoolCorrespondence CoalescedPoolInitialization.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan WordMemory ViewAccess.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameGroupKeepForm.
From Kcert.Forms.row_scan_stage Require Import StagedInitial StagedContract.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Contract Extent Total Candidate RunSpec PassCheck Pool Thread Dense
  DenseTop Fresh Staged PrefixRun PlanKernel PlanSrc PrefixAgree StageWorkgroup PlanStatic SourceFrames
  Inject PhaseRun StoreEvents PlanSrcIter PlanInv Plan PlanReady PlanThread0 PlanStart PlanThread12 PlanThread12Src PlanSegLen PlanIterB2 PlanThreadB PlanAssemble StagePlan PlanScope
  PlanIterA2 PlanThreadA PrefixX PlanStartX.
From Kcert.Analyses.phases Require Import SegmentRun ScalarSteps PhaseViews PlanBuild WordCells.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.machine Require Import TypedStorage.
From Kcert.Forms.row_scan_stage Require Import StagedViews.
From Kcert.Spec.machine Require Import AddressBinding ThreadStep AccessEvents PhaseAdmission.
Import ListNotations.
Open Scope Z_scope.

Section Open.
Variable settings:interleaving_settings.
Local Notation limits:=(settings_limits settings).
Local Notation cfg:=(settings_memory settings).
Variable initial:barrier_state.
Local Notation memory:=(collective_memory initial).
Local Notation threads:=(collective_threads initial).
Local Notation env0 thread:=(coalesced_entry_environment thread).
Variable gplan:group_pipeline_plan.
Variables (grid T Rm rows:Z) (params:list (nat*runtime_type)) (E0:runtime_environment).
Variables serial_mid serial_end:Z -> byte_memory.
Variables (sfuel:nat) (scfg:byte_memory_config) (sctx:thread_execution_context).
Local Notation N:=(gpp_next gplan).
Local Notation galloc:=(gp_kgalloc initial).
Local Notation wgalloc:=(gp_kwgalloc initial).
Local Notation zalloc:=(gp_kgalloc initial (gpp_z gplan)).
Local Notation goff:=(gp_kgoff initial).
Local Notation wgoff:=(fun _:nat => 0).
Local Notation L:=(gp_seg_bound (3 * sfuel)).
Local Notation F:=(gpp_F gplan).
Local Notation D:=(gpp_D gplan).
Local Notation KA:=(gpp_KA gplan).
Local Notation KB:=(gpp_KB gplan).
Local Notation iw:=(launch_index_width limits).
Local Notation owns:=(gp_kowns gplan T galloc goff wgalloc wgoff grid).
Local Notation readonly:=(gp_kreadonly gplan galloc wgalloc grid).
Local Notation start:=(gp_kstart' gplan T params rows scfg sctx E0).
Local Notation ready:=(gp_kready gplan T rows memory galloc goff wgalloc wgoff grid zalloc 0 serial_mid serial_end).
Local Notation event_ok:=(gp_event_ok readonly owns).
Local Notation idx v:=(Some (ScalarBinding (Bits Index v))).
Local Notation col thread:=(gp_col_of gplan (thread_block thread)).
Local Notation act thread:=(gp_active_of gplan (thread_block thread) rows).
Local Notation envA envP thread:=
  (gp_envA gplan envP (thread_lane thread) (KA * col thread) (KA * col thread + KA) (act thread)).
Local Notation envB envA thread:=
  (gp_envB gplan envA (thread_lane thread) (KB * col thread) (KB * col thread + KB) (act thread)).
Local Notation EB envP thread:=(envB (envA envP thread) thread).
Local Notation nA thread:=
  (gp_count (KA * col thread + thread_lane thread) (if act thread then KA * col thread + KA else KA * col thread) T).

(** Open: the phase environments' column bounds (phase-B agent: gp_kstart''). *)
Definition gp_open_th_phase_env : Prop :=forall index thread envP,nth_error threads index=Some thread ->
  gp_prefix_env gplan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  gp_src_agree Index64 scfg sctx gplan E0 (thread_block thread) envP ->
  envP (gkf_lo1 F)=idx (KA * col thread) /\ envP (gkf_hi1 F)=idx (KA * col thread + KA) /\
  envP (gk_lo1 N)=None /\ envP (gk_hi1 N)=None /\ envA envP thread (gkf_i1 F)=None /\
  envA envP thread (gkf_lo2 F)=idx (KB * col thread) /\ envA envP thread (gkf_hi2 F)=idx (KB * col thread + KB) /\
  envA envP thread (gk_tid N)=idx (thread_lane thread) /\ envA envP thread (gk_cT N)=idx T /\
  envA envP thread (gk_active N)=Some (ScalarBinding (Bits (Integer W1) (flag_value (act thread)))) /\
  envA envP thread (gk_lo2 N)=None /\ envA envP thread (gk_hi2 N)=None /\
  envB (envA envP thread) thread (gkf_i2 F)=None.
Definition gp_open_th_phase_envB : Prop :=forall index thread envP,nth_error threads index=Some thread ->
  gp_prefix_env gplan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  envA envP thread (gkf_lo2 F)=idx (KB * col thread) /\ envA envP thread (gkf_hi2 F)=idx (KB * col thread + KB) /\
  envA envP thread (gk_tid N)=idx (thread_lane thread) /\ envA envP thread (gk_cT N)=idx T /\
  envA envP thread (gk_active N)=Some (ScalarBinding (Bits (Integer W1) (flag_value (act thread)))) /\
  envA envP thread (gk_lo2 N)=None /\ envA envP thread (gk_hi2 N)=None /\
  envB (envA envP thread) thread (gkf_i2 F)=None.
(** Open: phase A (phase-A agent: PlanThreadA wrappers of PlanIterA2.gp_kiterA_inv and PlanStep1.gp_kready_step1). *)
Definition gp_open_iterA : Prop :=forall index thread envP fz,nth_error threads index=Some thread ->
  gp_prefix_env gplan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  environment_views gp_dense_view envP -> ready (block_of_thread thread) 1 fz -> memory_headers_equal memory fz ->
  gp_src_agree Index64 scfg sctx gplan E0 (thread_block thread) envP ->
  exists Inv:nat -> byte_memory -> Prop,Inv 0%nat fz /\ forall j m,(j < nA thread)%nat -> Inv j m ->
    exists m' stp local,
      segment_run Index64 cfg (plan_context settings thread) YieldExit [] (gpp_bodyA gplan)
        (gp_iter_env (envA envP thread) (gkf_i1 F) (KA * col thread + thread_lane thread) T j) m stp
        (RegionEnd YieldExit []) local m' /\
      ((forall e,In e (run_events stp) -> event_ok thread 1 e) /\ (length stp <= L)%nat) /\ Inv (S j) m'.
Definition gp_open_ready_step1 : Prop :=forall block fz fz' (starts:nat -> thread_control),
  (exists index thread,nth_error threads index=Some thread /\ block_of_thread thread=block) ->
  ready block 1 fz -> memory_headers_equal memory fz -> memory_headers_equal fz fz' ->
  (forall index thread,nth_error threads index=Some thread -> block_of_thread thread=block -> start thread 1 (starts index)) ->
  (forall index thread steps stop final id offset,nth_error threads index=Some thread -> block_of_thread thread=block ->
    phase_run iw cfg (plan_context settings thread) (starts index) fz steps stop final -> at_stop stop=true ->
    cell_writes id offset (run_events steps)<>[] -> phase_cell fz' id offset=phase_cell final id offset) ->
  (forall id offset,(forall index thread steps stop final,nth_error threads index=Some thread ->
    block_of_thread thread=block ->
    phase_run iw cfg (plan_context settings thread) (starts index) fz steps stop final -> at_stop stop=true ->
    cell_writes id offset (run_events steps)=[]) -> phase_cell fz' id offset=phase_cell fz id offset) ->
  ready block 2 fz'.
(** Open: phase B (phase-B agent: PlanThreadB2); [scope_colB] is PlanScope.gp_scope_colB. *)
Definition gp_open_th_kernel : Prop :=forall index thread envP,nth_error threads index=Some thread ->
  gp_prefix_env gplan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  EB envP thread (gkf_i2 F)=None /\
  (forall id,envP id<>None -> EB envP thread id=envP id) /\
  (forall k,gr_dfree (gp_extend (EB envP thread) (gkf_i2 F) (ScalarBinding (Bits Index k))) (gpp_bodyB gplan)) /\
  (forall v,In v (gp_load_views (gpp_bodyB gplan)) \/ In v (gp_store_views (gpp_bodyB gplan)) ->
     exists b dv,EB envP thread v=Some b /\ runtime_view_layout b=Some dv) /\
  (forall v,In v (gpp_outs gplan) -> exists b dv,EB envP thread v=Some b /\ runtime_view_layout b=Some dv /\
     view_allocation dv=galloc v /\ view_offset dv=goff v) /\
  (forall v b dv E i,In v (gp_load_views (gpp_bodyB gplan)) -> EB envP thread v=Some b -> runtime_view_layout b=Some dv ->
     gp_dense32 dv E -> 0<=i<E ->
     readonly (view_allocation dv) \/
     exists l p,(p < 2)%nat /\ owns (thread_block thread) l p (view_allocation dv) (view_offset dv+i)).
Definition gp_open_srcB : Prop :=forall index thread envP fz,nth_error threads index=Some thread ->
  gp_prefix_env gplan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  act thread=true -> ready (block_of_thread thread) 2 fz -> memory_headers_equal memory fz ->
  exists local Etop Reads Wr Dw sig,
    gp_srcB settings memory gplan rows galloc goff serial_end Rm sfuel scfg sctx E0
      thread envP fz local Etop Reads Wr Dw sig.

(** Open (phase-A agent): PlanThreadA's [th_kernelA], [srcA]; the ph=1 ready step is PlanStep1X. *)
Definition gp_open_th_kernelA : Prop :=forall index thread envP,nth_error threads index=Some thread ->
  gp_prefix_env gplan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  envA envP thread (gkf_i1 F)=None /\
  (forall id,envP id<>None -> envA envP thread id=envP id) /\
  (forall k,gr_dfree (gp_extend (envA envP thread) (gkf_i1 F) (ScalarBinding (Bits Index k))) (gpp_bodyA gplan)) /\
  (forall v,In v (gp_load_views (gpp_bodyA gplan)) \/ In v (gp_store_views (gpp_bodyA gplan)) ->
     exists b dv,envA envP thread v=Some b /\ runtime_view_layout b=Some dv) /\
  (forall v,In v (gpp_ts gplan) -> exists b dv,envA envP thread v=Some b /\ runtime_view_layout b=Some dv /\
     view_allocation dv=galloc v /\ view_offset dv=goff v) /\
  (forall e,In e (gpp_dupsA gplan) -> exists b dv,envA envP thread (ge_wview e)=Some b /\ runtime_view_layout b=Some dv /\
     view_allocation dv=wgalloc (thread_block thread) (ge_wview e) /\ view_offset dv=wgoff (ge_wview e)) /\
  (forall v b dv E i,In v (gp_load_views (gpp_bodyA gplan)) -> envA envP thread v=Some b -> runtime_view_layout b=Some dv ->
     gp_dense32 dv E -> 0<=i<E ->
     readonly (view_allocation dv) \/
     exists l p,(p < 1)%nat /\ owns (thread_block thread) l p (view_allocation dv) (view_offset dv+i)).
Definition gp_open_srcA : Prop :=forall index thread envP fz,nth_error threads index=Some thread ->
  gp_prefix_env gplan T params (thread_block thread) (thread_lane thread) rows (env0 thread) envP ->
  act thread=true -> ready (block_of_thread thread) 1 fz -> memory_headers_equal memory fz ->
  exists local Etop Reads Wr Dw sig,
    gp_srcA settings memory gplan rows galloc goff wgalloc serial_mid Rm sfuel scfg sctx E0
      thread envP fz local Etop Reads Wr Dw sig.
End Open.
