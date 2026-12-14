(** * Start controls with source agreement (#1639 step 3b, item (2); STATUS "Prefix agreement agent").
    [gp_kstart'] is PlanReady.gp_kstart with one more LAST conjunct in the phase-1 and phase-2 disjuncts: the
    prefix environment [envP] agrees with the source's evaluation of the thread's group
    (PlanSrc.gp_src_agree, source index width Index64, source configuration [scfg], context [sctx] and argument
    environment [E0]). Plan.v is instantiated with [gp_start := gp_kstart']; PlanStart0.v discharges phase 0. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory AddressBinding LaunchContext ThreadStep Interleaving Barrier PhaseAdmission.
From Kcert.Analyses.phases Require Import PhaseRun PhaseViews.
From Kcert.Analyses.coalesce Require Import CoalescedPoolInitialization.
From Kcert.Analyses.samefusion Require Import SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.row_scan_stage Require Import StagedInitial.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate RunSpec PlanKernel DenseTop PlanReady PlanSrc.
Import ListNotations.
Open Scope Z_scope.

Section Start.
Variables (plan:group_pipeline_plan) (T:Z) (params:list (nat*runtime_type)) (rows:Z).
Variables (scfg:byte_memory_config) (sctx:thread_execution_context) (E0:runtime_environment).
Local Notation F := (gpp_F plan).
Local Notation KA := (gpp_KA plan).
Local Notation idx v := (Some (ScalarBinding (Bits Index v))).

Definition gp_kstart' (thread:barrier_thread) (ph:nat) (control:thread_control) : Prop :=
  let b := thread_block thread in let l := thread_lane thread in
  let env0 := coalesced_entry_environment thread in
  (ph = 0%nat /\ control = thread_state (collective_thread thread)) \/
  (ph = 1%nat /\ exists envP, gp_prefix_env plan T params b l rows env0 envP /\
     control = ThreadRunning ReturnExit [] (gp_phaseA_region plan) envP FinishThread /\
     phase_control_views gp_dense_view control /\
     gp_src_agree Index64 scfg sctx plan E0 b envP) \/
  (ph = 2%nat /\ exists envP, gp_prefix_env plan T params b l rows env0 envP /\
     envP (gkf_lo1 F) = idx (KA * gp_col_of plan b) /\ envP (gkf_hi1 F) = idx (KA * gp_col_of plan b + KA) /\
     control = ThreadRunning ReturnExit [] (gp_phaseB_region plan)
       (gp_envA plan envP l (KA * gp_col_of plan b) (KA * gp_col_of plan b + KA) (gp_active_of plan b rows)) FinishThread /\
     phase_control_views gp_dense_view control /\
     gp_src_agree Index64 scfg sctx plan E0 b envP).

Lemma gp_kstart'_weaken : forall thread ph control,
  gp_kstart' thread ph control -> gp_kstart plan T params rows thread ph control.
Proof.
  intros thread ph control [S|[[E [envP [P [C [V _]]]]]|[E [envP [P [L [H [C [V _]]]]]]]]].
  - left; exact S.
  - right; left; split; [exact E|exists envP; exact (conj P (conj C V))].
  - right; right; split; [exact E|exists envP; exact (conj P (conj L (conj H (conj C V))))].
Qed.

Theorem gp_kstart'_initial : forall thread, gp_kstart' thread 0 (thread_state (collective_thread thread)).
Proof. intros thread; left; split; reflexivity. Qed.
End Start.
