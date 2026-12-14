(** Checked pure setup has an actual ordinary prefix, preserves callers, and
    establishes the physical thread identity at the local-loop boundary. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import contextual.ContextualAdmission admission.PrimitivePrefixAdmissionControl prefix.PrimitivePrefixIdentityFrame prefix.PurePrefix readonly.ReadonlyRegion execution.StructuredBindingFrame execution.IterationFootprints.
Import ListNotations.
Theorem actual_pure_identity_prefix_total:forall iw scope facts instructions final_facts
 (tree:contextual_readonly_primitive_prefix iw scope facts instructions final_facts)cfg limits physical base env memory following tracked,
 scope(PhysicalContext limits physical)->check_execution_context iw(PhysicalContext limits physical)=Returned tt->
 dim_y(launch_block(context_launch physical))=1->dim_z(launch_block(context_launch physical))=1->
 forallb pure_prefix_instruction instructions=true->physical_tid_prefixb tracked instructions=true->
 admission_environment_models iw cfg(physical_access_context physical)base facts env->memory_initialized_extension base memory->physical_tid_pending tracked physical env->
 exists local,eval_pure_prefix iw(PhysicalContext limits physical)instructions env=Returned local /\
 admission_environment_models iw cfg(physical_access_context physical)base final_facts local /\physical_tid_pending tracked physical local /\
 thread_execution iw cfg(PhysicalContext limits physical)(ThreadRunning ReturnExit[](fold_right RegionDo following instructions)env FinishThread)memory
 (ThreadRunning ReturnExit[]following local FinishThread)memory.
Proof.
 intros iw scope facts instructions final_facts tree;induction tree;intros cfg limits physical base env memory following tracked Scope Context Y Z Pure Writers Models Extension Pending.
 - exists env;split;[reflexivity|];split;[exact Models|];split;[exact Pending|constructor].
 - apply Bool.andb_true_iff in Pure as[Pure RestPure];unfold physical_tid_prefixb in Writers;cbn[forallb]in Writers;apply Bool.andb_true_iff in Writers as[Writer RestWriters].
   destruct(contextual_instruction_total _ _ _ _ checked cfg(PhysicalContext limits physical)base env memory(N.to_nat(contextual_instruction_budget _ _ _ _ checked))
   Scope Context Models Extension(Nat.le_refl _))as[local[written[Execute[Local Initialized]]]].
   pose proof Execute as Ordinary;rewrite(pure_instruction_memory_independent _ _ _ _ _ _ _ _ Pure)in Execute.
   destruct(eval_pure_instruction iw(PhysicalContext limits physical)instruction env)as[actual|reason| |reason|reason]eqn:Head;cbn[bind_execution]in Execute;try discriminate;inversion Execute;subst actual written.
   assert(NextPending:physical_tid_pending tracked physical local)by(eapply actual_setup_instruction_preserves_physical_tid;[exact Context|exact Y|exact Z|exact Writer|exact Pending|exact Ordinary]).
   destruct(IHtree cfg limits physical base local memory following tracked Scope Context Y Z RestPure RestWriters Local Extension NextPending)as[endenv[History[Final[FinalPending Suffix]]]].
   exists endenv;split.
   + cbn[eval_pure_prefix];rewrite Head;cbn[bind_execution];exact History.
   + split;[exact Final|];split;[exact FinalPending|].
     eapply thread_execution_step;[|exact Suffix].
     cbn[fold_right];rewrite(step_thread_primitive_correspondence iw cfg(PhysicalContext limits physical)ReturnExit[]instruction(fold_right RegionDo following instructions)env FinishThread memory
     (N.to_nat(contextual_instruction_budget _ _ _ _ checked))(eval_region_in_context(N.to_nat(contextual_instruction_budget _ _ _ _ checked))iw cfg(PhysicalContext limits physical))e Context),Ordinary;reflexivity.
Qed.
