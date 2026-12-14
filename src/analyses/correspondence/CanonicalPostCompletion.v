(** The actual admitted post-store continuation completes without changing
    memory. It may contain any checked no-memory following region. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding RuntimeStructured SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses.contextual Require Import ContextualAdmission ContextualValueAdmission ContextualValueAdmissionTree ContextualValuePrefix ContextualValueControlAdmission.
From Kcert.Analyses.correspondence Require Import OwnedPostDispatch CanonicalPostFactory.
From Kcert.Analyses.execution Require Import PostBranchControl StructuredControlFrame NoMemoryExecution.
Import ListNotations.
Theorem actual_canonical_post_following_finishes:forall iw shape facts roles parameters prefix region
 (checked:checked_canonical_post iw shape facts roles parameters prefix region)cfg context base parent local memory,
 launch_context_scope shape context->check_execution_context iw context=Returned tt->
 admission_environment_models iw cfg(execution_access_context context)base
   (contextual_prefix_facts _ _ _ _(postrelease_prefix_certificate _ _ _ _(canonical_dispatch _ _ _ _ _ _ _ checked)))parent->
 memory_initialized_extension base memory->
 thread_execution iw cfg context
   (ThreadRunning YieldExit[](RegionEnd YieldExit[])local
     (ResumeBranch(contextual_value_parent ReturnExit[][](postrelease_following _ _ _ _(canonical_dispatch _ _ _ _ _ _ _ checked))parent)FinishThread))
   memory ThreadFinished memory.
Proof.
 intros iw shape facts roles parameters prefix region checked cfg context base parent local memory Scope Context Model Extension.
 pose(dispatch:=canonical_dispatch _ _ _ _ _ _ _ checked).
 pose(admitted:=contextual_value_tree_admission _ _ _ _ _ _(postrelease_following_tree _ _ _ _ dispatch)).
 pose(fuel:=N.to_nat(contextual_value_region_admission_budget _ _ _ _ _ _ admitted)).
 destruct(contextual_value_region_admission_total _ _ _ _ _ _ admitted cfg context base parent memory fuel
   Scope Context Model Extension(Nat.le_refl _))as[values[final[Run[Defined Initialized]]]].
 assert(values=[])by(inversion Defined;reflexivity);subst values.
 assert(NoMemory:no_memory_regionb(postrelease_following _ _ _ _ dispatch)=true).
 { eapply no_memory_region_part;[apply StructuredPartNext;constructor|exact(canonical_idle_no_memory _ _ _ _ _ _ _ checked)]. }
 pose proof(actual_no_memory_void_region_execution _ _ _ _ _ _ _ _ _ NoMemory Run)as Memory;subst final.
 eapply thread_execution_step with(middle:=ThreadRunning ReturnExit[](postrelease_following _ _ _ _ dispatch)parent FinishThread)(next_memory:=memory).
 - unfold step_thread;rewrite Context;reflexivity.
 - eapply eval_region_thread_execution;[exact Run|reflexivity].
Qed.
