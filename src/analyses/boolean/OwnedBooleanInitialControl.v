(** * Actual full owned initialization supplies every static context fact.
    Physical contexts and descriptor bindings come from the checked invocation.
    The caller supplies ordinary buffers and values under the original contract. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory MemoryTotality LaunchContext LaunchCoverage KernelArguments StaticScratch StaticAttributions AttributedInvocation
 CompactParticipants Invocation Interleaving Barrier ThreadStep.
From Kcert.Analyses Require Import contextual.ContextualAdmission execution.StructuredControlFrame correspondence.OwnedScratchConstruction correspondence.OwnedOriginalEntryAgreement admission.MappedCollectiveAdmission.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol boolean.CheckedBooleanPoolTransfer.
From Kcert.Analyses Require Import boolean.OwnedBooleanInitialEnvironment boolean.OwnedBooleanEntryFactory boolean.OwnedBooleanDenseViews.
Import ListNotations.

From Kcert.Analyses Require Import boolean.OwnedBooleanInitialContext.
Theorem owned_boolean_member_initial_control:forall settings declarations caller(realization:owned_scratch_realization settings declarations caller)
 capabilities body parameters values arguments initial original,
 attach_arguments parameters values=Returned arguments->initialize_owned_invocation _ _ _ realization capabilities body parameters values=Returned initial->
 In original(collective_threads initial)->
 thread_state(collective_thread original)=ThreadRunning ReturnExit[]body
 (owned_boolean_origin arguments declarations(realized_owned_instances _ _ _ realization)(thread_context(collective_thread original)))FinishThread.
Proof.
 intros settings declarations caller realization capabilities body parameters values arguments initial original Attached Initialized Member.
 destruct(actual_owned_member_context_and_binding _ _ _ realization _ _ _ _ _ _ _ Attached Initialized Member)as[participant[Thread[Owner[Bound Binding]]]].
 rewrite Thread;cbn[start_collective start_thread collective_thread thread_context thread_state initial_thread_control seed_context seed_body seed_environment].
 rewrite(actual_owned_boolean_origin _ _ _ _ _ Binding);reflexivity.
Qed.
