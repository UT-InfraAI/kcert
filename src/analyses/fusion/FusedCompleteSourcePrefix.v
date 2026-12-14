(** Construct both generated branches from the completed source members.
    Readonly input framing justifies moving the second reduction before stores. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace.
From Kcert.Analyses Require Import fusion.FusedSourceDecode fusion.FusedSourceCompletion fusion.FusedPhaseProgram fusion.FusedSetupLayout fusion.FusedGeneratedSetup fusion.FusedSetupFrames fusion.FusedSetupExports fusion.FusedJointSource fusion.FusedPublicationArguments fusion.FusedProgramObserved fusion.FusedControlTypes prefix.CompleteFusedPrefix execution.StructuredInstructionChain readonly.ReadonlyRegion prefix.PurePrefix base.BoundedEnvironment execution.BoundedStructured prefix.InferredPrefixTrail scheduling.ScopedObservedPaths scheduling.WorkgroupScopedThread scheduling.WorkgroupMemoryContext scheduling.ThreadFragmentContext readonly.ReadonlyFixedViews execution.RuntimeResultReadFrames execution.StructuredFuelMonotonicity execution.ScopedPairedRegion execution.StructuredBindingFrame tiling.TiledRuntimeCallbacks readonly.ReadonlyGuardTotality prefix.PendingPrefixInitialization.
From Kcert.Analyses Require Import fusion.FusedMemberObserved fusion.FusedMemberReplay fusion.FusedSourcePaths fusion.FusedSetupCompletion.
Import ListNotations.

Lemma fusion_source_suffix_observed : forall fuel iw cfg context body env memory final,
 eval_region_in_context fuel iw cfg context YieldExit[]body env memory=Returned([],final)->
 exists events,observed_thread_path iw cfg context(ThreadRunning YieldExit[]body env FinishThread)memory ThreadFinished final events.
Proof. intros;eapply complete_prefix_has_observed_path;eapply eval_region_thread_execution;[exact H|reflexivity]. Qed.
Lemma fusion_combined_setup : forall outer_fuel inner_fuel iw cfg context member parent outer inner memory,
 completed_instruction_chain outer_fuel iw cfg context(fusion_member_outer_setup member)parent memory outer memory->
 completed_instruction_chain inner_fuel iw cfg context(fusion_member_inner_setup member)outer memory inner memory->
 exists fuel,completed_instruction_chain fuel iw cfg context(fusion_member_setup member)parent memory inner memory.
Proof. intros;exists(Nat.max outer_fuel inner_fuel);unfold fusion_member_setup;eapply completed_instruction_chain_append;
 eapply completed_instruction_chain_more_fuel;[exact H|lia|exact H0|lia]. Qed.
