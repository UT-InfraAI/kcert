(** Actual entry to a checked void branch permits a store-bearing branch body. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep.
From Kcert.Analyses Require Import contextual.ContextualAdmission contextual.ContextualValueAdmissionTree contextual.ContextualValueControlAdmission admission.ValueRegionAdmission admission.ConditionalAdmission.
Import ListNotations.
Open Scope Z_scope.
Theorem actual_checked_void_branch_entry : forall iw scope cfg context base facts env memory condition yes no following rest,
 scope context ->check_execution_context iw context=Returned tt ->
 admission_environment_models iw cfg(execution_access_context context)base facts env ->
 admission_runtime_operands_check facts[condition][ScalarType(Integer W1)]=true ->
 contextual_value_tree iw scope YieldExit facts[]yes ->contextual_value_tree iw scope YieldExit facts[]no ->
 contextual_value_tree iw scope ReturnExit facts[]following ->
 contextual_value_continuation_admitted iw scope cfg context base ReturnExit[]rest ->
 exists bits active,
 lookup_scalar env condition=Returned(Bits(Integer W1)bits) /\
 active=ThreadRunning YieldExit[](if bits=?0 then no else yes)env
 (ResumeBranch(contextual_value_parent ReturnExit[][]following env)rest) /\
 step_thread iw cfg context(ThreadRunning ReturnExit[](RegionDo(IfInstruction condition[][]yes no)following)env rest)memory=
 Returned(active,memory) /\contextual_value_control_admitted iw scope cfg context base active.
Proof.
 intros iw scope cfg context base facts env memory condition yes no following rest Scope Context Models Condition Yes No Following Rest.
 destruct(admitted_boolean_lookup iw cfg(execution_access_context context)base facts env condition Condition Models)as[bits[Lookup Defined]].
 exists bits,(ThreadRunning YieldExit[](if bits=?0 then no else yes)env
 (ResumeBranch(contextual_value_parent ReturnExit[][]following env)rest));split;[exact Lookup|];split;[reflexivity|];split.
 - unfold step_thread;rewrite Context;cbn[bind_execution];rewrite Lookup;cbn[bind_execution];unfold begin_branch;rewrite Defined;reflexivity.
 - eapply ContextualValueControlRunning with(facts:=facts);[destruct(bits=?0);assumption|exact Models|].
   eapply ContextualValueContinuationBranch with(facts:=facts)(resultfacts:=facts);[reflexivity|exact Following|exact Models|exact Rest].
Qed.
