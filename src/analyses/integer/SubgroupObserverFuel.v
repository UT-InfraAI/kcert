(** Source observations need only their straight-line prefix budget.
    Loop scheduling and source execution fuel do not change observed values. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import prefix.PrefixExecution readonly.ReadonlyPrefixReadSetTransport
 integer.I32SubgroupEpilogue integer.SourceTernaryIteration integer.SourceI32Fold integer.SourceI32Form.
Import ListNotations.
Theorem subgroup_prefix_minimal_fuel:forall instructions fuel iw cfg context env memory remaining local final,
 forallb readonly_prefix_primitiveb instructions=true ->
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned(remaining,(local,final)) ->
 eval_instruction_prefix(List.length instructions)iw cfg context instructions env memory=Returned(0%nat,(local,final)).
Proof.
 induction instructions as[|instruction following IH];intros fuel iw cfg context env memory remaining local final Checked Run.
 - injection Run as <- <- <-;reflexivity.
 - cbn[forallb]in Checked;apply Bool.andb_true_iff in Checked as[Head Tail].
   cbn[eval_instruction_prefix]in Run.
   destruct(check_execution_context iw context)as[[]| | | |]eqn:Context;cbn[bind_execution]in Run;try discriminate.
   destruct fuel;[discriminate|].
   destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
    as[[middle state]| | | |]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   cbn[List.length eval_instruction_prefix];rewrite Context;cbn[bind_execution].
   rewrite <-(readonly_prefix_primitive_fuel instruction iw cfg context fuel(List.length following)
    (eval_region_in_context fuel iw cfg context)(eval_region_in_context(List.length following)iw cfg context)env memory Head),Step.
   cbn[bind_execution];eapply IH;[exact Tail|exact Run].
Qed.
Theorem subgroup_epilogue_observer_minimal:forall ids fuel cfg context env memory bytes,
 observe_subgroup_epilogue ids fuel cfg context env memory=Some bytes ->
 observe_subgroup_epilogue ids 6 cfg context env memory=Some bytes.
Proof.
 intros ids fuel cfg context env memory bytes Observed;unfold observe_subgroup_epilogue in Observed|-*.
 destruct(eval_instruction_prefix fuel Index64 cfg context(subgroup_epilogue_prefix ids)env memory)
 as[[remaining[local state]]| | | |]eqn:Prefix;try discriminate.
 pose proof(subgroup_prefix_minimal_fuel(subgroup_epilogue_prefix ids)fuel Index64 cfg context env memory remaining local state eq_refl Prefix)as Minimal.
 change(eval_instruction_prefix 6 Index64 cfg context(subgroup_epilogue_prefix ids)env memory=Returned(0%nat,(local,state)))in Minimal.
 rewrite Minimal;exact Observed.
Qed.
Theorem subgroup_ternary_observer_minimal:forall inputs prefix fuel cfg context parent induction descriptor index memory value,
 forallb readonly_prefix_primitiveb prefix=true ->
 observe_source_ternary_term inputs prefix fuel cfg context parent induction descriptor index memory=Some value ->
 observe_source_ternary_term inputs prefix(List.length prefix)cfg context parent induction descriptor index memory=Some value.
Proof.
 intros inputs prefix fuel cfg context parent induction descriptor index memory value Checked Observed.
 unfold observe_source_ternary_term in Observed|-*.
 destruct(bind_runtime_values parent[induction;NormalizedTernaryDot.dot_accumulator inputs]
  [ScalarBinding(make_bits Index64 Index(BinInt.Z.of_nat index));SourceI32Fold.source_i32_binding BinNums.Z0])as[env| | | |];try discriminate.
 destruct(eval_instruction_prefix fuel Index64 cfg context prefix env memory)as[[remaining[local state]]| | | |]eqn:Run;try discriminate.
 rewrite(subgroup_prefix_minimal_fuel _ _ _ _ _ _ _ _ _ _ Checked Run);exact Observed.
Qed.

Theorem subgroup_i32_observer_minimal:forall form fuel cfg context parent induction index memory value,
 forallb readonly_prefix_primitiveb(source_i32_prefix form)=true ->
 observe_source_i32_term form fuel cfg context parent induction index memory=Some value ->
 observe_source_i32_term form(List.length(source_i32_prefix form))cfg context parent induction index memory=Some value.
Proof.
 intros form fuel cfg context parent induction index memory value Checked Observed.
 unfold observe_source_i32_term in Observed|-*.
 destruct(bind_runtime_values parent[induction;source_i32_carry form]
  [ScalarBinding(make_bits Index64 Index(Z.of_nat index));source_i32_binding 0])as[env| | | |];try discriminate.
 destruct(eval_instruction_prefix fuel Index64 cfg context(source_i32_prefix form)env memory)
 as[[remaining[local state]]| | | |]eqn:Run;try discriminate.
 rewrite(subgroup_prefix_minimal_fuel _ _ _ _ _ _ _ _ _ _ Checked Run);exact Observed.
Qed.
