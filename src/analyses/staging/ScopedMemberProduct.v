(** * A finite list of source callbacks in isolated ordinary SSA scopes.
    This extends the existing binary scoped-application construction. Values
    come from actual source-region executions, including their type checks.
    Fresh outer results do not consume another member's local SSA bindings. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.IterationFootprints
 execution.ScopedRegionApplication execution.ScopedPairedRegion execution.StructuredBindingFrame
 execution.StructuredBodyCorrespondence execution.StructuredFuelMonotonicity
 execution.TerminalValueLoopExecution prefix.PrefixExecution fusion.FusedStaticLoop tiling.TiledRuntimeCallbacks.
Import ListNotations.
Record scoped_product_member := {
 product_arguments:list nat;product_input_types:list runtime_type;product_operands:list nat;
 product_results:list nat;product_result_types:list runtime_type;
 product_region:structured_region;product_fallback:list nat
}.
Definition scoped_product_instruction condition member:=scoped_region_application condition
 (product_arguments member)(product_input_types member)(product_operands member)
 (product_results member)(product_result_types member)(product_region member)(product_fallback member).
Definition scoped_product_instructions condition members:=map(scoped_product_instruction condition)members.
Definition scoped_product_result_ids members:=flat_map product_results members.
Definition scoped_product_result_types members:=flat_map product_result_types members.
Definition scoped_product_region condition members:=fold_right RegionDo
 (RegionEnd YieldExit(scoped_product_result_ids members))(scoped_product_instructions condition members).
Definition scoped_product_member_bounded bound member:=
 identities_below bound(product_arguments member)/\bounded_structured_regionb bound(product_region member)=true/\
 Forall(fun id=>(bound<=id)%nat)(product_results member)/\
 length(product_results member)=length(product_result_types member).
Definition scoped_product_source_result fuel iw cfg context parent memory member output:=
 exists inputs local,
 lookup_bindings parent(product_operands member)=Returned inputs/\
 runtime_arguments_check iw(product_input_types member)inputs=true/\
 bind_runtime_values parent(product_arguments member)inputs=Returned local/\
 eval_region_in_context fuel iw cfg context YieldExit(product_result_types member)(product_region member)
  local memory=Returned(output,memory).
Theorem scoped_member_product_prefix_exact : forall members outputs fuel bound iw cfg context condition parent current after memory,
 check_execution_context iw context=Returned tt->
 environments_agree_below bound parent current->existing_bindings_preserved parent current->
 lookup_scalar parent condition=Returned(Bits(Integer W1)1%Z)->
 Forall(scoped_product_member_bounded bound)members->
 Forall2(scoped_product_source_result fuel iw cfg context parent memory)members outputs->
 bind_runtime_values current(scoped_product_result_ids members)(concat outputs)=Returned after->
 eval_instruction_prefix(length members+S fuel)iw cfg context(scoped_product_instructions condition members)current memory=
  Returned(S fuel,(after,memory)).
Proof.
 induction members as[|member rest IH];intros outputs fuel bound iw cfg context condition parent current after memory
 Context Agree Frame Condition Bounded Runs Bind.
 - inversion Runs;subst;cbn[scoped_product_result_ids flat_map concat bind_runtime_values]in Bind.
   injection Bind as <-;reflexivity.
 - inversion Bounded as[|head tail Member Tail];subst.
   destruct Member as[Arguments[Body[ResultsAbove Arity]]].
   inversion Runs as[|head output tail remaining Run TailRuns];subst.
   destruct Run as[inputs[local[Inputs[InputTypes[Local Source]]]]].
   assert(OutputTypes:runtime_arguments_check iw(product_result_types member)output=true)
    by(eapply eval_region_in_context_result_typed;exact Source).
   assert(Length:length(product_results member)=length output)
    by(rewrite Arity;eapply runtime_arguments_length;exact OutputTypes).
   cbn[scoped_product_result_ids flat_map concat]in Bind.
   rewrite(fusion_bind_runtime_values_append _ _ Length)in Bind.
   destruct(bind_runtime_values current(product_results member)output)as[middle|reason| |reason|reason]eqn:Head;
    cbn[bind_execution]in Bind;try discriminate.
   assert(CurrentInputs:lookup_bindings current(product_operands member)=Returned inputs)
    by(eapply runtime_lookup_existing_frame;[exact Frame|exact Inputs]).
   assert(CurrentCondition:lookup_scalar current condition=Returned(Bits(Integer W1)1%Z)).
   { unfold lookup_scalar in Condition|-*.
     destruct(parent condition)as[value|]eqn:Known;[|discriminate].
     rewrite(Frame _ _ Known);exact Condition. }
   assert(Execute:eval_instruction_in_context iw cfg context(length rest+S fuel)
    (eval_region_in_context(length rest+S fuel)iw cfg context)(scoped_product_instruction condition member)
    current memory=Returned(middle,memory)).
   { replace(length rest+S fuel)%nat with(S(length rest+fuel))by lia.
     eapply scoped_original_instruction_application;try eassumption.
     eapply region_complete_more_fuel with(first_fuel:=fuel);[lia|exact Source]. }
   change(bind_execution(check_execution_context iw context)(fun _=>
    bind_execution(eval_instruction_in_context iw cfg context(length rest+S fuel)
     (eval_region_in_context(length rest+S fuel)iw cfg context)(scoped_product_instruction condition member)current memory)
     (fun '(next,state)=>eval_instruction_prefix(length rest+S fuel)iw cfg context
      (scoped_product_instructions condition rest)next state))=Returned(S fuel,(after,memory))).
   rewrite Context;cbn[bind_execution];rewrite Execute;cbn[bind_execution].
   eapply IH;[exact Context| | |exact Condition|exact Tail|exact TailRuns|exact Bind].
   + eapply environments_agree_below_trans;[exact Agree|].
     apply fresh_runtime_values_preserve_below with(ids:=product_results member)(values:=output);
      [exact ResultsAbove|exact Head].
   + intros id value Known;eapply bind_runtime_values_preserves_existing;[exact Head|apply Frame;exact Known].
Qed.

Lemma scoped_member_product_outputs_typed : forall members outputs fuel iw cfg context parent memory,
 Forall2(scoped_product_source_result fuel iw cfg context parent memory)members outputs->
 runtime_arguments_check iw(scoped_product_result_types members)(concat outputs)=true.
Proof.
 intros members outputs fuel iw cfg context parent memory Runs;induction Runs.
 - reflexivity.
 - destruct H as[inputs[local[Lookup[Types[Bind Run]]]]].
   cbn[scoped_product_result_types flat_map concat].
   apply runtime_types_append;[eapply eval_region_in_context_result_typed;exact Run|exact IHRuns].
Qed.
Theorem scoped_member_product_actual_execution : forall members outputs fuel bound iw cfg context condition parent current after memory,
 check_execution_context iw context=Returned tt->
 environments_agree_below bound parent current->existing_bindings_preserved parent current->
 lookup_scalar parent condition=Returned(Bits(Integer W1)1%Z)->
 Forall(scoped_product_member_bounded bound)members->
 Forall2(scoped_product_source_result fuel iw cfg context parent memory)members outputs->
 bind_runtime_values current(scoped_product_result_ids members)(concat outputs)=Returned after->
 eval_region_in_context(length members+S fuel)iw cfg context YieldExit(scoped_product_result_types members)
  (scoped_product_region condition members)current memory=Returned(concat outputs,memory).
Proof.
 intros members outputs fuel bound iw cfg context condition parent current after memory Context Agree Frame Condition Bounded Runs Bind.
 unfold scoped_product_region;rewrite region_prefix_execution.
 rewrite(scoped_member_product_prefix_exact _ _ _ _ _ _ _ _ _ _ _ _ Context Agree Frame Condition Bounded Runs Bind).
 cbn[bind_execution];eapply scoped_yield_known_bindings;[exact Context| |].
 - eapply successful_runtime_results_readback;exact Bind.
 - eapply scoped_member_product_outputs_typed;exact Runs.
Qed.
