(** Actual region evaluation supplies output operations and the lazy selected branch. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PrefixExecution execution.StructuredBindingFrame halfdot.HalfDotExecution halfdot.GuardedHalfDotTailExecution.
From Kcert.Domains.halfdot Require Import CanonicalOutputSyntax.
Import ListNotations.
Theorem actual_region_instruction_then_tail:forall fuel iw cfg context expected types instruction following env memory values final,
 eval_region_in_context fuel iw cfg context expected types(RegionDo instruction following)env memory=Returned(values,final)->
 exists rest local middle,fuel=S rest /\
 eval_instruction_in_context iw cfg context rest(eval_region_in_context rest iw cfg context)instruction env memory=Returned(local,middle) /\
 eval_region_in_context rest iw cfg context expected types following local middle=Returned(values,final).
Proof.
 intros fuel iw cfg context expected types instruction following env memory values final Run.
 destruct fuel as[|rest];cbn[eval_region_in_context]in Run;
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Run;try discriminate.
 destruct(eval_instruction_in_context iw cfg context rest(eval_region_in_context rest iw cfg context)instruction env memory)
 as[[local middle]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
 exists rest,local,middle;repeat split;try assumption;reflexivity.
Qed.
Theorem actual_bind_runtime_single_lookup:forall env id value local,
 bind_runtime_values env[id][value]=Returned local ->local id=Some value.
Proof.
 intros env id value local Bind;cbn[bind_runtime_values]in Bind.
 destruct(bind_fresh env id value)as[next|reason| |reason|reason]eqn:Fresh;cbn[bind_execution bind_runtime_values]in Bind;try discriminate.
 inversion Bind;subst;apply bind_fresh_lookup in Fresh;exact Fresh.
Qed.
Theorem actual_bind_runtime_pair_lookups:forall env first second left right local,
 bind_runtime_values env[first;second][left;right]=Returned local ->local first=Some left /\local second=Some right.
Proof.
 intros env first second left right local Bind;cbn[bind_runtime_values]in Bind.
 destruct(bind_fresh env first left)as[middle|reason| |reason|reason]eqn:First;cbn[bind_execution]in Bind;try discriminate.
 destruct(bind_fresh middle second right)as[next|reason| |reason|reason]eqn:Second;cbn[bind_execution bind_runtime_values]in Bind;try discriminate.
 inversion Bind;subst;split;[eapply bind_fresh_preserves_known;[exact Second|eapply bind_fresh_lookup;exact First]|eapply bind_fresh_lookup;exact Second].
Qed.
Theorem actual_truncate_yield_one:forall iw cfg context fuel operand result env memory sum values final,
 env operand=Some sum ->
 eval_region_in_context fuel iw cfg context YieldExit[FloatingType Binary16]
  (RegionDo(FloatingInstruction result(FloatTruncate NearestEven)[operand])(RegionEnd YieldExit[result]))env memory=Returned(values,final)->
 exists half,values=[half] /\final=memory /\eval_floating iw(FloatTruncate NearestEven)[sum]=Returned half.
Proof.
 intros iw cfg context fuel operand result env memory sum values final Known Run.
 destruct(actual_region_instruction_then_tail _ _ _ _ _ _ _ _ _ _ _ _ Run)as(rest&local&middle&Fuel&Step&Yield).
 destruct(floating_instruction_result _ _ _ _ _ _ _ _ _ _ _ _ Step)as[Memory[args[value[Lookup[Eval[Bind Typed]]]]]].
 subst middle;cbn[lookup_bindings]in Lookup;rewrite Known in Lookup;cbn[bind_execution]in Lookup;inversion Lookup;subst args.
 destruct(yield_one_returned rest iw cfg context[FloatingType Binary16]result local memory values final Yield)as[half[Half[Values Final]]].
 pose proof(bind_fresh_lookup _ _ _ _ Bind)as Actual;rewrite Actual in Half;inversion Half;subst half.
 exists value;repeat split;assumption.
Qed.
Theorem actual_canonical_fast_truncates_leader_result:forall iw cfg context fuel ids env memory sum values final,
 env(output_leader_result_id ids)=Some sum ->
 eval_region_in_context fuel iw cfg context YieldExit[FloatingType Binary16](canonical_output_fast ids)env memory=Returned(values,final)->
 exists half,values=[half] /\final=memory /\eval_floating iw(FloatTruncate NearestEven)[sum]=Returned half.
Proof. intros;unfold canonical_output_fast in H0;eapply actual_truncate_yield_one;eassumption. Qed.
