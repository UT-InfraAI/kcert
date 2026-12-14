(** Compile a static pairwise plan to ordinary FP32 SSA instructions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR FloatingOps FloatingCompute ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BalancedReductionPlan halfdot.ReductionPlanExecution prefix.PrefixExecution execution.StructuredBindingFrame execution.IterationFootprints prefix.PurePrefixPositiveAgreement.
Import ListNotations.
Record reduction_code:={reduction_instructions:list structured_instruction;reduction_result:nat;reduction_next:nat}.
Fixpoint compile_reduction_plan partial_ids fresh plan:option reduction_code:=match plan with
 |ReductionLeaf index=>match nth_error partial_ids index with
 |Some id=>Some{|reduction_instructions:=[];reduction_result:=id;reduction_next:=fresh|}|None=>None end
 |ReductionJoin lhs rhs=>match compile_reduction_plan partial_ids fresh lhs with
 |Some first=>match compile_reduction_plan partial_ids(reduction_next first)rhs with
 |Some second=>Some{|reduction_instructions:=reduction_instructions first++reduction_instructions second++
 [FloatingInstruction(reduction_next second)(FloatBinary Binary32 NearestEven ComputeAdd)[reduction_result first;reduction_result second]];
 reduction_result:=reduction_next second;reduction_next:=S(reduction_next second)|}
 |None=>None end|None=>None end end.
Theorem reduction_code_fresh_monotone:forall plan ids fresh code,
 compile_reduction_plan ids fresh plan=Some code->(fresh<=reduction_next code)%nat.
Proof.
 induction plan as[index|lhs IHlhs rhs IHrhs];intros ids fresh code Run;cbn[compile_reduction_plan]in Run.
 - destruct(nth_error ids index);try discriminate;injection Run as Equal;subst code;cbn;lia.
 - destruct(compile_reduction_plan ids fresh lhs)as[first|]eqn:First;[|discriminate].
   destruct(compile_reduction_plan ids(reduction_next first)rhs)as[second|]eqn:Second;[|discriminate].
   injection Run as Equal;subst code;cbn[reduction_next];pose proof(IHlhs _ _ _ First);pose proof(IHrhs _ _ _ Second);lia.
Qed.
Theorem instruction_prefix_append:forall prefix following fuel iw cfg context env memory,
 eval_instruction_prefix fuel iw cfg context(prefix++following)env memory=
 bind_execution(eval_instruction_prefix fuel iw cfg context prefix env memory)
 (fun '(remaining,(local,state))=>eval_instruction_prefix remaining iw cfg context following local state).
Proof.
 induction prefix as[|instruction rest IH];intros;[reflexivity|].
 cbn[app eval_instruction_prefix];destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution];try reflexivity.
 destruct fuel as[|fuel];[reflexivity|].
 destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
 as[[local state]|reason| |reason|reason];cbn[bind_execution];try reflexivity.
 rewrite IH;destruct(eval_instruction_prefix fuel iw cfg context rest local state)as[[remaining[after final]]|reason| |reason|reason];reflexivity.
Qed.
Theorem instruction_prefix_append_result:forall prefix following fuel iw cfg context env memory remaining after final,
 eval_instruction_prefix fuel iw cfg context(prefix++following)env memory=Returned(remaining,(after,final))->
 exists middle_fuel middle_env middle_memory,
 eval_instruction_prefix fuel iw cfg context prefix env memory=Returned(middle_fuel,(middle_env,middle_memory))/\
 eval_instruction_prefix middle_fuel iw cfg context following middle_env middle_memory=Returned(remaining,(after,final)).
Proof.
 intros;rewrite instruction_prefix_append in H.
 destruct(eval_instruction_prefix fuel iw cfg context prefix env memory)as[[middle_fuel[middle_env middle_memory]]|reason| |reason|reason]eqn:Prefix;
 cbn[bind_execution]in H;try discriminate;exists middle_fuel,middle_env,middle_memory;auto.
Qed.
Lemma lookup_bindings_at_index:forall ids env values index id,
 lookup_bindings env ids=Returned values->nth_error ids index=Some id->
 exists value,nth_error values index=Some value/\env id=Some value.
Proof.
 induction ids as[|head rest IH];intros env values index id Run Identity.
 - destruct index;discriminate.
 - cbn[lookup_bindings]in Run;destruct(env head)as[binding|]eqn:Binding;[|discriminate].
   destruct(lookup_bindings env rest)as[tail|reason| |reason|reason]eqn:Tail;cbn[bind_execution]in Run;try discriminate.
   injection Run as Equal;subst values;destruct index as[|index];cbn[nth_error]in Identity|-*.
   + injection Identity as Same;subst id;exists binding;auto.
   + eapply IH;eassumption.
Qed.
Lemma floating_add_instruction_result:forall iw cfg context fuel run result lhs rhs env memory local final a b,
 check_execution_context iw context=Returned tt->env lhs=Some a->env rhs=Some b->
 eval_instruction_in_context iw cfg context fuel run
 (FloatingInstruction result(FloatBinary Binary32 NearestEven ComputeAdd)[lhs;rhs])env memory=Returned(local,final)->
 exists value,eval_floating iw(FloatBinary Binary32 NearestEven ComputeAdd)[a;b]=Returned value/\
 local result=Some value/\final=memory.
Proof.
 intros iw cfg context fuel run result lhs rhs env memory local final a b Context Left Right Run.
 unfold eval_instruction_in_context in Run;rewrite Context in Run;cbn[bind_execution lookup_bindings]in Run.
 rewrite Left,Right in Run;cbn[bind_execution]in Run;unfold bind_binding_result in Run.
 floating_in_reduce_in Run;destruct(eval_floating iw(FloatBinary Binary32 NearestEven ComputeAdd)[a;b])as[value|reason| |reason|reason]eqn:Add;
 cbn[bind_execution]in Run;try discriminate.
 destruct(bind_fresh env result value)as[after|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Run;try discriminate.
 injection Run as SameLocal SameMemory;subst local final;exists value;split;[reflexivity|];split;[eapply bind_fresh_lookup;exact Bind|reflexivity].
Qed.
Lemma single_instruction_prefix_result:forall instruction fuel iw cfg context env memory remaining after final,
 check_execution_context iw context=Returned tt->
 eval_instruction_prefix fuel iw cfg context[instruction]env memory=Returned(remaining,(after,final))->
 eval_instruction_in_context iw cfg context remaining(eval_region_in_context remaining iw cfg context)instruction env memory=Returned(after,final).
Proof.
 intros instruction[|fuel]iw cfg context env memory remaining after final Context Run;
 cbn[eval_instruction_prefix]in Run;rewrite Context in Run;cbn[bind_execution]in Run;try discriminate.
 destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
 as[[local written]|reason| |reason|reason]eqn:Step;cbn[bind_execution eval_instruction_prefix]in Run;try discriminate.
 injection Run as Fuel SameLocal SameMemory;subst remaining after final;exact Step.
Qed.
Theorem compiled_reduction_program_evaluates_plan:forall plan iw cfg context ids fresh code partials env memory fuel remaining after final,
 compile_reduction_plan ids fresh plan=Some code->check_execution_context iw context=Returned tt->
 lookup_bindings env ids=Returned partials->
 eval_instruction_prefix fuel iw cfg context(reduction_instructions code)env memory=Returned(remaining,(after,final))->
 exists value,eval_partial_reduction_plan iw partials plan=Returned value/\after(reduction_result code)=Some value/\final=memory.
Proof.
 induction plan as[index|lhs IHlhs rhs IHrhs];intros iw cfg context ids fresh code partials env memory fuel remaining after final Compiled Context Lookup Run.
 - cbn[compile_reduction_plan]in Compiled;destruct(nth_error ids index)as[id|]eqn:Identity;[|discriminate].
   injection Compiled as Equal;subst code;cbn[reduction_instructions eval_instruction_prefix]in Run.
   injection Run as Fuel Environment Memory;subst remaining after final.
   destruct(lookup_bindings_at_index _ _ _ _ _ Lookup Identity)as[value[Nth Binding]].
   exists value;split;[cbn[eval_partial_reduction_plan];rewrite Nth;reflexivity|];split;[exact Binding|reflexivity].
 - cbn[compile_reduction_plan]in Compiled.
   destruct(compile_reduction_plan ids fresh lhs)as[first|]eqn:First;[|discriminate].
   destruct(compile_reduction_plan ids(reduction_next first)rhs)as[second|]eqn:Second;[|discriminate].
   injection Compiled as Equal;subst code;cbn[reduction_instructions]in Run|-*.
   destruct(instruction_prefix_append_result _ _ _ _ _ _ _ _ _ _ _ Run)
   as[first_fuel[first_env[first_memory[FirstRun Following]]]].
   destruct(IHlhs iw cfg context ids fresh first partials env memory fuel first_fuel first_env first_memory First Context Lookup FirstRun)
   as[a[LeftValue[LeftBinding LeftMemory]]];subst first_memory.
   assert(FirstLookup:lookup_bindings first_env ids=Returned partials).
   { eapply existing_runtime_bindings_lookup;[intros id value Held;eapply instruction_prefix_preserves_existing;[exact FirstRun|exact Held]|exact Lookup]. }
   destruct(instruction_prefix_append_result _ _ _ _ _ _ _ _ _ _ _ Following)
   as[second_fuel[second_env[second_memory[SecondRun Last]]]].
   destruct(IHrhs iw cfg context ids(reduction_next first)second partials first_env memory first_fuel second_fuel second_env second_memory Second Context FirstLookup SecondRun)
   as[b[RightValue[RightBinding RightMemory]]];subst second_memory.
   assert(LeftHeld:second_env(reduction_result first)=Some a).
   { eapply instruction_prefix_preserves_existing;[exact SecondRun|exact LeftBinding]. }
   pose proof(single_instruction_prefix_result _ _ _ _ _ _ _ _ _ _ Context Last)as AddRun.
   destruct(floating_add_instruction_result iw cfg context remaining(eval_region_in_context remaining iw cfg context)
    (reduction_next second)(reduction_result first)(reduction_result second)second_env memory after final a b Context LeftHeld RightBinding AddRun)
   as[value[Added[Binding Memory]]].
   exists value;split.
   + cbn[eval_partial_reduction_plan];rewrite LeftValue,RightValue;cbn[bind_execution];exact Added.
   + split;[exact Binding|exact Memory].
Qed.
