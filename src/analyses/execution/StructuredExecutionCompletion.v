(** Completed thread transitions supply hierarchical region evaluations.
    The continuation relation records exact intermediate values and memories. *)
From Stdlib Require Import Strings.String Lists.List Bool.Bool ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import execution.StructuredFuelMonotonicity rewrite.SequenceScheduling.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Inductive continuation_completion iw cfg context : thread_continuation -> list runtime_binding -> byte_memory -> byte_memory -> Prop :=
| CompletionFinish : forall memory, continuation_completion iw cfg context FinishThread [] memory memory
| CompletionBranch : forall parent rest values memory local fuel out after final,
 bind_runtime_values(resume_environment parent)(resume_results parent)values=Returned local ->
 eval_region_in_context fuel iw cfg context(resume_exit parent)(resume_types parent)(resume_region parent)local memory=Returned(out,after) ->
 continuation_completion iw cfg context rest out after final ->
 continuation_completion iw cfg context(ResumeBranch parent rest)values memory final
| CompletionLoop : forall frame rest values memory fuel out after final,
 runtime_arguments_check iw(loop_types frame)values=true ->
 run_runtime_for fuel iw(loop_types frame)
  (loop_region_body iw(loop_parent frame)(loop_induction frame)(loop_arguments frame)(loop_types frame)(loop_region frame)
   (eval_region_in_context fuel iw cfg context))
  (loop_next_index frame)(loop_upper frame)(loop_step frame)values memory=Returned(out,after) ->
 continuation_completion iw cfg context(ResumeBranch(loop_parent frame)rest)out after final ->
 continuation_completion iw cfg context(ResumeLoop frame rest)values memory final.

Definition control_completion iw cfg context control memory final:Prop :=
 match control with
 | ThreadFinished => memory=final
 | ThreadRunning expected types region env rest => exists fuel values after,
   eval_region_in_context fuel iw cfg context expected types region env memory=Returned(values,after) /\
   continuation_completion iw cfg context rest values after final
 end.

Lemma completed_parent_continuation:forall iw cfg context parent rest values memory next final,
 resume_parent parent rest values=Returned next ->
 control_completion iw cfg context next memory final ->
 continuation_completion iw cfg context(ResumeBranch parent rest)values memory final.
Proof.
 intros iw cfg context parent rest values memory next final Resume Complete.
 unfold resume_parent in Resume.
 destruct(bind_runtime_values(resume_environment parent)(resume_results parent)values)as[local|reason| |reason|reason]eqn:Bind;
 cbn[bind_execution]in Resume;try discriminate;injection Resume as <-.
 destruct Complete as[fuel[out[after[Run Tail]]]].
 econstructor;[exact Bind|exact Run|exact Tail].
Qed.

Lemma completed_enter_loop:forall iw cfg context parent induction arguments types body iv upper step values rest memory next final,
 enter_loop iw parent induction arguments types body iv upper step values rest=Returned next ->
 control_completion iw cfg context next memory final ->
 exists fuel out after,
 runtime_arguments_check iw types values=true /\
 run_runtime_for fuel iw types(loop_region_body iw parent induction arguments types body(eval_region_in_context fuel iw cfg context))
  iv upper step values memory=Returned(out,after) /\
 continuation_completion iw cfg context(ResumeBranch parent rest)out after final.
Proof.
 intros iw cfg context parent induction arguments types body iv upper step values rest memory next final Enter Complete.
 unfold enter_loop in Enter.
 destruct(runtime_arguments_check iw types values)eqn:Types;[|discriminate].
 destruct(iv<?upper)eqn:Active.
 - destruct(signed_index_rangeb iw(iv+step))eqn:Range;[|discriminate].
   destruct(bind_runtime_values(resume_environment parent)(induction::arguments)(ScalarBinding(make_bits iw Index iv)::values))
    as[local|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Enter;try discriminate;injection Enter as <-.
   destruct Complete as[body_fuel[body_values[body_memory[Body Tail]]]].
   inversion Tail as[| |frame k carried current tail_fuel out after end_memory Typed Run Parent];subst.
   set(budget:=Nat.max body_fuel tail_fuel).
   exists(S budget),out,after;split;[reflexivity|];split;[|exact Parent].
   change((if iv<?upper then if signed_index_rangeb iw(iv+step)then
    bind_execution(check_runtime_region_result iw types
     (loop_region_body iw parent induction arguments types body(eval_region_in_context(S budget)iw cfg context)iv values memory))
    (fun '(ys,state)=>run_runtime_for budget iw types
     (loop_region_body iw parent induction arguments types body(eval_region_in_context(S budget)iw cfg context))
      (iv+step)upper step ys state)else Undefined "loop induction update overflow" else Returned(values,memory))=Returned(out,after)).
   rewrite Active,Range;unfold loop_region_body;rewrite Bind;cbn[bind_execution].
   rewrite(region_complete_more_fuel body_fuel(S budget)iw cfg context YieldExit types body local memory body_values body_memory
    ltac:(unfold budget;lia)Body).
   unfold check_runtime_region_result,check_typed_region_result;cbn[bind_execution].
   rewrite(eval_region_in_context_result_typed _ _ _ _ _ _ _ _ _ _ _ Body);cbn[bind_execution].
   eapply typed_for_complete_more_fuel with(first_fuel:=tail_fuel);[unfold budget;lia| |exact Run].
   intros index ys state returned last Iteration.
   unfold loop_region_body in Iteration|-*;cbn[loop_parent loop_induction loop_arguments loop_types loop_region]in Iteration.
   destruct(bind_runtime_values(resume_environment parent)(induction::arguments)(ScalarBinding(make_bits iw Index index)::ys))
    as[environment|reason| |reason|reason];cbn[bind_execution]in Iteration|-*;try discriminate.
   eapply region_complete_more_fuel with(first_fuel:=tail_fuel);[unfold budget;lia|exact Iteration].
 - exists 0%nat,values,memory;split;[reflexivity|];split.
   + cbn[run_runtime_for run_typed_for];rewrite Active;reflexivity.
   + eapply completed_parent_continuation;[exact Enter|exact Complete].
Qed.

Lemma completed_resume_continuation:forall iw cfg context rest values memory next final,
 resume_continuation iw rest values=Returned next -> control_completion iw cfg context next memory final ->
 continuation_completion iw cfg context rest values memory final.
Proof.
 intros iw cfg context rest values memory next final Resume Complete;destruct rest as[|parent rest|frame rest].
 - destruct values;cbn[resume_continuation]in Resume;[|discriminate];injection Resume as <-.
   cbn[control_completion]in Complete;subst;constructor.
 - eapply completed_parent_continuation;[exact Resume|exact Complete].
 - destruct(completed_enter_loop iw cfg context(loop_parent frame)(loop_induction frame)(loop_arguments frame)
    (loop_types frame)(loop_region frame)(loop_next_index frame)(loop_upper frame)(loop_step frame)values rest memory next final
    Resume Complete)as[fuel[out[after[Typed[Run Parent]]]]].
   econstructor;[exact Typed|exact Run|exact Parent].
Qed.

Lemma completed_instruction_and_following:forall iw cfg context expected types instruction following env memory local state
 instruction_fuel following_fuel values after rest final,
 check_execution_context iw context=Returned tt ->
 eval_instruction_in_context iw cfg context instruction_fuel(eval_region_in_context instruction_fuel iw cfg context)
  instruction env memory=Returned(local,state) ->
 eval_region_in_context following_fuel iw cfg context expected types following local state=Returned(values,after) ->
 continuation_completion iw cfg context rest values after final ->
 control_completion iw cfg context(ThreadRunning expected types(RegionDo instruction following)env rest)memory final.
Proof.
 intros iw cfg context expected types instruction following env memory local state instruction_fuel following_fuel values after rest final Context Head Tail Finish.
 set(budget:=Nat.max instruction_fuel following_fuel).
 exists(S budget),values,after;split;[|exact Finish].
 cbn[eval_region_in_context];rewrite Context;cbn[bind_execution].
 rewrite(instruction_complete_more_fuel iw cfg context instruction_fuel budget
  (eval_region_in_context instruction_fuel iw cfg context)(eval_region_in_context budget iw cfg context)
   instruction env memory local state ltac:(unfold budget;lia)
   ltac:(intros e ts b en m vs n Run;eapply region_complete_more_fuel with(first_fuel:=instruction_fuel);[unfold budget;lia|exact Run])Head).
 cbn[bind_execution];eapply region_complete_more_fuel with(first_fuel:=following_fuel);[unfold budget;lia|exact Tail].
Qed.

Theorem completed_step_backwards:forall iw cfg context control memory next state final,
 step_thread iw cfg context control memory=Returned(next,state) ->
 control_completion iw cfg context next state final -> control_completion iw cfg context control memory final.
Proof.
 intros iw cfg context control memory next state final Step Complete.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason]eqn:Context.
 2-5:unfold step_thread in Step;rewrite Context in Step;discriminate.
 destruct control as[expected types region env rest|];[|eapply finished_thread_no_transition in Step;contradiction].
 destruct region as[kind operands|instruction following].
 - unfold step_thread in Step;rewrite Context in Step;cbn[bind_execution]in Step.
   destruct(exit_eqb kind expected)eqn:Exit;[|discriminate].
   destruct(lookup_bindings env operands)as[values|reason| |reason|reason]eqn:Values;cbn[bind_execution]in Step;try discriminate.
   destruct(runtime_arguments_check iw types values)eqn:Types;[|discriminate].
   destruct(resume_continuation iw rest values)as[resumed|reason| |reason|reason]eqn:Resume;
    cbn[bind_execution]in Step;try discriminate;injection Step as <- <-.
   exists 1%nat,values,memory;split.
   + cbn[eval_region_in_context];rewrite Context;cbn[bind_execution];rewrite Exit.
     unfold check_runtime_region_result,check_typed_region_result;rewrite Values;cbn[bind_execution];rewrite Types;reflexivity.
   + eapply completed_resume_continuation;[exact Resume|exact Complete].
 - destruct(primitive_instruction instruction)eqn:Primitive.
   + rewrite(step_thread_primitive_correspondence iw cfg context expected types instruction following env rest memory
      0 no_nested_runner Primitive Context)in Step.
     destruct(eval_instruction_in_context iw cfg context 0 no_nested_runner instruction env memory)
      as[[local after]|reason| |reason|reason]eqn:Instruction;cbn[bind_execution]in Step;try discriminate;injection Step as <- <-.
     destruct Complete as[fuel[values[last[Tail Finish]]]].
     eapply completed_instruction_and_following with(instruction_fuel:=0%nat);[exact Context| |exact Tail|exact Finish].
     rewrite<-(scheduling_primitive_budget_independent instruction iw cfg context 0 0 no_nested_runner
      (eval_region_in_context 0 iw cfg context)env memory Primitive);exact Instruction.
   + destruct instruction as[result operation operands|result view indices|view value indices|result view dimension|
      result source ty|result source offsets sizes steps ty|result operation operands|operation operands|
      condition results branch_types yes no|lower upper step induction arguments initial results carried_types body|result operation operands|name];
     cbn[primitive_instruction]in Primitive;try discriminate.
     * unfold step_thread in Step;rewrite Context in Step;cbn[bind_execution]in Step.
       destruct(lookup_scalar env condition)as[value|reason| |reason|reason]eqn:Condition;cbn[bind_execution]in Step;try discriminate.
       unfold begin_branch in Step.
       destruct(scalar_arguments_check iw[Integer W1][value])eqn:ConditionType;[|discriminate].
       destruct value as[value_type bits|value_type];[|discriminate].
       cbn[bind_execution]in Step;injection Step as <- <-.
       destruct Complete as[branch_fuel[branch_values[branch_memory[Branch Finish]]]].
       inversion Finish as[|parent k carried current local following_fuel out after end_memory Bind Tail Rest|];subst.
       eapply completed_instruction_and_following with(instruction_fuel:=branch_fuel);
        [exact Context| |exact Tail|exact Rest].
       unfold eval_instruction_in_context;rewrite Context;cbn[bind_execution];rewrite Condition;cbn[bind_execution].
       unfold bind_instruction_results,eval_runtime_if,eval_typed_if;rewrite ConditionType.
       destruct(bits=?0)eqn:Selected;cbn in Branch.
       all:rewrite Branch;unfold check_runtime_region_result,check_typed_region_result;cbn[bind_execution].
       all:rewrite(eval_region_in_context_result_typed _ _ _ _ _ _ _ _ _ _ _ Branch);cbn[bind_execution].
       all:cbn[resume_environment resume_results]in Bind;rewrite Bind;reflexivity.
     * unfold step_thread in Step;rewrite Context in Step;cbn[bind_execution]in Step.
       destruct(lookup_scalar env lower)as[lo|reason| |reason|reason]eqn:Lower;cbn[bind_execution]in Step;try discriminate.
       destruct(lookup_scalar env upper)as[hi|reason| |reason|reason]eqn:Upper;cbn[bind_execution]in Step;try discriminate.
       destruct(lookup_scalar env step)as[delta|reason| |reason|reason]eqn:Stride;cbn[bind_execution]in Step;try discriminate.
       destruct(lookup_bindings env initial)as[values|reason| |reason|reason]eqn:Values;cbn[bind_execution]in Step;try discriminate.
       set(parent:={|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=following;resume_environment:=env|}).
       change(bind_execution(begin_loop iw parent induction arguments carried_types body lo hi delta values rest)
        (fun active=>Returned(active,memory))=Returned(next,state))in Step.
       unfold begin_loop in Step.
       destruct(Nat.eqb(length arguments)(length carried_types)&&Nat.eqb(length(resume_results parent))(length carried_types))eqn:Arity;[|discriminate].
       destruct(scalar_arguments_check iw[Index;Index;Index][lo;hi;delta]&&runtime_arguments_check iw carried_types values)eqn:InputTypes;[|discriminate].
       destruct lo as[lo_type lo_bits|lo_type];destruct hi as[hi_type hi_bits|hi_type];destruct delta as[delta_type delta_bits|delta_type];try discriminate.
       destruct(0<?signed_bits iw Index delta_bits)eqn:Positive;[|discriminate].
       destruct(enter_loop iw parent induction arguments carried_types body(signed_bits iw Index lo_bits)
         (signed_bits iw Index hi_bits)(signed_bits iw Index delta_bits)values rest)as[entered|reason| |reason|reason]eqn:Enter;
        cbn[bind_execution]in Step;try discriminate;injection Step as <- <-.
       destruct(completed_enter_loop iw cfg context parent induction arguments carried_types body(signed_bits iw Index lo_bits)
        (signed_bits iw Index hi_bits)(signed_bits iw Index delta_bits)values rest memory entered final Enter Complete)
        as[loop_fuel[out[after[Typed[Loop Finish]]]]].
       inversion Finish as[|p k returned current local following_fuel ys last end_memory Bind Tail Rest|];subst.
       eapply completed_instruction_and_following with(instruction_fuel:=loop_fuel);
        [exact Context| |exact Tail|exact Rest].
       unfold eval_instruction_in_context;rewrite Context;cbn[bind_execution];rewrite Lower,Upper,Stride,Values;cbn[bind_execution].
       change(Nat.eqb(length arguments)(length carried_types)&&Nat.eqb(length results)(length carried_types)=true)in Arity.
       rewrite Arity;unfold bind_instruction_results,eval_runtime_for,eval_typed_for;rewrite InputTypes;cbn beta iota zeta.
       rewrite Positive.
       change(bind_execution(run_runtime_for loop_fuel iw carried_types
        (loop_region_body iw parent induction arguments carried_types body(eval_region_in_context loop_fuel iw cfg context))
        (signed_bits iw Index lo_bits)(signed_bits iw Index hi_bits)(signed_bits iw Index delta_bits)values memory)
        (fun '(vs,m)=>bind_execution(bind_runtime_values env results vs)(fun local=>Returned(local,m)))=Returned(local,after)).
       rewrite Loop;cbn[bind_execution];unfold parent in Bind;cbn[resume_environment resume_results]in Bind;rewrite Bind;reflexivity.
Qed.

Theorem completed_thread_hierarchical_control:forall iw cfg context control memory final,
 thread_execution iw cfg context control memory ThreadFinished final -> control_completion iw cfg context control memory final.
Proof.
 intros iw cfg context control memory final Run;remember ThreadFinished as finished eqn:End.
 induction Run;[subst;reflexivity|].
 eapply completed_step_backwards;[exact H|apply IHRun;exact End].
Qed.
Theorem completed_thread_hierarchical_region:forall iw cfg context expected types region env memory final,
 thread_execution iw cfg context(ThreadRunning expected types region env FinishThread)memory ThreadFinished final ->
 exists fuel,eval_region_in_context fuel iw cfg context expected types region env memory=Returned([],final).
Proof.
 intros iw cfg context expected types region env memory final Run.
 destruct(completed_thread_hierarchical_control _ _ _ _ _ _ Run)as[fuel[values[after[Region Finish]]]].
 inversion Finish;subst;exists fuel;exact Region.
Qed.

Theorem completed_physical_thread_hierarchical:forall limits shape context cfg body env memory final,
 check_bound_launch_context limits shape context=Returned tt ->
 thread_execution(launch_index_width limits)cfg(PhysicalContext limits context)
  (initial_thread_control body env)memory ThreadFinished final ->
 exists fuel,eval_physical_thread fuel limits shape context cfg body env memory=Returned([],final).
Proof.
 intros limits shape context cfg body env memory final Bound Run.
 destruct(completed_thread_hierarchical_region _ _ _ _ _ _ _ _ _ Run)as[fuel Region].
 exists fuel;unfold eval_physical_thread;rewrite Bound;exact Region.
Qed.
