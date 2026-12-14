(** More execution fuel preserves every completed structured execution.
    This law also permits a proved pointwise replacement of the loop body. *)
From Stdlib Require Import Strings.String Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics Structured RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import rewrite.SequenceScheduling.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Theorem typed_for_complete_more_fuel:forall A first_fuel second_fuel iw check(first second:typed_loop_body A),
 (first_fuel<=second_fuel)%nat->
 (forall iv values memory out final,first iv values memory=Returned(out,final)->second iv values memory=Returned(out,final))->
 forall iv upper step values memory out final,
 run_typed_for first_fuel iw check first iv upper step values memory=Returned(out,final)->
 run_typed_for second_fuel iw check second iv upper step values memory=Returned(out,final).
Proof.
 intros A first_fuel;induction first_fuel as[|first_fuel IH];intros second_fuel iw check first second Fuel Body iv upper step values memory out final Source.
 - cbn[run_typed_for]in Source;destruct(iv<?upper)eqn:Active;[discriminate|].
   destruct second_fuel;cbn[run_typed_for];rewrite Active;exact Source.
 - destruct second_fuel as[|second_fuel];[lia|].
   cbn[run_typed_for]in Source|-*;destruct(iv<?upper);[|exact Source].
   destruct(signed_index_rangeb iw(iv+step));[|discriminate].
   unfold check_typed_region_result in Source|-*.
   destruct(first iv values memory)as[[next state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Source;try discriminate.
   rewrite(Body _ _ _ _ _ Step);cbn[bind_execution].
   destruct(check next);cbn[bind_execution]in Source|-*;[|discriminate].
   eapply IH;[lia|exact Body|exact Source].
Qed.
Theorem typed_for_evaluation_complete_more_fuel:forall A first_fuel second_fuel iw check(first second:typed_loop_body A),
 (first_fuel<=second_fuel)%nat->
 (forall iv values memory out final,first iv values memory=Returned(out,final)->second iv values memory=Returned(out,final))->
 forall lower upper step values memory out final,
 eval_typed_for first_fuel iw check first lower upper step values memory=Returned(out,final)->
 eval_typed_for second_fuel iw check second lower upper step values memory=Returned(out,final).
Proof.
 intros A first_fuel second_fuel iw check first second Fuel Body lower upper step values memory out final Source.
 unfold eval_typed_for in Source|-*.
 destruct(scalar_arguments_check iw[Index;Index;Index][lower;upper;step]&&check values);[|discriminate].
 destruct lower,upper,step;try discriminate.
 destruct(0<?signed_bits iw Index bits1);[|discriminate].
 eapply typed_for_complete_more_fuel;[exact Fuel|exact Body|exact Source].
Qed.
Definition completed_region_runner_refinement(first second:region_runner):Prop:=
 forall expected types body env memory values final,
 first expected types body env memory=Returned(values,final)->
 second expected types body env memory=Returned(values,final).
Theorem instruction_complete_more_fuel:forall iw cfg context first_fuel second_fuel first_run second_run instruction env memory local final,
 (first_fuel<=second_fuel)%nat->completed_region_runner_refinement first_run second_run->
 eval_instruction_in_context iw cfg context first_fuel first_run instruction env memory=Returned(local,final)->
 eval_instruction_in_context iw cfg context second_fuel second_run instruction env memory=Returned(local,final).
Proof.
 intros iw cfg context first_fuel second_fuel first_run second_run instruction env memory local final Fuel Run Source.
 destruct(primitive_instruction instruction)eqn:Primitive.
 - rewrite<-(scheduling_primitive_budget_independent instruction iw cfg context first_fuel second_fuel first_run second_run env memory Primitive);exact Source.
 - destruct instruction as[result operation operands|result view indices|view value indices|
   result view dimension|result source ty|result source offsets sizes steps ty|
   result operation operands|operation operands|condition results types yes no|
   lower upper step induction arguments initial results types body|result operation operands|name];
   cbn[primitive_instruction]in Primitive;try discriminate;
   unfold eval_instruction_in_context in Source|-*;
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Source|-*;try discriminate.
   + destruct(lookup_scalar env condition)as[value|reason| |reason|reason];cbn[bind_execution]in Source|-*;try discriminate.
     unfold bind_instruction_results,eval_runtime_if,eval_typed_if in Source|-*.
     destruct(scalar_arguments_check iw[Integer W1][value]);[|discriminate].
     destruct value as[ty bits|ty];[|discriminate].
     destruct(bits=?0);unfold check_typed_region_result in Source|-*.
     all:match type of Source with
       |context[?runner YieldExit ?ts ?branch ?base ?initial_memory]=>
        destruct(runner YieldExit ts branch base initial_memory)as[[values state]|reason| |reason|reason]eqn:Branch;
        cbn[bind_execution]in Source;try discriminate;
        rewrite(Run _ _ _ _ _ _ _ Branch);cbn[bind_execution];exact Source end.
   + destruct(lookup_scalar env lower)as[lo|reason| |reason|reason];cbn[bind_execution]in Source|-*;try discriminate.
     destruct(lookup_scalar env upper)as[hi|reason| |reason|reason];cbn[bind_execution]in Source|-*;try discriminate.
     destruct(lookup_scalar env step)as[delta|reason| |reason|reason];cbn[bind_execution]in Source|-*;try discriminate.
     destruct(lookup_bindings env initial)as[values|reason| |reason|reason];cbn[bind_execution]in Source|-*;try discriminate.
     destruct(Nat.eqb(length arguments)(length types)&&Nat.eqb(length results)(length types));[|discriminate].
     unfold bind_instruction_results in Source|-*.
     match type of Source with
       |context[eval_runtime_for first_fuel iw types ?first_body lo hi delta values memory]=>
        destruct(eval_runtime_for first_fuel iw types first_body lo hi delta values memory)
        as[[returned state]|reason| |reason|reason]eqn:Loop;cbn[bind_execution]in Source;try discriminate;
        assert(Mapped:eval_runtime_for second_fuel iw types
         (fun index carried current=>bind_execution
          (bind_runtime_values env(induction::arguments)(ScalarBinding(make_bits iw Index index)::carried))
          (fun after=>second_run YieldExit types body after current))lo hi delta values memory=Returned(returned,state))
        by(eapply typed_for_evaluation_complete_more_fuel;[exact Fuel| |exact Loop];
         intros index carried current out finalstate Body;cbn beta in Body|-*;
         destruct(bind_runtime_values env(induction::arguments)(ScalarBinding(make_bits iw Index index)::carried))
         as[after|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Body|-*;try discriminate;
         eapply Run;exact Body)
     end.
     rewrite Mapped;cbn[bind_execution];exact Source.
Qed.
Theorem region_complete_more_fuel:forall first_fuel second_fuel iw cfg context expected types body env memory values final,
 (first_fuel<=second_fuel)%nat->
 eval_region_in_context first_fuel iw cfg context expected types body env memory=Returned(values,final)->
 eval_region_in_context second_fuel iw cfg context expected types body env memory=Returned(values,final).
Proof.
 induction first_fuel as[|first_fuel IH];intros second_fuel iw cfg context expected types body env memory values final Fuel Source.
 - cbn[eval_region_in_context]in Source;
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Source;discriminate.
 - destruct second_fuel as[|second_fuel];[lia|].
   change(bind_execution(check_execution_context iw context)(fun _=>match body with
   |RegionEnd kind ids=>if exit_eqb kind expected then check_runtime_region_result iw types
      (bind_execution(lookup_bindings env ids)(fun returned=>Returned(returned,memory)))else Unsupported "wrong region terminator"
   |RegionDo instruction next=>bind_execution
     (eval_instruction_in_context iw cfg context first_fuel(eval_region_in_context first_fuel iw cfg context)instruction env memory)
     (fun '(local,state)=>eval_region_in_context first_fuel iw cfg context expected types next local state)end)=Returned(values,final))in Source.
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason]eqn:Context;cbn[bind_execution]in Source;try discriminate.
   destruct body as[kind ids|instruction next].
   + cbn[eval_region_in_context];rewrite Context;cbn[bind_execution];exact Source.
   + change(bind_execution(check_execution_context iw context)(fun _=>bind_execution
      (eval_instruction_in_context iw cfg context second_fuel(eval_region_in_context second_fuel iw cfg context)instruction env memory)
      (fun '(local,state)=>eval_region_in_context second_fuel iw cfg context expected types next local state))=Returned(values,final)).
     rewrite Context;cbn[bind_execution].
     destruct(eval_instruction_in_context iw cfg context first_fuel(eval_region_in_context first_fuel iw cfg context)instruction env memory)
      as[[local state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Source;try discriminate.
     rewrite(instruction_complete_more_fuel iw cfg context first_fuel second_fuel
      (eval_region_in_context first_fuel iw cfg context)(eval_region_in_context second_fuel iw cfg context)instruction env memory local state
      ltac:(lia)ltac:(intros e ts b en m vs n Execute;eapply IH;[lia|exact Execute])Step);cbn[bind_execution].
     eapply IH;[lia|exact Source].
Qed.
