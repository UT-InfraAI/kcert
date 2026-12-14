(** Successful structured execution is stable under a larger interpreter budget.
    The result law also permits fresh bindings outside the body's identities. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR Structured.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import rewrite.BodyCorrespondence execution.BoundedStraightRegion contextual.ContextualAdmissionTree base.BoundedEnvironment execution.StructuredBodyCorrespondence base.BoundedSameContext.
Import ListNotations.

Theorem typed_for_budget_transport:forall A first_fuel second_fuel iw check(first second:typed_loop_body A)
 index upper step values memory out final,
 (first_fuel<=second_fuel)%nat->
 (forall i carried current next written,first i carried current=Returned(next,written)->second i carried current=Returned(next,written))->
 run_typed_for first_fuel iw check first index upper step values memory=Returned(out,final)->
 run_typed_for second_fuel iw check second index upper step values memory=Returned(out,final).
Proof.
 intros A first_fuel;induction first_fuel as[|first_fuel IH];intros second_fuel iw check first second index upper step values memory out final Budget Bodies Run.
 - destruct(index<?upper)%Z eqn:Active.
   + cbn[run_typed_for]in Run;rewrite Active in Run;discriminate.
   + rewrite(run_typed_for_zero_iterations A check 0 iw first index upper step values memory(proj1(Z.ltb_ge _ _)Active))in Run.
     rewrite(run_typed_for_zero_iterations A check second_fuel iw second index upper step values memory(proj1(Z.ltb_ge _ _)Active));exact Run.
 - destruct second_fuel as[|second_fuel];[lia|].
   cbn[run_typed_for]in Run|-*;destruct(index<?upper)%Z eqn:Active;[|exact Run].
   destruct(signed_index_rangeb iw(index+step));[|discriminate].
   unfold check_typed_region_result in Run|-*.
   destruct(first index values memory)as[[next written]|r| |r|r]eqn:First;cbn[bind_execution]in Run;try discriminate.
   rewrite(Bodies _ _ _ _ _ First);cbn[bind_execution].
   destruct(check next);cbn[bind_execution]in Run|-*;[|discriminate].
   eapply IH;[lia|exact Bodies|exact Run].
Qed.
Definition successful_runner_transport(first second:region_runner):=forall expected types body env memory out final,
 first expected types body env memory=Returned(out,final)->second expected types body env memory=Returned(out,final).
Theorem instruction_budget_transport:forall iw cfg context first_fuel second_fuel first_run second_run instruction env memory local final,
 (first_fuel<=second_fuel)%nat->successful_runner_transport first_run second_run->
 eval_instruction_in_context iw cfg context first_fuel first_run instruction env memory=Returned(local,final)->
 eval_instruction_in_context iw cfg context second_fuel second_run instruction env memory=Returned(local,final).
Proof.
 intros iw cfg context first_fuel second_fuel first_run second_run instruction env memory local final Budget Runners Run.
 destruct(primitive_instruction instruction)eqn:Primitive.
 - rewrite<-(primitive_instruction_budget_independent instruction iw cfg context first_fuel first_run second_fuel second_run env memory Primitive);exact Run.
 - destruct instruction;cbn[primitive_instruction]in Primitive;try discriminate;
   unfold eval_instruction_in_context in Run|-*;
   destruct(check_execution_context iw context)as[[]|r| |r|r];cbn[bind_execution]in Run|-*;try discriminate.
   + destruct(lookup_scalar env condition)as[value|r| |r|r];cbn[bind_execution]in Run|-*;try discriminate.
     unfold bind_instruction_results,eval_runtime_if,eval_typed_if in Run|-*.
     destruct(scalar_arguments_check iw[Integer W1][value]);[|discriminate].
     destruct value as[ty bits|ty];[|discriminate].
     destruct(bits=?0)%Z;
     unfold check_typed_region_result in Run|-*;
     match type of Run with
     |context[first_run ?expected ?types ?body ?env ?memory]=>
      destruct(first_run expected types body env memory)as[[out written]|r| |r|r]eqn:Branch;
      cbn[bind_execution]in Run;try discriminate;
      rewrite(Runners _ _ _ _ _ _ _ Branch);cbn[bind_execution];exact Run
     end.
   + destruct(lookup_scalar env lower)as[lo|r| |r|r];cbn[bind_execution]in Run|-*;try discriminate.
     destruct(lookup_scalar env upper)as[hi|r| |r|r];cbn[bind_execution]in Run|-*;try discriminate.
     destruct(lookup_scalar env step)as[delta|r| |r|r];cbn[bind_execution]in Run|-*;try discriminate.
     destruct(lookup_bindings env initial)as[values|r| |r|r];cbn[bind_execution]in Run|-*;try discriminate.
     destruct(Nat.eqb(length arguments)(length types)&&Nat.eqb(length results)(length types));[|discriminate].
     unfold bind_instruction_results,eval_runtime_for,eval_typed_for in Run|-*.
     destruct(scalar_arguments_check iw[Index;Index;Index][lo;hi;delta]&&runtime_arguments_check iw types values);[|discriminate].
     destruct lo,hi,delta;try discriminate;destruct(0<?signed_bits iw Index bits1)%Z;[|discriminate].
     match type of Run with
     |context[run_typed_for first_fuel iw ?check ?callback ?lo ?hi ?stride values memory]=>
      destruct(run_typed_for first_fuel iw check callback lo hi stride values memory)as[[out written]|r| |r|r]eqn:Loop;
      cbn[bind_execution]in Run;try discriminate;
      assert(Target:run_typed_for second_fuel iw check
       (fun index carried current=>bind_execution(bind_runtime_values env(induction::arguments)(ScalarBinding(make_bits iw Index index)::carried))
       (fun local=>second_run YieldExit types body local current))lo hi stride values memory=Returned(out,written))
      by(eapply typed_for_budget_transport;[exact Budget| |exact Loop];
       intros index carried current next written_after Next;cbn beta in Next|-*;
       destruct(bind_runtime_values env(induction::arguments)(ScalarBinding(make_bits iw Index index)::carried))as[bound|r| |r|r]eqn:Bound;
       cbn[bind_execution]in Next|-*;try discriminate;eapply Runners;exact Next);
      rewrite Target;cbn[bind_execution];exact Run
     end.
Qed.
Theorem structured_region_budget_transport:forall first_fuel second_fuel iw cfg context expected types body env memory out final,
 (first_fuel<=second_fuel)%nat->
 eval_region_in_context first_fuel iw cfg context expected types body env memory=Returned(out,final)->
 eval_region_in_context second_fuel iw cfg context expected types body env memory=Returned(out,final).
Proof.
 induction first_fuel as[|first_fuel IH];intros second_fuel iw cfg context expected types body env memory out final Budget Run;
 destruct second_fuel as[|second_fuel];try lia;
 cbn[eval_region_in_context]in Run|-*;
 destruct(check_execution_context iw context)as[[]|r| |r|r];cbn[bind_execution]in Run|-*;try discriminate.
 destruct body as[kind ids|instruction following];[exact Run|].
 destruct(eval_instruction_in_context iw cfg context first_fuel(eval_region_in_context first_fuel iw cfg context)instruction env memory)
 as[[local written]|r| |r|r]eqn:Head;cbn[bind_execution]in Run;try discriminate.
 rewrite(instruction_budget_transport iw cfg context first_fuel second_fuel
 (eval_region_in_context first_fuel iw cfg context)(eval_region_in_context second_fuel iw cfg context)instruction env memory local written ltac:(lia)
 ltac:(intros e ts b en m o f Execute;eapply IH;[lia|exact Execute])Head).
 cbn[bind_execution];eapply IH;[lia|exact Run].
Qed.
Theorem bounded_structured_region_joint_completion:forall bound first_fuel second_fuel iw cfg context expected types body first second memory
 left left_memory right right_memory,
 check_execution_context iw context=Returned tt->environments_agree_below bound first second->bounded_structured_regionb bound body=true->
 eval_region_in_context first_fuel iw cfg context expected types body first memory=Returned(left,left_memory)->
 eval_region_in_context second_fuel iw cfg context expected types body second memory=Returned(right,right_memory)->
 left=right/\left_memory=right_memory.
Proof.
 intros bound first_fuel second_fuel iw cfg context expected types body first second memory left left_memory right right_memory Context Agreement Body Left Right.
 pose proof(structured_region_budget_transport first_fuel(Nat.max first_fuel second_fuel)iw cfg context expected types body first memory left left_memory(Nat.le_max_l _ _)Left)as LeftLarge.
 pose proof(structured_region_budget_transport second_fuel(Nat.max first_fuel second_fuel)iw cfg context expected types body second memory right right_memory(Nat.le_max_r _ _)Right)as RightLarge.
 pose proof(bounded_region_same_context _ _ _ _ _ _ _ _ _ _ _ _ _ Context Agreement Body LeftLarge)as Transport.
 rewrite RightLarge in Transport;injection Transport;intros;subst;auto.
Qed.
Theorem bounded_structured_region_budget_transport:forall bound first_fuel second_fuel iw cfg context expected types body first second memory out final,
 (first_fuel<=second_fuel)%nat->check_execution_context iw context=Returned tt->
 environments_agree_below bound first second->bounded_structured_regionb bound body=true->
 eval_region_in_context first_fuel iw cfg context expected types body first memory=Returned(out,final)->
 eval_region_in_context second_fuel iw cfg context expected types body second memory=Returned(out,final).
Proof.
 intros bound first_fuel second_fuel iw cfg context expected types body first second memory out final Budget Context Agreement Body Run.
 eapply bounded_region_same_context;[exact Context|exact Agreement|exact Body|].
 eapply structured_region_budget_transport;[exact Budget|exact Run].
Qed.

Theorem bounded_straight_value_region_structured:forall body bound,
 bounded_straight_value_regionb bound body=true->bounded_structured_regionb bound body=true.
Proof.
 induction body as[kind ids|instruction following IH];intros bound Body;[exact Body|].
 cbn[bounded_straight_value_regionb]in Body;apply Bool.andb_true_iff in Body as[Head Tail].
 assert(Following:bounded_structured_regionb bound following=true)by(apply IH;exact Tail).
 destruct instruction;cbn[bounded_elementwise_instructionb BodyCorrespondence.elementwise_instruction_ids]in Head;
 cbn[bounded_structured_regionb];try discriminate;apply Bool.andb_true_iff;split.
 all:assumption.
Qed.
