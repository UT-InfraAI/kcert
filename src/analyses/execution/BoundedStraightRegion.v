(** Primitive callback bodies have a fixed structural evaluation budget.
    Exact transport can use a different enclosing loop budget. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.BodyCorrespondence execution.StructuredBodyCorrespondence base.BoundedSameContext.
Fixpoint bounded_straight_value_regionb bound region:=match region with
 |RegionEnd _ ids=>bounded_identitiesb bound ids
 |RegionDo instruction following=>bounded_elementwise_instructionb bound instruction && bounded_straight_value_regionb bound following end.
Fixpoint straight_value_region_budget region:=match region with RegionEnd _ _=>1%nat|RegionDo _ following=>S(straight_value_region_budget following)end.
Theorem bounded_straight_value_region_transport : forall body bound first_fuel second_fuel iw cfg context expected types first second memory out final,
 (straight_value_region_budget body<=second_fuel)%nat->check_execution_context iw context=Returned tt->
 environments_agree_below bound first second->bounded_straight_value_regionb bound body=true->
 eval_region_in_context first_fuel iw cfg context expected types body first memory=Returned(out,final)->
 eval_region_in_context second_fuel iw cfg context expected types body second memory=Returned(out,final).
Proof.
 induction body as[kind ids|instruction following IH];intros bound first_fuel second_fuel iw cfg context expected types first second memory out final Budget Context Agreement Body Run;
 destruct first_fuel as[|first_fuel];cbn[eval_region_in_context]in Run;rewrite Context in Run;cbn[bind_execution]in Run;try discriminate;
 destruct second_fuel as[|second_fuel];cbn[straight_value_region_budget]in Budget;try lia;
 cbn[eval_region_in_context];rewrite Context;cbn[bind_execution].
 - cbn[bounded_straight_value_regionb]in Body;apply bounded_identitiesb_sound in Body.
   rewrite <-(bounded_lookup_bindings _ _ _ _ Agreement Body);exact Run.
 - cbn[bounded_straight_value_regionb]in Body;apply Bool.andb_true_iff in Body as[Instruction Following].
   destruct(eval_instruction_in_context iw cfg context first_fuel(eval_region_in_context first_fuel iw cfg context)instruction first memory)
   as[[local written]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   destruct(bounded_primitive_same_context bound iw cfg context first_fuel second_fuel
    (eval_region_in_context first_fuel iw cfg context)(eval_region_in_context second_fuel iw cfg context)
    instruction first second memory local written Context Agreement(bounded_elementwise_instructionb_sound _ _ Instruction)Step)
   as[changed[Changed LocalAgreement]].
   rewrite Changed;cbn[bind_execution];eapply IH;[lia|exact Context|exact LocalAgreement|exact Following|exact Run].
Qed.
Theorem successful_region_sequence_budget : forall body fuel iw cfg context expected types env memory out final,
 check_execution_context iw context=Returned tt->
 eval_region_in_context fuel iw cfg context expected types body env memory=Returned(out,final)->
 (straight_value_region_budget body<=fuel)%nat.
Proof.
 induction body as[kind ids|instruction following IH];intros[|fuel]iw cfg context expected types env memory out final Context Run;
 cbn[eval_region_in_context]in Run;rewrite Context in Run;cbn[bind_execution]in Run;try discriminate.
 - cbn[straight_value_region_budget];lia.
 - destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
   as[[local written]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   pose proof(IH fuel iw cfg context expected types local written out final Context Run);cbn[straight_value_region_budget];lia.
Qed.
