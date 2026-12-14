(** Omitted integer flags and explicit false/false overflow flags have the
    same scalar semantics. Only those empty flags are erased. Requested
    overflow, exact, and unknown properties are refused. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses.prefix Require Import PurePrefix.
Import ListNotations.
Definition strip_empty_overflow_operation operation:option scalar_operation:=match scalar_properties operation with
 |[]=>Some operation
 |[OverflowFlags false false]=>if supports_overflow_flags(scalar_instruction operation)then Some{|
   scalar_instruction:=scalar_instruction operation;scalar_operands:=scalar_operands operation;
   scalar_result:=scalar_result operation;scalar_properties:=[]|}else None
 |_=>None end.
Theorem strip_empty_overflow_operation_execution:forall operation canonical iw values,
 strip_empty_overflow_operation operation=Some canonical->eval_scalar iw operation values=eval_scalar iw canonical values.
Proof.
 intros[code inputs result properties]canonical iw values Checked.
 destruct properties as[|property rest];[injection Checked as <-;reflexivity|].
 destruct rest as[|property2 rest].
 2:{ destruct property as[nsw nuw| |name];[destruct nsw,nuw| |];discriminate. }
 destruct property as[nsw nuw| |name];[destruct nsw,nuw| |];
   cbn[strip_empty_overflow_operation scalar_properties scalar_instruction scalar_operands scalar_result]in Checked;try discriminate.
 destruct(supports_overflow_flags code)eqn:Supported;[|discriminate].
 injection Checked as <-.
 unfold eval_scalar,validate_scalar_operation;cbn[scalar_instruction scalar_properties scalar_result scalar_operands properties_check].
 rewrite Supported;reflexivity.
Qed.
Fixpoint strip_empty_overflow_prefix instructions:option(list structured_instruction):=match instructions with
 |[]=>Some[]
 |ScalarInstruction result operation operands::following=>match strip_empty_overflow_operation operation,
   strip_empty_overflow_prefix following with
   |Some canonical,Some rest=>Some(ScalarInstruction result canonical operands::rest)|_,_=>None end
 |_=>None end.
Theorem strip_empty_overflow_prefix_is_pure:forall instructions canonical,
 strip_empty_overflow_prefix instructions=Some canonical->forallb pure_prefix_instruction instructions=true.
Proof.
 induction instructions as[|instruction following IH];intros canonical Checked;[reflexivity|].
 destruct instruction;cbn[strip_empty_overflow_prefix]in Checked;try discriminate.
 destruct(strip_empty_overflow_operation operation);[|discriminate].
 destruct(strip_empty_overflow_prefix following)as[rest|]eqn:Rest;[|discriminate].
 cbn[forallb pure_prefix_instruction];eapply IH;reflexivity.
Qed.
Theorem strip_empty_overflow_pure_instruction:forall operation canonical result operands iw context environment,
 strip_empty_overflow_operation operation=Some canonical->
 eval_pure_instruction iw context(ScalarInstruction result operation operands)environment=
 eval_pure_instruction iw context(ScalarInstruction result canonical operands)environment.
Proof.
 intros operation canonical result operands iw context environment Checked;unfold eval_pure_instruction.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution];try reflexivity.
 destruct(lookup_scalars environment operands)as[values|reason| |reason|reason];cbn[bind_execution];try reflexivity.
 rewrite(strip_empty_overflow_operation_execution operation canonical iw values Checked);reflexivity.
Qed.
Theorem strip_empty_overflow_prefix_execution:forall instructions canonical,
 strip_empty_overflow_prefix instructions=Some canonical->forall iw context environment,
 eval_pure_prefix iw context instructions environment=eval_pure_prefix iw context canonical environment.
Proof.
 induction instructions as[|instruction following IH];intros canonical Checked iw context environment.
 - injection Checked as <-;reflexivity.
 - destruct instruction;cbn[strip_empty_overflow_prefix]in Checked;try discriminate.
   destruct(strip_empty_overflow_operation operation)as[normalized|]eqn:Operation;[|discriminate].
   destruct(strip_empty_overflow_prefix following)as[rest|]eqn:Rest;[|discriminate].
   injection Checked as <-;cbn[eval_pure_prefix].
   rewrite(strip_empty_overflow_pure_instruction operation normalized result operands iw context environment Operation).
   destruct(eval_pure_instruction iw context(ScalarInstruction result normalized operands)environment)
     as[local|reason| |reason|reason];cbn[bind_execution];try reflexivity.
   apply IH;reflexivity.
Qed.
