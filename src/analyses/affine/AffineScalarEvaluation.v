(** Source scalar facts retain exact unsigned bits across checked affine arithmetic.
    Division and remainder use only constant positive divisors with divisible
    coordinate coefficients. Unsupported expressions produce no new fact. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import memory.IndexProvenance affine.EuclideanAffine prefix.ScalarPrefixProvenance execution.StructuredBindingFrame execution.IterationFootprints.
Import ListNotations.
Open Scope Z_scope.
Definition affine_unsigned_binary opcode lhs rhs:option affine_index:=match opcode with
 |Add=>Some(affine_add lhs rhs)|Sub=>Some(affine_subtract lhs rhs)|Mul=>affine_multiply lhs rhs
 |DivU=>match affine_exact_constant rhs with Some divisor=>affine_exact_divide lhs divisor|None=>None end
 |RemU=>match affine_exact_constant rhs with Some divisor=>affine_exact_remainder lhs divisor|None=>None end
 |_=>None end.
Theorem affine_unsigned_binary_payload:forall opcode lhs rhs result iw ty row column,
 affine_unsigned_binary opcode lhs rhs=Some result->
 eval_binary_payload iw ty opcode(PayloadBits(affine_value lhs row column))(PayloadBits(affine_value rhs row column))=
 Returned(PayloadBits(affine_value result row column)).
Proof.
 intros opcode lhs rhs result iw ty row column Checked;destruct opcode;
 cbn[affine_unsigned_binary]in Checked;try discriminate.
 - injection Checked as <-;cbn[eval_binary_payload];rewrite affine_value_add;reflexivity.
 - injection Checked as <-;cbn[eval_binary_payload];rewrite affine_value_subtract;reflexivity.
 - rewrite(affine_value_multiply _ _ _ _ _ Checked);reflexivity.
 - destruct(affine_exact_constant rhs)as[divisor|]eqn:Constant;[|discriminate].
   pose proof(affine_exact_constant_sound _ _ Constant row column)as Value.
   unfold affine_exact_divide in Checked;destruct(affine_coefficient_divisibleb lhs divisor)eqn:Divisible;[|discriminate].
   injection Checked as <-;destruct(divisible_affine_decomposition lhs divisor row column Divisible)as[_ Positive].
   cbn[eval_binary_payload];rewrite Value;assert(Nonzero:(divisor=?0)=false)by(apply Z.eqb_neq;lia).
   rewrite Nonzero;rewrite affine_divide_exact by exact Divisible;reflexivity.
 - destruct(affine_exact_constant rhs)as[divisor|]eqn:Constant;[|discriminate].
   pose proof(affine_exact_constant_sound _ _ Constant row column)as Value.
   unfold affine_exact_remainder in Checked;destruct(affine_coefficient_divisibleb lhs divisor)eqn:Divisible;[|discriminate].
   injection Checked as <-;destruct(divisible_affine_decomposition lhs divisor row column Divisible)as[_ Positive].
   cbn[eval_binary_payload];rewrite Value;assert(Nonzero:(divisor=?0)=false)by(apply Z.eqb_neq;lia).
   rewrite Nonzero;rewrite affine_remainder_exact by exact Divisible;reflexivity.
Qed.
Definition affine_unsigned_payload operation expressions:option affine_index:=
 match scalar_instruction operation,expressions with
 |Constant number,[]=>Some(affine_literal number)
 |Binary opcode,[lhs;rhs]=>affine_unsigned_binary opcode lhs rhs
 |Cast ExtendU,[source]|Cast Truncate,[source]|Cast IndexCastU,[source]=>Some source
 |_,_=>None end.
Definition affine_value_models row column expression value:=
 exists ty,value=Bits ty(affine_value expression row column).
Theorem affine_unsigned_payload_sound:forall operation expressions result args iw row column,
 affine_unsigned_payload operation expressions=Some result->
 Forall2(affine_value_models row column)expressions args->
 eval_scalar_payload iw operation args=Returned(PayloadBits(affine_value result row column)).
Proof.
 intros operation expressions result args iw row column Checked Models.
 unfold affine_unsigned_payload in Checked;destruct(scalar_instruction operation)as[number|opcode|predicate|cast| |name]eqn:Code;try discriminate.
 - destruct expressions as[|first rest];[|discriminate];injection Checked as <-.
   inversion Models;subst;unfold eval_scalar_payload;rewrite Code;unfold affine_value,affine_literal;cbn;f_equal;f_equal;ring.
 - destruct expressions as[|lhs[|rhs[|extra rest]]];try discriminate.
   inversion Models as[|xa va xrest vrest First Tail];subst;inversion Tail as[|xb vb xs vs Second End];subst;inversion End;subst.
   destruct First as[ty ->];destruct Second as[other ->].
   unfold eval_scalar_payload;rewrite Code;apply affine_unsigned_binary_payload;exact Checked.
 - destruct cast;try discriminate;
   destruct expressions as[|source[|extra rest]];try discriminate;injection Checked as <-;
   inversion Models as[|xa va xs vs Source End];subst;inversion End;subst;
   destruct Source as[ty ->];unfold eval_scalar_payload;rewrite Code;reflexivity.
Qed.
Definition checked_affine_scalar iw box operation expressions:=
 match affine_unsigned_payload operation expressions with
 |Some result=>if affine_unsigned_rangeb iw(scalar_result operation)box result then Some result else None
 |None=>None end.
Theorem checked_affine_scalar_value:forall iw box operation expressions result row column args value,
 checked_affine_scalar iw box operation expressions=Some result->affine_box_contains box row column->
 Forall2(affine_value_models row column)expressions args->eval_scalar iw operation args=Returned value->
 value=Bits(scalar_result operation)(affine_value result row column).
Proof.
 intros iw box operation expressions result row column args value Checked Box Models Run.
 unfold checked_affine_scalar in Checked.
 destruct(affine_unsigned_payload operation expressions)as[expression|]eqn:Payload;[|discriminate].
 destruct(affine_unsigned_rangeb iw(scalar_result operation)box expression)eqn:Range;[|discriminate].
 injection Checked as <-.
 pose proof(affine_unsigned_payload_sound operation expressions expression args iw row column Payload Models)as Exact.
 unfold eval_scalar in Run;destruct(validate_scalar_operation iw operation);[|discriminate].
 destruct(scalar_arguments_check iw(scalar_operands operation)args);[|discriminate].
 rewrite Exact in Run;cbn[bind_execution pack_scalar]in Run.
 rewrite(affine_checked_normalization _ _ _ _ _ _ Range Box)in Run;injection Run as <-;reflexivity.
Qed.
Definition typed_affine_facts:=list(nat*(scalar_type*affine_index)).
Fixpoint typed_affine_lookup(facts:typed_affine_facts)id:=match facts with
 |[]=>None|(key,value)::rest=>if Nat.eqb id key then Some value else typed_affine_lookup rest id end.
Definition typed_affine_models row column(facts:typed_affine_facts)(env:runtime_environment):=
 forall id ty expression,typed_affine_lookup facts id=Some(ty,expression)->
 env id=Some(ScalarBinding(Bits ty(affine_value expression row column))).
Fixpoint typed_affine_operands facts operands:=match operands with
 |[]=>Some[]|id::rest=>match typed_affine_lookup facts id,typed_affine_operands facts rest with
 |Some(_,expression),Some tail=>Some(expression::tail)|_,_=>None end end.
Theorem typed_affine_operands_sound:forall operands facts expressions row column env args,
 typed_affine_operands facts operands=Some expressions->typed_affine_models row column facts env->
 lookup_scalars env operands=Returned args->Forall2(affine_value_models row column)expressions args.
Proof.
 induction operands as[|id rest IH];intros facts expressions row column env args Checked Models Args.
 - cbn[typed_affine_operands]in Checked;injection Checked as <-;cbn[lookup_scalars]in Args;injection Args as <-;constructor.
 - cbn[typed_affine_operands]in Checked.
   destruct(typed_affine_lookup facts id)as[[ty expression]|]eqn:Fact;[|discriminate].
   destruct(typed_affine_operands facts rest)as[tail|]eqn:Tail;[|discriminate].
   injection Checked as <-;cbn[lookup_scalars]in Args;rewrite(Models _ _ _ Fact)in Args;cbn[bind_execution]in Args.
   destruct(lookup_scalars env rest)as[values|reason| |reason|reason]eqn:Values;cbn[bind_execution]in Args;try discriminate.
   injection Args as <-;constructor;[exists ty;reflexivity|eapply IH;eassumption].
Qed.
Definition advance_typed_affine_scalar iw box facts result operation operands:=
 match typed_affine_operands facts operands with
 |Some expressions=>match checked_affine_scalar iw box operation expressions with
 |Some expression=>(result,(scalar_result operation,expression))::facts|None=>facts end|None=>facts end.
Theorem typed_affine_models_frame:forall row column facts before after,
 typed_affine_models row column facts before->existing_bindings_preserved before after->typed_affine_models row column facts after.
Proof. intros row column facts before after Models Frame id ty expression Fact;eapply Frame;eapply Models;exact Fact. Qed.
Theorem advance_typed_affine_scalar_sound:forall iw box facts result operation operands row column cfg context fuel run env memory local final,
 affine_box_contains box row column->typed_affine_models row column facts env->
 eval_instruction_in_context iw cfg context fuel run(ScalarInstruction result operation operands)env memory=Returned(local,final)->
 typed_affine_models row column(advance_typed_affine_scalar iw box facts result operation operands)local.
Proof.
 intros iw box facts result operation operands row column cfg context fuel run env memory local final Box Models Run.
 pose proof(structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Run)as Frame.
 pose proof(typed_affine_models_frame _ _ _ _ _ Models Frame)as Next.
 unfold advance_typed_affine_scalar.
 destruct(typed_affine_operands facts operands)as[expressions|]eqn:Operands;[|exact Next].
 destruct(checked_affine_scalar iw box operation expressions)as[expression|]eqn:Checked;[|exact Next].
 destruct(actual_scalar_instruction_provenance _ _ _ _ _ _ _ _ _ _ _ _ Run)as[args[value[Args[Eval Binding]]]].
 pose proof(typed_affine_operands_sound _ _ _ _ _ _ _ Operands Models Args)as Meaning.
 pose proof(checked_affine_scalar_value iw box operation expressions expression row column args value Checked Box Meaning Eval)as Value;subst value.
 intros id ty held Fact;cbn[typed_affine_lookup]in Fact.
 destruct(Nat.eqb id result)eqn:Equal.
 - apply Nat.eqb_eq in Equal;subst id;injection Fact as <- <-;exact Binding.
 - eapply Next;exact Fact.
Qed.
