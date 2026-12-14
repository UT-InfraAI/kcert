(** Decode integer expression provenance from actual successful source facts. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Analyses Require Import rewrite.ScalarReplayFacts execution.RegionComparison prefix.ScalarPrefixProvenance.
Import ListNotations.
Definition source_word_binaryb code operation:=scalar_operation_eqb operation
 {|scalar_instruction:=Binary code;scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W32;
 scalar_properties:=scalar_properties operation|}.
Theorem source_word_binaryb_fields:forall code operation,
 source_word_binaryb code operation=true->scalar_instruction operation=Binary code/\
 scalar_result operation=Integer W32/\scalar_operands operation=[Integer W32;Integer W32].
Proof.
 intros code operation Checked;unfold source_word_binaryb in Checked;apply scalar_operation_eqb_spec in Checked.
 pose proof(f_equal scalar_instruction Checked)as Code;pose proof(f_equal scalar_result Checked)as Result;
 pose proof(f_equal scalar_operands Checked)as Operands;auto.
Qed.
Fixpoint find_source_definition history result:=match history with
 |[]=>None|fact::following=>if Nat.eqb(replay_source_result fact)result then Some fact else find_source_definition following result end.
Theorem find_source_definition_sound:forall history result fact,
 find_source_definition history result=Some fact->In fact history/\replay_source_result fact=result.
Proof.
 induction history as[|head following IH];intros result fact Found;[discriminate|].
 cbn[find_source_definition]in Found;destruct(Nat.eqb(replay_source_result head)result)eqn:Same.
 - injection Found as <-;apply Nat.eqb_eq in Same;split;[left;reflexivity|exact Same].
 - destruct(IH _ _ Found)as[Member Result];split;[right;exact Member|exact Result].
Qed.
Definition decode_source_binary history code result:=match find_source_definition history result with
 |Some fact=>if source_word_binaryb code(replay_source_operation fact)then match replay_source_operands fact with
 |[first;second]=>Some(first,second)|_=>None end else None|None=>None end.
Theorem decoded_source_binary_provenance:forall history code result first second iw env,
 decode_source_binary history code result=Some(first,second)->scalar_execution_models iw history env->
 exists operation args value,
 scalar_instruction operation=Binary code/\scalar_result operation=Integer W32/\scalar_operands operation=[Integer W32;Integer W32]/\
 lookup_scalars env[first;second]=Returned args/\eval_scalar iw operation args=Returned value/\env result=Some(ScalarBinding value).
Proof.
 intros history code result first second iw env Decode Models;unfold decode_source_binary in Decode.
 destruct(find_source_definition history result)as[fact|]eqn:Found;[|discriminate].
 destruct(source_word_binaryb code(replay_source_operation fact))eqn:Shape;[|discriminate].
 destruct(replay_source_operands fact)as[|a[|b[|extra rest]]]eqn:Operands;try discriminate;injection Decode as <- <-.
 destruct(find_source_definition_sound _ _ _ Found)as[Member Result].
 destruct(Models fact Member)as[args[value[Args[Eval Binding]]]].
 destruct(source_word_binaryb_fields _ _ Shape)as[Code[ResultType Inputs]].
 exists(replay_source_operation fact),args,value;repeat split;try assumption;rewrite ?Operands in Args;rewrite ?Result in Binding;assumption.
Qed.
Theorem source_binary_evaluated_bits:forall history code result first second iw env x y answer,
 decode_source_binary history code result=Some(first,second)->scalar_execution_models iw history env->
 env first=Some(ScalarBinding(Bits(Integer W32)x))->env second=Some(ScalarBinding(Bits(Integer W32)y))->
 eval_binary_payload iw(Integer W32)code(PayloadBits x)(PayloadBits y)=Returned(PayloadBits answer)->
 env result=Some(ScalarBinding(make_bits iw(Integer W32)answer)).
Proof.
 intros history code result first second iw env x y answer Decode Models First Second Payload.
 destruct(decoded_source_binary_provenance _ _ _ _ _ _ _ Decode Models)
 as[operation[args[value[Code[Result[Inputs[Args[Eval Binding]]]]]]]].
 cbn[lookup_scalars]in Args;rewrite First,Second in Args;cbn[bind_execution]in Args;injection Args as <-.
 unfold eval_scalar in Eval;destruct(validate_scalar_operation iw operation);[|discriminate].
 destruct(scalar_arguments_check iw(scalar_operands operation)[Bits(Integer W32)x;Bits(Integer W32)y]);[|discriminate].
 unfold eval_scalar_payload in Eval;rewrite Code,Result in Eval;cbn[payload_of]in Eval;rewrite Payload in Eval.
 cbn[bind_execution pack_scalar]in Eval;injection Eval as <-;exact Binding.
Qed.
Theorem source_binary_operands_typed:forall history code result first second iw env,
 decode_source_binary history code result=Some(first,second)->scalar_execution_models iw history env->
 exists lhs rhs,env first=Some(ScalarBinding lhs)/\env second=Some(ScalarBinding rhs)/\
 value_type lhs=Integer W32/\value_well_formed iw lhs/\value_type rhs=Integer W32/\value_well_formed iw rhs.
Proof.
 intros history code result first second iw env Decode Models.
 destruct(decoded_source_binary_provenance _ _ _ _ _ _ _ Decode Models)
 as[operation[args[value[Code[Result[Inputs[Args[Eval Binding]]]]]]]].
 destruct(lookup_scalars_pair_actual_bindings _ _ _ _ Args)as[lhs[rhs[Values[First Second]]]];subst args.
 destruct(eval_scalar_requires_checked_inputs _ _ _ _ Eval)as[_ Typed].
 unfold scalar_arguments_well_formed in Typed;rewrite Inputs in Typed.
 inversion Typed as[|ty left types values Left Tail];subst.
 inversion Tail as[|ty right types values Right End];subst.
 destruct Left as[LeftType LeftValid];destruct Right as[RightType RightValid].
 exists lhs,rhs;repeat split;assumption.
Qed.
