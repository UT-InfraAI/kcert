(** Exact scalar values and SSA framing for full-tile and cleanup controls. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import admission.LaunchAdmission admission.IndexQuotientAdmission prefix.PurePrefix prefix.PurePrefixCorrespondence rewrite.ScalarReplayFacts base.BoundedEnvironment.
Import ListNotations.
Open Scope Z_scope.
Definition tile_index_constant_operation value:scalar_operation:=
 {|scalar_instruction:=Constant value;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}.
Definition tile_index_constant result value:=ScalarInstruction result(tile_index_constant_operation value)[].
Definition tile_control_prefix base width stride lower upper:=
 [tile_index_constant base 0;tile_index_constant(base+1)%nat 1;
  tile_index_constant(base+2)%nat width;tile_index_constant(base+3)%nat(width*stride);
  ScalarInstruction(base+4)%nat index_quotient_operation[upper;(base+3)%nat];
  ScalarInstruction(base+13)%nat(index_arithmetic_operation IndexProduct)[(base+4)%nat;(base+3)%nat];
  ScalarInstruction(base+6)%nat(index_arithmetic_operation IndexSum)[lower;(base+13)%nat]].
Lemma scalar_definition_result : forall iw facts env result operation operands args value,
 scalar_execution_models iw facts env->
 In{|replay_source_result:=result;replay_source_operation:=operation;replay_source_operands:=operands|}facts->
 lookup_scalars env operands=Returned args->eval_scalar iw operation args=Returned value->env result=Some(ScalarBinding value).
Proof.
 intros iw facts env result operation operands args value Models Member Lookup Eval.
 destruct(Models _ Member)as[actual_args[actual_value[Args[Value Binding]]]];cbn in Args,Value,Binding.
 rewrite Lookup in Args;injection Args as Same;subst actual_args.
 rewrite Eval in Value;injection Value as Same;subst actual_value;exact Binding.
Qed.
Lemma tile_index_constant_eval : forall iw value,
 value_well_formed iw(Bits Index value)->eval_scalar iw(tile_index_constant_operation value)[]=Returned(Bits Index value).
Proof.
 intros iw value Valid.
 unfold eval_scalar.
 assert(Schema:validate_scalar_operation iw(tile_index_constant_operation value)=true).
 { cbn[validate_scalar_operation tile_index_constant_operation scalar_shape_check scalar_instruction scalar_operands scalar_result scalar_properties properties_check literal_check].
   change(value_wfb iw(Bits Index value)=true);apply value_wfb_spec;exact Valid. }
 rewrite Schema;cbn[tile_index_constant_operation scalar_operands scalar_arguments_check eval_scalar_payload scalar_instruction scalar_result bind_execution pack_scalar].
 unfold make_bits;rewrite(normalize_bits_small _ _ _ Valid);reflexivity.
Qed.
Theorem tile_control_prefix_values : forall iw context base width stride lower upper lane rows env after,
 0<width*stride->check_execution_context iw context=Returned tt->
 env lower=Some(ScalarBinding(Bits Index lane))->env upper=Some(ScalarBinding(Bits Index rows))->
 (forall z,In z[0;1;width;stride;width*stride;lane;rows;rows/(width*stride);rows/(width*stride)*(width*stride);lane+rows/(width*stride)*(width*stride)]->value_well_formed iw(Bits Index z))->
 eval_pure_prefix iw context(tile_control_prefix base width stride lower upper)env=Returned after->
 environments_agree_below base env after /\
 after base=Some(ScalarBinding(Bits Index 0)) /\after(base+1)%nat=Some(ScalarBinding(Bits Index 1)) /\
 after(base+2)%nat=Some(ScalarBinding(Bits Index width)) /\after(base+3)%nat=Some(ScalarBinding(Bits Index(width*stride))) /\
 after(base+4)%nat=Some(ScalarBinding(Bits Index(rows/(width*stride)))) /\
 after(base+6)%nat=Some(ScalarBinding(Bits Index(lane+rows/(width*stride)*(width*stride)))).
Proof.
 intros iw context base width stride lower upper lane rows env after Span Context Lower Upper Values Run.
 set(facts:=scalar_prefix_execution_facts[](tile_control_prefix base width stride lower upper)).
 assert(Models:scalar_execution_models iw facts after).
 { unfold facts;eapply scalar_prefix_execution_facts_sound;[apply scalar_execution_models_empty|exact Run]. }
 assert(Fresh:forallb(fresh_pure_instructionb base)(tile_control_prefix base width stride lower upper)=true).
 { unfold tile_control_prefix,tile_index_constant;cbn[forallb fresh_pure_instructionb pure_instruction_result].
   repeat rewrite Bool.andb_true_iff;repeat split;try reflexivity;apply Nat.leb_le;lia. }
 assert(Frame:environments_agree_below base env after)by(eapply pure_prefix_preserves_below;[exact Fresh|exact Run]).
 assert(LowerAfter:after lower=Some(ScalarBinding(Bits Index lane)))by(eapply pure_prefix_preserves_existing;[exact Run|exact Lower]).
 assert(UpperAfter:after upper=Some(ScalarBinding(Bits Index rows)))by(eapply pure_prefix_preserves_existing;[exact Run|exact Upper]).
 assert(Constant:forall id value,In(tile_index_constant id value)(tile_control_prefix base width stride lower upper)->
 value_well_formed iw(Bits Index value)->after id=Some(ScalarBinding(Bits Index value))).
 { intros id value Member Valid;eapply scalar_definition_result with(operation:=tile_index_constant_operation value)(operands:=[])(args:=[]);[exact Models| |reflexivity|apply tile_index_constant_eval;exact Valid].
   unfold facts;clear -Member;unfold tile_control_prefix,tile_index_constant in *;cbn[scalar_prefix_execution_facts advance_scalar_execution_facts]in *.
   destruct Member as[Same|[Same|[Same|[Same|[Impossible|[Impossible|[Impossible|Impossible]]]]]]];try contradiction;try discriminate;
   injection Same;intros;subst;cbn;auto 12. }
 assert(Zero:after base=Some(ScalarBinding(Bits Index 0))).
 { apply Constant;[unfold tile_control_prefix;cbn;auto|apply Values;cbn;auto 14]. }
 assert(One:after(base+1)%nat=Some(ScalarBinding(Bits Index 1))).
 { apply Constant;[unfold tile_control_prefix;cbn;auto|apply Values;cbn;auto 14]. }
 assert(Width:after(base+2)%nat=Some(ScalarBinding(Bits Index width))).
 { apply Constant;[unfold tile_control_prefix;cbn;auto|apply Values;cbn;auto 14]. }
 assert(Stride:after(base+3)%nat=Some(ScalarBinding(Bits Index(width*stride)))).
 { apply Constant;[unfold tile_control_prefix;cbn;auto|apply Values;cbn;auto 14]. }
 assert(Groups:after(base+4)%nat=Some(ScalarBinding(Bits Index(rows/(width*stride))))).
 { eapply scalar_definition_result with(operands:=[upper;(base+3)%nat])(operation:=index_quotient_operation)
   (args:=[Bits Index rows;Bits Index(width*stride)]);[exact Models| | |].
   - unfold facts,tile_control_prefix,tile_index_constant;cbn[scalar_prefix_execution_facts advance_scalar_execution_facts In];auto 12.
   - cbn[lookup_scalars];rewrite UpperAfter,Stride;reflexivity.
   - rewrite(index_quotient_eval iw rows(width*stride)ltac:(apply Values;cbn;auto 14)ltac:(apply Values;cbn;auto 14)Span).
     unfold make_bits;rewrite(normalize_bits_small iw Index (rows/(width*stride)) ltac:(apply Values;cbn;auto 14));reflexivity. }
 assert(Jump:after(base+13)%nat=Some(ScalarBinding(Bits Index(rows/(width*stride)*(width*stride))))).
 { eapply scalar_definition_result with(operands:=[(base+4)%nat;(base+3)%nat])(operation:=index_arithmetic_operation IndexProduct)
   (args:=[Bits Index(rows/(width*stride));Bits Index(width*stride)]);[exact Models| | |].
   - unfold facts,tile_control_prefix,tile_index_constant;cbn[scalar_prefix_execution_facts advance_scalar_execution_facts In];auto 12.
   - cbn[lookup_scalars];rewrite Groups,Stride;reflexivity.
   - rewrite(index_arithmetic_eval iw IndexProduct(rows/(width*stride))(width*stride)ltac:(apply Values;cbn;auto 14)ltac:(apply Values;cbn;auto 14)).
     unfold make_bits;cbn[index_arithmetic_value];rewrite(normalize_bits_small iw Index (rows/(width*stride)*(width*stride)) ltac:(apply Values;cbn;auto 14));reflexivity. }
 assert(Tail:after(base+6)%nat=Some(ScalarBinding(Bits Index(lane+rows/(width*stride)*(width*stride))))).
 { eapply scalar_definition_result with(operands:=[lower;(base+13)%nat])(operation:=index_arithmetic_operation IndexSum)
   (args:=[Bits Index lane;Bits Index(rows/(width*stride)*(width*stride))]);[exact Models| | |].
   - unfold facts,tile_control_prefix,tile_index_constant;cbn[scalar_prefix_execution_facts advance_scalar_execution_facts In];auto 12.
   - cbn[lookup_scalars];rewrite LowerAfter,Jump;reflexivity.
   - rewrite(index_arithmetic_eval iw IndexSum lane(rows/(width*stride)*(width*stride))ltac:(apply Values;cbn;auto 14)ltac:(apply Values;cbn;auto 14)).
     unfold make_bits;cbn[index_arithmetic_value];rewrite(normalize_bits_small iw Index (lane+rows/(width*stride)*(width*stride)) ltac:(apply Values;cbn;auto 14));reflexivity. }
 repeat split;assumption.
Qed.
