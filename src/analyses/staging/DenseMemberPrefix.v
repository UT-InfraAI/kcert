(** * Actual generated source indices select the proved private members.
    Successful scalar SSA execution supplies every value; the bounds prevent
    index normalization from changing a member coordinate. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Analyses Require Import admission.LaunchAdmission memory.RankOneAccess
 prefix.PurePrefix prefix.PurePrefixBindings staging.RegisterProductRegion mapping.SerialRectangularForm staging.DenseOutputSource.
Import ListNotations.
Open Scope Z_scope.
Lemma private_axis_member_capacity : forall iw stride owner count member,
 0<stride<scalar_half iw Index->0<=owner<stride->(member<count)%nat->
 Z.of_nat count*stride<=scalar_half iw Index->
 0<=owner+Z.of_nat member*stride<scalar_half iw Index/\
 value_well_formed iw(Bits Index(Z.of_nat member))/\value_well_formed iw(Bits Index stride)/\
 value_well_formed iw(Bits Index(Z.of_nat member*stride))/\
 value_well_formed iw(Bits Index(owner+Z.of_nat member*stride)).
Proof.
 intros iw stride owner count member Stride Owner Member Capacity.
 assert(MemberZ:Z.of_nat member+1<=Z.of_nat count)by lia.
 pose proof(index_half_modulus iw).
 unfold value_well_formed;repeat split;nia.
Qed.
Theorem actual_product_offset_prefix_value : forall prefix iw context first final base start stride member owner span,
 (forall instruction,In instruction(product_offset_prefix base start stride member)->In instruction prefix)->
 eval_pure_prefix iw context prefix first=Returned final->
 final start=Some(ScalarBinding(Bits Index owner))->final stride=Some(ScalarBinding(Bits Index span))->
 value_well_formed iw(Bits Index(Z.of_nat member))->value_well_formed iw(Bits Index span)->
 value_well_formed iw(Bits Index(Z.of_nat member*span))->value_well_formed iw(Bits Index owner)->
 value_well_formed iw(Bits Index(owner+Z.of_nat member*span))->
 final(base+2)%nat=Some(ScalarBinding(Bits Index(owner+Z.of_nat member*span))).
Proof.
 intros prefix iw context first final base start stride member owner span Included Prefix Start Stride MemberValid SpanValid ProductValid OwnerValid ResultValid.
 assert(Member:final base=Some(ScalarBinding(Bits Index(Z.of_nat member)))).
 { replace(Bits Index(Z.of_nat member))with(make_bits iw Index(Z.of_nat member))
    by(unfold make_bits;rewrite(normalize_bits_small _ _ _ MemberValid);reflexivity).
   eapply pure_prefix_scalar_binding with(args:=[]).
   - apply Included;cbn[product_offset_prefix];left;reflexivity.
   - exact Prefix.
   - reflexivity.
   - assert(Operation:validate_scalar_operation iw
      {|scalar_instruction:=Constant(Z.of_nat member);scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}=true).
     { change(value_wfb iw(Bits Index(Z.of_nat member))=true);apply value_wfb_spec;exact MemberValid. }
     unfold eval_scalar;rewrite Operation;reflexivity. }
 assert(Product:final(base+1)%nat=Some(ScalarBinding(Bits Index(Z.of_nat member*span)))).
 { replace(Bits Index(Z.of_nat member*span))with(make_bits iw Index(Z.of_nat member*span))
    by(unfold make_bits;rewrite(normalize_bits_small _ _ _ ProductValid);reflexivity).
   eapply pure_prefix_scalar_binding with(args:=[Bits Index(Z.of_nat member);Bits Index span]).
   - apply Included;cbn[product_offset_prefix];right;left;reflexivity.
   - exact Prefix.
   - cbn[lookup_scalars];rewrite Member,Stride;reflexivity.
   - apply index_arithmetic_eval;assumption. }
 replace(Bits Index(owner+Z.of_nat member*span))with(make_bits iw Index(owner+Z.of_nat member*span))
  by(unfold make_bits;rewrite(normalize_bits_small _ _ _ ResultValid);reflexivity).
 eapply pure_prefix_scalar_binding with(args:=[Bits Index owner;Bits Index(Z.of_nat member*span)]).
 - apply Included;cbn[product_offset_prefix];right;right;left;reflexivity.
 - exact Prefix.
 - cbn[lookup_scalars];rewrite Start,Product;reflexivity.
 - apply index_arithmetic_eval;assumption.
Qed.
Lemma generated_row_offset_in_prefix : forall base geometry description member instruction,
 (member<product_member_rows geometry)%nat->
 In instruction(product_offset_prefix(base+3+3*member)%nat
  (rectangular_lower(dense_output_grid description))(rectangular_step(dense_output_grid description))member)->
 In instruction(product_generated_prefix base geometry description).
Proof.
 intros base geometry description member instruction Member Included;unfold product_generated_prefix.
 apply in_or_app;right;apply in_or_app;left;apply in_flat_map.
 exists member;split;[apply in_seq;lia|exact Included].
Qed.
Lemma generated_column_offset_in_prefix : forall base geometry description member instruction,
 (member<product_member_columns geometry)%nat->
 In instruction(product_offset_prefix(base+3+3*product_member_rows geometry+3*member)%nat
  (rectangular_inner_lower(rectangular_row(dense_output_grid description)))
  (rectangular_inner_step(rectangular_row(dense_output_grid description)))member)->
 In instruction(product_generated_prefix base geometry description).
Proof.
 intros base geometry description member instruction Member Included;unfold product_generated_prefix.
 apply in_or_app;right;apply in_or_app;right;apply in_flat_map.
 exists member;split;[apply in_seq;lia|exact Included].
Qed.
Theorem actual_generated_row_member_value : forall base geometry description member iw context first final owner stride,
 (member<product_member_rows geometry)%nat->0<stride<scalar_half iw Index->0<=owner<stride->
 Z.of_nat(product_member_rows geometry)*stride<=scalar_half iw Index->
 eval_pure_prefix iw context(product_generated_prefix base geometry description)first=Returned final->
 final(rectangular_lower(dense_output_grid description))=Some(ScalarBinding(Bits Index owner))->
 final(rectangular_step(dense_output_grid description))=Some(ScalarBinding(Bits Index stride))->
 final(product_row_start base member)=Some(ScalarBinding(Bits Index(owner+Z.of_nat member*stride))).
Proof.
 intros base geometry description member iw context first final owner stride Member Stride Owner Capacity Prefix Start Step.
 destruct(private_axis_member_capacity iw stride owner(product_member_rows geometry)member Stride Owner Member Capacity)
  as[Range[MemberValid[StrideValid[ProductValid ResultValid]]]].
 unfold product_row_start;eapply actual_product_offset_prefix_value;try eassumption.
 - intros;eapply generated_row_offset_in_prefix;eassumption.
 - unfold value_well_formed;pose proof(index_half_modulus iw);lia.
Qed.
Theorem actual_generated_column_member_value : forall base geometry description member iw context first final owner stride,
 (member<product_member_columns geometry)%nat->0<stride<scalar_half iw Index->0<=owner<stride->
 Z.of_nat(product_member_columns geometry)*stride<=scalar_half iw Index->
 eval_pure_prefix iw context(product_generated_prefix base geometry description)first=Returned final->
 final(rectangular_inner_lower(rectangular_row(dense_output_grid description)))=Some(ScalarBinding(Bits Index owner))->
 final(rectangular_inner_step(rectangular_row(dense_output_grid description)))=Some(ScalarBinding(Bits Index stride))->
 final(product_column_start base geometry member)=Some(ScalarBinding(Bits Index(owner+Z.of_nat member*stride))).
Proof.
 intros base geometry description member iw context first final owner stride Member Stride Owner Capacity Prefix Start Step.
 destruct(private_axis_member_capacity iw stride owner(product_member_columns geometry)member Stride Owner Member Capacity)
  as[Range[MemberValid[StrideValid[ProductValid ResultValid]]]].
 unfold product_column_start;eapply actual_product_offset_prefix_value;try eassumption.
 - intros;eapply generated_column_offset_in_prefix;eassumption.
 - unfold value_well_formed;pose proof(index_half_modulus iw);lia.
Qed.
