(** The publication owner coordinates and guard strides come from executed
    generated SSA, retaining signed representability for inactive slots. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import memory.RankOneAccess execution.IterationControl prefix.PurePrefix prefix.PurePrefixBindings prefix.ConstantPrefixBindings mapping.SerialRectangularForm mapping.NestedOwnership
 staging.DenseOutputSource staging.RegisterProductRegion staging.DenseMemberCallback staging.DenseMemberPrefix.
From Kcert.Analyses.staging Require Import ProductPublicationShape.
Import ListNotations.
Open Scope Z_scope.
Lemma actual_generated_guard_stride : forall base geometry description iw context initial environment,
 0<=product_maximum_rows geometry->0<=product_maximum_columns geometry->
 2*product_maximum_rows geometry+1<scalar_half iw Index->2*product_maximum_columns geometry+1<scalar_half iw Index->
 eval_pure_prefix iw context(product_generated_prefix base geometry description)initial=Returned environment->
 environment base=Some(ScalarBinding(Bits Index(product_maximum_rows geometry+1)))/\
 environment(base+1)%nat=Some(ScalarBinding(Bits Index(product_maximum_columns geometry+1))).
Proof.
 intros base geometry description iw context initial environment Rows Columns RowCap ColumnCap Prefix.
 assert(RowValid:value_well_formed iw(Bits Index(product_maximum_rows geometry+1))).
 { unfold value_well_formed;pose proof(index_half_modulus iw);lia. }
 assert(ColumnValid:value_well_formed iw(Bits Index(product_maximum_columns geometry+1))).
 { unfold value_well_formed;pose proof(index_half_modulus iw);lia. }
 split.
 - replace(Bits Index(product_maximum_rows geometry+1))with(make_bits iw Index(product_maximum_rows geometry+1))
    by(unfold make_bits;rewrite(normalize_bits_small _ _ _ RowValid);reflexivity).
   eapply index_prefix_constant_runtime;[|exact Prefix].
   cbn[product_generated_prefix app index_prefix_constants index_constant_binding scalar_instruction scalar_result];left;reflexivity.
 - replace(Bits Index(product_maximum_columns geometry+1))with(make_bits iw Index(product_maximum_columns geometry+1))
    by(unfold make_bits;rewrite(normalize_bits_small _ _ _ ColumnValid);reflexivity).
   eapply index_prefix_constant_runtime;[|exact Prefix].
   cbn[product_generated_prefix app index_prefix_constants index_constant_binding scalar_instruction scalar_result];right;left;reflexivity.
Qed.

Theorem actual_product_publication_coordinates : forall base geometry description member iw context initial environment row_owner row_stride column_owner column_stride,
 (member/product_member_columns geometry<product_member_rows geometry)%nat->
 (member mod product_member_columns geometry<product_member_columns geometry)%nat->
 0<row_stride<scalar_half iw Index->0<=row_owner<row_stride->
 0<column_stride<scalar_half iw Index->0<=column_owner<column_stride->
 Z.of_nat(product_member_rows geometry)*row_stride<=scalar_half iw Index->
 Z.of_nat(product_member_columns geometry)*column_stride<=scalar_half iw Index->
 0<=product_maximum_rows geometry->0<=product_maximum_columns geometry->
 2*product_maximum_rows geometry+1<scalar_half iw Index->2*product_maximum_columns geometry+1<scalar_half iw Index->
 eval_pure_prefix iw context(product_generated_prefix base geometry description)initial=Returned environment->
 environment(rectangular_lower(dense_output_grid description))=Some(ScalarBinding(Bits Index row_owner))->
 environment(rectangular_step(dense_output_grid description))=Some(ScalarBinding(Bits Index row_stride))->
 environment(rectangular_inner_lower(rectangular_row(dense_output_grid description)))=Some(ScalarBinding(Bits Index column_owner))->
 environment(rectangular_inner_step(rectangular_row(dense_output_grid description)))=Some(ScalarBinding(Bits Index column_stride))->
 let row:=row_owner+Z.of_nat(member/product_member_columns geometry)*row_stride in
 let column:=column_owner+Z.of_nat(member mod product_member_columns geometry)*column_stride in
 nested_mapping_environment(product_publication_ids base geometry description member)
  row(product_maximum_rows geometry+1)column(product_maximum_columns geometry+1)environment/\
 0<=row<scalar_half iw Index/\0<product_maximum_rows geometry+1<scalar_half iw Index/\
 0<=column<scalar_half iw Index/\0<product_maximum_columns geometry+1<scalar_half iw Index.
Proof.
 intros base geometry description member iw context initial environment row_owner row_stride column_owner column_stride
 RowMember ColumnMember RowStride RowOwner ColumnStride ColumnOwner RowCapacity ColumnCapacity Rows Columns RowCap ColumnCap
 Prefix RowStart RowStep ColumnStart ColumnStep;cbn zeta.
 pose proof(actual_generated_row_member_value base geometry description _ iw context initial environment row_owner row_stride
  RowMember RowStride RowOwner RowCapacity Prefix RowStart RowStep)as Row.
 pose proof(actual_generated_column_member_value base geometry description _ iw context initial environment column_owner column_stride
  ColumnMember ColumnStride ColumnOwner ColumnCapacity Prefix ColumnStart ColumnStep)as Column.
 destruct(actual_generated_guard_stride base geometry description iw context initial environment Rows Columns RowCap ColumnCap Prefix)
  as[RowGuard ColumnGuard].
 destruct(private_axis_member_capacity iw row_stride row_owner(product_member_rows geometry)_ RowStride RowOwner RowMember RowCapacity)
  as[RowRange _].
 destruct(private_axis_member_capacity iw column_stride column_owner(product_member_columns geometry)_ ColumnStride ColumnOwner ColumnMember ColumnCapacity)
  as[ColumnRange _].
 split.
 - unfold nested_mapping_environment,product_publication_ids,product_member_controls;
   cbn[nested_row_lower nested_row_step nested_column_lower nested_column_step member_row_start member_row_step member_column_start member_column_step].
   repeat split;assumption.
 - repeat split;lia.
Qed.

Theorem actual_generated_publication_flag : forall base geometry description iw context initial environment,
 eval_pure_prefix iw context(product_generated_prefix base geometry description)initial=Returned environment->
 lookup_scalar environment(base+2)%nat=Returned(Bits(Integer W1)1).
Proof.
 intros base geometry description iw context initial environment Execute.
 assert(Flag:environment(base+2)%nat=Some(ScalarBinding(Bits(Integer W1)1))).
 { eapply pure_prefix_scalar_binding with(prefix:=product_generated_prefix base geometry description)(args:=[])
    (operation:={|scalar_instruction:=Constant 1;scalar_operands:=[];scalar_result:=Integer W1;scalar_properties:=[]|});
   [cbn[product_generated_prefix app In];auto|exact Execute|reflexivity|].
   destruct iw;reflexivity. }
 unfold lookup_scalar;rewrite Flag;reflexivity.
Qed.

Theorem actual_product_prefix_flag_in_frame : forall base geometry description iw context initial environment common,
 eval_pure_prefix iw context(product_publication_prefix base geometry description)initial=Returned environment->
 execution.IterationFootprints.existing_bindings_preserved environment common->
 lookup_scalar common(base+2)%nat=Returned(Bits(Integer W1)1).
Proof.
 intros base geometry description iw context initial environment common Prefix Frame.
 unfold product_publication_prefix in Prefix;rewrite pure_prefix_append in Prefix.
 destruct(eval_pure_prefix iw context(rectangular_prefix(dense_output_grid description))initial)as[root|reason| |reason|reason];
 cbn[bind_execution]in Prefix;try discriminate.
 pose proof(actual_generated_publication_flag base geometry description iw context root environment Prefix)as Flag.
 unfold lookup_scalar in Flag|-*.
 destruct(environment(base+2)%nat)as[binding|]eqn:Value;[|discriminate].
 destruct binding;try discriminate;injection Flag as <-;rewrite(Frame _ _ Value);reflexivity.
Qed.
