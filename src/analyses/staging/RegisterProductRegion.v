(** * Canonical ordinary SSA proposal for a finite private output product.
    This proposal still requires source/caller/physical-phase certification.
    It copies the admitted dot and store bodies rather than encoding answers. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue RuntimeBinding StructuredIR.
From Kcert.Analyses Require Import admission.LaunchAdmission execution.StructuredEquality execution.RuntimeResultReadFrames
 execution.ScopedRegionApplication prefix.PurePrefix mapping.SerialRectangularForm
 staging.DenseOutputSource staging.DenseOutputIndices staging.DenseDotSourceBody staging.DenseMemberCallback staging.ScopedMemberProduct.
Import ListNotations.
Open Scope Z_scope.
Record register_product_geometry := {
 product_member_rows:nat;product_member_columns:nat;product_maximum_rows:Z;product_maximum_columns:Z
}.
Definition product_member_count geometry:=(product_member_rows geometry*product_member_columns geometry)%nat.
Definition register_product_geometry_check geometry:=
 Nat.ltb 0(product_member_rows geometry)&&Nat.ltb 0(product_member_columns geometry)&&
 Nat.leb(product_member_count geometry)64&&(0<=?product_maximum_rows geometry)&&(0<=?product_maximum_columns geometry).
Definition product_offset_prefix base start stride member:=
 [ScalarInstruction base{|scalar_instruction:=Constant(Z.of_nat member);scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}[];
  ScalarInstruction(base+1)%nat(index_arithmetic_operation IndexProduct)[base;stride];
  ScalarInstruction(base+2)%nat(index_arithmetic_operation IndexSum)[start;(base+1)%nat]].
Definition product_row_start base member:=(base+3+3*member+2)%nat.
Definition product_column_start base geometry member:=(base+3+3*product_member_rows geometry+3*member+2)%nat.
Definition product_private_input base geometry:=(base+3+3*(product_member_rows geometry+product_member_columns geometry))%nat.
Definition product_source_bound base geometry:=(product_private_input base geometry+3)%nat.
Definition product_common_induction base geometry:=product_source_bound base geometry.
Definition product_carry_argument base geometry member:=(product_source_bound base geometry+1+member)%nat.
Definition product_callback_result base geometry member:=(product_source_bound base geometry+1+product_member_count geometry+member)%nat.
Definition product_final_result base geometry member:=(product_source_bound base geometry+1+2*product_member_count geometry+member)%nat.
Definition product_generated_prefix base geometry description:=
 let grid:=dense_output_grid description in let row:=rectangular_row grid in
 [ScalarInstruction base{|scalar_instruction:=Constant(product_maximum_rows geometry+1);scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}[];
  ScalarInstruction(base+1)%nat{|scalar_instruction:=Constant(product_maximum_columns geometry+1);scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}[];
  ScalarInstruction(base+2)%nat{|scalar_instruction:=Constant 1;scalar_operands:=[];scalar_result:=Integer W1;scalar_properties:=[]|}[]]++
 flat_map(fun member=>product_offset_prefix(base+3+3*member)%nat(rectangular_lower grid)(rectangular_step grid)member)(seq 0(product_member_rows geometry))++
 flat_map(fun member=>product_offset_prefix(base+3+3*product_member_rows geometry+3*member)%nat
  (rectangular_inner_lower row)(rectangular_inner_step row)member)(seq 0(product_member_columns geometry)).
Definition product_member_controls base geometry member:dense_member_controls:=
 {|member_row_start:=product_row_start base(member/product_member_columns geometry)%nat;
 member_column_start:=product_column_start base geometry(member mod product_member_columns geometry)%nat;
 member_row_step:=base;member_column_step:=(base+1)%nat;
 member_row_argument:=(product_private_input base geometry+1)%nat;member_initial:=product_private_input base geometry;
 member_result:=(product_private_input base geometry+2)%nat|}.
Definition product_member_application base geometry description member:scoped_product_member:=
 {|product_arguments:=[dense_inner_induction(dense_output_inner description);product_private_input base geometry];
 product_input_types:=[ScalarType Index;FloatingType Binary32];
 product_operands:=[product_common_induction base geometry;product_carry_argument base geometry member];
 product_results:=[product_callback_result base geometry member];product_result_types:=[FloatingType Binary32];
 product_region:=dense_member_callback description(product_member_controls base geometry member);
 product_fallback:=[product_carry_argument base geometry member]|}.
Definition product_member_applications base geometry description:=
 map(product_member_application base geometry description)(seq 0(product_member_count geometry)).
Definition product_member_store_body base geometry description member:=
 let grid:=dense_output_grid description in let row:=rectangular_row grid in let inner:=dense_output_inner description in
 let controls:=product_member_controls base geometry member in
 RegionDo(ForInstruction(member_row_start controls)(rectangular_rows grid)(member_row_step controls)(rectangular_row_induction grid)[][][][]
  (fold_right RegionDo
   (RegionDo(ForInstruction(member_column_start controls)(rectangular_columns row)(member_column_step controls)
    (rectangular_column_induction row)[][][][](described_dense_output_store(dense_inner_result inner)(dense_inner_store inner)))
    (RegionEnd YieldExit[]))(rectangular_setup row)))
  (RegionEnd YieldExit[]).
Definition product_member_store base geometry description member:=
 scoped_region_application(base+2)%nat[dense_inner_result(dense_output_inner description)][FloatingType Binary32]
  [product_final_result base geometry member][][](product_member_store_body base geometry description member)[].
Definition register_product_source_region base geometry description:=
 let inner:=dense_output_inner description in let members:=seq 0(product_member_count geometry)in
 fold_right RegionDo
  (RegionDo(ForInstruction(dense_inner_lower inner)(dense_inner_upper inner)(dense_inner_step inner)
   (product_common_induction base geometry)(map(product_carry_argument base geometry)members)
   (repeat(dense_inner_initial inner)(product_member_count geometry))(map(product_final_result base geometry)members)
   (repeat(FloatingType Binary32)(product_member_count geometry))
   (scoped_product_region(base+2)%nat(product_member_applications base geometry description)))
   (fold_right RegionDo(RegionEnd ReturnExit[])(map(product_member_store base geometry description)members)))
  (rectangular_prefix(dense_output_grid description)++product_generated_prefix base geometry description).
Definition product_index_setup_instructionb instruction:=match instruction with
 |ScalarInstruction _ operation _=>scalar_type_eqb(scalar_result operation)Index|_=>false end.
Definition product_root_controls_check argument_ids description:=
 let grid:=dense_output_grid description in let inner:=dense_output_inner description in
 let root_ids:=argument_ids++runtime_prefix_result_ids(rectangular_prefix grid)in
 forallb(fun id=>existsb(Nat.eqb id)root_ids)
  [dense_inner_lower inner;dense_inner_upper inner;dense_inner_step inner;dense_inner_initial inner]&&
 forallb product_index_setup_instructionb(rectangular_setup(rectangular_row grid)).
Record checked_register_product_region argument_ids base geometry original candidate := {
 product_source_description:dense_output_source;
 product_source_derived:derive_dense_output_source original=Some product_source_description;
 product_geometry_checked:register_product_geometry_check geometry=true;
 product_root_controls_checked:product_root_controls_check argument_ids product_source_description=true;
 product_source_indices:Kcert.Analyses.staging.DenseSourceIndices.dense_source_indices;
 product_source_indices_derived:derive_dense_output_indices product_source_description=Some product_source_indices;
 product_candidate_shape:candidate=register_product_source_region base geometry product_source_description
}.
Definition certify_register_product_region argument_ids base geometry original candidate:
 option(checked_register_product_region argument_ids base geometry original candidate).
Proof.
 destruct(derive_dense_output_source original)as[description|]eqn:Source;[|exact None].
 destruct(register_product_geometry_check geometry)eqn:Geometry;[|exact None].
 destruct(product_root_controls_check argument_ids description)eqn:Controls;[|exact None].
 destruct(derive_dense_output_indices description)as[indices|]eqn:Indices;[|exact None].
 destruct(structured_region_equalb candidate(register_product_source_region base geometry description))eqn:Shape;[|exact None].
 exact(Some{|product_source_description:=description;product_source_derived:=Source;product_geometry_checked:=Geometry;
  product_root_controls_checked:=Controls;product_source_indices:=indices;product_source_indices_derived:=Indices;
  product_candidate_shape:=proj1(structured_region_equalb_spec _ _)Shape|}).
Defined.
