(** Original emitted-source consumers, including distinct exact arithmetic
    sources and actual decoded lane dataflow/property refusals. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingOps FloatingCompute StructuredIR NormalizedStructured NormalizedTypes StaticTypes.
From Kcert.Analyses Require Import staging.DenseOutputSource mapping.SerialRectangularForm.
From Kcert.Test.ir Require Import OriginalShapeProductCompletionRegression RegisterProductExecutionRegression.
From Kcert.Analyses.staging Require Import ProductPhaseAdmission NamedDenseLaneSource.
Import ListNotations.
Open Scope Z_scope.
Fixpoint separate_source_fma fuel region:=match fuel with
 |O=>region
 |S more=>match region with
 |RegionEnd kind values=>RegionEnd kind values
 |RegionDo(FloatingInstruction result(FloatFMA Binary32 mode)[a;b;carry])following=>
  RegionDo(FloatingInstruction 900(FloatBinary Binary32 mode ComputeMultiply)[a;b])
   (RegionDo(FloatingInstruction result(FloatBinary Binary32 mode ComputeAdd)[carry;900%nat])(separate_source_fma more following))
 |RegionDo(ForInstruction lo hi step induction args initial results types body)following=>
  RegionDo(ForInstruction lo hi step induction args initial results types(separate_source_fma more body))(separate_source_fma more following)
 |RegionDo instruction following=>RegionDo instruction(separate_source_fma more following)
 end end.
Definition full_separate_publication_checked:=match decode_normalized_body Index64 full_product_environment KernelTerminator[]full_product_body with
 |Some source=>match derive_dense_output_source(separate_source_fma 100 source)with
 |Some description=>match certify_product_phase_source Index64 rp_config full_product_shape(full_product_schema 0)
  (combine(map fst full_product_parameters)full_product_types)1000 full_product_geometry description with Some _=>true|None=>false end
 |None=>false end|None=>false end.
Example actual_original_geometry_separate_mul_add_publication_plans:full_separate_publication_checked=true.
Proof. vm_compute;reflexivity. Qed.
Definition alter_lane_instruction(mode:bool)instruction:=match instruction with
 |ScalarInstruction result operation operands=>
  if Nat.eqb result 17 then
    if mode then ScalarInstruction result operation[12%nat;13%nat]else instruction
  else if Nat.eqb result 21 then
    if mode then instruction else ScalarInstruction result
     {|scalar_instruction:=scalar_instruction operation;scalar_operands:=scalar_operands operation;
       scalar_result:=scalar_result operation;scalar_properties:=[OverflowFlags true false]|}operands
  else instruction
 |_=>instruction end.
Definition alter_lane_source mode description:=
 let grid:=dense_output_grid description in
 {|dense_output_grid:={|rectangular_prefix:=map(alter_lane_instruction mode)(rectangular_prefix grid);
 rectangular_lower:=rectangular_lower grid;rectangular_rows:=rectangular_rows grid;rectangular_step:=rectangular_step grid;
 rectangular_row_induction:=rectangular_row_induction grid;rectangular_row:=rectangular_row grid|};
 dense_output_inner:=dense_output_inner description|}.
Definition lane_refusal_checked mode:=match decode_normalized_body Index64 full_product_environment KernelTerminator[]full_product_body with
 |Some source=>match derive_dense_output_source source with
 |Some description=>match certify_named_dense_lane_source Index64(alter_lane_source mode description)full_product_shape with
  Some _=>true|None=>false end
 |None=>false end|None=>false end.
Example changed_actual_block_quotient_operand_refused:lane_refusal_checked true=false.
Proof. vm_compute;reflexivity. Qed.
Example requested_actual_overflow_property_refused:lane_refusal_checked false=false.
Proof. vm_compute;reflexivity. Qed.
