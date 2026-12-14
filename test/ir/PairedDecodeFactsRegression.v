(** Static layout facts are source-derived; unsupported facts cause refusal. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue FloatingCompute FloatingOps ExecutionOutcome RuntimeBinding StructuredIR NormalizedInt4Pair NormalizedMacro StaticTypes.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import memory.IndexProvenance affine.EuclideanAffine affine.AffineGpuQueries affine.AffineScalarEvaluation affine.AffineValueRelations correspondence.SourceScalarState correspondence.SourceCaptureTransfer correspondence.SourcePointFacts base.PairedDecodeSite int4.NativeInt4Pair.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope Z_scope.
Definition pair_box:affine_coordinate_box:={|affine_row_cap:=511;affine_column_cap:=0|}.
Definition pair_word:affine_index:={|affine_row:=8;affine_column:=0;affine_constant:=7|}.
Example word_quotient_is_symbolic:affine_exact_divide pair_word 8=Some{|affine_row:=1;affine_column:=0;affine_constant:=0|}.
Proof. vm_compute;reflexivity. Qed.
Example word_remainder_is_constant:affine_exact_remainder pair_word 8=Some(affine_literal 7).
Proof. vm_compute;reflexivity. Qed.
Example unsupported_division_is_refused:affine_exact_divide pair_word 3=None.
Proof. vm_compute;reflexivity. Qed.
Example zero_divisor_is_refused:affine_exact_divide pair_word 0=None.
Proof. vm_compute;reflexivity. Qed.
Definition source_add:scalar_operation:={|scalar_instruction:=Binary Add;scalar_operands:=[Integer W8;Integer W8];scalar_result:=Integer W8;scalar_properties:=[]|}.
Example wrapping_affine_claim_is_refused:checked_affine_scalar Index64 pair_box source_add[affine_literal 255;affine_literal 1]=None.
Proof. vm_compute;reflexivity. Qed.
Example valid_affine_claim_is_accepted:checked_affine_scalar Index64 pair_box source_add[affine_literal 254;affine_literal 1]=Some(affine_literal 255).
Proof. vm_compute;reflexivity. Qed.
Definition pair_shape:launch_shape:={|launch_grid:={|dim_x:=512;dim_y:=1;dim_z:=1|};
 launch_block:={|dim_x:=128;dim_y:=1;dim_z:=1|}|}.
Definition query_instruction result kind:=GpuIdentityInstruction result
 {|identity_kind:=kind;identity_axis:=AxisX;identity_result:=Index;identity_operands:=[];identity_properties:=[]|}[].
Definition index_literal result number:=ScalarInstruction result
 {|scalar_instruction:=Constant number;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}[].
Definition index_binary result operation first second:=ScalarInstruction result
 {|scalar_instruction:=Binary operation;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|}[first;second].
Definition pair_setup: list structured_instruction:=[query_instruction 0 GpuBlockId;query_instruction 1 GpuThreadId;
 index_literal 2 8;index_literal 3 2;index_literal 4 1;index_literal 5 16;index_literal 6 4;
 index_binary 7 Mul 0 2;index_binary 8 Mul 1 3;index_binary 9 RemU 8 2;
 index_binary 10 Add 8 4;index_binary 11 RemU 10 2;
 index_binary 12 Add 7 9;index_binary 13 Add 7 11;
 index_binary 14 DivU 12 2;index_binary 15 DivU 13 2;
 index_binary 16 RemU 9 3;index_binary 17 RemU 11 3;
 index_binary 18 DivU 9 3;index_binary 19 DivU 11 3;
 index_binary 20 Mul 16 5;index_binary 21 Mul 17 5;
 index_binary 22 Mul 18 6;index_binary 23 Mul 19 6;
 index_binary 24 Add 20 22;index_binary 25 Add 21 23].
Definition index_to_word result input:=ScalarInstruction result
 {|scalar_instruction:=Cast IndexCastU;scalar_operands:=[Index];scalar_result:=Integer W32;scalar_properties:=[]|}[input].
Definition pair_capture:=IfInstruction 90[40;41;42;43]%nat[ScalarType Index;ScalarType Index;ScalarType Index;ScalarType Index]
 (fold_right RegionDo(RegionEnd YieldExit[14;15;24;25]%nat)pair_setup)
 (fold_right RegionDo(RegionEnd YieldExit[14;15;24;25]%nat)pair_setup).
Definition pair_body:=RegionDo pair_capture(RegionDo(index_to_word 44 42)
 (RegionDo(index_to_word 45 43)(RegionDo(index_literal 46 0)(RegionEnd ReturnExit[])))).
Definition pair_facts thread:=certify_source_scalar_point Index64 pair_shape thread[3%nat]pair_body.
Definition pair_checks thread:=match pair_facts thread with
 |Some checked=>let state:=point_output _ _ _ _ _ _ checked in
 typed_affine_equalb(source_affine state)40 41&&typed_affine_bit_pairb(source_case_box pair_shape)(source_affine state)44 45
 |None=>false end.
Example capture_keeps_symbolic_word_and_exact_bit_positions:pair_checks 0=true.
Proof. vm_compute;reflexivity. Qed.
Example all_thread_cases_pass_static_layout_checks:check_source_thread_cases pair_shape pair_checks=true.
Proof. vm_compute;reflexivity. Qed.
Example wrong_bit_order_is_refused:match pair_facts 0 with Some checked=>
 typed_affine_bit_pairb(source_case_box pair_shape)(source_affine(point_output _ _ _ _ _ _ checked))45 44|None=>true end=false.
Proof. vm_compute;reflexivity. Qed.
Example unknown_source_position_is_refused:match certify_source_scalar_point Index64 pair_shape 0[9%nat]pair_body with
 |Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Open Scope nat_scope.
Definition decode_pair:normalized_int4_pair:={|int4_pair_low_source:=0;int4_pair_high_source:=1;
 int4_pair_low_result:=5;int4_pair_high_result:=6;int4_pair_word:=2;int4_pair_zero:=3;int4_pair_shift:=4;int4_pair_fresh_base:=7|}.
Definition int4_fixture_types:type_environment:=fun id=>if Nat.ltb id 5 then Some(ScalarType(Integer W32))else None.
Example paired_reference_is_two_original_conversions:match decode_normalized_macro Index64 int4_fixture_types(NormalizedInt4PairMacro decode_pair)with
 |Some([FloatingInstruction 5 _[0];FloatingInstruction 6 _[1]],_)=>true|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example missing_native_inputs_are_refused:decode_normalized_macro Index64(fun id=>if Nat.ltb id 2 then Some(ScalarType(Integer W32))else None)
 (NormalizedInt4PairMacro decode_pair)=None.
Proof. vm_compute;reflexivity. Qed.
Example native_emission_waits_for_context_validation:normalized_print_macro true(NormalizedInt4PairMacro decode_pair)=None.
Proof. reflexivity. Qed.

Definition word_literal result number:=ScalarInstruction result
 {|scalar_instruction:=Constant number;scalar_operands:=[];scalar_result:=Integer W32;scalar_properties:=[]|}[].
Definition word_binary result code first second:=ScalarInstruction result
 {|scalar_instruction:=Binary code;scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W32;scalar_properties:=[]|}[first;second].
Definition decode_lane base word zero shift:=
 [word_binary base ShiftRightU word shift;word_binary(S base)ShiftRightU zero shift;
 word_binary(base+2)And base 48;word_binary(base+3)And(S base)48;word_binary(base+4)Sub(base+2)(base+3)].
Definition decode_setup mask (wrong_address changed_memory:bool):=
 [pair_capture;index_to_word 44 42;index_to_word 45 43;word_literal 48 mask;
 LoadInstruction 50 110[40];LoadInstruction 51 111[40];
 LoadInstruction 52 110[if wrong_address then 99 else 41];LoadInstruction 53 111[41]]++
 (if changed_memory then [StoreInstruction 111 50[40]]else[])++decode_lane 60 50 51 44++decode_lane 70 52 53 45.
Definition decode_casts:=RegionDo(FloatingInstruction 80(FloatFromInteger true W32 Binary16 NearestEven)[64])
 (RegionDo(FloatingInstruction 81(FloatFromInteger true W32 Binary16 NearestEven)[74])(RegionEnd ReturnExit[])).
Definition decode_body mask wrong_address changed_memory:=fold_right RegionDo decode_casts(decode_setup mask wrong_address changed_memory).
Definition actual_decode_pair:normalized_int4_pair:={|int4_pair_low_source:=64;int4_pair_high_source:=74;
 int4_pair_low_result:=80;int4_pair_high_result:=81;int4_pair_word:=50;int4_pair_zero:=51;int4_pair_shift:=44;int4_pair_fresh_base:=90|}.
Definition decode_check mask wrong_address changed_memory packet:=int4_site_checkedb Index64 pair_shape
 [List.length(decode_setup mask wrong_address changed_memory)](decode_body mask wrong_address changed_memory)packet.
Example all_source_decode_layouts_are_accepted:decode_check 15 false false actual_decode_pair=true.
Proof. vm_compute;reflexivity. Qed.
Example wrong_source_mask_is_refused:decode_check 7 false false actual_decode_pair=false.
Proof. vm_compute;reflexivity. Qed.
Example different_word_address_is_refused:decode_check 15 true false actual_decode_pair=false.
Proof. vm_compute;reflexivity. Qed.
Example possible_write_invalidates_load_provenance:decode_check 15 false true actual_decode_pair=false.
Proof. vm_compute;reflexivity. Qed.
Definition forged_decode_pair:normalized_int4_pair:={|int4_pair_low_source:=64;int4_pair_high_source:=74;
 int4_pair_low_result:=80;int4_pair_high_result:=81;int4_pair_word:=52;int4_pair_zero:=51;int4_pair_shift:=44;int4_pair_fresh_base:=90|}.
Example changed_native_operand_is_refused:decode_check 15 false false forged_decode_pair=false.
Proof. vm_compute;reflexivity. Qed.
Example packed_decode_requires_existing_packed_target_capability:normalized_print_int4_pair false actual_decode_pair=None.
Proof. reflexivity. Qed.

Definition renamed_query_setup:=[index_literal 1000 1;query_instruction 100 GpuBlockId;index_binary 0 Mul 100 1000]++tl pair_setup.
Definition renamed_pair_capture:=IfInstruction 90[40;41;42;43][ScalarType Index;ScalarType Index;ScalarType Index;ScalarType Index]
 (fold_right RegionDo(RegionEnd YieldExit[14;15;24;25])pair_setup)
 (fold_right RegionDo(RegionEnd YieldExit[14;15;24;25])renamed_query_setup).
Definition renamed_decode_setup:=renamed_pair_capture::tl(decode_setup 15 false false).
Example branch_local_query_names_do_not_block_decode:int4_site_checkedb Index64 pair_shape
 [List.length renamed_decode_setup](fold_right RegionDo decode_casts renamed_decode_setup)actual_decode_pair=true.
Proof. vm_compute;reflexivity. Qed.
Definition mismatched_pair_capture:=IfInstruction 90[40;41;42;43][ScalarType Index;ScalarType Index;ScalarType Index;ScalarType Index]
 (fold_right RegionDo(RegionEnd YieldExit[14;15;24;25])pair_setup)
 (fold_right RegionDo(RegionEnd YieldExit[14;15;25;24])renamed_query_setup).
Definition mismatched_decode_setup:=mismatched_pair_capture::tl(decode_setup 15 false false).
Example disagreeing_branch_exports_are_refused:int4_site_checkedb Index64 pair_shape
 [List.length mismatched_decode_setup](fold_right RegionDo decode_casts mismatched_decode_setup)actual_decode_pair=false.
Proof. vm_compute;reflexivity. Qed.
