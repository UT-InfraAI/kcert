(** Source-position checks for raw INT4-to-FP32 packing. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue FloatingCompute FloatingOps RuntimeBinding StructuredIR NormalizedInt4RawPair.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses.int4 Require Import RawInt4Site PackedInt4Raw NativeRawInt4.
Import ListNotations.
Open Scope nat_scope.
Definition raw_literal result ty number := ScalarInstruction result
 {|scalar_instruction:=Constant number;scalar_operands:=[];scalar_result:=ty;scalar_properties:=[]|} [].
Definition raw_binary result code first second := ScalarInstruction result
 {|scalar_instruction:=Binary code;scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W32;scalar_properties:=[]|} [first;second].
Definition raw_fixture_shape : launch_shape :=
 {|launch_grid:={|dim_x:=1;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=32;dim_y:=1;dim_z:=1|}|}.
Definition raw_fixture_prefix mask shift other_address :=
 [raw_literal 0 Index 0;raw_literal 1 Index other_address;
  raw_literal 2 (Integer W32) mask;raw_literal 3 (Integer W32) shift;
  raw_literal 4 (Integer W32) (shift+16);
  LoadInstruction 5 100 [0];LoadInstruction 6 100 [1];
  raw_binary 7 ShiftRightU 5 3;raw_binary 8 And 7 2;
  raw_binary 9 ShiftRightU 6 4;raw_binary 10 And 9 2].
Definition raw_fixture_body mask shift other_address := fold_right RegionDo
 (RegionDo (FloatingInstruction 11 (FloatFromInteger true W32 Binary32 NearestEven) [8])
 (RegionDo (FloatingInstruction 12 (FloatFromInteger true W32 Binary32 NearestEven) [10]) (RegionEnd ReturnExit [])))
 (raw_fixture_prefix mask shift other_address).
Definition raw_fixture_packet : normalized_int4_raw_pair :=
 {|raw_int4_low_source:=8;raw_int4_high_source:=10;raw_int4_low_result:=11;raw_int4_high_result:=12;
 raw_int4_word:=5;raw_int4_shift:=3;raw_int4_fresh_base:=101|}.
Definition raw_fixture_checked mask shift other_address :=
 raw_int4_site_checkedb Index64 raw_fixture_shape [11] (raw_fixture_body mask shift other_address) raw_fixture_packet.
Example raw_low_and_high_nibbles_are_accepted : raw_fixture_checked 15 0 0=true.
Proof. vm_compute;reflexivity. Qed.
Example a_second_bit_slice_is_accepted : raw_fixture_checked 15 12 0=true.
Proof. vm_compute;reflexivity. Qed.
Example a_wrong_mask_is_refused : raw_fixture_checked 7 0 0=false.
Proof. vm_compute;reflexivity. Qed.
Example a_shift_outside_the_pair_range_is_refused : raw_fixture_checked 15 16 0=false.
Proof. vm_compute;reflexivity. Qed.
Example a_different_weight_address_is_refused : raw_fixture_checked 15 0 1=false.
Proof. vm_compute;reflexivity. Qed.
Example all_bits_decode_to_exact_fp32_values :
 raw_int4_float_result 4294967295 12=Some (1097859072,1097859072)%Z.
Proof. vm_compute;reflexivity. Qed.
Print Assumptions raw_int4_float_exact.
Print Assumptions native_raw_int4_matches_source.
Print Assumptions checked_raw_int4_native_matches_source.
