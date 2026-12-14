(** Paired loops retain heterogeneous carries and reject invalid control/results. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Analyses Require Import readonly.ReadonlyPairedCarriedLoops scheduling.ParticipantCoarseningCounts.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition pair_test_memory:byte_memory:=fun _=>None.
Definition pair_test_integer:=ScalarBinding(Bits(Integer W32)0).
Definition pair_test_nan:=FloatingBinding(FloatBits Binary16 32341).
Definition pair_test_add:scalar_operation:=
 {|scalar_instruction:=Binary Add;scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W32;scalar_properties:=[]|}.
Definition pair_test_first:runtime_loop_body:=fun _ values memory=>match values with
 |[ScalarBinding value]=>bind_execution(eval_scalar Index64 pair_test_add[value;Bits(Integer W32)1])
 (fun next=>Returned([ScalarBinding next],memory))
 |_=>Unsupported "test carry type"end.
Definition pair_test_second:runtime_loop_body:=fun _ values memory=>Returned(values,memory).
Definition pair_test_run fuel lower upper step:=eval_runtime_for fuel Index64
 [ScalarType(Integer W32);FloatingType Binary16]
 (paired_carried_body 1(runtime_arguments_check Index64[ScalarType(Integer W32)])
 (runtime_arguments_check Index64[FloatingType Binary16])pair_test_first pair_test_second)
 (Bits Index lower)(Bits Index upper)(Bits Index step)[pair_test_integer;pair_test_nan]pair_test_memory.
Example paired_actual_controller_counts_three_steps_and_copies_nan_bits:
 pair_test_run 5 0 3 1=Returned([ScalarBinding(Bits(Integer W32)3);pair_test_nan],pair_test_memory).
Proof. vm_compute;reflexivity. Qed.
Example paired_zero_iteration_retains_both_initial_carries:
 pair_test_run 5 3 0 1=Returned([pair_test_integer;pair_test_nan],pair_test_memory).
Proof. vm_compute;reflexivity. Qed.
Example paired_zero_stride_is_undefined:
 pair_test_run 5 0 3 0=Undefined "nonpositive loop step".
Proof. vm_compute;reflexivity. Qed.
Example paired_insufficient_fuel_remains_exhausted:pair_test_run 1 0 3 1=Exhausted.
Proof. vm_compute;reflexivity. Qed.
Definition pair_test_wrong_first:runtime_loop_body:=fun _ _ memory=>Returned([],memory).
Example paired_first_result_cannot_use_the_second_components_type:
 eval_runtime_for 5 Index64[ScalarType(Integer W32);FloatingType Binary16]
 (paired_carried_body 1(runtime_arguments_check Index64[ScalarType(Integer W32)])
 (runtime_arguments_check Index64[FloatingType Binary16])pair_test_wrong_first pair_test_second)
 (Bits Index 0)(Bits Index 3)(Bits Index 1)[pair_test_integer;pair_test_nan]pair_test_memory=
 Unsupported "region result types or values".
Proof. vm_compute;reflexivity. Qed.
Definition coarsen_test old factor:=match certify_participant_coarsening_counts old factor with
 |Some checked=>Some(coarsened_physical_threads _ _ checked)|None=>None end.
Example two_virtual_members_halve_the_physical_count:coarsen_test 256 2=Some 128.
Proof. vm_compute;reflexivity. Qed.
Example four_virtual_members_have_complete_division:coarsen_test 256 4=Some 64.
Proof. vm_compute;reflexivity. Qed.
Example partial_groups_are_refused:coarsen_test 256 3=None.
Proof. vm_compute;reflexivity. Qed.
Example invalid_factors_and_counts_are_refused:
 [coarsen_test 256 0;coarsen_test 256(-1);coarsen_test 256 1;coarsen_test 0 2]=[None;None;None;None].
Proof. vm_compute;reflexivity. Qed.
Example physical_and_member_coordinates_cover_the_last_virtual_thread:
 coarsened_virtual_thread 2 127 1=255/\
 coarsened_virtual_thread 2 127 1/2=127/\coarsened_virtual_thread 2 127 1 mod 2=1.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example adjacent_output_members_have_one_shared_reduction_lane:
 coarsened_virtual_thread 2 7 0/8=1/\coarsened_virtual_thread 2 7 1/8=1/\
 coarsened_virtual_thread 2 7 0 mod 8=6/\coarsened_virtual_thread 2 7 1 mod 8=7.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example a_nondividing_group_can_give_different_reduction_lanes:
 coarsened_virtual_thread 2 1 0/3=0/\coarsened_virtual_thread 2 1 1/3=1.
Proof. vm_compute;repeat split;reflexivity. Qed.
