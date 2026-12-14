From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding FloatingCompute FloatingOps StructuredIR SequenceAdmission.
From Kcert.Analyses Require Import rewrite.AdmittedReplacementPath.
From Kcert.Forms.loop_tile_ordered Require Import Decoded.
From Kcert.Forms.loop_tile_serial Require Import Extension.
Import ListNotations.
Open Scope Z_scope.
Definition serial_tile_facts:admission_facts:=
 [(0%nat,AdmissionIndex 0 1);(1%nat,AdmissionIndex 0 38);(2%nat,AdmissionIndex 1 2);
 (3%nat,AdmissionFloating Binary32);(4%nat,AdmissionFloating Binary32);(5%nat,AdmissionFloating Binary32)].
Definition serial_fma_body:=RegionDo(FloatingInstruction 9(FloatFMA Binary32 NearestEven)[3;4;7]%nat)(RegionEnd YieldExit[9]%nat).
Definition serial_muladd_body:=RegionDo(FloatingInstruction 9(FloatBinary Binary32 NearestEven ComputeMultiply)[3;4]%nat)
 (RegionDo(FloatingInstruction 11(FloatBinary Binary32 NearestEven ComputeAdd)[7;9]%nat)(RegionEnd YieldExit[11]%nat)).
Definition serial_tile_loop body:=ForInstruction 0 1 2 6[7]%nat[5]%nat[8]%nat[FloatingType Binary32]body.
Definition serial_tile_rewritten body width stride:=ordered_tile_runtime_instruction 100 width stride(serial_tile_loop body).
Definition serial_tile_local_accepted body fresh width stride candidate:=
 match serial_tile_local_checker Index64 fresh width stride serial_tile_facts(serial_tile_loop body)candidate with Some _=>true|None=>false end.
Definition serial_tile_case body width stride:=match serial_tile_rewritten body width stride with
 Some candidate=>serial_tile_local_accepted body 100(Z.to_nat width)stride candidate|None=>false end.
Example fma_serial_tile_accepted:serial_tile_case serial_fma_body 4 1=true.
Proof. vm_compute;reflexivity. Qed.
Example separate_muladd_serial_tile_accepted:serial_tile_case serial_muladd_body 4 1=true.
Proof. vm_compute;reflexivity. Qed.
Example serial_tile_refuses_width_and_stride:
 map(fun '(width,stride)=>serial_tile_case serial_fma_body width stride)[(0,1);(1,1);(65,1);(4,0);(4,2)]=repeat false 5.
Proof. vm_compute;reflexivity. Qed.
Example serial_tile_refuses_unmodified_candidate:
 serial_tile_local_accepted serial_fma_body 100 4 1(serial_tile_loop serial_fma_body)=false.
Proof. vm_compute;reflexivity. Qed.
Example serial_tile_refuses_changed_arithmetic:
 match serial_tile_rewritten serial_muladd_body 4 1 with Some candidate=>
 serial_tile_local_accepted serial_fma_body 100 4 1 candidate|None=>true end=false.
Proof. vm_compute;reflexivity. Qed.
Example serial_tile_refuses_captured_generated_id:
 match serial_tile_rewritten serial_fma_body 4 1 with Some candidate=>
 serial_tile_local_accepted serial_fma_body 5 4 1 candidate|None=>true end=false.
Proof. vm_compute;reflexivity. Qed.
Definition serial_nested_source body:=RegionDo(ForInstruction 0 1 2 12[][][][]
 (RegionDo(serial_tile_loop body)(RegionEnd YieldExit[])))(RegionEnd ReturnExit[]).
Definition serial_nested_candidate body:=match serial_tile_rewritten body 4 1 with Some candidate=>
 RegionDo(ForInstruction 0 1 2 12[][][][](RegionDo candidate(RegionEnd YieldExit[])))(RegionEnd ReturnExit[])
 |None=>RegionEnd ReturnExit[]end.
Definition serial_nested_accepted body path:=match certify_admitted_replacement_path Index64(fun _=>True)
 (serial_tile_primitive_checker Index64)(serial_tile_local_checker Index64 100 4 1)
 ReturnExit serial_tile_facts []path(serial_nested_source body)(serial_nested_candidate body)with Some _=>true|None=>false end.
Example nested_void_loop_fma_accepted:serial_nested_accepted serial_fma_body[0;0]%nat=true.
Proof. vm_compute;reflexivity. Qed.
Example nested_void_loop_muladd_accepted:serial_nested_accepted serial_muladd_body[0;0]%nat=true.
Proof. vm_compute;reflexivity. Qed.
Example wrong_site_refused:map(serial_nested_accepted serial_fma_body)[[];[1];[0;1]]%nat=repeat false 3.
Proof. vm_compute;reflexivity. Qed.
Definition carried_ancestor body:=RegionDo(ForInstruction 0 1 2 12[13]%nat[5]%nat[14]%nat[FloatingType Binary32]
 (RegionDo(serial_tile_loop body)(RegionEnd YieldExit[13]%nat)))(RegionEnd ReturnExit[]).
Definition carried_ancestor_candidate body:=match serial_tile_rewritten body 4 1 with Some candidate=>
 RegionDo(ForInstruction 0 1 2 12[13]%nat[5]%nat[14]%nat[FloatingType Binary32]
 (RegionDo candidate(RegionEnd YieldExit[13]%nat)))(RegionEnd ReturnExit[])|None=>RegionEnd ReturnExit[]end.
Example carried_ancestor_explicitly_refuses:match certify_admitted_replacement_path Index64(fun _=>True)
 (serial_tile_primitive_checker Index64)(serial_tile_local_checker Index64 100 4 1)
 ReturnExit serial_tile_facts [][0;0]%nat(carried_ancestor serial_fma_body)(carried_ancestor_candidate serial_fma_body)
 with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
