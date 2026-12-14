(** Regression for [loop.reindex] (issue #1640): finite local checks of the
    split, coalesce and interchange modes, widths above the [loop.tile_serial]
    cap, refusals, and the assumptions of the three steps and of the
    reordering law. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding FloatingCompute FloatingOps StructuredIR SequenceAdmission.
From Kcert.Analyses Require Import rewrite.AdmittedReplacementPath reindex.IterationPermutation reindex.CoalesceNest
 admission.LaunchAdmission base.ContractArguments reindex.InterchangeNest reindex.InterchangeJoint reindex.InterchangeFootprint
 reindex.EquivReplacement.
From Kcert.Spec.ir Require Import RuntimeTypes.
From Kcert.Spec.machine Require Import ByteEncoding.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Forms.loop_tile_ordered Require Import Decoded.
From Kcert.Forms.loop_tile_serial Require Import Extension.
From Kcert.Forms.loop_reindex Require Import Checked CoalesceChecked InterchangeChecked EquivStep Extension.
Import ListNotations.
Open Scope Z_scope.
Definition reindex_facts:admission_facts:=
 [(0%nat,AdmissionIndex 0 1);(1%nat,AdmissionIndex 0 2049);(2%nat,AdmissionIndex 1 2);
 (3%nat,AdmissionFloating Binary32);(4%nat,AdmissionFloating Binary32);(5%nat,AdmissionFloating Binary32)].
Definition reindex_fma_body:=RegionDo(FloatingInstruction 9(FloatFMA Binary32 NearestEven)[3;4;7]%nat)(RegionEnd YieldExit[9]%nat).
Definition reindex_loop body:=ForInstruction 0 1 2 6[7]%nat[5]%nat[8]%nat[FloatingType Binary32]body.
Definition reindex_rewritten body width stride:=ordered_tile_runtime_instruction 100 width stride(reindex_loop body).
Definition reindex_case body width stride:=match reindex_rewritten body width stride with
 Some candidate=>match reindex_split_local_checker Index64 100(Z.to_nat width)stride reindex_facts(reindex_loop body)candidate with
  Some _=>true|None=>false end|None=>false end.
Definition tile_case body width stride:=match reindex_rewritten body width stride with
 Some candidate=>match serial_tile_local_checker Index64 100(Z.to_nat width)stride reindex_facts(reindex_loop body)candidate with
  Some _=>true|None=>false end|None=>false end.
Example reindex_accepts_wide_groups:map(fun width=>reindex_case reindex_fma_body width 1)[2;64;128;1024]=repeat true 4.
Proof. vm_compute;reflexivity. Qed.
Example tile_serial_keeps_its_cap:map(fun width=>tile_case reindex_fma_body width 1)[64;128]=[true;false].
Proof. vm_compute;reflexivity. Qed.
Example reindex_refuses_width_and_stride:
 map(fun '(width,stride)=>reindex_case reindex_fma_body width stride)[(0,1);(1,1);(4,0);(4,2)]=repeat false 4.
Proof. vm_compute;reflexivity. Qed.
Example reindex_refuses_unmodified_candidate:
 match reindex_split_local_checker Index64 100 128 1 reindex_facts(reindex_loop reindex_fma_body)(reindex_loop reindex_fma_body)with
 Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example interchange_visits_column_major:map(interchange_index 2 3)(seq 0 6)=[0;3;1;4;2;5]%nat.
Proof. reflexivity. Qed.
(** Coalesce: [for i0 < rows { for i1 < B { t = i0 + i1 } }] with lower 0 (id 0), step 1 (id 2). *)
Definition coalesce_facts inner_lower inner_upper:admission_facts:=
 [(0%nat,AdmissionIndex 0 1);(1%nat,AdmissionIndex 0 3);(2%nat,AdmissionIndex 1 2);(3%nat,AdmissionIndex inner_lower inner_upper)].
Definition coalesce_body:=RegionDo(ScalarInstruction 9(index_arithmetic_operation IndexSum)[6;7]%nat)(RegionEnd YieldExit[]).
Definition coalesce_nest:=ForInstruction 0 1 2 6[][][][](RegionDo(ForInstruction 0 3 2 7[][][][]coalesce_body)(RegionEnd YieldExit[])).
Definition coalesce_case facts:=match coalesce_runtime_instruction 100 coalesce_nest with
 Some candidate=>match reindex_coalesce_local_checker Index64 100 facts coalesce_nest candidate with Some _=>true|None=>false end
 |None=>false end.
Example coalesce_accepts_perfect_nest:map(fun '(lo,hi)=>coalesce_case(coalesce_facts lo hi))[(4,5);(8,9)]=[true;true].
Proof. vm_compute;reflexivity. Qed.
(** A runtime-ranged inner extent passes the source check, but the candidate's [divui]/[remui]
    by a non-constant divisor is not admitted, so the step is refused. *)
Example coalesce_refuses_ranged_inner_extent:map(fun '(lo,hi)=>coalesce_case(coalesce_facts lo hi))[(1,9);(2,4)]=[false;false].
Proof. vm_compute;reflexivity. Qed.
Example coalesce_refuses_empty_inner_range:coalesce_case(coalesce_facts 0 5)=false.
Proof. vm_compute;reflexivity. Qed.
Example coalesce_refuses_unmodified_candidate:
 match reindex_coalesce_local_checker Index64 100(coalesce_facts 4 5)coalesce_nest coalesce_nest with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
(** Interchange: [for r < rows { for g < 32 { i = r*32 + g; v = z[i]; out[target] = v } }].
    Parameters: z (id 0), out (id 1), rows (id 2). Facts: lower 0 (id 3), step 1 (id 4),
    the constant 32 (id 5), rows in [0, 3) (id 2). *)
Definition ic_parameters:list(nat*runtime_type):=
 [(0%nat,MemrefType(rank_one_constraints Store32 256));(1%nat,MemrefType(rank_one_constraints Store32 256));(2%nat,ScalarType Index)].
Definition ic_facts:admission_facts:=
 [(0%nat,AdmissionView Store32 256 true false);(1%nat,AdmissionView Store32 256 false true);(2%nat,AdmissionIndex 0 3);
  (3%nat,AdmissionIndex 0 1);(4%nat,AdmissionIndex 1 2);(5%nat,AdmissionIndex 32 33)].
Definition ic_schema separations:input_contract_schema:={|contract_scalars:=[];contract_buffers:=[];contract_separations:=separations|}.
Definition ic_body(load store:nat):=
 RegionDo(ScalarInstruction 8(index_arithmetic_operation IndexProduct)[6;5]%nat)
 (RegionDo(ScalarInstruction 9(index_arithmetic_operation IndexSum)[8;7]%nat)
 (RegionDo(LoadInstruction 10 0[load]%nat)
 (RegionDo(StoreInstruction 1 10[store]%nat)(RegionEnd YieldExit[])))).
Definition ic_nest body:=ForInstruction 3 2 4 6[][][][](RegionDo(ForInstruction 3 5 4 7[][][][]body)(RegionEnd YieldExit[])).
Definition ic_case separations body:=match interchange_runtime_instruction(ic_nest body)with
 Some candidate=>match reindex_interchange_local_checker Index64 ic_parameters(ic_schema separations)100 ic_facts(ic_nest body)candidate with
  Some _=>true|None=>false end|None=>false end.
Example interchange_accepts_separated_row_major:ic_case[(0,1)%nat](ic_body 9 9)=true.
Proof. vm_compute;reflexivity. Qed.
Example interchange_refuses_unseparated_views:ic_case[](ic_body 9 9)=false.
Proof. vm_compute;reflexivity. Qed.
(** Every row stores to out[g]: the row-independent index is not injective. *)
Example interchange_refuses_overwrite:ic_case[(0,1)%nat](ic_body 9 7)=false.
Proof. vm_compute;reflexivity. Qed.
Example interchange_refuses_unmodified_candidate:
 match reindex_interchange_local_checker Index64 ic_parameters(ic_schema[(0,1)%nat])100 ic_facts(ic_nest(ic_body 9 9))(ic_nest(ic_body 9 9))with
 Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Print Assumptions reindex_extension.
Print Assumptions checked_reindex_coalesce_evaluation.
Print Assumptions coalesce_instruction_joint_completion.
Print Assumptions checked_reindex_split_evaluation.
Print Assumptions run_iterations_permutation.
Print Assumptions run_iterations_bijection.
Print Assumptions run_iterations_interchange.
Print Assumptions void_loop_iterations.
Print Assumptions checked_reindex_interchange_joint.
Print Assumptions reindex_interchange_local_checker.
Print Assumptions interchange_instruction_joint.
Print Assumptions interchange_footprint_law.
Print Assumptions interchange_iterations_independent.
Print Assumptions certify_reindex_equiv_step.
