(** The fusion adapter reads the current coarsened source and rejects changes
    to its conditions, loop effects, arities, and phase structure. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Analyses Require Import coarsen.CoarsenedPhaseProgram coarsen.CoarsenedLaunch affine.LaunchDimensionConstants execution.StructuredInstructionChain.
From Kcert.Analyses Require Import fusion.FusedSourceDecode fusion.FusedSourceCompletion.
Import ListNotations.
Open Scope nat_scope.
Definition decode_test_shape:launch_shape :=
 {|launch_grid:={|dim_x:=1;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=4;dim_y:=1;dim_z:=1|}|}.
Definition decode_test_barrier:barrier_operation :=
 {|barrier_site:=7;barrier_operand_types:=[];barrier_result_types:=[];barrier_properties:=[]|}.
Definition decode_test_setup :=
 [ScalarInstruction 0(launch_index_constant 0)[];
 ScalarInstruction 1(launch_index_constant 8)[];
 ScalarInstruction 2(launch_index_constant 1)[];
 ScalarInstruction 5{|scalar_instruction:=Constant 1;scalar_operands:=[];scalar_result:=Integer W32;scalar_properties:=[]|}[]].
Definition decode_test_body := RegionDo
 (ScalarInstruction 7{|scalar_instruction:=Binary Add;scalar_operands:=[Integer W32;Integer W32];
 scalar_result:=Integer W32;scalar_properties:=[]|}[4;5])
 (RegionEnd YieldExit[7]).
Definition decode_test_loop body arguments := ForInstruction 0 1 2 3 arguments[5][6][ScalarType(Integer W32)]body.
Definition decode_test_description body arguments:coarsened_phase_source :=
 {|coarsened_phase_setup:=decode_test_setup;
 coarsened_phase_before:=[decode_test_loop body arguments;StoreInstruction 8 6[0]];
 coarsened_phase_barrier:=decode_test_barrier;coarsened_phase_after:=RegionEnd ReturnExit[]|}.
Definition decode_test_source := coarsened_phase_program 2 decode_test_shape 100(decode_test_description decode_test_body[4]).
Definition fusion_source_acceptsb bound source := match certify_fusion_source_phase bound source with Some _=>true|None=>false end.
Example the_current_coarsened_source_decodes:fusion_source_acceptsb 128 decode_test_source=true.
Proof. vm_compute;reflexivity. Qed.
Example generated_coarsening_bindings_are_included_in_the_bound:
 fusion_source_acceptsb 100 decode_test_source=false.
Proof. vm_compute;reflexivity. Qed.
Example a_source_truth_constant_changed_to_false_is_refused:
 fusion_source_acceptsb 128(match decode_test_source with
 |RegionDo _ tail=>RegionDo(ScalarInstruction 100
 {|scalar_instruction:=Constant 0;scalar_operands:=[];scalar_result:=Integer W1;scalar_properties:=[]|}[])tail
 |source=>source end)=false.
Proof. vm_compute;reflexivity. Qed.
Example an_extra_member_is_refused:
 fusion_source_acceptsb 128(coarsened_phase_program 3 decode_test_shape 100(decode_test_description decode_test_body[4]))=false.
Proof. vm_compute;reflexivity. Qed.
Example a_loop_store_is_refused:
 fusion_source_acceptsb 128(coarsened_phase_program 2 decode_test_shape 100
 (decode_test_description(RegionDo(StoreInstruction 8 4[0])decode_test_body)[4]))=false.
Proof. vm_compute;reflexivity. Qed.
Example a_wrong_loop_argument_arity_is_refused:
 fusion_source_acceptsb 128(coarsened_phase_program 2 decode_test_shape 100(decode_test_description decode_test_body[]))=false.
Proof. vm_compute;reflexivity. Qed.
Definition decode_test_first := match decode_test_source with RegionDo _ (RegionDo first _)=>first
 |_=>BarrierInstruction decode_test_barrier[]end.
Example a_changed_inner_condition_is_refused:
 match certify_fusion_member 128 100(match decode_fusion_member decode_test_first with
 |Some member=>private_void_scope 100(fold_right RegionDo
 (RegionDo(private_void_scope 99(fusion_member_inner_region member))(RegionEnd YieldExit[]))
 (fusion_member_outer_setup member))
 |None=>decode_test_first end)with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example a_nonempty_outer_false_branch_is_refused:
 match certify_fusion_member 128 100(match decode_test_first with
 |IfInstruction condition ids types yes _=>IfInstruction condition ids types yes
 (RegionDo(ScalarInstruction 127(launch_index_constant 0)[])(RegionEnd YieldExit[]))
 |other=>other end)with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example the_exact_retained_barrier_and_post_region_are_returned:
 match certify_fusion_source_phase 128 decode_test_source with
 |Some checked=>barrier_site(fusion_phase_barrier(checked_fusion_phase _ _ checked))=7%N/\
 fusion_phase_after(checked_fusion_phase _ _ checked)=RegionDo
 (coarsened_phase_member 2 decode_test_shape 100 0 decode_test_setup(RegionEnd YieldExit[]))
 (RegionDo(coarsened_phase_member 2 decode_test_shape 100 1 decode_test_setup(RegionEnd YieldExit[]))(RegionEnd ReturnExit[]))
 |None=>False end.
Proof. vm_compute;split;reflexivity. Qed.
Example source_evidence_is_derived_for_every_completed_checked_member:
 forall bound truth instruction(checked:checked_fusion_member bound truth instruction)
 fuel iw cfg context parent memory final,
 LaunchContext.check_execution_context iw context=ExecutionOutcome.Returned tt->
 lookup_scalar parent truth=ExecutionOutcome.Returned(Bits(Integer W1)1%Z)->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction parent memory=
 ExecutionOutcome.Returned(parent,final)->
 let member:=checked_fusion_member_source _ _ _ checked in
 exists outer_fuel inner_fuel loop_fuel outer inner loop_env,
 completed_instruction_chain outer_fuel iw cfg context(fusion_member_outer_setup member)parent memory outer memory/\
 completed_instruction_chain inner_fuel iw cfg context(fusion_member_inner_setup member)outer memory inner memory/\
 eval_instruction_in_context iw cfg context loop_fuel(eval_region_in_context loop_fuel iw cfg context)
 (fusion_member_loop member)inner memory=ExecutionOutcome.Returned(loop_env,memory)/\
 eval_region_in_context loop_fuel iw cfg context YieldExit[](fusion_member_suffix member)loop_env memory=ExecutionOutcome.Returned([],final).
Proof. exact checked_member_source_evaluations. Qed.
