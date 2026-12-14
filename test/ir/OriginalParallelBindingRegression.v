(** Focused formal checks use the actual production-shaped source. The complete
    dependent constructor is also tested after proof-preserving extraction. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding StructuredIR NormalizedDeclarations ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Framework Require Import OwnedSourcePreparation SourceFamily.
From Kcert.Analyses Require Import halfdot.ParallelHalfDotRewrite prefix.PurePrefix.
From Kcert.Test.ir Require Import NestedHalfDotContextInitializationRegression.
From Kcert.Analyses Require Import correspondence.OriginalParallelPostfixChecks.
From Kcert.Core Require Import OriginalParallelProposalSchema.
From Kcert.Test.ir Require Import OriginalParallelExecutableFixture.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Local Notation pd_source := (pd_source (product_cap:=ProductCap128)).
Definition production_shape:launch_shape:={|launch_grid:={|dim_x:=16;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=32;dim_y:=1;dim_z:=1|}|}.
Definition production_proposal:=pd_source 32 16 1[13%nat;2%nat;8%nat]awq_input_module.
Example production_shaped_original_rewrite_exists:match production_proposal with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example production_shaped_original_owned_plan_decodes:
 match production_proposal with Some source=>match certify_owned_source_preparation awq_target source awq_selector production_shape with Some _=>true|None=>false end|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example fixed_request_recovers_path_and_lanes:
 decode_original_parallel_parameters[13%nat;2%nat;8%nat](original_parallel_parameters[13%nat;2%nat;8%nat]32)=Some 32.
Proof. vm_compute;reflexivity. Qed.
Example fixed_request_refuses_changed_source_path:
 decode_original_parallel_parameters[13%nat;2%nat;8%nat](original_parallel_parameters[13%nat;2%nat;7%nat]32)=None.
Proof. vm_compute;reflexivity. Qed.
Example fixed_request_refuses_extra_lane_argument:
 decode_original_parallel_parameters[13%nat;2%nat;8%nat]{|parameter_sites:=[13%nat;2%nat;8%nat];parameter_integers:=[32;64];parameter_strings:=[]|}=None.
Proof. vm_compute;reflexivity. Qed.
Example fixed_request_refuses_unmodeled_strings:
 decode_original_parallel_parameters[13%nat;2%nat;8%nat]{|parameter_sites:=[13%nat;2%nat;8%nat];parameter_integers:=[32];parameter_strings:=["unsafe"]|}=None.
Proof. vm_compute;reflexivity. Qed.
Definition simple_writer:=[ScalarInstruction 59{|scalar_instruction:=Binary Add;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[OverflowFlags false false]|}[22%nat;23%nat]].
Example scalar_writer_tail_accepts_existing_half:
 match certify_scalar_store_following simple_writer 58 4[59%nat]with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example scalar_writer_tail_refuses_half_redefinition:
 certify_scalar_store_following[ScalarInstruction 58{|scalar_instruction:=Binary Add;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[OverflowFlags false false]|}[22%nat;23%nat]]58 4[59%nat]=None.
Proof. vm_compute;reflexivity. Qed.
Example scalar_writer_tail_refuses_extra_memory_effect:
 certify_scalar_store_following[StoreInstruction 4 58[59%nat]]58 4[59%nat]=None.
Proof. vm_compute;reflexivity. Qed.
Definition empty_env:runtime_environment:=fun _=>None.
Example terminal_outer_branch_really_finishes_in_two_steps:
 run_thread_steps 2 Index64 {|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;config_alignment:=fun _=>1;config_hardware:=HardwareArithmetic.fp32_witness_hardware|}(LogicalContext {|context_block:=0;context_thread:=0|})
 (ThreadRunning YieldExit[](RegionEnd YieldExit[])empty_env(terminal_void_branch_continuation empty_env))(fun _=>None)=
 Returned(ThreadFinished,(fun _=>None)).
Proof. vm_compute;reflexivity. Qed.

Example actual_full_original_based_constructor_accepts_32_lanes:actual_parallel_acceptsb 32=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_full_original_based_constructor_accepts_one_lane:actual_parallel_acceptsb 1=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_full_original_based_constructor_accepts_two_lanes:actual_parallel_acceptsb 2=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_full_original_based_constructor_refuses_zero:actual_parallel_acceptsb 0=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_full_original_based_constructor_refuses_negative:actual_parallel_acceptsb(-1)=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_full_original_based_constructor_refuses_target_thread_overrun:actual_parallel_acceptsb 2048=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_full_original_based_constructor_retains_contract_and_roles:
 actual_parallel_static_summary=Some(1,16,256,[60%nat;61%nat;62%nat;32%nat;33%nat;66%nat;5%nat;63%nat],[(60%nat,[32]);(61%nat,[32])]).
Proof. vm_compute;reflexivity. Qed.
