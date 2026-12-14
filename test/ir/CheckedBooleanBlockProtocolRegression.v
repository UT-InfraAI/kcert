(** The finite generic pre-phase constructor accepts the actual decoded AWQ proposal. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar StructuredIR NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.target Require Import Barrier.
From Kcert.Analyses Require Import contextual.ContextualAdmission halfdot.HalfDotForm execution.StructuredInputReadEvents.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Analyses Require Import halfdot.ParallelHalfDotRewrite.
From Kcert.Test.ir Require Import ParallelHalfDotRewriteRegression.
From Kcert.Analyses Require Import contextual.ContextualValuePrefix.
From Kcert.Test.ir Require Import AWQPostEntry AWQLocalPublicationEntry.
Import ListNotations.
Fixpoint skip_actual_region instructions region:=match instructions,region with
 |0%nat,_=>Some region|S n,RegionDo _ following=>skip_actual_region n following|_,_=>None end.
Fixpoint focus_actual_for path region:=match path with
 |[]=>Some region
 |position::rest=>match skip_actual_region position region with
  |Some(RegionDo(ForInstruction _ _ _ _ _ _ _ _ body)_)=>focus_actual_for rest body|_=>None end end.
Definition original_awq_body:=match decode_normalized_module Index64 awq_input_module with
 |Some {|decoded_module_items:=[DecodedGpuItem {|decoded_gpu_functions:=[function]|}]|}=>decoded_body(decoded_function_region function)
 |_=>RegionEnd ReturnExit[]end.
Definition original_awq_dot_body:=match focus_actual_for[13%nat;2%nat;8%nat]original_awq_body with Some body=>body|None=>RegionEnd YieldExit[]end.
Definition original_awq_operand_prefix:=match describe_half_dot_body 33 original_awq_dot_body with Some form=>half_dot_prefix form|None=>[]end.
Definition actual_awq_boolean_syntax:boolean_block_protocol_syntax:={|
 protocol_setup:=awq_local_setup_prefix;protocol_partial_view_id:=60;protocol_flag_view_id:=61;protocol_tid_id:=62;
 protocol_upper_id:=5;protocol_stride_id:=63;protocol_induction_id:=32;protocol_partial_argument:=33;protocol_validity_argument:=66;
 protocol_partial_initial:=19;protocol_validity_initial:=64;protocol_partial_result:=73;protocol_validity_result:=74;protocol_flag_word_result:=75;
 protocol_local_body:=awq_local_body;protocol_barrier:={|barrier_site:=60%N;barrier_operand_types:=[];barrier_result_types:=[];barrier_properties:=[]|};
 protocol_post:=awq_postbarrier_suffix|}.
Definition actual_awq_boolean_protocol_checked:=certify_boolean_block_protocol Index64(launch_context_scope awq_parallel_shape)
 (certify_contextual_value_instruction Index64 awq_parallel_shape)awq_parallel_initial_facts awq_parallel_body original_awq_operand_prefix actual_awq_boolean_syntax.
Example immutable_original_operand_prefix_is_found:length original_awq_operand_prefix=19%nat.
Proof. vm_compute;reflexivity. Qed.
Example shared_constructor_accepts_actual_awq_prephase:
 match actual_awq_boolean_protocol_checked with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example shared_constructor_refuses_stale_candidate_ast:
 match certify_boolean_block_protocol Index64(launch_context_scope awq_parallel_shape)(certify_contextual_value_instruction Index64 awq_parallel_shape)
 awq_parallel_initial_facts(RegionEnd ReturnExit[])original_awq_operand_prefix actual_awq_boolean_syntax with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example shared_constructor_refuses_missing_owned_initial_facts:
 match certify_boolean_block_protocol Index64(launch_context_scope awq_parallel_shape)(certify_contextual_value_instruction Index64 awq_parallel_shape)
 []awq_parallel_body original_awq_operand_prefix actual_awq_boolean_syntax with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example shared_constructor_refuses_wrong_original_operand_scope:
 match certify_boolean_block_protocol Index64(launch_context_scope awq_parallel_shape)(certify_contextual_value_instruction Index64 awq_parallel_shape)
 awq_parallel_initial_facts awq_parallel_body[]actual_awq_boolean_syntax with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
