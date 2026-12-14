(** Actual normalized AWQ leader/fallback paths and finite factory refusals. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Strings.String.
From Kcert.Spec.ir Require Import Scalar FloatingOps FloatingCompute RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref LaunchContext.
From Kcert.Spec.problem Require Import InputContract FloatingObservation.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotSourceContextTrace halfdot.LeaderFlags.
From Kcert.Domains.halfdot Require Import LeaderDecodedSyntax.
From Kcert.Analyses Require Import admission.AdmissionCertificate.
From Kcert.Test.ir Require Import AWQPostEntry OriginalOperandCouplingRegression.
From Kcert.Domains.halfdot Require Import CanonicalOutputSyntax.
From Kcert.Domains.halfdot Require Import CanonicalImmutableOutput.
From Kcert.Domains.halfdot Require Import OriginalFallbackOperandIdentity.
Import ListNotations.
Open Scope Z_scope.
Definition output_actual_ids:canonical_output_ids:={|
 output_leader_ids:={|leader_partial_view_id:=60;leader_flag_view_id:=61;leader_index_id:=76;
 leader_sum_carry_id:=77;leader_valid_carry_id:=78;leader_loaded_partial_id:=79;leader_loaded_flag_id:=80;
 leader_next_valid_id:=82;leader_next_sum_id:=81|};
 output_lower_id:=7;output_upper_id:=93;output_stride_id:=8;output_zero_id:=19;output_one_word_id:=65;
 output_leader_result_id:=83;output_leader_flag_id:=84;output_condition_id:=85;
 output_half_id:=58;output_fast_half_id:=91;output_fallback_half_id:=92;output_original_sum_id:=57|}.
Definition output_actual_original:=match awq_leader_branch with
 |RegionDo _(RegionDo _(RegionDo(IfInstruction _ _ _ _(RegionDo original _))_))=>original
 |_=>FloatingInstruction 999 FloatExtend[]end.
Definition output_actual_following:=match awq_leader_branch with
 |RegionDo _(RegionDo _(RegionDo _ following))=>following|_=>RegionEnd YieldExit[]end.
Definition output_actual_checked:=certify_canonical_immutable_output default_admission_rules Index64 operand_parent_facts 256 operand_parameters operand_schema 4
 output_actual_ids output_actual_original output_actual_following awq_leader_branch.
Example actual_awq_output_factory_accepts:match output_actual_checked with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_original_loop_is_literal:match output_actual_original with
 |ForInstruction 7 5 8 32 [33%nat][19%nat][57%nat][FloatingType Binary32]body=>body=match operand_find_source_dot operand_original_body with Some actual=>actual|None=>RegionEnd YieldExit[]end
 |_=>False end.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_output_factory_refuses_missing_input_separation:
 match certify_canonical_immutable_output default_admission_rules Index64 operand_parent_facts 256 operand_parameters
 {|contract_scalars:=[];contract_buffers:=[];contract_separations:=[]|}4 output_actual_ids output_actual_original output_actual_following awq_leader_branch with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_output_factory_refuses_iterator_overrun:
 match certify_canonical_immutable_output default_admission_rules Index64 operand_parent_facts 257 operand_parameters operand_schema 4
 output_actual_ids output_actual_original output_actual_following awq_leader_branch with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_output_factory_refuses_stale_selected_body:
 match certify_canonical_immutable_output default_admission_rules Index64 operand_parent_facts 256 operand_parameters operand_schema 4
 output_actual_ids output_actual_original output_actual_following(RegionEnd YieldExit[])with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Definition output_collision_ids:canonical_output_ids:={|
 output_leader_ids:=output_leader_ids output_actual_ids;output_lower_id:=7;output_upper_id:=93;output_stride_id:=8;
 output_zero_id:=19;output_one_word_id:=65;output_leader_result_id:=51;output_leader_flag_id:=84;output_condition_id:=85;
 output_half_id:=58;output_fast_half_id:=91;output_fallback_half_id:=92;output_original_sum_id:=57|}.
Example actual_awq_output_factory_refuses_source_operand_result_collision:
 match certify_canonical_immutable_output default_admission_rules Index64 operand_parent_facts 256 operand_parameters operand_schema 4
 output_collision_ids output_actual_original output_actual_following(canonical_output_leader output_collision_ids output_actual_original output_actual_following)with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Fixpoint output_word_cells offset(words:list Z)cells:=match words with
 |[]=>cells|word::rest=>output_word_cells(offset+4)rest(write_bytes cells offset(encode_integer LittleEndian Store32 word))end.
Definition output_scratch words:byte_allocation:={|allocation_domain:=WorkgroupDomain 9;allocation_base:=32768;
 allocation_size:=128;allocation_live:=true;allocation_readable:=true;allocation_writable:=true;
 allocation_cells:=output_word_cells 0 words(fun _=>None)|}.
Definition output_scratch_view identity:memref_descriptor:={|view_allocation:=identity;view_element:=Store32;view_space:=WorkgroupSpace;
 view_offset:=0;view_extents:=[32];view_strides:=[1]|}.
Definition output_candidate_memory(count:Z)x initialized partial(flag:bool):byte_memory:=fun id=>
 match id with
 |60%nat=>Some(output_scratch(partial::repeat 0 31))|61%nat=>Some(output_scratch((if flag then 1 else 0)::repeat 1 31))
 |_=>operand_memory x initialized id end.
Definition output_candidate_parent count:runtime_environment:=fun id=>match id with
 |60%nat=>Some(FloatingMemrefBinding Binary32(output_scratch_view 60))|61%nat=>Some(MemrefBinding(output_scratch_view 61))
 |65%nat=>Some(leader_flag_binding true)|93%nat=>Some(ScalarBinding(Bits Index 32))|_=>operand_parent count id end.
Definition output_observed_slot:floating_output_slot:={|output_format:=Binary16;output_allocation:=4;output_offset:=18|}.
Definition output_actual_result count x initialized partial flag:=
 match eval_region_in_context 128 Index64 a100_byte_memory_config operand_context YieldExit[]awq_leader_branch(output_candidate_parent count)
 (output_candidate_memory count x initialized partial flag)with
 |Returned([],memory)=>floating_slot_value LittleEndian memory output_observed_slot|_=>None end.
Definition output_original_result count x initialized:=match eval_region_in_context 128 Index64 a100_byte_memory_config operand_context YieldExit[FloatingType Binary16]
 (canonical_output_fallback output_actual_ids output_actual_original)(operand_parent count)(operand_memory x initialized)with
 |Returned([FloatingBinding(FloatBits Binary16 raw)],_)=>Some raw|_=>None end.
Example actual_zero_count_uses_true_leader_and_stores_positive_zero:output_actual_result 0 operand_x_raw false 0 true=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example actual_true_leader_output_stores_its_sum:output_actual_result 2 operand_x_raw false 1073741824 true=Some 16384.
Proof. vm_compute;reflexivity. Qed.
Definition output_missing_fallback_parent:runtime_environment:=fun id=>if Nat.eqb id 5 then None else output_candidate_parent 2 id.
Example actual_true_path_keeps_missing_original_fallback_lazy:
 match eval_region_in_context 128 Index64 a100_byte_memory_config operand_context YieldExit[]awq_leader_branch output_missing_fallback_parent
 (output_candidate_memory 2 operand_x_raw false 1073741824 true)with
 |Returned([],memory)=>floating_slot_value LittleEndian memory output_observed_slot|_=>None end=Some 16384.
Proof. vm_compute;reflexivity. Qed.
Example actual_false_path_reruns_full_original_from_zero:
 output_actual_result 2 operand_x_raw false 2143289344 false=output_original_result 2 operand_x_raw false /\output_original_result 2 operand_x_raw false<>None.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Example actual_false_path_ignores_arbitrary_leader_sum:
 output_actual_result 2 operand_x_raw false 2143289344 false=output_actual_result 2 operand_x_raw false 0 false.
Proof. vm_compute;reflexivity. Qed.
Example actual_false_path_preserves_preinitialized_output_domain:
 output_actual_result 2 operand_x_raw true 2143289344 false=output_original_result 2 operand_x_raw true /\
 output_actual_result 2 operand_x_raw true 2143289344 false=output_actual_result 2 operand_x_raw false 2143289344 false.
Proof. vm_compute;split;reflexivity. Qed.
Definition output_nan_x index:=if Z.eqb index 0 then 32256 else operand_x_raw index.
Definition output_inf_x index:=if Z.eqb index 0 then 31744 else operand_x_raw index.
Example actual_nan_fallback_stores_original_arithmetic_nan:
 output_actual_result 2 output_nan_x false 2143289344 false=Some 32256 /\output_actual_result 2 output_nan_x false 2143289344 false=output_original_result 2 output_nan_x false.
Proof. vm_compute;split;reflexivity. Qed.
Example actual_infinity_fallback_stores_original_infinity:
 output_actual_result 2 output_inf_x false 2139095040 false=Some 31744 /\output_actual_result 2 output_inf_x false 2139095040 false=output_original_result 2 output_inf_x false.
Proof. vm_compute;split;reflexivity. Qed.
Definition output_large_x(_ : Z):=22536.
Example actual_finite_cap_failure_remains_exact_original:
 output_actual_result 1 output_large_x false 2143289344 false=Some 22536 /\output_actual_result 1 output_large_x false 2143289344 false=output_original_result 1 output_large_x false.
Proof. vm_compute;split;reflexivity. Qed.
Example actual_fallback_operand_collector_keeps_source_prefix_bits:
 match operand_form with
 |Some form=>collect_original_half_dot_operand_prefixes 2 form 64 Index64 a100_byte_memory_config operand_context(operand_parent 2)32 33 0(operand_memory operand_x_raw false)=
 collect_original_half_dot_operand_prefixes 2 form 80 Index64 a100_byte_memory_config operand_context(output_candidate_parent 2)32 33 0(output_candidate_memory 2 operand_x_raw true 2143289344 false)
 |None=>False end.
Proof. vm_compute;reflexivity. Qed.
Example actual_fallback_source_parameter_bound_remains_zero_through_256:
 scalar_lower(hd {|scalar_argument:=99;scalar_lower:=1;scalar_upper:=1|}(contract_scalars operand_schema))=0 /\
 scalar_upper(hd {|scalar_argument:=99;scalar_lower:=1;scalar_upper:=1|}(contract_scalars operand_schema))=256.
Proof. vm_compute;split;reflexivity. Qed.
