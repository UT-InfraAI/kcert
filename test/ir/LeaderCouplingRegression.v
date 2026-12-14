From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics StructuredIR RuntimeBinding RuntimeMemory FloatingOps FloatingCompute FloatingNumericalBudget ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AccessEvents.
From Kcert.Spec.target Require Import Visibility.
From Kcert.Spec.numerics Require Import HalfDotScalar HalfDotGuards FloatingUnits HalfDotRuntimeGuards.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotExecution halfdot.HalfDotFoldExecution halfdot.HalfDotNumericalTrace base.RoundedReductionTree publication.BlockWordPublication.
From Kcert.Analyses.numerics Require Import FloatingReductionHeadroom.
From Kcert.Analyses Require Import halfdot.FP32LocalTrace.
From Kcert.Analyses.numerics Require Import FP32LocalArithmetic.
From Kcert.Test.ir Require Import FP32LocalRegression.
From Kcert.Analyses Require Import halfdot.ActualLaneIndices.
From Kcert.Analyses Require Import halfdot.ImmutablePartitionCorrespondence.
From Kcert.Analyses Require Import halfdot.ActualHalfProductPartition.
From Kcert.Test.ir Require Import LocalPartitionRegression.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import halfdot.LeaderFlags.
From Kcert.Analyses.numerics Require Import LeaderPartialArithmetic.
From Kcert.Domains.halfdot Require Import PublishedLeaderReads.
From Kcert.Domains.halfdot Require Import PublishedLeaderFold.
From Kcert.Analyses.numerics Require Import ActualLeaderCoupling.
From Kcert.Domains.halfdot Require Import LeaderExactFallback.
From Kcert.Numerics.output Require Import ActualPublishedOutput.
From Kcert.Analyses.numerics Require Import FP32LocalGuards ActualHalfProductPartitionNumerics.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Local Notation LocalFP32Step := (LocalFP32Step (product_cap:=ProductCap128)).
Local Notation actual_complete_collective_leader_tree := (actual_complete_collective_leader_tree (product_cap:=ProductCap128)).
Local Notation actual_complete_published_leader_output := (actual_complete_published_leader_output (product_cap:=ProductCap128)).
Local Notation actual_local_published_trace := (actual_local_published_trace (product_cap:=ProductCap128)).
Example leader_flag_unsigned_extend_true : eval_scalar Index64 leader_flag_extend_operation[guarded_dot_flag_value true]=Returned(Bits(Integer W32)1).
Proof. apply leader_flag_extend_exact. Qed.
Example leader_flag_unsigned_extend_false : eval_scalar Index32 leader_flag_extend_operation[guarded_dot_flag_value false]=Returned(Bits(Integer W32)0).
Proof. apply leader_flag_extend_exact. Qed.
Example leader_flag_signed_extend_would_be_wrong :
 eval_scalar Index64{|scalar_instruction:=Cast ExtendS;scalar_operands:=[Integer W1];scalar_result:=Integer W32;scalar_properties:=[]|}
 [guarded_dot_flag_value true]=Returned(Bits(Integer W32)4294967295).
Proof. vm_compute;reflexivity. Qed.
Example leader_all_true_flags : leader_flag_fold Index64 true[true;true;true;true]true.
Proof. repeat(eapply LeaderFlagStep;[apply leader_flag_and_exact|]);constructor. Qed.
Example leader_failed_lane_is_collectively_false : leader_flag_fold Index64 true[true;false;true;true]false.
Proof. repeat(eapply LeaderFlagStep;[apply leader_flag_and_exact|]);constructor. Qed.
Example leader_empty_flags_keep_true : leader_flag_fold Index64 true[]true.
Proof. constructor. Qed.
Example leader_false_cannot_be_repaired : forall flags result,leader_flag_fold Index64 false flags result ->result=false.
Proof. apply leader_flag_false_persistent. Qed.
Example leader_flag_roundtrip_test : forall flag,
 eval_scalar Index64 leader_flag_test_operation[leader_flag_word flag;leader_flag_word true]=Returned(guarded_dot_flag_value flag).
Proof. apply leader_flag_test_exact. Qed.

Definition leader_chunks : list(list Z) := [[local_two_units];[];[local_two_units];[]].
Definition leader_partials := [local_float_two;local_fp32_zero;local_float_two;local_fp32_zero].
Example leader_partial_fold_with_empty_chunks : leader_partial_fold Index64 local_fp32_zero leader_partials local_float_four.
Proof.
 unfold leader_partials;eapply LeaderPartialStep with(next:=local_float_two);[vm_compute;reflexivity|].
 eapply LeaderPartialStep with(next:=local_float_two);[vm_compute;reflexivity|].
 eapply LeaderPartialStep with(next:=local_float_four);[vm_compute;reflexivity|].
 eapply LeaderPartialStep with(next:=local_float_four);[vm_compute;reflexivity|constructor].
Qed.
Example leader_chunk_local_witnesses : Forall2(local_fp32_reduction_witness Index64)leader_chunks leader_partials.
Proof.
 unfold leader_chunks,leader_partials.
 constructor;[right;exact local_one_actual_product_has_zero_rounding_joins|].
 constructor;[left;split;reflexivity|].
 constructor;[right;exact local_one_actual_product_has_zero_rounding_joins|].
 constructor;[left;split;reflexivity|constructor].
Qed.
Example leader_two_original_products_have_one_join :
 seeded_fp32_reduction_trace Index64(concat leader_chunks)1 local_float_four.
Proof.
 eapply leader_actual_nonempty_join_count with(original:=[local_two_units;local_two_units])(partials:=leader_partials).
 - unfold leader_chunks;cbn;apply Permutation_refl.
 - discriminate.
 - exact leader_chunk_local_witnesses.
 - exact leader_partial_fold_with_empty_chunks.
 - vm_compute;reflexivity.
Qed.
Example leader_zero_before_and_after_single_product_has_no_join :
 seeded_fp32_reduction_trace Index64[local_two_units]0 local_float_two.
Proof.
 assert(Fold:leader_partial_fold Index64 local_fp32_zero[local_fp32_zero;local_float_two;local_fp32_zero]local_float_two).
 { eapply LeaderPartialStep with(next:=local_fp32_zero);[vm_compute;reflexivity|].
   eapply LeaderPartialStep with(next:=local_float_two);[vm_compute;reflexivity|].
   eapply LeaderPartialStep with(next:=local_float_two);[vm_compute;reflexivity|constructor]. }
 assert(Witnesses:Forall2(local_fp32_reduction_witness Index64)[[];[local_two_units];[]]
 [local_fp32_zero;local_float_two;local_fp32_zero]).
 { constructor;[left;auto|];constructor;[right;exact local_one_actual_product_has_zero_rounding_joins|].
   constructor;[left;auto|constructor]. }
 exact(leader_actual_nonempty_join_count Index64[local_two_units][[];[local_two_units];[]]_ local_float_two
 (Permutation_refl _)ltac:(discriminate)Witnesses Fold ltac:(vm_compute;reflexivity)).
Qed.
Example leader_all_empty_chunks_have_zero_units :
 leader_reduction_witness Index64[](local_fp32_zero).
Proof. vm_compute;reflexivity. Qed.
Example leader_signed_zero_empty_add_preserves_units :
 leader_reduction_witness Index64[](FloatingBinding(FloatBits Binary32 2147483648)) ->
 leader_reduction_witness Index64[]local_fp32_zero.
Proof.
 intros Left;eapply leader_actual_join_witness with(left_terms:=[])(right_terms:=[])
 (left:=FloatingBinding(FloatBits Binary32 2147483648))(right:=local_fp32_zero)(total:=0%nat)(norm:=0);
 try exact Left;vm_compute;reflexivity||easy.
Qed.
Example leader_local_tree_cannot_invent_an_empty_leaf : forall result,
 ~seeded_fp32_reduction_trace Index64[]0 result.
Proof.
 intros result Trace;destruct(actual_seeded_fp32_tree_numerical_trace _ _ _ _ Trace)as[units[Units Tree]].
 pose proof(rounded_tree_leaf_and_join_count _ _ _ _ _ Tree);discriminate.
Qed.

Fixpoint leader_word_cells(offset:Z)(words:list Z)(cells:Z->option Z):Z->option Z :=
 match words with[]=>cells|word::rest=>leader_word_cells(offset+4)rest
 (write_bytes cells offset(encode_integer LittleEndian Store32 word))end.
Definition leader_word_allocation base words:byte_allocation :=
 {|allocation_domain:=WorkgroupDomain 0;allocation_base:=base;allocation_size:=16;allocation_live:=true;
 allocation_readable:=true;allocation_writable:=true;allocation_cells:=leader_word_cells 0 words(fun _=>None)|}.
Definition leader_test_memory(partials flags:list Z):byte_memory := fun id=>
 if Nat.eqb id 100 then Some(leader_word_allocation 4096 partials)else
 if Nat.eqb id 101 then Some(leader_word_allocation 8192 flags)else None.
Definition leader_owner:access_context:={|context_block:=0;context_thread:=0|}.
Definition leader_partial_view:memref_descriptor := {|view_allocation:=100;view_element:=Store32;view_space:=WorkgroupSpace;
 view_offset:=0;view_extents:=[4];view_strides:=[1]|}.
Definition leader_flag_view:memref_descriptor := {|view_allocation:=101;view_element:=Store32;view_space:=WorkgroupSpace;
 view_offset:=0;view_extents:=[4];view_strides:=[1]|}.
Definition leader_memory := leader_test_memory[1073741824;1073741824;0;0][1;1;1;1].
Lemma leader_partial_dense_access : dense_owned_word_access Index64 local_cfg leader_owner leader_memory leader_partial_view 4.
Proof.
 constructor;try reflexivity.
 exists(leader_word_allocation 4096[1073741824;1073741824;0;0]);repeat split;reflexivity.
Qed.
Lemma leader_flag_dense_access : dense_owned_word_access Index64 local_cfg leader_owner leader_memory leader_flag_view 4.
Proof.
 constructor;try reflexivity.
 exists(leader_word_allocation 8192[1;1;1;1]);repeat split;reflexivity.
Qed.
Definition leader_actual_samples : list local_fp32_samples :=
 [[partition_sample 0];[partition_sample 1];[];[]].
Definition leader_actual_published : list(runtime_binding*bool) :=
 [(local_float_two,true);(local_float_two,true);(local_fp32_zero,true);(local_fp32_zero,true)].
Example leader_actual_lane_indices_complete : forall lane,(lane<4)%nat ->
 actual_lane_complete_indices 4 2 lane(nth lane leader_actual_samples[]).
Proof.
 intros[|[|[|[|lane]]]]Bound;[| | | |lia];unfold actual_lane_complete_indices;
 cbn[leader_actual_samples partition_sample nth];repeat split;try(repeat constructor;cbn;lia);cbn;lia.
Qed.
Example leader_actual_local_publications : Forall2(actual_local_published_trace Index64)leader_actual_samples leader_actual_published.
Proof.
 unfold leader_actual_samples,leader_actual_published.
 constructor;[unfold actual_local_published_trace;cbn[fst snd];eapply LocalFP32Step;[exact local_actual_one_product_step|constructor]|].
 constructor;[unfold actual_local_published_trace;cbn[fst snd];eapply LocalFP32Step;[exact local_actual_one_product_step|constructor]|].
 constructor;[constructor|];constructor;[constructor|constructor].
Qed.
Example leader_actual_original_operand_identity :
 Forall(source_half_operand_identity(constant_half_source 15360 16384))leader_actual_samples.
Proof. repeat constructor;reflexivity. Qed.
Example leader_actual_slot_zero : leader_published_slot Index64 local_cfg leader_memory leader_partial_view leader_flag_view 0 local_float_two true.
Proof.
 split.
 - exists 1073741824;split;[reflexivity|];split;[exists(leader_word_allocation 4096[1073741824;1073741824;0;0]);split;vm_compute;reflexivity|apply value_wfb_spec;vm_compute;reflexivity].
 - exists(leader_word_allocation 8192[1;1;1;1]);split;vm_compute;reflexivity.
Qed.
Example leader_actual_slot_one : leader_published_slot Index64 local_cfg leader_memory leader_partial_view leader_flag_view 1 local_float_two true.
Proof.
 split.
 - exists 1073741824;split;[reflexivity|];split;[exists(leader_word_allocation 4096[1073741824;1073741824;0;0]);split;vm_compute;reflexivity|apply value_wfb_spec;vm_compute;reflexivity].
 - exists(leader_word_allocation 8192[1;1;1;1]);split;vm_compute;reflexivity.
Qed.
Example leader_actual_slot_two : leader_published_slot Index64 local_cfg leader_memory leader_partial_view leader_flag_view 2 local_fp32_zero true.
Proof.
 split.
 - exists 0;split;[reflexivity|];split;[exists(leader_word_allocation 4096[1073741824;1073741824;0;0]);split;vm_compute;reflexivity|apply value_wfb_spec;vm_compute;reflexivity].
 - exists(leader_word_allocation 8192[1;1;1;1]);split;vm_compute;reflexivity.
Qed.
Example leader_actual_slot_three : leader_published_slot Index64 local_cfg leader_memory leader_partial_view leader_flag_view 3 local_fp32_zero true.
Proof.
 split.
 - exists 0;split;[reflexivity|];split;[exists(leader_word_allocation 4096[1073741824;1073741824;0;0]);split;vm_compute;reflexivity|apply value_wfb_spec;vm_compute;reflexivity].
 - exists(leader_word_allocation 8192[1;1;1;1]);split;vm_compute;reflexivity.
Qed.
Example leader_actual_published_bytes_reduce :
 published_leader_fold_trace Index64 local_cfg leader_owner leader_memory leader_partial_view leader_flag_view 4 0 local_fp32_zero true
 leader_actual_published local_float_four true.
Proof.
 unfold leader_actual_published.
 eapply PublishedLeaderStep with(next:=local_float_two)(next_valid:=true);[lia|exact leader_actual_slot_zero|vm_compute;reflexivity|].
 eapply PublishedLeaderStep with(next:=local_float_four)(next_valid:=true);[lia|exact leader_actual_slot_one|vm_compute;reflexivity|].
 eapply PublishedLeaderStep with(next:=local_float_four)(next_valid:=true);[lia|exact leader_actual_slot_two|vm_compute;reflexivity|].
 eapply PublishedLeaderStep with(next:=local_float_four)(next_valid:=true);[lia|exact leader_actual_slot_three|vm_compute;reflexivity|constructor].
Qed.
Example leader_actual_published_folds_extracted :
 leader_partial_fold Index64 local_fp32_zero(map fst leader_actual_published)local_float_four /\
 leader_flag_fold Index64 true(map snd leader_actual_published)true.
Proof. eapply actual_published_leader_folds;[exact leader_partial_dense_access|exact leader_flag_dense_access|exact leader_actual_published_bytes_reduce]. Qed.
Example leader_actual_collective_tree_with_empty_lanes :
 seeded_fp32_reduction_trace Index64(concat(actual_source_term_chunks(constant_half_source 15360 16384)leader_actual_samples))1 local_float_four.
Proof.
 destruct leader_actual_published_folds_extracted as[Fold Flags].
 destruct(actual_complete_collective_leader_tree Index64 4 2 leader_actual_samples leader_actual_published(constant_half_source 15360 16384)local_float_four
 ltac:(lia)eq_refl leader_actual_lane_indices_complete leader_actual_original_operand_identity leader_actual_local_publications Flags Fold ltac:(lia)
 ltac:(vm_compute;reflexivity))as[Terms[Partition[Order Tree]]];exact Tree.
Qed.

Definition leader_original_samples := immutable_source_operand_samples(constant_half_source 15360 16384)(seq 0 2).
Example leader_complete_original_scalar_fold : half_dot_fold_trace Index64(local_tail false)local_fp32_zero leader_original_samples local_float_four.
Proof.
 unfold leader_original_samples;cbn[immutable_source_operand_samples constant_half_source map seq].
 eapply HalfDotFoldStep with(next:=local_float_two).
 - exists(FloatingBinding(FloatBits Binary32 1065353216)),local_float_two,
 local_float_two,[FloatingBinding(FloatBits Binary32 1065353216);local_float_two],[local_fp32_zero;local_float_two].
   repeat split;try(left;split;reflexivity);vm_compute;reflexivity.
 - eapply HalfDotFoldStep with(next:=local_float_four).
   + exists(FloatingBinding(FloatBits Binary32 1065353216)),local_float_two,
     local_float_two,[FloatingBinding(FloatBits Binary32 1065353216);local_float_two],[local_float_two;local_float_two].
     repeat split;try(left;split;reflexivity);vm_compute;reflexivity.
   + constructor.
Qed.
Example leader_actual_full_stored_output_default_fp16 :
 exists reference actual,
 FloatingBinding(FloatBits Binary16 17408)=FloatingBinding(FloatBits Binary16 reference) /\
 FloatingBinding(FloatBits Binary16 17408)=FloatingBinding(FloatBits Binary16 actual) /\
 floating_budget_equiv Binary16(dot_output_budget DotFP16 2
 (half_dot_term_norm(immutable_source_values(source_half_term_lookup(constant_half_source 15360 16384))2)))reference actual.
Proof.
 eapply actual_complete_published_leader_output with(iw:=Index64)(cfg:=local_cfg)(owner:=leader_owner)(memory:=leader_memory)
 (partial_view:=leader_partial_view)(flag_view:=leader_flag_view)(lanes:=4%nat)(samples:=leader_actual_samples)
 (published:=leader_actual_published)(tail:=local_tail false)(source_result:=local_float_four)(result:=local_float_four);
 try exact leader_partial_dense_access;try exact leader_flag_dense_access;try exact leader_actual_lane_indices_complete;
 try exact leader_actual_original_operand_identity;try exact leader_actual_local_publications;try exact leader_actual_published_bytes_reduce;
 try exact leader_complete_original_scalar_fold;try reflexivity;try lia;vm_compute;reflexivity.
Qed.
Example leader_false_branch_retains_full_original_fold : forall candidate,
 eval_floating Index64(FloatTruncate NearestEven)[local_float_four]=Returned candidate ->
 candidate=FloatingBinding(FloatBits Binary16 17408).
Proof.
 intros candidate Candidate.
 eapply actual_false_leader_original_fallback with(iw:=Index64)(tail:=local_tail false)(samples:=leader_original_samples)
 (published:=[(local_float_two,true);(local_float_two,false)])(source_result:=local_float_four)(fallback_result:=local_float_four).
 - eapply LeaderFlagStep;[apply leader_flag_and_exact|];eapply LeaderFlagStep;[apply leader_flag_and_exact|constructor].
 - discriminate.
 - discriminate.
 - exact leader_complete_original_scalar_fold.
 - exact leader_complete_original_scalar_fold.
 - vm_compute;reflexivity.
 - exact Candidate.
Qed.
Example leader_actual_nan_payload_read_preserved :
 match traced_runtime_memref_load Index64 local_cfg leader_owner(leader_test_memory[2143289399;0;0;0][0;1;1;1])
 (FloatingMemrefBinding Binary32 leader_partial_view)[Bits Index 0]with
 |Returned(value,_)=>value=FloatingBinding(FloatBits Binary32 2143289399)|_=>False end.
Proof. vm_compute;reflexivity. Qed.
Example leader_actual_false_flag_and_nan_add :
 match published_leader_step Index64 local_cfg leader_owner(leader_test_memory[2143289399;0;0;0][0;1;1;1])
 leader_partial_view leader_flag_view 0 local_fp32_zero true with
 |Returned([result;flag],_)=>result=FloatingBinding(FloatBits Binary32 2143289344) /\flag=leader_flag_binding false|_=>False end.
Proof. vm_compute;split;reflexivity. Qed.
Definition leader_returnedb {A}(outcome:execution_outcome A) := match outcome with Returned _=>true|_=>false end.
Example leader_actual_uninitialized_slot_refused :
 leader_returnedb(published_leader_step Index64 local_cfg leader_owner(leader_test_memory[][])leader_partial_view leader_flag_view 0 local_fp32_zero true)=false.
Proof. vm_compute;reflexivity. Qed.
Example leader_actual_out_of_range_read_refused :
 leader_returnedb(published_leader_step Index64 local_cfg leader_owner leader_memory leader_partial_view leader_flag_view 4 local_fp32_zero true)=false.
Proof. vm_compute;reflexivity. Qed.
