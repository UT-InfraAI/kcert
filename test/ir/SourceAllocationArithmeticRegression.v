(** Executed generated publication is compared with an independent fold of the
    immutable original operand bucket. These fixtures are confined to tests. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Strings.String.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingOps FloatingCompute FloatingConversions RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory Memref LaunchContext MemoryTotality.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout.
From Kcert.Spec.numerics Require Import HalfDotRuntimeGuards.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.FP32LocalTrace base.StridedReductionPartition halfdot.ImmutablePartitionCorrespondence prefix.PrefixExecution.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Test.ir Require Import OriginalOperandCouplingRegression.
From Kcert.Analyses Require Import halfdot.OriginalOperandLookup.
From Kcert.Test.ir Require Import CheckedBooleanBlockProtocolRegression.
From Kcert.Domains.halfdot Require Import CheckedLocalProtocolBindings.
From Kcert.Domains.halfdot Require Import OrdinaryPublicationSourceAllocations.
From Kcert.Analyses Require Import readonly.ReadonlyInputAllocationTransport correspondence.ActualInputAllocationFrames.
From Kcert.Analyses Require Import correspondence.OriginalInputOutputEvents readonly.ReadonlyAllocationLocalTransport.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Local Notation certify_local_source_protocol := (certify_local_source_protocol (product_cap:=ProductCap128)).
Definition publication_partial:memref_descriptor:={|view_allocation:=100;view_element:=Store32;view_space:=WorkgroupSpace;view_offset:=0;view_extents:=[32];view_strides:=[1]|}.
Definition publication_flag:memref_descriptor:={|view_allocation:=101;view_element:=Store32;view_space:=WorkgroupSpace;view_offset:=0;view_extents:=[32];view_strides:=[1]|}.
Definition publication_holes id base:allocation_entry:={|entry_identity:=id;entry_allocation:={|allocation_domain:=WorkgroupDomain 9;allocation_base:=base;allocation_size:=128;
 allocation_live:=true;allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _=>None|};entry_virtual_base:=base|}.
Definition publication_memory x:=listed_memory(operand_entries x false++[publication_holes 100 24576;publication_holes 101 24704]).
Definition publication_initial count:runtime_environment:=fun id=>if Nat.eqb id 60 then Some(FloatingMemrefBinding Binary32 publication_partial)else
 if Nat.eqb id 61 then Some(MemrefBinding publication_flag)else operand_initial count id.
Definition publication_prefix:=(protocol_setup actual_awq_boolean_syntax++[boolean_protocol_local actual_awq_boolean_syntax;
 ScalarInstruction 75 {|scalar_instruction:=Cast ExtendU;scalar_operands:=[Integer W1];scalar_result:=Integer W32;scalar_properties:=[]|}[74%nat];
 StoreInstruction 60 73[62%nat];StoreInstruction 61 75[62%nat]])%list.

Fixpoint immutable_bucket_arithmetic (pairs:list(runtime_binding*runtime_binding)) carry valid :
 execution_outcome(runtime_binding*bool) :=
 match pairs with
 |[]=>Returned(carry,valid)
 |(lhs,rhs)::following=>
 bind_execution(eval_floating Index64 FloatExtend[lhs])(fun extended_left=>
 bind_execution(eval_floating Index64 FloatExtend[rhs])(fun extended_right=>
 bind_execution(eval_floating Index64(FloatBinary Binary32 NearestEven ComputeMultiply)[extended_left;extended_right])(fun product=>
 bind_execution(eval_floating Index64(FloatCompare Binary32 FloatOrderedLessEqual)
 [FloatingBinding(FloatBits Binary32 half_product_guard_negative_bits);product])(fun lower=>
 bind_execution(eval_floating Index64(FloatCompare Binary32 FloatOrderedLessEqual)
 [product;FloatingBinding(FloatBits Binary32 half_product_guard_positive_bits)])(fun upper=>
 match lower,upper with
 |ScalarBinding(Bits(Integer W1)low),ScalarBinding(Bits(Integer W1)high)=>
 bind_execution(eval_floating Index64(FloatBinary Binary32 NearestEven ComputeAdd)[carry;product])
 (fun next=>immutable_bucket_arithmetic following next(valid&&Z.eqb low 1&&Z.eqb high 1))
 |_,_=>Unsupported "malformed actual product guard"%string end)))))
 end.

Definition immutable_bucket_publication count x initialized:=
 bind_execution(operand_source_samples count x initialized)(fun samples=>
 let bucket:=nth 7(strided_reduction_terms 32
 (immutable_source_values(original_operand_lookup samples)count))[]in
 bind_execution(immutable_bucket_arithmetic bucket local_fp32_zero true)
 (fun '(partial,flag)=>Returned(partial,ScalarBinding(Bits(Integer W32)(if flag then 1 else 0))))).

Definition publication_words_from_memory count memory:=
 bind_execution(eval_instruction_prefix 512 Index64 a100_byte_memory_config operand_context
 publication_prefix(publication_initial(Z.of_nat count))memory)(fun '(_,(_,final))=>
 bind_execution(eval_runtime_memref_load Index64 a100_byte_memory_config(physical_access_context operand_physical)
 final(FloatingMemrefBinding Binary32 publication_partial)[Bits Index 7])(fun partial=>
 bind_execution(eval_runtime_memref_load Index64 a100_byte_memory_config(physical_access_context operand_physical)
 final(MemrefBinding publication_flag)[Bits Index 7])(fun flag=>Returned(partial,flag)))).

Definition generated_publication_words count x:=publication_words_from_memory count(publication_memory x).

Definition publication_words_returnedb outcome:=match outcome with
 |Returned(FloatingBinding(FloatBits Binary32 _),ScalarBinding(Bits(Integer W32)word))=>Z.eqb word 0||Z.eqb word 1
 |_=>false end.

Example all_compared_generated_publications_return_actual_words:
 map publication_words_returnedb
 [generated_publication_words 0 operand_x_raw;generated_publication_words 64 operand_x_raw;
 generated_publication_words 16 operand_nan_x;generated_publication_words 16 operand_inf_x;
 generated_publication_words 16 operand_large_x;generated_publication_words 256 operand_x_raw]=
 [true;true;true;true;true;true].
Proof. vm_compute;reflexivity. Qed.

Example generated_protocol_and_original_form_check:
 match operand_form with Some form=>match certify_local_source_protocol actual_awq_boolean_syntax 32 form operand_guard_ids 5 with
 Some _=>true|None=>false end|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.

Example wrong_original_induction_refuses_protocol:
 match operand_form with Some form=>match certify_local_source_protocol actual_awq_boolean_syntax 31 form operand_guard_ids 5 with
 Some _=>true|None=>false end|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.

Example wrong_original_count_binding_refuses_protocol:
 match operand_form with Some form=>match certify_local_source_protocol actual_awq_boolean_syntax 32 form operand_guard_ids 6 with
 Some _=>true|None=>false end|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.

Example empty_bucket_has_exact_actual_partial_and_guard:
 generated_publication_words 0 operand_x_raw=immutable_bucket_publication 0 operand_x_raw false.
Proof. vm_compute;reflexivity. Qed.

Example interleaved_bucket_uses_original_indices:
 nth 7(strided_reduction_indices 32 64)[]=[7%nat;39%nat].
Proof. vm_compute;reflexivity. Qed.

Example interleaved_bucket_has_exact_actual_partial_and_guard:
 generated_publication_words 64 operand_x_raw=immutable_bucket_publication 64 operand_x_raw false.
Proof. vm_compute;reflexivity. Qed.

Example nan_bucket_has_exact_actual_partial_and_false_guard:
 generated_publication_words 16 operand_nan_x=immutable_bucket_publication 16 operand_nan_x false /\
 match generated_publication_words 16 operand_nan_x with
 |Returned(_,word)=>word=ScalarBinding(Bits(Integer W32)0)|_=>False end.
Proof. vm_compute;split;reflexivity. Qed.

Example infinite_bucket_has_exact_actual_partial_and_false_guard:
 generated_publication_words 16 operand_inf_x=immutable_bucket_publication 16 operand_inf_x false /\
 match generated_publication_words 16 operand_inf_x with
 |Returned(_,word)=>word=ScalarBinding(Bits(Integer W32)0)|_=>False end.
Proof. vm_compute;split;reflexivity. Qed.

Example finite_cap_failure_has_exact_actual_partial_and_false_guard:
 generated_publication_words 16 operand_large_x=immutable_bucket_publication 16 operand_large_x false /\
 match generated_publication_words 16 operand_large_x with
 |Returned(_,word)=>word=ScalarBinding(Bits(Integer W32)0)|_=>False end.
Proof. vm_compute;split;reflexivity. Qed.

Definition initialized_publication_memory x:=listed_memory(operand_entries x true++
 [publication_holes 100 24576;publication_holes 101 24704]).
Definition overwritten_output_publication_memory x:=eval_runtime_memref_store Index64 a100_byte_memory_config
 (physical_access_context operand_physical)(initialized_publication_memory x)
 (FloatingMemrefBinding Binary16(operand_view 4 Store16 16))[Bits Index 0]
 (FloatingBinding(FloatBits Binary16 15360)).

Example actual_output_overwrite_changes_preinitialized_bytes:
 match overwritten_output_publication_memory operand_x_raw with
 |Returned memory=>match initialized_publication_memory operand_x_raw 4%nat,memory 4%nat with
 |Some before,Some after=>allocation_cells before 0=Some 99 /\allocation_cells after 0=Some 0 /\allocation_cells after 1=Some 60
 |_,_=>False end|_=>False end.
Proof. vm_compute;repeat split;reflexivity. Qed.

Example overwritten_initialized_output_keeps_actual_source_bucket_publication:
 bind_execution(overwritten_output_publication_memory operand_x_raw)(publication_words_from_memory 64)=
 immutable_bucket_publication 64 operand_x_raw true.
Proof. vm_compute;reflexivity. Qed.

Example overwritten_initialized_output_keeps_nan_guard_and_raw_partial:
 bind_execution(overwritten_output_publication_memory operand_nan_x)(publication_words_from_memory 16)=
 immutable_bucket_publication 16 operand_nan_x true.
Proof. vm_compute;reflexivity. Qed.

Example overwritten_initialized_output_publications_return_actual_words:
 publication_words_returnedb(bind_execution(overwritten_output_publication_memory operand_x_raw)(publication_words_from_memory 64))=true /\
 publication_words_returnedb(bind_execution(overwritten_output_publication_memory operand_nan_x)(publication_words_from_memory 16))=true.
Proof. vm_compute;split;reflexivity. Qed.

Example maximum_count_bucket_has_exact_actual_partial_and_guard:
 generated_publication_words 256 operand_x_raw=immutable_bucket_publication 256 operand_x_raw false.
Proof. vm_compute;reflexivity. Qed.

Example overwritten_initialized_output_preserves_original_operand_allocations:
 match overwritten_output_publication_memory operand_x_raw with
 |Returned memory=>input_allocations_agree [0%nat;1%nat;2%nat;3%nat]
 (initialized_publication_memory operand_x_raw)memory|_=>False end.
Proof.
 vm_compute;intros id Member;destruct Member as[<-|[<-|[<-|[<-|[]]]]];split;try reflexivity;intro address;reflexivity.
Qed.
