(** Actual original prefix histories and the original-based builder agree on
    the finite readset, including absence and the caller count SSA value. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Strings.String.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext StaticScratch StaticAttributions SerialInvocation KernelArguments.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
From Kcert.Analyses Require Import prefix.PurePrefix halfdot.ParallelHalfDotRewrite.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalFactory.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Framework Require Import SourceLaunch.
From Kcert.Domains.halfdot Require Import OriginalParallelSyntax.
From Kcert.Test.ir Require Import ParallelHalfDotRewriteRegression.
From Kcert.Test.ir Require Import ParallelOutputProvenanceRegression.
From Kcert.Test.ir Require Import OriginalOperandCouplingRegression.
From Kcert.Domains.halfdot Require Import ActualOriginalParentCount.
From Kcert.Domains.halfdot Require Import ActualOriginalParallelSetupAgreement.
From Kcert.Domains.halfdot Require Import ActualSourceBlockCoordinateMatch.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Local Notation pd_source := (pd_source (product_cap:=ProductCap128)).
Definition entry_actual_kernel:=match pd_source 32 16 1[13%nat;2%nat;8%nat]Kcert.Test.ir.ParallelHalfDotRewriteRegression.awq_input_module with
 |Some source=>match decode_normalized_module Index64 source with
 |Some {|decoded_module_items:=[DecodedGpuItem {|decoded_gpu_functions:=[function]|}]|}=>Some function|_=>None end
 |None=>None end.

Definition entry_scratch id allocation base:attribution_instance:=
 {|instance_declaration:=id;instance_reservation:={|scratch_identity:=allocation;scratch_owner_id:=BlockScratch 9;
 scratch_abstract_base:=base;scratch_virtual_base:=base;scratch_byte_size:=128|}|}.
Definition entry_instances:=[entry_scratch 60 100 24576;entry_scratch 61 101 24704].

Example executed_original_root_is_the_immutable_source_root:
 output_take_prefix 13 operand_original_body=output_actual_root.
Proof. vm_compute;reflexivity. Qed.

Example executed_original_setup_and_dot_are_immutable_source_fragments:
 match output_drop_prefix 13 operand_original_body with
 |RegionDo(ForInstruction _ _ _ 20 _ _ _ _ body)_=>output_take_prefix 2 body=output_actual_setup /\
 match output_drop_prefix 2 body with
 |RegionDo(ForInstruction _ _ _ 23 _ _ _ _ column)_=>output_take_prefix 8 column=output_actual_dot_prefix
 |_=>False end|_=>False end.
Proof. vm_compute;split;reflexivity. Qed.

Definition entry_original_parent count:=
 bind_execution(attach_arguments operand_parameters(operand_values count))(fun arguments=>
 bind_execution(eval_pure_prefix Index64(PhysicalContext a100_launch_limits serial_launch_context)output_actual_root(argument_environment arguments))(fun root=>
 bind_execution(bind_runtime_values root[20%nat][ScalarBinding(Bits Index 0)])(fun row=>
 bind_execution(eval_pure_prefix Index64(PhysicalContext a100_launch_limits serial_launch_context)output_actual_setup row)(fun setup=>
 bind_execution(bind_runtime_values setup[23%nat][ScalarBinding(Bits Index 9)])(fun column=>
 eval_pure_prefix Index64(PhysicalContext a100_launch_limits serial_launch_context)output_actual_dot_prefix column))))).

Definition entry_candidate_setup count:=match entry_actual_kernel with
 |Some kernel=>match describe_parallel_boolean_protocol(decoded_body(decoded_function_region kernel))with
 |Some syntax=>bind_execution(attach_arguments(decoded_function_parameters kernel)(operand_values count))(fun arguments=>
 bind_execution(bind_attributions(argument_environment arguments)(decoded_function_attributions kernel)entry_instances
 (physical_access_context operand_physical))(fun origin=>eval_pure_prefix Index64 operand_context(protocol_setup syntax)origin))
 |None=>Undefined "missing generated syntax"%string end
 |None=>Undefined "missing generated kernel"%string end.

Definition entry_readset:=match operand_form with
 |Some form=>(original_operand_entry_ids form++[5%nat])%list|None=>[]end.
Definition entry_agreement count:=match entry_original_parent count,entry_candidate_setup count with
 |Returned original,Returned candidate=>Some(map original entry_readset,map candidate entry_readset,candidate 5%nat)
 |_,_=>None end.

Example actual_original_based_builder_setup_returns:
 match entry_candidate_setup 64 with Returned _=>true|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.

Example empty_count_original_and_candidate_entries_agree:
 match entry_agreement 0 with Some(original,candidate,count)=>original=candidate /\count=Some(ScalarBinding(Bits Index 0))|None=>False end.
Proof. vm_compute;split;reflexivity. Qed.

Example interleaved_count_original_and_candidate_entries_agree:
 match entry_agreement 64 with Some(original,candidate,count)=>original=candidate /\count=Some(ScalarBinding(Bits Index 64))|None=>False end.
Proof. vm_compute;split;reflexivity. Qed.

Example maximum_count_original_and_candidate_entries_agree:
 match entry_agreement 256 with Some(original,candidate,count)=>original=candidate /\count=Some(ScalarBinding(Bits Index 256))|None=>False end.
Proof. vm_compute;split;reflexivity. Qed.

Example actual_source_entry_absence_is_preserved:
 match entry_original_parent 64,entry_candidate_setup 64 with
 |Returned original,Returned candidate=>original 35%nat=None /\candidate 35%nat=None /\original 33%nat=None /\candidate 33%nat=None
 |_,_=>False end.
Proof. vm_compute;repeat split;reflexivity. Qed.

Example actual_attributed_origin_is_distinct_from_original_parent:
 match entry_original_parent 64,entry_candidate_setup 64 with
 |Returned original,Returned candidate=>original 60%nat=None /\match candidate 60%nat with Some(FloatingMemrefBinding Binary32 _)=>True|_=>False end
 |_,_=>False end.
Proof. vm_compute;split;[reflexivity|exact I]. Qed.

Example actual_physical_block_matches_original_column:
 gpu_identity_value operand_physical GpuBlockId AxisY=0 /\gpu_identity_value operand_physical GpuBlockId AxisX=9 /\
 2*(gpu_identity_value operand_physical GpuBlockId AxisY*16+gpu_identity_value operand_physical GpuBlockId AxisX)=18.
Proof. vm_compute;repeat split;reflexivity. Qed.
