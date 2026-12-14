(** Source-derived output coordinates remain valid through actual resumable
    execution. Successful output events obtain their index from the checked
    writer, including after typed loops and lazy fallback branches. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR ExecutionOutcome FloatingOps.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref LaunchContext ThreadStep AccessEvents Trace StaticAttributions KernelArguments.
From Kcert.Analyses Require Import memory.IndexProvenance prefix.PrefixExecution readonly.ReadonlyPrefixReadSetTransport correspondence.SourcePrefixAffine execution.RuntimeResultReadFrames mapping.RectangularCallerIdentities execution.StructuredControlFrame.
From Kcert.Analyses Require Import execution.ParallelCoordinateExecution.
From Kcert.Analyses Require Import correspondence.CanonicalParallelParentAgreement.
From Kcert.Domains.halfdot Require Import CanonicalParallelOutputAddress.
From Kcert.Analyses Require Import correspondence.SourceIndexWriterControl.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Theorem actual_attributed_prefix_index_absent:forall iw cfg context parameters values arguments declarations instances first prefix fuel memory remaining local final index,
 attach_arguments parameters values=Returned arguments->
 ~In index(map fst parameters)->~In index(map attribution_identity declarations)->~In index(runtime_prefix_result_ids prefix)->
 bind_attributions(argument_environment arguments)declarations instances(execution_access_context context)=Returned first->
 eval_instruction_prefix fuel iw cfg context prefix first memory=Returned(remaining,(local,final))->local index=None.
Proof.
 intros iw cfg context parameters values arguments declarations instances first prefix fuel memory remaining local final index Attached Parameters Attributions Prefix Bound Execute.
 rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ Execute index Prefix).
 rewrite(bind_attributions_frame _ _ _ _ _ _ Bound Attributions).
 apply lookup_argument_absent;rewrite(attached_argument_identities _ _ _ Attached);exact Parameters.
Qed.
Theorem canonical_parallel_parent_writer_environment:forall iw physical facts parent index left right pitch,
 affine_environment_models iw(gpu_identity_value physical GpuBlockId AxisY)(gpu_identity_value physical GpuBlockId AxisX)facts parent->
 affine_lookup facts left=Some(affine_scale pitch affine_row_index)->affine_lookup facts right=Some affine_column_index->parent index=None->
 index_writer_environment iw index left right
 (pitch*gpu_identity_value physical GpuBlockId AxisY)(gpu_identity_value physical GpuBlockId AxisX)parent.
Proof.
 intros iw physical facts parent index left right pitch Models Left Right Absent.
 unfold index_writer_environment;split.
 - pose proof(Models left _ (affine_lookup_member _ _ _ Left))as Value;replace(affine_value(affine_scale pitch affine_row_index)(gpu_identity_value physical GpuBlockId AxisY)(gpu_identity_value physical GpuBlockId AxisX))with(pitch*gpu_identity_value physical GpuBlockId AxisY)in Value by(unfold affine_value,affine_scale,affine_row_index;cbn;ring);exact Value.
 - split;[|left;exact Absent].
   pose proof(Models right _ (affine_lookup_member _ _ _ Right))as Value;rewrite affine_value_column in Value;exact Value.
Qed.
Theorem index_writer_barrier_release:forall iw index left right a b root expected types site declaration following env rest,
 index_writer_control_frame iw index left right a b root(ThreadRunning expected types(RegionDo(BarrierInstruction site declaration)following)env rest)->
 index_writer_control_frame iw index left right a b root(ThreadRunning expected types following env rest).
Proof.
 intros iw index left right a b root expected types site declaration following env rest[Part[Env Rest]].
 split;[eapply structured_region_part_next;exact Part|split;assumption].
Qed.
Theorem actual_writer_store_index:forall iw cfg context expected types following env rest memory event view_id value_id index left right a b,
 index_writer_environment iw index left right a b env->0<=a+b<scalar_modulus iw Index->
 thread_access iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction view_id value_id[index])following)env rest)memory=Returned(Some event)->
 env index=Some(ScalarBinding(Bits Index(a+b))).
Proof.
 intros iw cfg context expected types following env rest memory event view_id value_id index left right a b[Left[Right Tracked]]Range Access.
 destruct Tracked as[Absent|Exact].
 - cbn[thread_access]in Access.
   destruct(lookup_runtime_view env view_id)as[view|reason| |reason|reason];cbn[bind_execution]in Access;try discriminate.
   destruct(lookup_binding env value_id)as[value|reason| |reason|reason];cbn[bind_execution]in Access;try discriminate.
   cbn[lookup_scalars lookup_scalar]in Access;rewrite Absent in Access;discriminate.
 - unfold make_bits in Exact;rewrite normalize_bits_small in Exact by exact Range;exact Exact.
Qed.
Theorem actual_writer_store_event_slot:forall iw cfg context root expected types following env rest memory event view_id value_id index left right a b view,
 index_writer_control_frame iw index left right a b root(ThreadRunning expected types(RegionDo(StoreInstruction view_id value_id[index])following)env rest)->
 0<=a+b<scalar_modulus iw Index->env view_id=Some(FloatingMemrefBinding owned_output_format view)->
 view_element view=owned_output_storage->view_offset view=0->view_strides view=[1]->view_space view=GlobalSpace->
 thread_access iw cfg context(ThreadRunning expected types(RegionDo(StoreInstruction view_id value_id[index])following)env rest)memory=Returned(Some event)->
 event_domain event=GlobalDomain/\event_mode event=WriteAccess/\event_allocation event=view_allocation view/\event_width event=owned_output_storage/\event_offset event=owned_output_bytes*(a+b).
Proof.
 intros iw cfg context root expected types following env rest memory event view_id value_id index left right a b view[Part[Env Rest]]Range View Element Origin Stride Global Access.
 pose proof(actual_writer_store_index iw cfg context expected types following env rest memory event view_id value_id index left right a b Env Range Access)as Index.
 eapply actual_parallel_store_event_slot;[exact View|exact Index|exact Element|exact Origin|exact Stride|exact Global|exact Access].
Qed.
Definition parallel_source_block_slot physical:=Z.of_N(context_block(physical_access_context physical)).
Theorem physical_row_major_linear_block:forall limits physical pitch,
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt->
 dim_x(launch_grid(context_launch physical))=pitch->dim_z(launch_grid(context_launch physical))=1->
 pitch*gpu_identity_value physical GpuBlockId AxisY+gpu_identity_value physical GpuBlockId AxisX=
 parallel_source_block_slot physical.
Proof.
 intros limits physical pitch Checked Pitch Flat.
 cbn[check_execution_context]in Checked.
 assert(Width:index_width_eqb(launch_index_width limits)(launch_index_width limits)=true)by(destruct(launch_index_width limits);reflexivity).
 rewrite Width in Checked.
 destruct(check_launch_context_sound _ _ Checked)as[Limits[Launch[Block Thread]]].
 pose proof Block as OriginalBlock;unfold coordinates_in_bounds in Block;rewrite Flat in Block.
 assert(Zero:dim_z(context_block_coordinates physical)=0)by lia.
 assert(Nonnegative:0<=linearize_coordinates(context_block_coordinates physical)(launch_grid(context_launch physical))).
 { apply(proj1(linearize_coordinates_bounds _ _ (proj1 Launch)OriginalBlock)). }
 unfold parallel_source_block_slot,physical_access_context;cbn[context_block];rewrite Z2N.id by exact Nonnegative.
 unfold linearize_coordinates,gpu_identity_value;cbn[axis_component];rewrite Pitch,Zero;ring.
Qed.
Theorem actual_writer_store_event_linear_block:forall limits cfg physical root expected types following env rest memory event view_id value_id index left right pitch view,
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt->
 dim_x(launch_grid(context_launch physical))=pitch->dim_z(launch_grid(context_launch physical))=1->
 index_writer_control_frame(launch_index_width limits)index left right
 (pitch*gpu_identity_value physical GpuBlockId AxisY)(gpu_identity_value physical GpuBlockId AxisX)root
 (ThreadRunning expected types(RegionDo(StoreInstruction view_id value_id[index])following)env rest)->
 0<=parallel_source_block_slot physical<scalar_modulus(launch_index_width limits)Index->
 env view_id=Some(FloatingMemrefBinding owned_output_format view)->view_element view=owned_output_storage->view_offset view=0->view_strides view=[1]->view_space view=GlobalSpace->
 thread_access(launch_index_width limits)cfg(PhysicalContext limits physical)
 (ThreadRunning expected types(RegionDo(StoreInstruction view_id value_id[index])following)env rest)memory=Returned(Some event)->
 event_domain event=GlobalDomain/\event_mode event=WriteAccess/\event_allocation event=view_allocation view/\event_width event=owned_output_storage/\event_offset event=owned_output_bytes*parallel_source_block_slot physical.
Proof.
 intros limits cfg physical root expected types following env rest memory event view_id value_id index left right pitch view Checked Pitch Flat Frame Range View Element Origin Stride Global Access.
 pose proof(physical_row_major_linear_block _ _ _ Checked Pitch Flat)as Slot.
 replace(parallel_source_block_slot physical)with(pitch*gpu_identity_value physical GpuBlockId AxisY+gpu_identity_value physical GpuBlockId AxisX)in Range|-*by exact Slot.
 eapply actual_writer_store_event_slot;eassumption.
Qed.

Definition output_affine_equal_dec(first second:affine_index):{first=second}+{first<>second}.
Proof. decide equality;apply Z.eq_dec. Defined.
Definition output_affine_lookup_equal_dec(first second:option affine_index):{first=second}+{first<>second}.
Proof. decide equality;apply output_affine_equal_dec. Defined.
Record checked_parallel_output_writer facts root index left right pitch:={
 output_writer_operands_distinct:left<>right;
 output_writer_row_lookup:affine_lookup facts left=Some(affine_scale pitch affine_row_index);
 output_writer_column_lookup:affine_lookup facts right=Some affine_column_index;
 output_writer_checked:index_writer_regionb index(checked_index_add_writer index left right)root=true
}.
Definition certify_parallel_output_writer facts root index left right pitch:
 option(checked_parallel_output_writer facts root index left right pitch).
Proof.
 destruct(Nat.eq_dec left right)as[Same|Different];[exact None|].
 destruct(output_affine_lookup_equal_dec(affine_lookup facts left)(Some(affine_scale pitch affine_row_index)))as[Row|Row];[|exact None].
 destruct(output_affine_lookup_equal_dec(affine_lookup facts right)(Some affine_column_index))as[Column|Column];[|exact None].
 destruct(index_writer_regionb index(checked_index_add_writer index left right)root)eqn:Checked;[|exact None].
 exact(Some{|output_writer_operands_distinct:=Different;output_writer_row_lookup:=Row;
 output_writer_column_lookup:=Column;output_writer_checked:=Checked|}).
Defined.
Theorem certified_parallel_output_writer_initial:forall iw physical facts root index left right pitch
 (checked:checked_parallel_output_writer facts root index left right pitch)env,
 affine_environment_models iw(gpu_identity_value physical GpuBlockId AxisY)(gpu_identity_value physical GpuBlockId AxisX)facts env->env index=None->
 index_writer_control_frame iw index left right
 (pitch*gpu_identity_value physical GpuBlockId AxisY)(gpu_identity_value physical GpuBlockId AxisX)root(initial_thread_control root env).
Proof.
 intros iw physical facts root index left right pitch checked env Models Absent.
 cbn[index_writer_control_frame initial_thread_control];split;[constructor|];split;[|exact I].
 eapply canonical_parallel_parent_writer_environment;[exact Models|exact(output_writer_row_lookup _ _ _ _ _ _ checked)|exact(output_writer_column_lookup _ _ _ _ _ _ checked)|exact Absent].
Qed.
Theorem certified_parallel_output_writer_step:forall iw cfg context physical facts root index left right pitch
 (checked:checked_parallel_output_writer facts root index left right pitch)control memory active final,
 check_execution_context iw context=Returned tt->
 index_writer_control_frame iw index left right
 (pitch*gpu_identity_value physical GpuBlockId AxisY)(gpu_identity_value physical GpuBlockId AxisX)root control->
 step_thread iw cfg context control memory=Returned(active,final)->
 index_writer_control_frame iw index left right
 (pitch*gpu_identity_value physical GpuBlockId AxisY)(gpu_identity_value physical GpuBlockId AxisX)root active.
Proof.
 intros; eapply checked_index_writer_control_step;
 [exact(output_writer_operands_distinct _ _ _ _ _ _ checked)|exact(output_writer_checked _ _ _ _ _ _ checked)|eassumption|eassumption|eassumption].
Qed.

End OutputProfile.
