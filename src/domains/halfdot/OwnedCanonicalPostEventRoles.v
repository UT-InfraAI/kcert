(** Released event roles combine the finite post syntax with the actual
    source-index writer. Arithmetic intermediates and fallback branches keep
    their original input allocation identities. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome SequenceAdmission.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref MemoryTotality LaunchContext ThreadStep Trace AccessEvents.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.IterationControl execution.StructuredControlFrame execution.StructuredFootprints readonly.ReadonlyPrefixReadSetTransport correspondence.OriginalInputOutputEvents collective.BlockPoolConflicts.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax.
From Kcert.Analyses Require Import correspondence.CanonicalPostFactory.
From Kcert.Analyses Require Import correspondence.CanonicalPostControl.
From Kcert.Analyses Require Import correspondence.CanonicalPostReadEvents.
From Kcert.Analyses Require Import correspondence.SourceIndexWriterControl.
From Kcert.Domains.halfdot Require Import CanonicalParallelStoreProvenance.
Import ListNotations.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Definition output_store_indexb output index instruction:=match instruction with
 |StoreInstruction view _ indices=>if Nat.eqb view output then match indices with [actual]=>Nat.eqb actual index|_=>false end else true
 | _=>true end.
Theorem checked_output_store_index:forall output index root expected types value view indices following env rest iw left right a b,
 forallb(output_store_indexb output index)(structured_instructions root)=true->
 index_writer_control_frame iw index left right a b root(ThreadRunning expected types(RegionDo(StoreInstruction view value indices)following)env rest)->
 view=output->indices=[index].
Proof.
 intros output index root expected types value view indices following env rest iw left right a b Checked[Part[Environment Rest]]View;subst view.
 apply forallb_forall with(x:=StoreInstruction output value indices)in Checked;
 [|eapply structured_region_part_instructions;[exact Part|cbn[structured_instructions];left;reflexivity]].
 cbn[output_store_indexb]in Checked;rewrite Nat.eqb_refl in Checked.
 destruct indices as[|actual[|extra indices]];try discriminate.
 apply Nat.eqb_eq in Checked;subst actual;reflexivity.
Qed.
Theorem canonical_post_memory_source_from_frame:forall iw shape facts roles parameters instructions region
 (checked:checked_canonical_post iw shape facts roles parameters instructions region)cfg limits physical release initial control memory event signature schema values entries partial_view flag_view P,
 input_contract_valid iw cfg signature schema values entries->memory_initialized_extension release memory->
 same_block_scratch_headers memory partial_view flag_view(context_block(physical_access_context physical))->
 (forall env,P physical env->original_post_view_frame roles parameters values partial_view flag_view env)->
 canonical_post_control iw shape facts roles parameters instructions region checked cfg limits physical release P initial control->
 thread_access iw cfg(PhysicalContext limits physical)control memory=Returned(Some event)->
 context_thread(event_owner event)=0%N /\
 ((input_read_event(original_input_allocation_ids parameters values instructions)event)\/
 block_scratch_read_event event\/
 (exists expected types value indices following env rest,
 control=ThreadRunning expected types(RegionDo(StoreInstruction(canonical_output_view roles)value indices)following)env rest /\P physical env)).
Proof.
 intros iw shape facts roles parameters instructions region checked cfg limits physical release initial control memory event signature schema values entries partial_view flag_view P
 Contract Initialized Headers Frame Cap Access.
 destruct(canonical_post_event_source_role iw shape facts roles parameters instructions region checked cfg limits physical release P initial control memory event Cap Access)
 as[Owner(expected&types&following&env&rest&Property&Role)].
 destruct(Frame env Property)as[Parameters[Partial Flag]];split;[exact Owner|].
 destruct Role as[(result&view&indices&Control&View)|(value&indices&Control)].
 - destruct View as[Original|Scratch].
   + left;eapply actual_post_original_load_event;[exact Contract|exact Parameters|exact(canonical_source_direct _ _ _ _ _ _ _ checked)|
     apply(canonical_input_scopeb_sound _ _ (canonical_source_scope _ _ _ _ _ _ _ checked));exact Original|rewrite <-Control;exact Access].
   + right;left;eapply actual_post_scratch_load_event with(roles:=roles)(context:=PhysicalContext limits physical)(release:=memory);
     [apply memory_initialized_extension_refl|exact Partial|exact Flag|exact Headers|exact Scratch|rewrite <-Control;exact Access].
 - right;right;exists expected,types,value,indices,following,env,rest;auto.
Qed.
Theorem canonical_post_actual_output_event:forall limits cfg physical root iw shape facts roles parameters instructions region
 (checked:checked_canonical_post iw shape facts roles parameters instructions region)release initial control memory event signature schema values entries partial_view flag_view P
 index left right pitch view,
 iw=launch_index_width limits->
 check_execution_context iw(PhysicalContext limits physical)=Returned tt->
 dim_x(launch_grid(context_launch physical))=pitch->dim_z(launch_grid(context_launch physical))=1->
 0<=parallel_source_block_slot physical<scalar_modulus iw Index->
 input_contract_valid iw cfg signature schema values entries->memory_initialized_extension release memory->
 same_block_scratch_headers memory partial_view flag_view(context_block(physical_access_context physical))->
 (forall env,P physical env->original_post_view_frame roles parameters values partial_view flag_view env /\env(canonical_output_view roles)=Some(FloatingMemrefBinding owned_output_format view))->
 view_element view=owned_output_storage->view_offset view=0->view_strides view=[1]->view_space view=GlobalSpace->
 forallb(output_store_indexb(canonical_output_view roles)index)(structured_instructions root)=true->
 canonical_post_control iw shape facts roles parameters instructions region checked cfg limits physical release P initial control->
 index_writer_control_frame iw index left right(pitch*gpu_identity_value physical GpuBlockId AxisY)(gpu_identity_value physical GpuBlockId AxisX)root control->
 thread_access iw cfg(PhysicalContext limits physical)control memory=Returned(Some event)->
 owned_block_post_event(original_input_allocation_ids parameters values instructions)(view_allocation view)(fun block=>Z.of_N block)event.
Proof.
 intros limits cfg physical root iw shape facts roles parameters instructions region checked release initial control memory event signature schema values entries partial_view flag_view P
 index left right pitch view Width Context Pitch Flat Range Contract Initialized Headers Frame Element Origin Stride Global OutputIndices Cap Writer Access.
 subst iw.
 destruct(canonical_post_memory_source_from_frame (launch_index_width limits)shape facts roles parameters instructions region checked cfg limits physical release initial control memory event signature schema values entries partial_view flag_view P
 Contract Initialized Headers (fun env Property=>proj1(Frame env Property))Cap Access)as[Owner[Input|[Scratch|(expected&types&value&indices&following&env&rest&Control&Property)]]].
 - split;[exact Owner|left;exact Input].
 - split;[exact Owner|right;left;exact Scratch].
 - subst control.
   pose proof(checked_output_store_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ OutputIndices Writer eq_refl)as Indices;subst indices.
   pose proof(actual_writer_store_event_linear_block limits cfg physical root expected types following env rest memory event
   (canonical_output_view roles)value index left right pitch view Context Pitch Flat Writer Range(proj2(Frame env Property))Element Origin Stride Global Access)as Store.
   split;[exact Owner|right;right;unfold block_output_event].
   rewrite(proj2(thread_access_valid _ _ _ _ _ _ Access));exact Store.
Qed.

End OutputProfile.
