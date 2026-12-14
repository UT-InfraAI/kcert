(** Actual local execution retains the complete computed setup environment. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryTotality LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import contextual.ContextualAdmission admission.PrimitivePrefixAdmissionControl prefix.PrimitivePrefixIdentityFrame execution.StructuredControlFrame execution.IterationFootprints prefix.PurePrefix publication.PublicationBindingFrame.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol boolean.CheckedBooleanBlockControl vector.LanePublicationControl.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
Import ListNotations.
Definition actual_setup_binding_frame setup env:=existing_bindings_preserved setup env.
Theorem actual_setup_binding_frame_initial:forall setup,actual_setup_binding_frame setup setup.
Proof. intros setup id value Known;exact Known. Qed.
Theorem actual_setup_binding_frame_stable:forall setup,environment_frame_property(actual_setup_binding_frame setup).
Proof. intros setup before after Frame Known id value Present;apply Frame;apply Known;exact Present. Qed.
Theorem actual_ordinary_step_excludes_publication_barrier:forall iw cfg context control memory active final operation following,
 check_execution_context iw context=Returned tt->step_thread iw cfg context control memory=Returned(active,final)->
 forall env,control<>publication_barrier_control operation following env.
Proof.
 intros iw cfg context control memory active final operation following Context Step env Same;subst control.
 unfold publication_barrier_control,step_thread in Step;rewrite Context in Step;cbn[bind_execution]in Step;unfold eval_instruction_in_context in Step;rewrite Context in Step;cbn[bind_execution]in Step;discriminate.
Qed.
Theorem checked_boolean_actual_execution_keeps_pre_control:forall iw scope cfg limits physical base initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol iw scope initial_facts source operand_prefix syntax)partial_view flag_view P origin extent,
 scope(PhysicalContext limits physical)->check_execution_context iw(PhysicalContext limits physical)=Returned tt->
 dim_y(launch_block(context_launch physical))=1->dim_z(launch_block(context_launch physical))=1->environment_frame_property P->
 (forall env,P env->env(protocol_partial_view_id syntax)=Some(FloatingMemrefBinding Binary32 partial_view)/\env(protocol_flag_view_id syntax)=Some(MemrefBinding flag_view))->
 view_allocation partial_view<>view_allocation flag_view->(0<=Z.of_N(context_thread(physical_access_context physical))<extent)%Z->
 forall control memory active final,
 thread_execution iw cfg(PhysicalContext limits physical)control memory active final->
 memory_initialized_extension base memory->dense_owned_word_access iw cfg(physical_access_context physical)memory partial_view extent->
 dense_owned_word_access iw cfg(physical_access_context physical)memory flag_view extent->
 checked_boolean_pre_control iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory control->
 memory_initialized_extension base final/\checked_boolean_pre_control iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin final active.
Proof.
 intros iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin extent Scope Context Y Z Stable Views Different Range
 control memory active final Execution;induction Execution;intros Initialized Partial Flag Pre.
 - split;assumption.
 - destruct(checked_boolean_pre_step_preserves iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory control extent middle next_memory
 Scope Context Y Z Stable Views Initialized Partial Flag Different Range Pre
 (actual_ordinary_step_excludes_publication_barrier _ _ _ _ _ _ _ _ _ Context H)H)as[Extension Next].
   apply IHExecution.
   + eapply memory_initialized_extension_trans;[exact Initialized|exact Extension].
   + eapply dense_owned_word_access_initialized_extension;[exact Partial|exact Extension].
   + eapply dense_owned_word_access_initialized_extension;[exact Flag|exact Extension].
   + exact Next.
Qed.
Theorem actual_completed_setup_and_local_publication_keep_models:forall iw scope cfg limits physical base initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol iw scope initial_facts source operand_prefix syntax)partial_view flag_view origin setup memory env final extent,
 scope(PhysicalContext limits physical)->check_execution_context iw(PhysicalContext limits physical)=Returned tt->
 dim_y(launch_block(context_launch physical))=1->dim_z(launch_block(context_launch physical))=1->
 memory_initialized_extension base memory->
 eval_pure_prefix iw(PhysicalContext limits physical)(protocol_setup syntax)origin=Returned setup->
 admission_environment_models iw cfg(physical_access_context physical)base(boolean_protocol_setup_facts _ _ _ _ _ _ checked)setup->
 publication_bindings(protocol_partial_view_id syntax)(protocol_flag_view_id syntax)(protocol_tid_id syntax)partial_view flag_view(Z.of_N(context_thread(physical_access_context physical)))setup->
 dense_owned_word_access iw cfg(physical_access_context physical)memory partial_view extent->dense_owned_word_access iw cfg(physical_access_context physical)memory flag_view extent->
 view_allocation partial_view<>view_allocation flag_view->(0<=Z.of_N(context_thread(physical_access_context physical))<extent)%Z->
 thread_execution iw cfg(PhysicalContext limits physical)(ThreadRunning ReturnExit[](boolean_protocol_following syntax)setup FinishThread)memory
 (publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)env)final->
 memory_initialized_extension base final/\
 admission_environment_models iw cfg(physical_access_context physical)base(boolean_protocol_final_facts _ _ _ _ _ _ checked)env/\
 actual_setup_binding_frame setup env/\
 publication_bindings(protocol_partial_view_id syntax)(protocol_flag_view_id syntax)(protocol_tid_id syntax)partial_view flag_view(Z.of_N(context_thread(physical_access_context physical)))env.
Proof.
 intros iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view origin setup memory env final extent
 Scope Context Y Z Initialized History Models Bindings Partial Flag Different Range Execution.
 assert(Pre:checked_boolean_pre_control iw scope cfg limits physical base initial_facts source operand_prefix syntax checked partial_view flag_view
 (actual_setup_binding_frame setup)origin memory(ThreadRunning ReturnExit[](boolean_protocol_following syntax)setup FinishThread)).
 { eapply CheckedBooleanPreSetup with(done:=protocol_setup syntax)(instructions:=[])(facts:=boolean_protocol_setup_facts _ _ _ _ _ _ checked).
   - rewrite app_nil_r;reflexivity.
   - exact History.
   - constructor.
   - reflexivity.
   - reflexivity.
   - exact Models.
   - apply actual_setup_binding_frame_initial.
   - right;exact(proj2(proj2 Bindings)). }
 destruct(checked_boolean_actual_execution_keeps_pre_control _ _ _ _ _ _ _ _ _ _ checked partial_view flag_view(actual_setup_binding_frame setup)origin extent
 Scope Context Y Z(actual_setup_binding_frame_stable setup)ltac:(intros local Frame;destruct Bindings as[PV[FV Tid]];split;[apply Frame;exact PV|apply Frame;exact FV])
 Different Range _ _ _ _ Execution Initialized Partial Flag Pre)as[Extension FinalPre].
 destruct(checked_boolean_pre_barrier_environment _ _ _ _ _ _ _ _ _ _ checked _ _ _ _ _ _ FinalPre)as[FinalModels[Frame[FinalBindings Words]]].
 split;[exact Extension|];split;[exact FinalModels|];split;assumption.
Qed.
