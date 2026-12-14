(** The canonical checked factory supplies actual release and per-step laws. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding RuntimeStructured SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory MemoryTotality LaunchContext ThreadStep ThreadRank Trace AccessEvents.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PrefixExecution contextual.ContextualAdmission contextual.ContextualValueControlAdmission execution.StructuredControlFrame execution.StructuredFootprints admission.PrimitivePrefixAdmissionControl.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import publication.PublishedAdmissionUpgrade contextual.ContextualValuePrefix base.CheckedVoidDispatch correspondence.OwnedPostDispatch boolean.BooleanGuardProvenance.
From Kcert.Analyses Require Import prefix.PurePrefixHistory.
From Kcert.Analyses Require Import prefix.PurePrefixControlHistory.
From Kcert.Analyses Require Import execution.PostBranchControl.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax.
From Kcert.Analyses Require Import correspondence.CanonicalPostFactory.
Import ListNotations.
Theorem canonical_modeled_zero_binding :forall iw cfg owner memory facts env zero,
 admission_environment_models iw cfg owner memory facts env ->admission_lookup facts zero=Some(AdmissionIndex 0 1)->
 env zero=Some(ScalarBinding(Bits Index 0)).
Proof.
 intros iw cfg owner memory facts env zero Models Zero;specialize(Models zero);rewrite Zero in Models.
 destruct Models as[binding[Known[bits[Binding[Valid Bounds]]]]];subst binding;assert(bits=0%Z)by lia;subst;exact Known.
Qed.
Theorem canonical_one_dimensional_lane_zero_owner :forall iw shape limits physical,
 dim_y(launch_block shape)=1%Z ->dim_z(launch_block shape)=1%Z ->
 launch_context_scope shape(PhysicalContext limits physical)->check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 dim_x(context_thread_coordinates physical)=0%Z ->context_thread(execution_access_context(PhysicalContext limits physical))=0%N.
Proof.
 intros iw shape limits physical BlockY BlockZ Scope Context Lane.
 assert(Shape:context_launch physical=shape).
 { destruct Scope as(otherlimits&otherphysical&Same&KnownShape);injection Same as LimitsSame PhysicalSame;rewrite <-PhysicalSame in KnownShape;exact KnownShape. }
 pose proof(check_physical_execution_context_sound _ _ _ Context)as[_[_[_[_ Coordinates]]]].
 rewrite Shape in Coordinates;unfold coordinates_in_bounds in Coordinates;rewrite BlockY,BlockZ in Coordinates.
 destruct Coordinates as[X[Y Z]];assert(YZero:dim_y(context_thread_coordinates physical)=0%Z)by lia;
 assert(ZZero:dim_z(context_thread_coordinates physical)=0%Z)by lia.
 unfold execution_access_context,physical_access_context;cbn[context_thread];rewrite Shape;
 unfold linearize_coordinates;rewrite Lane,YZero,ZZero;repeat rewrite Z.mul_0_r;reflexivity.
Qed.
Lemma canonical_prefix_following_scope :forall prefix child following,
 structured_region_part child following ->structured_region_part child(fold_right RegionDo following prefix).
Proof. induction prefix;intros;cbn;[exact H|apply StructuredPartNext;apply IHprefix;exact H]. Qed.
Section CanonicalControl.
Variable iw:index_width.
Variable shape:launch_shape.
Variable facts:admission_facts.
Variable roles:canonical_post_roles.
Variable parameters:list(nat*runtime_type).
Variable source_prefix:list structured_instruction.
Variable region:structured_region.
Variable checked:checked_canonical_post iw shape facts roles parameters source_prefix region.
Local Notation dispatch:=(canonical_dispatch _ _ _ _ _ _ _ checked).
Local Notation guards:=(postrelease_prefix _ _ _ _ dispatch).
Local Notation condition:=(postrelease_condition _ _ _ _ dispatch).
Local Notation yes:=(postrelease_yes _ _ _ _ dispatch).
Local Notation no:=(postrelease_no _ _ _ _ dispatch).
Local Notation following:=(postrelease_following _ _ _ _ dispatch).
Local Notation final_facts:=(contextual_prefix_facts _ _ _ _(postrelease_prefix_certificate _ _ _ _ dispatch)).
Definition canonical_post_boundary:=RegionDo(IfInstruction condition[][]yes no)following.
Definition canonical_post_frame(P:launch_context->runtime_environment->Prop)physical env:=P physical env /\
 env(canonical_tid_id roles)=Some(ScalarBinding(Bits Index(dim_x(context_thread_coordinates physical)))) /\
 env(canonical_zero_id roles)=Some(ScalarBinding(Bits Index 0)).
Theorem canonical_post_frame_stable :forall P physical,
 environment_frame_property(P physical)->environment_frame_property(canonical_post_frame P physical).
Proof. intros P physical Stable before after Frame[Original[Tid Zero]];split;[eapply Stable;eassumption|split;eapply Frame;eassumption]. Qed.
Theorem canonical_checked_guards_are_pure :forallb pure_prefix_instruction guards=true.
Proof. rewrite(canonical_guard_syntax _ _ _ _ _ _ _ checked);reflexivity. Qed.
Theorem canonical_checked_leader_and_following_scope :structured_region_part yes region /\structured_region_part following region.
Proof.
 assert(Parts:structured_region_part yes(fold_right RegionDo(RegionDo(IfInstruction condition[][]yes no)following)guards) /\structured_region_part following(fold_right RegionDo(RegionDo(IfInstruction condition[][]yes no)following)guards)).
 { split;apply canonical_prefix_following_scope;[apply StructuredPartYes;constructor|apply StructuredPartNext;constructor]. }
 rewrite <-(postrelease_syntax _ _ _ _ dispatch)in Parts;exact Parts.
Qed.
Definition canonical_post_control cfg limits physical release P initial control :=
 (checked_pure_prefix_control iw(launch_context_scope shape)cfg(PhysicalContext limits physical)release
 final_facts guards canonical_post_boundary initial control /\canonical_post_frame P physical initial)\/
 owned_post_branch_control iw(launch_context_scope shape)cfg(PhysicalContext limits physical)release
 (canonical_post_frame P physical)region(canonical_dispatch_idle _ _ _ _ dispatch)control.
Theorem canonical_post_release_initial :forall cfg limits physical first release env partial_view flag_view P,
 admission_environment_models iw cfg(physical_access_context physical)first facts env ->memory_initialized_extension first release ->
 env(canonical_partial_id roles)=Some(FloatingMemrefBinding Binary32 partial_view)->env(canonical_flag_id roles)=Some(MemrefBinding flag_view)->
 env(canonical_tid_id roles)=Some(ScalarBinding(Bits Index(dim_x(context_thread_coordinates physical))))->P physical env ->
 dense_owned_word_access iw cfg(physical_access_context physical)release partial_view(canonical_extent roles)->published_dense_word_array iw cfg release partial_view(canonical_extent roles)->
 dense_owned_word_access iw cfg(physical_access_context physical)release flag_view(canonical_extent roles)->published_dense_word_array iw cfg release flag_view(canonical_extent roles)->
 canonical_post_control cfg limits physical release P env(ThreadRunning ReturnExit[]region env FinishThread).
Proof.
 intros cfg limits physical first release env partial_view flag_view P Models Extension PartialBinding FlagBinding Tid Frame PartialAccess PartialPublished FlagAccess FlagPublished.
 assert(Published:admission_environment_models iw cfg(physical_access_context physical)release(canonical_post_upgraded_facts facts roles)env).
 { unfold canonical_post_upgraded_facts;eapply actual_published_owned_entry_models with
 (partial_old:=AdmissionFloatingView Binary32(canonical_extent roles)false true)(flag_old:=AdmissionView Store32(canonical_extent roles)false true).
   - exact(canonical_partial_not_flag _ _ _ _ _ _ _ checked).
   - exact(canonical_partial_fact _ _ _ _ _ _ _ checked).
   - exact(canonical_flag_fact _ _ _ _ _ _ _ checked).
   - exact PartialBinding.
   - exact FlagBinding.
   - exact Models.
   - exact Extension.
   - exact PartialAccess.
   - exact PartialPublished.
   - exact FlagAccess.
   - exact FlagPublished. }
 left;split.
 - assert(Cap:checked_pure_prefix_control iw(launch_context_scope shape)cfg(PhysicalContext limits physical)release final_facts guards canonical_post_boundary env
   (ThreadRunning ReturnExit[](fold_right RegionDo canonical_post_boundary guards)env FinishThread)).
   { rewrite <-(canonical_guard_final_facts _ _ _ _ _ _ _ checked);eapply checked_pure_prefix_initial;
     [exact canonical_checked_guards_are_pure|exact Published]. }
   unfold canonical_post_boundary in Cap;rewrite <-(postrelease_syntax _ _ _ _ dispatch)in Cap;exact Cap.
 - split;[exact Frame|];split;[exact Tid|];eapply canonical_modeled_zero_binding;
   [exact Models|exact(canonical_zero_fact _ _ _ _ _ _ _ checked)].
Qed.
Theorem canonical_postguard_boundary_step :forall cfg limits physical release P initial env memory,
 launch_context_scope shape(PhysicalContext limits physical)->check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 environment_frame_property(P physical)->memory_initialized_extension release memory ->
 checked_pure_prefix_control iw(launch_context_scope shape)cfg(PhysicalContext limits physical)release
 final_facts guards canonical_post_boundary initial(ThreadRunning ReturnExit[]canonical_post_boundary env FinishThread)->
 canonical_post_frame P physical initial ->
 exists active,step_thread iw cfg(PhysicalContext limits physical)(ThreadRunning ReturnExit[]canonical_post_boundary env FinishThread)memory=Returned(active,memory) /\
 owned_post_branch_control iw(launch_context_scope shape)cfg(PhysicalContext limits physical)release
 (canonical_post_frame P physical)region(canonical_dispatch_idle _ _ _ _ dispatch)active.
Proof.
 intros cfg limits physical release P initial env memory Scope Context Stable Initialized Cap Initial.
 destruct(checked_pure_prefix_boundary _ _ _ _ _ _ _ _ _ _ Cap)as[Models History].
 assert(Frame:canonical_post_frame P physical env).
 { eapply canonical_post_frame_stable;[exact Stable|eapply pure_prefix_preserves_existing;exact History|exact Initial]. }
 destruct(actual_checked_void_branch_entry iw(launch_context_scope shape)cfg(PhysicalContext limits physical)release final_facts
 env memory condition yes no following FinishThread Scope Context Models(postrelease_condition_checked _ _ _ _ dispatch)
 (postrelease_yes_tree _ _ _ _ dispatch)(postrelease_no_tree _ _ _ _ dispatch)(postrelease_following_tree _ _ _ _ dispatch)
 (ContextualValueContinuationFinish _ _ _ _ _))as(bits&active&Lookup&Active&Step&Typed).
 exists active;split;[exact Step|].
 destruct(bits=?0)%Z eqn:Selected.
 - apply OwnedPostIdle;[exact Typed|];rewrite Active;cbn[structured_control_frame structured_continuation_frame contextual_value_parent canonical_dispatch_idle].
   split;[apply StructuredPartYes;constructor|];split;[exact Frame|];split;[apply StructuredPartNext;constructor|];split;[exact Frame|exact I].
 - assert(Nonzero:bits<>0%Z)by(apply Z.eqb_neq;exact Selected).
   assert(Execute:eval_instruction_prefix(length guards)iw cfg(PhysicalContext limits physical)guards initial memory=Returned(0%nat,(env,memory))).
   { replace(length guards)with(length guards+0)%nat by apply Nat.add_0_r.
     eapply pure_prefix_history_actual_prefix;[exact canonical_checked_guards_are_pure|exact Context|exact History]. }
   assert(Lane:dim_x(context_thread_coordinates physical)=0%Z).
   { rewrite(canonical_guard_syntax _ _ _ _ _ _ _ checked)in Execute.
     rewrite(canonical_condition_syntax _ _ _ _ _ _ _ checked)in Lookup.
     eapply actual_conjoined_index_zero_guard_selects_leader;
     [exact(canonical_guard_condition_node roles)|exact(canonical_guard_middle_node roles)|exact(canonical_guard_lane_node roles)|
      exact Execute|exact(proj1(proj2 Initial))|exact(proj2(proj2 Initial))|exact Lookup|exact Nonzero]. }
   apply OwnedPostLeader.
   + eapply canonical_one_dimensional_lane_zero_owner;
     [exact(canonical_block_y _ _ _ _ _ _ _ checked)|exact(canonical_block_z _ _ _ _ _ _ _ checked)|exact Scope|exact Context|exact Lane].
   + exact Typed.
   + rewrite Active;cbn[structured_control_frame structured_continuation_frame contextual_value_parent].
     split;[exact(proj1 canonical_checked_leader_and_following_scope)|];split;[exact Frame|].
     split;[exact(proj2 canonical_checked_leader_and_following_scope)|];split;[exact Frame|exact I].
Qed.
Theorem canonical_post_control_progress :forall cfg limits physical release P initial control memory,
 launch_context_scope shape(PhysicalContext limits physical)->check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 environment_frame_property(P physical)->memory_initialized_extension release memory ->
 canonical_post_control cfg limits physical release P initial control ->control<>ThreadFinished ->
 exists active final,step_thread iw cfg(PhysicalContext limits physical)control memory=Returned(active,final) /\
 canonical_post_control cfg limits physical release P initial active /\memory_initialized_extension release final.
Proof.
 intros cfg limits physical release P initial control memory Scope Context Stable Initialized Cap Unfinished.
 destruct Cap as[[Guard Frame]|Branch].
 - destruct(actual_pure_prefix_history_boundary_cases _ _ _ _ _ _(proj2 Guard))as[[env Ready]|NotReady].
   + subst control;destruct(canonical_postguard_boundary_step _ _ _ _ _ _ _ _ Scope Context Stable Initialized Guard Frame)as[active[Step Next]].
     exists active,memory;split;[exact Step|];split;[right;exact Next|exact Initialized].
   + destruct(checked_pure_prefix_progress _ _ _ _ _ _ _ _ _ _ _ Scope Context Initialized Guard NotReady)as[active[Step Next]].
     exists active,memory;split;[exact Step|];split;[left;split;assumption|exact Initialized].
 - destruct(owned_post_branch_progress _ _ _ _ _ _ _ _ _ _ Scope Context(canonical_post_frame_stable _ _ Stable)Branch Initialized Unfinished)
   as(active&final&Step&Next&Extension);exists active,final;split;[exact Step|];split;[right;exact Next|exact Extension].
Qed.
Theorem canonical_post_control_step_preserves :forall cfg limits physical release P initial control memory active final,
 launch_context_scope shape(PhysicalContext limits physical)->check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 environment_frame_property(P physical)->memory_initialized_extension release memory ->
 canonical_post_control cfg limits physical release P initial control ->
 step_thread iw cfg(PhysicalContext limits physical)control memory=Returned(active,final)->
 canonical_post_control cfg limits physical release P initial active /\memory_initialized_extension release final.
Proof.
 intros cfg limits physical release P initial control memory active final Scope Context Stable Initialized Cap Step.
 assert(Unfinished:control<>ThreadFinished)by(intros Equal;subst;unfold step_thread in Step;rewrite Context in Step;discriminate).
 destruct(canonical_post_control_progress _ _ _ _ _ _ _ _ Scope Context Stable Initialized Cap Unfinished)
 as(next&memory'&Actual&Next&Extension);rewrite Step in Actual;inversion Actual;subst;auto.
Qed.
Theorem canonical_post_control_positive :forall cfg limits physical release P initial control,
 canonical_post_control cfg limits physical release P initial control ->control_positive control.
Proof.
 intros cfg limits physical release P initial control Cap;destruct Cap as[[Guard Frame]|Branch].
 - eapply readonly_primitive_prefix_control_positive;exact(proj1 Guard).
 - destruct Branch;eapply contextual_value_control_positive;eassumption.
Qed.
Theorem canonical_post_guard_no_memory_event :forall cfg limits physical release initial control memory,
 checked_pure_prefix_control iw(launch_context_scope shape)cfg(PhysicalContext limits physical)release
 final_facts guards canonical_post_boundary initial control ->thread_access iw cfg(PhysicalContext limits physical)control memory=Returned None.
Proof.
 intros cfg limits physical release initial control memory Guard.
 destruct(actual_pure_prefix_history_boundary_cases _ _ _ _ _ _(proj2 Guard))as[[env Ready]|NotReady].
 - subst control;reflexivity.
 - eapply actual_pure_prefix_history_nonboundary_is_silent;[exact(proj2 Guard)|exact NotReady].
Qed.
Theorem canonical_post_event_source_role :forall cfg limits physical release P initial control memory event,
 canonical_post_control cfg limits physical release P initial control ->
 thread_access iw cfg(PhysicalContext limits physical)control memory=Returned(Some event)->
 context_thread(event_owner event)=0%N /\exists expected types following env rest,
 P physical env /\
 ((exists result view indices,control=ThreadRunning expected types(RegionDo(LoadInstruction result view indices)following)env rest /\
   (In view(canonical_input_views roles)\/view=canonical_partial_id roles\/view=canonical_flag_id roles))\/
  (exists value indices,control=ThreadRunning expected types(RegionDo(StoreInstruction(canonical_output_view roles)value indices)following)env rest)).
Proof.
 intros cfg limits physical release P initial control memory event Cap Access;destruct Cap as[[Guard Frame]|Branch].
 - rewrite(canonical_post_guard_no_memory_event _ _ _ _ _ _ _ Guard)in Access;discriminate.
 - destruct(owned_post_branch_memory_event_source _ _ _ _ _ _ _ _ _ _ _(canonical_idle_no_memory _ _ _ _ _ _ _ checked)Branch Access)
   as[Owner(expected&types&instruction&following&env&rest&Control&Member&Frame&Role)].
   split;[exact Owner|];exists expected,types,following,env,rest;split;[exact(proj1 Frame)|].
   pose proof(canonical_memory_roles _ _ _ _ _ _ _ checked)as Roles.
   apply forallb_forall with(x:=instruction)in Roles;[|exact Member].
   destruct Role as[(result&view&indices&Load)|(view&value&indices&Store)];subst instruction.
   + left;exists result,view,indices;split;[exact Control|eapply canonical_post_load_role;exact Roles].
   + pose proof(canonical_post_store_role _ _ _ _ Roles)as View;subst view;right;exists value,indices;exact Control.
Qed.
End CanonicalControl.
