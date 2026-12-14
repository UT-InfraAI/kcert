(** The actual released AWQ suffix has a stable small-step admission capability. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding RuntimeStructured SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory MemoryTotality LaunchContext ThreadStep Trace AccessEvents.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PrefixExecution contextual.ContextualAdmission contextual.ContextualValueControlAdmission execution.StructuredControlFrame execution.StructuredFootprints admission.PrimitivePrefixAdmissionControl.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import publication.PublishedAdmissionUpgrade.
From Kcert.Analyses Require Import contextual.ContextualValuePrefix.
From Kcert.Analyses Require Import base.CheckedVoidDispatch.
From Kcert.Test.ir Require Import AWQPostEntry.
From Kcert.Test.ir Require Import AWQLocalPublicationEntry.
From Kcert.Test.ir Require Import AWQGuardProvenance.
From Kcert.Test.ir Require Import AWQSourceScope.
From Kcert.Analyses Require Import prefix.PurePrefixHistory.
From Kcert.Analyses Require Import prefix.PurePrefixControlHistory.
From Kcert.Analyses Require Import execution.PostBranchControl.
Import ListNotations.
Definition awq_post_guard_boundary:=RegionDo(IfInstruction awq_outer_condition[][]awq_leader_branch awq_nonleader_branch)awq_outer_following.
Definition awq_post_idle_root:=RegionDo(IfInstruction awq_outer_condition[][]awq_nonleader_branch awq_nonleader_branch)awq_outer_following.
Definition awq_post_frame P (limits:launch_limits) physical env:=P env /\
 env 62%nat=Some(ScalarBinding(Bits Index(dim_x(context_thread_coordinates physical)))) /\
 env 7%nat=Some(ScalarBinding(Bits Index 0)).
Theorem awq_post_frame_stable :forall P limits physical,
 environment_frame_property P ->environment_frame_property(awq_post_frame P limits physical).
Proof. intros P limits physical Stable before after Frame[Original[Tid Zero]];split;[eapply Stable;eassumption|split;eapply Frame;eassumption]. Qed.
Definition awq_residual_postguards_checked:=certify_readonly_primitive_prefix Index64(launch_context_scope awq_parallel_shape)
 (certify_contextual_value_instruction Index64 awq_parallel_shape)awq_postbarrier_facts awq_postguard_prefix.
Example actual_awq_residual_postguards_checks :match awq_residual_postguards_checked with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition actual_awq_residual_postguards_certificate :checked_readonly_primitive_prefix Index64(launch_context_scope awq_parallel_shape)awq_postbarrier_facts awq_postguard_prefix.
Proof.
 destruct awq_residual_postguards_checked as[checked|]eqn:Checked;[exact checked|].
 pose proof actual_awq_residual_postguards_checks as Passed;rewrite Checked in Passed;discriminate.
Defined.
Theorem actual_awq_residual_postguards_facts :readonly_primitive_final_facts _ _ _ _ actual_awq_residual_postguards_certificate=awq_postguard_facts.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_residual_postguards_are_pure :forallb pure_prefix_instruction awq_postguard_prefix=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_post_idle_root_is_memory_free :no_memory_regionb awq_post_idle_root=true.
Proof. vm_compute;reflexivity. Qed.
Theorem actual_awq_post_leader_and_following_scope :structured_region_part awq_leader_branch awq_postbarrier_suffix /\
 structured_region_part awq_outer_following awq_postbarrier_suffix.
Proof.
 rewrite actual_awq_postbarrier_decomposition;split;apply structured_prefix_scope_contains_following;
 [apply StructuredPartYes;constructor|apply StructuredPartNext;constructor].
Qed.
Definition awq_post_release_control cfg limits physical release P initial control :=
 (checked_pure_prefix_control Index64(launch_context_scope awq_parallel_shape)cfg(PhysicalContext limits physical)release
 awq_postguard_facts awq_postguard_prefix awq_post_guard_boundary initial control /\awq_post_frame P limits physical initial)\/
 owned_post_branch_control Index64(launch_context_scope awq_parallel_shape)cfg(PhysicalContext limits physical)release
 (awq_post_frame P limits physical)awq_postbarrier_suffix awq_post_idle_root control.
Theorem actual_awq_post_release_initial :forall cfg limits physical first release env partial_view flag_view P,
 admission_environment_models Index64 cfg(physical_access_context physical)first awq_prebarrier_facts env ->memory_initialized_extension first release ->
 env 60%nat=Some(FloatingMemrefBinding Binary32 partial_view)->env 61%nat=Some(MemrefBinding flag_view)->
 dense_owned_word_access Index64 cfg(physical_access_context physical)release partial_view 32 ->published_dense_word_array Index64 cfg release partial_view 32 ->
 dense_owned_word_access Index64 cfg(physical_access_context physical)release flag_view 32 ->published_dense_word_array Index64 cfg release flag_view 32 ->
 awq_post_frame P limits physical env ->
 awq_post_release_control cfg limits physical release P env(ThreadRunning ReturnExit[]awq_postbarrier_suffix env FinishThread).
Proof.
 intros cfg limits physical first release env partial_view flag_view P Models Extension PartialBinding FlagBinding PartialAccess PartialPublished FlagAccess FlagPublished Frame.
 assert(Published:admission_environment_models Index64 cfg(physical_access_context physical)release awq_postbarrier_facts env).
 { unfold awq_postbarrier_facts;eapply actual_published_owned_entry_models with(partial_old:=AdmissionFloatingView Binary32 32 false true)(flag_old:=AdmissionView Store32 32 false true).
   - discriminate.
   - exact(proj1 actual_awq_scratch_ids_are_present).
   - exact(proj2 actual_awq_scratch_ids_are_present).
   - exact PartialBinding.
   - exact FlagBinding.
   - exact Models.
   - exact Extension.
   - exact PartialAccess.
   - exact PartialPublished.
   - exact FlagAccess.
   - exact FlagPublished. }
 left;split;[|exact Frame].
 rewrite actual_awq_postbarrier_decomposition;unfold awq_post_guard_boundary.
 rewrite <-actual_awq_residual_postguards_facts;eapply checked_pure_prefix_initial;
 [exact actual_awq_residual_postguards_are_pure|exact Published].
Qed.
Theorem actual_awq_postguard_boundary_step :forall cfg limits physical release P initial env memory,
 launch_context_scope awq_parallel_shape(PhysicalContext limits physical)->check_execution_context Index64(PhysicalContext limits physical)=Returned tt ->
 environment_frame_property P ->memory_initialized_extension release memory ->
 checked_pure_prefix_control Index64(launch_context_scope awq_parallel_shape)cfg(PhysicalContext limits physical)release
 awq_postguard_facts awq_postguard_prefix awq_post_guard_boundary initial(ThreadRunning ReturnExit[]awq_post_guard_boundary env FinishThread)->
 awq_post_frame P limits physical initial ->
 exists active,step_thread Index64 cfg(PhysicalContext limits physical)(ThreadRunning ReturnExit[]awq_post_guard_boundary env FinishThread)memory=Returned(active,memory) /\
 owned_post_branch_control Index64(launch_context_scope awq_parallel_shape)cfg(PhysicalContext limits physical)release
 (awq_post_frame P limits physical)awq_postbarrier_suffix awq_post_idle_root active.
Proof.
 intros cfg limits physical release P initial env memory Scope Context Stable Initialized Cap Initial.
 destruct(checked_pure_prefix_boundary _ _ _ _ _ _ _ _ _ _ Cap)as[Models History].
 assert(Frame:awq_post_frame P limits physical env).
 { eapply awq_post_frame_stable;[exact Stable|eapply pure_prefix_preserves_existing;exact History|exact Initial]. }
 destruct(actual_checked_void_branch_entry Index64(launch_context_scope awq_parallel_shape)cfg(PhysicalContext limits physical)release awq_postguard_facts
 env memory awq_outer_condition awq_leader_branch awq_nonleader_branch awq_outer_following FinishThread Scope Context Models
 actual_awq_outer_condition_is_checked actual_awq_leader_tree actual_awq_nonleader_tree actual_awq_outer_following_tree
 (ContextualValueContinuationFinish _ _ _ _ _))as(bits&active&Lookup&Active&Step&Typed).
 exists active;split;[exact Step|].
 destruct(bits=?0)%Z eqn:Selected.
 - apply OwnedPostIdle;[exact Typed|];rewrite Active;cbn[structured_control_frame structured_continuation_frame contextual_value_parent awq_post_idle_root].
   split;[apply StructuredPartYes;constructor|];split;[exact Frame|];split;[apply StructuredPartNext;constructor|];split;[exact Frame|exact I].
 - assert(Nonzero:bits<>0%Z)by(apply Z.eqb_neq;exact Selected).
   assert(Execute:eval_instruction_prefix(length awq_postguard_prefix)Index64 cfg(PhysicalContext limits physical)awq_postguard_prefix initial memory=Returned(0%nat,(env,memory))).
   { replace(length awq_postguard_prefix)with(length awq_postguard_prefix+0)%nat by apply Nat.add_0_r.
     eapply pure_prefix_history_actual_prefix;[exact actual_awq_residual_postguards_are_pure|exact Context|exact History]. }
   assert(Lane:dim_x(context_thread_coordinates physical)=0%Z).
   { eapply actual_awq_selected_leader_has_physical_lane_zero;[exact Execute|exact(proj1(proj2 Initial))|exact(proj2(proj2 Initial))|exact Lookup|exact Nonzero]. }
   apply OwnedPostLeader.
   + eapply actual_awq_physical_lane_zero_has_owner_zero;[exact Scope|exact Context|exact Lane].
   + exact Typed.
   + rewrite Active;cbn[structured_control_frame structured_continuation_frame contextual_value_parent].
     split;[exact(proj1 actual_awq_post_leader_and_following_scope)|];split;[exact Frame|].
     split;[exact(proj2 actual_awq_post_leader_and_following_scope)|];split;[exact Frame|exact I].
Qed.
