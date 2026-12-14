(** Selected leader controls retain the actual bounds through the full branch. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding RuntimeStructured SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadRank Trace AccessEvents.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PrefixExecution contextual.ContextualAdmission contextual.ContextualValueControlAdmission execution.StructuredControlFrame execution.StructuredFootprints admission.PrimitivePrefixAdmissionControl contextual.ContextualValuePrefix base.CheckedVoidDispatch correspondence.OwnedPostDispatch boolean.BooleanGuardProvenance.
From Kcert.Analyses Require Import prefix.PurePrefixHistory.
From Kcert.Analyses Require Import prefix.PurePrefixControlHistory.
From Kcert.Analyses Require Import execution.PostBranchControl.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax.
From Kcert.Analyses Require Import correspondence.CanonicalPostFactory.
From Kcert.Analyses Require Import correspondence.CanonicalPostControl.
From Kcert.Analyses Require Import base.SelectedCanonicalGuard.
Import ListNotations.
Definition selected_coordinate_bounds batch batch_upper column column_upper:=
 (0<=batch<batch_upper /\0<=column<column_upper)%Z.
Definition selected_coordinate_bindings roles batch batch_upper column column_upper env:=
 env(canonical_batch_id roles)=Some(ScalarBinding(Bits Index batch)) /\
 env(canonical_batch_upper_id roles)=Some(ScalarBinding(Bits Index batch_upper)) /\
 env(canonical_column_id roles)=Some(ScalarBinding(Bits Index column)) /\
 env(canonical_column_upper_id roles)=Some(ScalarBinding(Bits Index column_upper)).
Theorem selected_continuation_frame_forgets_bounds:forall root P bounds rest,
 structured_continuation_frame root(fun env=>P env /\bounds)rest ->structured_continuation_frame root P rest.
Proof.
 intros root P bounds rest;induction rest as[|parent rest IH|loop rest IH];cbn;intros Frame.
 - exact I.
 - destruct Frame as[Part[[Original Bounds]Following]];split;[exact Part|];split;[exact Original|apply IH;exact Following].
 - destruct Frame as[Body[Part[[Original Bounds]Following]]];split;[exact Body|];split;[exact Part|];split;[exact Original|apply IH;exact Following].
Qed.
Theorem selected_control_frame_forgets_bounds:forall root P bounds control,
 structured_control_frame root(fun env=>P env /\bounds)control ->structured_control_frame root P control.
Proof.
 intros root P bounds control Frame;destruct control as[expected types region env rest|];[|exact I].
 destruct Frame as[Part[[Original Bounds]Following]];split;[exact Part|];split;[exact Original|].
 eapply selected_continuation_frame_forgets_bounds;exact Following.
Qed.
Inductive selected_branch_control iw scope cfg context base P leader_root idle_root bounds:thread_control->Prop:=
| SelectedBranchLeader:forall control,
 context_thread(execution_access_context context)=0%N ->
 contextual_value_control_admitted iw scope cfg context base control ->
 structured_control_frame leader_root(fun env=>P env /\bounds)control ->
 selected_branch_control iw scope cfg context base P leader_root idle_root bounds control
| SelectedBranchIdle:forall control,
 contextual_value_control_admitted iw scope cfg context base control ->
 structured_control_frame idle_root P control ->
 selected_branch_control iw scope cfg context base P leader_root idle_root bounds control.
Theorem selected_frame_property_stable:forall P bounds,
 environment_frame_property P ->environment_frame_property(fun env=>P env /\bounds).
Proof. intros P bounds Stable before after Frame[Original Bounds];split;[eapply Stable;eassumption|exact Bounds]. Qed.
Theorem selected_branch_progress:forall iw scope cfg context base P leader_root idle_root bounds control memory,
 scope context ->check_execution_context iw context=Returned tt ->environment_frame_property P ->
 selected_branch_control iw scope cfg context base P leader_root idle_root bounds control ->
 memory_initialized_extension base memory ->control<>ThreadFinished ->
 exists active final,step_thread iw cfg context control memory=Returned(active,final) /\
 selected_branch_control iw scope cfg context base P leader_root idle_root bounds active /\memory_initialized_extension base final.
Proof.
 intros iw scope cfg context base P leader_root idle_root bounds control memory Scope Context Stable Cap Initialized Unfinished.
 destruct Cap as[control Owner Typed Frame|control Typed Frame].
 - destruct(contextual_value_control_step _ _ _ _ _ _ _ Scope Context Typed Initialized Unfinished)as(active&final&Step&Next&Extension).
   exists active,final;split;[exact Step|];split;[|exact Extension].
   apply SelectedBranchLeader;[exact Owner|exact Next|].
   eapply structured_control_step_frame;[apply selected_frame_property_stable;exact Stable|exact Context|exact Frame|exact Step].
 - destruct(contextual_value_control_step _ _ _ _ _ _ _ Scope Context Typed Initialized Unfinished)as(active&final&Step&Next&Extension).
   exists active,final;split;[exact Step|];split;[|exact Extension].
   apply SelectedBranchIdle;[exact Next|];eapply structured_control_step_frame;eassumption.
Qed.
Theorem selected_branch_event_bounds:forall iw scope cfg context base P leader_root idle_root bounds control memory event,
 no_memory_regionb idle_root=true ->selected_branch_control iw scope cfg context base P leader_root idle_root bounds control ->
 thread_access iw cfg context control memory=Returned(Some event)->bounds.
Proof.
 intros iw scope cfg context base P leader_root idle_root bounds control memory event Idle Cap Access.
 destruct Cap as[control Owner Typed Frame|control Typed Frame].
 - destruct control as[expected types region env rest|];[|discriminate].
   destruct Frame as[Part[[Original Bounds]Parents]];exact Bounds.
 - rewrite(source_frame_no_memory_access _ _ _ _ _ _ _ Idle Frame)in Access;discriminate.
Qed.
Theorem selected_branch_has_original_post_control:forall iw scope cfg context base P leader_root idle_root bounds control,
 selected_branch_control iw scope cfg context base P leader_root idle_root bounds control ->
 owned_post_branch_control iw scope cfg context base P leader_root idle_root control.
Proof.
 intros iw scope cfg context base P leader_root idle_root bounds control Cap;destruct Cap.
 - apply OwnedPostLeader;[exact H|exact H0|];eapply selected_control_frame_forgets_bounds;exact H1.
 - apply OwnedPostIdle;assumption.
Qed.
Section SelectedCanonicalControl.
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
Local Notation following:=(postrelease_following _ _ _ _ dispatch).
Local Notation final_facts:=(contextual_prefix_facts _ _ _ _(postrelease_prefix_certificate _ _ _ _ dispatch)).
Local Notation boundary:=(canonical_post_boundary _ _ _ _ _ _ _ checked).
Local Notation frame:=(canonical_post_frame roles).
Definition selected_canonical_post_control cfg limits physical release P initial batch batch_upper column column_upper control:=
 (checked_pure_prefix_control iw(launch_context_scope shape)cfg(PhysicalContext limits physical)release final_facts guards boundary initial control /\
 frame P physical initial /\selected_coordinate_bindings roles batch batch_upper column column_upper initial)\/
 selected_branch_control iw(launch_context_scope shape)cfg(PhysicalContext limits physical)release(frame P physical)
  region(canonical_dispatch_idle _ _ _ _ dispatch)(selected_coordinate_bounds batch batch_upper column column_upper)control.
Theorem selected_canonical_post_has_original_control:forall cfg limits physical release P initial batch batch_upper column column_upper control,
 selected_canonical_post_control cfg limits physical release P initial batch batch_upper column column_upper control ->
 canonical_post_control _ _ _ _ _ _ _ checked cfg limits physical release P initial control.
Proof.
 intros cfg limits physical release P initial batch batch_upper column column_upper control Cap.
 destruct Cap as[[Guard[Frame Bindings]]|Branch];[left;split;assumption|right;eapply selected_branch_has_original_post_control;exact Branch].
Qed.
Theorem selected_canonical_post_from_published_models:forall cfg limits physical release P initial batch batch_upper column column_upper,
 admission_environment_models iw cfg(physical_access_context physical)release(canonical_post_upgraded_facts facts roles)initial ->
 frame P physical initial ->selected_coordinate_bindings roles batch batch_upper column column_upper initial ->
 selected_canonical_post_control cfg limits physical release P initial batch batch_upper column column_upper
  (ThreadRunning ReturnExit[]region initial FinishThread).
Proof.
 intros cfg limits physical release P initial batch batch_upper column column_upper Models Frame Bindings.
 left;split;[|split;assumption].
 assert(Cap:checked_pure_prefix_control iw(launch_context_scope shape)cfg(PhysicalContext limits physical)release final_facts guards boundary initial
  (ThreadRunning ReturnExit[](fold_right RegionDo boundary guards)initial FinishThread)).
 { rewrite <-(canonical_guard_final_facts _ _ _ _ _ _ _ checked);eapply checked_pure_prefix_initial;
   [apply(canonical_checked_guards_are_pure _ _ _ _ _ _ _ checked)|exact Models]. }
 unfold canonical_post_boundary in Cap;rewrite <-(postrelease_syntax _ _ _ _ dispatch)in Cap;exact Cap.
Qed.
Theorem selected_canonical_post_boundary_step:forall cfg limits physical release P initial batch batch_upper column column_upper env memory,
 launch_context_scope shape(PhysicalContext limits physical)->check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 environment_frame_property(P physical)->memory_initialized_extension release memory ->
 checked_pure_prefix_control iw(launch_context_scope shape)cfg(PhysicalContext limits physical)release final_facts guards boundary initial
  (ThreadRunning ReturnExit[]boundary env FinishThread)->
 frame P physical initial ->selected_coordinate_bindings roles batch batch_upper column column_upper initial ->
 exists active,step_thread iw cfg(PhysicalContext limits physical)(ThreadRunning ReturnExit[]boundary env FinishThread)memory=Returned(active,memory) /\
 selected_branch_control iw(launch_context_scope shape)cfg(PhysicalContext limits physical)release(frame P physical)
  region(canonical_dispatch_idle _ _ _ _ dispatch)(selected_coordinate_bounds batch batch_upper column column_upper)active.
Proof.
 intros cfg limits physical release P initial batch batch_upper column column_upper env memory Scope Context Stable Initialized Cap Initial Bindings.
 destruct(checked_pure_prefix_boundary _ _ _ _ _ _ _ _ _ _ Cap)as[Models History].
 assert(Frame:frame P physical env).
 { eapply canonical_post_frame_stable;[exact Stable|eapply pure_prefix_preserves_existing;exact History|exact Initial]. }
 destruct(actual_checked_void_branch_entry iw(launch_context_scope shape)cfg(PhysicalContext limits physical)release final_facts env memory
  condition(postrelease_yes _ _ _ _ dispatch)(postrelease_no _ _ _ _ dispatch)following FinishThread Scope Context Models
  (postrelease_condition_checked _ _ _ _ dispatch)(postrelease_yes_tree _ _ _ _ dispatch)(postrelease_no_tree _ _ _ _ dispatch)
  (postrelease_following_tree _ _ _ _ dispatch)(ContextualValueContinuationFinish _ _ _ _ _))as(bits&active&Lookup&Active&Step&Typed).
 exists active;split;[exact Step|].
 destruct(bits=?0)%Z eqn:Selected.
 - apply SelectedBranchIdle;[exact Typed|];rewrite Active;cbn[structured_control_frame structured_continuation_frame contextual_value_parent canonical_dispatch_idle].
   split;[apply StructuredPartYes;constructor|];split;[exact Frame|];split;[apply StructuredPartNext;constructor|];split;[exact Frame|exact I].
 - assert(Nonzero:bits<>0%Z)by(apply Z.eqb_neq;exact Selected).
   assert(Execute:eval_instruction_prefix(length guards)iw cfg(PhysicalContext limits physical)guards initial memory=Returned(0%nat,(env,memory))).
   { replace(length guards)with(length guards+0)%nat by apply Nat.add_0_r.
     eapply pure_prefix_history_actual_prefix;[apply(canonical_checked_guards_are_pure _ _ _ _ _ _ _ checked)|exact Context|exact History]. }
   rewrite(canonical_guard_syntax _ _ _ _ _ _ _ checked)in Execute.
   rewrite(canonical_condition_syntax _ _ _ _ _ _ _ checked)in Lookup.
   destruct Bindings as[Batch[BatchUpper[Column ColumnUpper]]].
   assert(Bounds:selected_coordinate_bounds batch batch_upper column column_upper).
   { unfold selected_coordinate_bounds;eapply actual_canonical_guard_prefix_selected_bounds;eassumption. }
   assert(Lane:dim_x(context_thread_coordinates physical)=0%Z).
   { eapply actual_conjoined_index_zero_guard_selects_leader;
     [apply canonical_guard_condition_node|apply canonical_guard_middle_node|apply canonical_guard_lane_node|exact Execute|
      exact(proj1(proj2 Initial))|exact(proj2(proj2 Initial))|exact Lookup|exact Nonzero]. }
   apply SelectedBranchLeader.
   + eapply canonical_one_dimensional_lane_zero_owner;
     [exact(canonical_block_y _ _ _ _ _ _ _ checked)|exact(canonical_block_z _ _ _ _ _ _ _ checked)|exact Scope|exact Context|exact Lane].
   + exact Typed.
   + rewrite Active;cbn[structured_control_frame structured_continuation_frame contextual_value_parent].
     split;[exact(proj1(canonical_checked_leader_and_following_scope _ _ _ _ _ _ _ checked))|];split;[split;assumption|].
     split;[exact(proj2(canonical_checked_leader_and_following_scope _ _ _ _ _ _ _ checked))|];split;[split;assumption|exact I].
Qed.
Theorem selected_canonical_post_progress:forall cfg limits physical release P initial batch batch_upper column column_upper control memory,
 launch_context_scope shape(PhysicalContext limits physical)->check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 environment_frame_property(P physical)->memory_initialized_extension release memory ->
 selected_canonical_post_control cfg limits physical release P initial batch batch_upper column column_upper control ->control<>ThreadFinished ->
 exists active final,step_thread iw cfg(PhysicalContext limits physical)control memory=Returned(active,final) /\
 selected_canonical_post_control cfg limits physical release P initial batch batch_upper column column_upper active /\memory_initialized_extension release final.
Proof.
 intros cfg limits physical release P initial batch batch_upper column column_upper control memory Scope Context Stable Initialized Cap Unfinished.
 destruct Cap as[[Guard[Frame Bindings]]|Branch].
 - destruct(actual_pure_prefix_history_boundary_cases _ _ _ _ _ _(proj2 Guard))as[[env Ready]|NotReady].
   + subst control;destruct(selected_canonical_post_boundary_step _ _ _ _ _ _ _ _ _ _ _ _ Scope Context Stable Initialized Guard Frame Bindings)as[active[Step Next]].
     exists active,memory;split;[exact Step|];split;[right;exact Next|exact Initialized].
   + destruct(checked_pure_prefix_progress _ _ _ _ _ _ _ _ _ _ _ Scope Context Initialized Guard NotReady)as[active[Step Next]].
     exists active,memory;split;[exact Step|];split;[left;split;[exact Next|split;assumption]|exact Initialized].
 - destruct(selected_branch_progress _ _ _ _ _ _ _ _ _ _ _ Scope Context(canonical_post_frame_stable roles P physical Stable)Branch Initialized Unfinished)
   as(active&final&Step&Next&Extension);exists active,final;split;[exact Step|];split;[right;exact Next|exact Extension].
Qed.
Theorem selected_canonical_post_step_preserves:forall cfg limits physical release P initial batch batch_upper column column_upper control memory active final,
 launch_context_scope shape(PhysicalContext limits physical)->check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 environment_frame_property(P physical)->memory_initialized_extension release memory ->
 selected_canonical_post_control cfg limits physical release P initial batch batch_upper column column_upper control ->
 step_thread iw cfg(PhysicalContext limits physical)control memory=Returned(active,final)->
 selected_canonical_post_control cfg limits physical release P initial batch batch_upper column column_upper active /\memory_initialized_extension release final.
Proof.
 intros cfg limits physical release P initial batch batch_upper column column_upper control memory active final Scope Context Stable Initialized Cap Step.
 assert(Unfinished:control<>ThreadFinished)by(intros Equal;subst;unfold step_thread in Step;rewrite Context in Step;discriminate).
 destruct(selected_canonical_post_progress _ _ _ _ _ _ _ _ _ _ _ _ Scope Context Stable Initialized Cap Unfinished)as(next&memory'&Actual&Next&Extension).
 rewrite Step in Actual;inversion Actual;subst;auto.
Qed.
Theorem selected_canonical_post_event_bounds:forall cfg limits physical release P initial batch batch_upper column column_upper control memory event,
 selected_canonical_post_control cfg limits physical release P initial batch batch_upper column column_upper control ->
 thread_access iw cfg(PhysicalContext limits physical)control memory=Returned(Some event)->
 selected_coordinate_bounds batch batch_upper column column_upper.
Proof.
 intros cfg limits physical release P initial batch batch_upper column column_upper control memory event Cap Access.
 destruct Cap as[[Guard[Frame Bindings]]|Branch].
 - rewrite(canonical_post_guard_no_memory_event _ _ _ _ _ _ _ checked _ _ _ _ _ _ _ Guard)in Access;discriminate.
 - eapply selected_branch_event_bounds;[exact(canonical_idle_no_memory _ _ _ _ _ _ _ checked)|exact Branch|exact Access].
Qed.
Theorem selected_canonical_post_empty_columns_have_no_event:forall cfg limits physical release P initial batch batch_upper column control memory event,
 selected_canonical_post_control cfg limits physical release P initial batch batch_upper column 0%Z control ->
 thread_access iw cfg(PhysicalContext limits physical)control memory=Returned(Some event)->False.
Proof. intros;pose proof(selected_canonical_post_event_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ H H0)as[_ Empty];lia. Qed.
Theorem selected_canonical_post_control_positive:forall cfg limits physical release P initial batch batch_upper column column_upper control,
 selected_canonical_post_control cfg limits physical release P initial batch batch_upper column column_upper control ->control_positive control.
Proof. intros;eapply canonical_post_control_positive;eapply selected_canonical_post_has_original_control;exact H. Qed.
End SelectedCanonicalControl.
