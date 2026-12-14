(** Released loads retain original caller allocation or actual owned block scope. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding RuntimeMemory RuntimeStructured SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Visibility.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence MemoryTotality LaunchContext ThreadStep Trace AccessEvents.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.IterationControl readonly.ReadonlyGlobalPrefixContext correspondence.OriginalInputOutputEvents readonly.ReadonlyPrefixReadSetTransport execution.StructuredControlFrame collective.BlockPhaseConflicts.
From Kcert.Analyses Require Import publication.OwnedBlockWordPublication.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax.
From Kcert.Analyses Require Import correspondence.CanonicalPostFactory.
From Kcert.Analyses Require Import correspondence.CanonicalPostControl.
Import ListNotations.
Theorem initialized_extension_retains_allocation_domain :forall first memory id allocation,
 memory_initialized_extension first memory ->first id=Some allocation ->
 exists actual,memory id=Some actual /\allocation_domain actual=allocation_domain allocation.
Proof.
 intros first memory id allocation Extension Known.
 destruct(initialized_extension_preserves_known_header _ _ _ _ Extension Known)as[actual[Lookup Header]].
 exists actual;split;[exact Lookup|].
 destruct allocation,actual;unfold allocation_header in Header;cbn in Header;inversion Header;reflexivity.
Qed.
Theorem actual_runtime_load_has_known_domain :forall iw cfg owner memory binding args value event view allocation,
 runtime_view_layout binding=Some view ->memory(view_allocation view)=Some allocation ->
 traced_runtime_memref_load iw cfg owner memory binding args=Returned(value,event)->
 event_domain event=allocation_domain allocation /\event_mode event=ReadAccess.
Proof.
 intros iw cfg owner memory binding args value event view allocation Layout Known Load.
 destruct(traced_runtime_load_origin _ _ _ _ _ _ _ _ Load)as[actual[container[Actual[Recorded Converted]]]].
 rewrite Layout in Actual;injection Actual as Same;subst actual.
 destruct(traced_memref_load_faithful _ _ _ _ _ _ _ _ Recorded)as[Valid[Read[Owner[Allocation Rest]]]].
 destruct Valid as[found[Lookup[Domain Tail]]];rewrite Allocation,Known in Lookup;injection Lookup as Same;subst found.
 split;[exact Domain|exact(proj1 Read)].
Qed.
Definition original_post_view_frame roles parameters values partial_view flag_view env:=
 parameter_environment parameters values env /\env(canonical_partial_id roles)=Some(FloatingMemrefBinding Binary32 partial_view) /\env(canonical_flag_id roles)=Some(MemrefBinding flag_view).
Theorem original_post_view_frame_stable :forall roles parameters values partial_view flag_view,
 environment_frame_property(original_post_view_frame roles parameters values partial_view flag_view).
Proof.
 intros roles parameters values partial_view flag_view before after Frame[Parameters[Partial Flag]];split.
 - eapply parameter_environment_preserved;eassumption.
 - split;eapply Frame;eassumption.
Qed.
Definition same_block_scratch_headers release partial_view flag_view block:=
 (exists allocation,release(view_allocation partial_view)=Some allocation /\allocation_domain allocation=WorkgroupDomain block) /\
 (exists allocation,release(view_allocation flag_view)=Some allocation /\allocation_domain allocation=WorkgroupDomain block).
Theorem actual_post_scratch_load_event :forall roles iw cfg context release memory env partial_view flag_view expected types result view indices following rest event,
 memory_initialized_extension release memory ->
 env(canonical_partial_id roles)=Some(FloatingMemrefBinding Binary32 partial_view)->env(canonical_flag_id roles)=Some(MemrefBinding flag_view)->
 same_block_scratch_headers release partial_view flag_view(context_block(execution_access_context context))->
 (view=canonical_partial_id roles \/view=canonical_flag_id roles)->
 thread_access iw cfg context(ThreadRunning expected types(RegionDo(LoadInstruction result view indices)following)env rest)memory=Returned(Some event)->
 event_domain event=WorkgroupDomain(context_block(event_owner event)) /\event_mode event=ReadAccess.
Proof.
 intros roles iw cfg context release memory env partial_view flag_view expected types result view indices following rest event
 Extension Partial Flag[PartialHeader FlagHeader]View Access.
 pose proof(proj2(thread_access_valid _ _ _ _ _ _ Access))as Owner.
 cbn[thread_access]in Access;unfold lookup_runtime_view in Access.
 destruct View as[View|View];subst view;
 [rewrite Partial in Access;destruct PartialHeader as[allocation[Known Domain]]|
  rewrite Flag in Access;destruct FlagHeader as[allocation[Known Domain]]];cbn[bind_execution]in Access.
 all:destruct(lookup_scalars env indices)as[args|reason| |reason|reason]eqn:Args;cbn[bind_execution]in Access;try discriminate.
 - destruct(traced_runtime_memref_load iw cfg(execution_access_context context)memory(FloatingMemrefBinding Binary32 partial_view)args)
   as[[value recorded]|reason| |reason|reason]eqn:Load;cbn[bind_execution]in Access;try discriminate;injection Access as Same;subst recorded.
   destruct(initialized_extension_retains_allocation_domain _ _ _ _ Extension Known)as[actual[Lookup SameDomain]].
   destruct(actual_runtime_load_has_known_domain iw cfg(execution_access_context context)memory
   (FloatingMemrefBinding Binary32 partial_view)args value event partial_view actual eq_refl Lookup Load)as[RecordedDomain Mode].
   rewrite Owner;split;[rewrite RecordedDomain,SameDomain;exact Domain|exact Mode].
 - destruct(traced_runtime_memref_load iw cfg(execution_access_context context)memory(MemrefBinding flag_view)args)
   as[[value recorded]|reason| |reason|reason]eqn:Load;cbn[bind_execution]in Access;try discriminate;injection Access as Same;subst recorded.
   destruct(initialized_extension_retains_allocation_domain _ _ _ _ Extension Known)as[actual[Lookup SameDomain]].
   destruct(actual_runtime_load_has_known_domain iw cfg(execution_access_context context)memory
   (MemrefBinding flag_view)args value event flag_view actual eq_refl Lookup Load)as[RecordedDomain Mode].
   rewrite Owner;split;[rewrite RecordedDomain,SameDomain;exact Domain|exact Mode].
Qed.
Theorem actual_post_original_load_event :forall iw cfg signature schema values entries parameters instructions env context memory expected types result view indices following rest event,
 input_contract_valid iw cfg signature schema values entries ->parameter_environment parameters values env ->
 direct_parameter_loadsb parameters instructions=true ->In view(readonly_prefix_views instructions)->
 thread_access iw cfg context(ThreadRunning expected types(RegionDo(LoadInstruction result view indices)following)env rest)memory=Returned(Some event)->
 global_read_event event /\In(event_allocation event)(original_input_allocation_ids parameters values instructions).
Proof.
 intros iw cfg signature schema values entries parameters instructions env context memory expected types result view indices following rest event
 Contract Parameters Direct Member Access;cbn[thread_access]in Access;unfold lookup_runtime_view in Access.
 destruct(env view)as[binding|]eqn:Known;cbn[bind_execution]in Access;try discriminate;
 destruct binding as[scalar|descriptor|floating|format descriptor];cbn[bind_execution]in Access;try discriminate.
 all:destruct(lookup_scalars env indices)as[args|reason| |reason|reason]eqn:Args;cbn[bind_execution]in Access;try discriminate.
 - destruct(traced_runtime_memref_load iw cfg(execution_access_context context)memory(MemrefBinding descriptor)args)
   as[[value recorded]|reason| |reason|reason]eqn:Load;cbn[bind_execution]in Access;try discriminate;injection Access as Same;subst recorded;
   eapply checked_original_load_input_event;eassumption.
 - destruct(traced_runtime_memref_load iw cfg(execution_access_context context)memory(FloatingMemrefBinding format descriptor)args)
   as[[value recorded]|reason| |reason|reason]eqn:Load;cbn[bind_execution]in Access;try discriminate;injection Access as Same;subst recorded;
   eapply checked_original_load_input_event;eassumption.
Qed.
Section CanonicalReadEvents.
Variable iw:index_width.
Variable shape:launch_shape.
Variable facts:admission_facts.
Variable roles:canonical_post_roles.
Variable parameters:list(nat*runtime_type).
Variable instructions:list structured_instruction.
Variable region:structured_region.
Variable checked:checked_canonical_post iw shape facts roles parameters instructions region.
Theorem canonical_post_memory_read_or_output_source :forall cfg limits physical release initial control memory event signature schema values entries partial_view flag_view,
 input_contract_valid iw cfg signature schema values entries ->memory_initialized_extension release memory ->
 same_block_scratch_headers release partial_view flag_view(context_block(physical_access_context physical))->
 canonical_post_control iw shape facts roles parameters instructions region checked cfg limits physical release
 (fun _=>original_post_view_frame roles parameters values partial_view flag_view)initial control ->
 thread_access iw cfg(PhysicalContext limits physical)control memory=Returned(Some event)->
 context_thread(event_owner event)=0%N /\
 ((global_read_event event /\In(event_allocation event)(original_input_allocation_ids parameters values instructions))\/
  (event_domain event=WorkgroupDomain(context_block(event_owner event)) /\event_mode event=ReadAccess)\/
  (exists expected types value indices following env rest,
   control=ThreadRunning expected types(RegionDo(StoreInstruction(canonical_output_view roles)value indices)following)env rest /\
   parameter_environment parameters values env)).
Proof.
 intros cfg limits physical release initial control memory event signature schema values entries partial_view flag_view
 Contract Initialized Headers Cap Access.
 destruct(canonical_post_event_source_role iw shape facts roles parameters instructions region checked cfg limits physical release
 (fun _=>original_post_view_frame roles parameters values partial_view flag_view)initial control memory event Cap Access)
 as[Owner(expected&types&following&env&rest&Frame&Role)].
 destruct Frame as[Parameters[Partial Flag]];split;[exact Owner|].
 destruct Role as[(result&view&indices&Control&View)|(value&indices&Control)].
 - destruct View as[Original|Scratch].
   + left;eapply actual_post_original_load_event;[exact Contract|exact Parameters|exact(canonical_source_direct _ _ _ _ _ _ _ checked)|
     apply(canonical_input_scopeb_sound _ _ (canonical_source_scope _ _ _ _ _ _ _ checked));exact Original|rewrite <-Control;exact Access].
   + right;left;eapply actual_post_scratch_load_event with(roles:=roles)(context:=PhysicalContext limits physical);
     [exact Initialized|exact Partial|exact Flag|exact Headers|exact Scratch|rewrite <-Control;exact Access].
 - right;right;exists expected,types,value,indices,following,env,rest;auto.
Qed.
End CanonicalReadEvents.
