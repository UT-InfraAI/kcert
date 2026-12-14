(** Released branches retain checked execution, source membership and ownership. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep Trace AccessEvents.
From Kcert.Analyses Require Import contextual.ContextualValueControlAdmission execution.StructuredControlFrame execution.StructuredFootprints.
Import ListNotations.
Definition no_memory_instructionb instruction:=match instruction with
 |LoadInstruction _ _ _|StoreInstruction _ _ _=>false|_=>true end.
Definition no_memory_regionb region:=forallb no_memory_instructionb(structured_instructions region).
Theorem source_frame_no_memory_access :forall root P iw cfg context control memory,
 no_memory_regionb root=true ->structured_control_frame root P control ->
 thread_access iw cfg context control memory=Returned None.
Proof.
 intros root P iw cfg context control memory NoneAllowed Frame.
 destruct control as[expected types region env rest|];[|reflexivity].
 destruct Frame as[Part[Current Parents]];destruct region as[kind operands|instruction following];[reflexivity|].
 assert(Member:In instruction(structured_instructions root)).
 { eapply structured_region_part_instructions;[exact Part|];cbn[structured_instructions];left;reflexivity. }
 unfold no_memory_regionb in NoneAllowed;apply forallb_forall with(x:=instruction)in NoneAllowed;[|exact Member].
 destruct instruction;cbn[no_memory_instructionb]in NoneAllowed;try discriminate;reflexivity.
Qed.
Inductive owned_post_branch_control iw scope cfg context base P leader_root idle_root:thread_control->Prop :=
| OwnedPostLeader:forall control,
 context_thread(execution_access_context context)=0%N ->
 contextual_value_control_admitted iw scope cfg context base control ->
 structured_control_frame leader_root P control ->
 owned_post_branch_control iw scope cfg context base P leader_root idle_root control
| OwnedPostIdle:forall control,
 contextual_value_control_admitted iw scope cfg context base control ->
 structured_control_frame idle_root P control ->
 owned_post_branch_control iw scope cfg context base P leader_root idle_root control.
Theorem owned_post_branch_progress :forall iw scope cfg context base P leader_root idle_root control memory,
 scope context ->check_execution_context iw context=Returned tt ->environment_frame_property P ->
 owned_post_branch_control iw scope cfg context base P leader_root idle_root control ->
 memory_initialized_extension base memory ->control<>ThreadFinished ->
 exists active final,step_thread iw cfg context control memory=Returned(active,final) /\
 owned_post_branch_control iw scope cfg context base P leader_root idle_root active /\
 memory_initialized_extension base final.
Proof.
 intros iw scope cfg context base P leader_root idle_root control memory Scope Context Stable Cap Initialized Unfinished.
 destruct Cap as[control Owner Typed Source|control Typed Source].
 - destruct(contextual_value_control_step _ _ _ _ _ _ _ Scope Context Typed Initialized Unfinished)
   as(active&final&Step&Next&Extension);exists active,final;split;[exact Step|];split.
   + apply OwnedPostLeader;[exact Owner|exact Next|eapply structured_control_step_frame;eassumption].
   + exact Extension.
 - destruct(contextual_value_control_step _ _ _ _ _ _ _ Scope Context Typed Initialized Unfinished)
   as(active&final&Step&Next&Extension);exists active,final;split;[exact Step|];split.
   + apply OwnedPostIdle;[exact Next|eapply structured_control_step_frame;eassumption].
   + exact Extension.
Qed.
Theorem owned_post_branch_step_preserves :forall iw scope cfg context base P leader_root idle_root control memory active final,
 scope context ->check_execution_context iw context=Returned tt ->environment_frame_property P ->
 owned_post_branch_control iw scope cfg context base P leader_root idle_root control ->
 memory_initialized_extension base memory ->step_thread iw cfg context control memory=Returned(active,final)->
 owned_post_branch_control iw scope cfg context base P leader_root idle_root active /\memory_initialized_extension base final.
Proof.
 intros iw scope cfg context base P leader_root idle_root control memory active final Scope Context Stable Cap Initialized Step.
 assert(Unfinished:control<>ThreadFinished).
 { intros Equal;subst;unfold step_thread in Step;rewrite Context in Step;discriminate. }
 destruct(owned_post_branch_progress _ _ _ _ _ _ _ _ _ _ Scope Context Stable Cap Initialized Unfinished)
 as(next&memory'&Actual&Next&Extension);rewrite Step in Actual;inversion Actual;subst;auto.
Qed.
Theorem owned_post_branch_memory_event_source :forall iw scope cfg context base P leader_root idle_root control memory event,
 no_memory_regionb idle_root=true ->owned_post_branch_control iw scope cfg context base P leader_root idle_root control ->
 thread_access iw cfg context control memory=Returned(Some event)->
 context_thread(event_owner event)=0%N /\exists expected types instruction following env rest,
 control=ThreadRunning expected types(RegionDo instruction following)env rest /\
 In instruction(structured_instructions leader_root) /\P env /\
 ((exists result view indices,instruction=LoadInstruction result view indices)\/
  (exists view value indices,instruction=StoreInstruction view value indices)).
Proof.
 intros iw scope cfg context base P leader_root idle_root control memory event Idle Cap Access.
 destruct Cap as[control Owner Typed Source|control Typed Source].
 - split.
   + rewrite(proj2(thread_access_valid _ _ _ _ _ _ Access));exact Owner.
   + destruct control as[expected types region env rest|];[|discriminate].
     destruct Source as[Part[Current Parents]];destruct region as[kind operands|instruction following];[discriminate|].
     assert(Member:In instruction(structured_instructions leader_root)).
     { eapply structured_region_part_instructions;[exact Part|];cbn[structured_instructions];left;reflexivity. }
     exists expected,types,instruction,following,env,rest;split;[reflexivity|];split;[exact Member|];split;[exact Current|].
     destruct instruction;cbn[thread_access]in Access;try discriminate.
     * left;eexists;eexists;eexists;reflexivity.
     * right;eexists;eexists;eexists;reflexivity.
 - rewrite(source_frame_no_memory_access _ _ _ _ _ _ _ Idle Source)in Access;discriminate.
Qed.
