(** All direct caller stores can retain an inferred nested read set.
    Separation is checked from the source signature and existing contract. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence LaunchContext.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import readonly.ReadonlyViewInference readonly.ReadonlyFixedViews readonly.ReadonlyAllocationLocalTransport execution.IterationControl execution.IterationIndependence base.InputFacts base.ContractArguments.
Import ListNotations.

Fixpoint region_write_view_ids body:=match body with
 |RegionEnd _ _=>[]
 |RegionDo instruction following=>
 (match instruction with
 |StoreInstruction view _ _=>[view]
 |IfInstruction _ _ _ yes no=>region_write_view_ids yes++region_write_view_ids no
 |ForInstruction _ _ _ _ _ _ _ _ nested=>region_write_view_ids nested
 |_=>[]end)++region_write_view_ids following end.
Definition inferred_read_write_separationb parameters schema reads writes:=
 forallb(fun read=>forallb(fun write=>
 match find_read_view_parameter parameters read,find_read_view_parameter parameters write with
 |Some first,Some second=>iteration_separation_check schema first second|_,_=>false end)writes)reads.

Lemma inferred_parameter_argument_view:forall parameters values environment id position binding view,
 parameter_environment parameters values environment->find_read_view_parameter parameters id=Some position->
 environment id=Some binding->runtime_view_layout binding=Some view->argument_view values position=Some view.
Proof.
 intros parameters values environment id position binding view Parameters Found Known Layout.
 destruct(find_read_view_parameter_sound _ _ _ Found)as[ty[Position Memref]].
 destruct(Parameters _ _ _ Position)as[actual[Value Env]].
 rewrite Known in Env;injection Env as Equal;subst actual.
 unfold argument_view;rewrite Value;destruct binding;exact Layout.
Qed.

Theorem checked_inferred_read_write_allocations:forall iw cfg parameters schema values entries reads writes read_env write_env read write
 read_binding write_binding source destination,
 input_contract_valid iw cfg(map snd parameters)schema values entries->
 parameter_environment parameters values read_env->parameter_environment parameters values write_env->
 inferred_read_write_separationb parameters schema reads writes=true->In read reads->In write writes->
 read_env read=Some read_binding->write_env write=Some write_binding->
 runtime_view_layout read_binding=Some source->runtime_view_layout write_binding=Some destination->
 view_allocation source<>view_allocation destination.
Proof.
 intros iw cfg parameters schema values entries reads writes read_env write_env read write read_binding write_binding source destination
 Contract ReadParameters WriteParameters Checked Read Write ReadKnown WriteKnown Source Destination.
 unfold inferred_read_write_separationb in Checked.
 apply forallb_forall with(x:=read)in Checked;[|exact Read].
 apply forallb_forall with(x:=write)in Checked;[|exact Write].
 destruct(find_read_view_parameter parameters read)as[first|]eqn:First;[|discriminate].
 destruct(find_read_view_parameter parameters write)as[second|]eqn:Second;[|discriminate].
 pose proof(inferred_parameter_argument_view _ _ _ _ _ _ _ ReadParameters First ReadKnown Source)as ReadView.
 pose proof(inferred_parameter_argument_view _ _ _ _ _ _ _ WriteParameters Second WriteKnown Destination)as WriteView.
 apply iteration_separation_check_sound in Checked as[Forward|Reverse].
 - destruct(input_contract_separation_fact _ _ _ _ _ _ _ Contract Forward)as[a[b[A[B Different]]]].
   cbn in A,B;rewrite ReadView in A;injection A as <-;rewrite WriteView in B;injection B as <-;exact Different.
 - destruct(input_contract_separation_fact _ _ _ _ _ _ _ Contract Reverse)as[a[b[A[B Different]]]].
   cbn in A,B;rewrite WriteView in A;injection A as <-;rewrite ReadView in B;injection B as <-;congruence.
Qed.

Theorem checked_caller_store_separates_inferred_reads:forall iw cfg parameters schema values entries reads writes read_env write_env write binding destination,
 input_contract_valid iw cfg(map snd parameters)schema values entries->
 parameter_environment parameters values read_env->parameter_environment parameters values write_env->
 inferred_read_write_separationb parameters schema reads writes=true->In write writes->
 write_env write=Some binding->runtime_view_layout binding=Some destination->
 fixed_views_store_separateb reads read_env binding=true.
Proof.
 intros iw cfg parameters schema values entries reads writes read_env write_env write binding destination
 Contract ReadParameters WriteParameters Checked Write Known Destination.
 unfold fixed_views_store_separateb;rewrite Destination;apply forallb_forall;intros read Read.
 unfold inferred_read_write_separationb in Checked.
 pose proof Checked as Pairs;apply forallb_forall with(x:=read)in Pairs;[|exact Read].
 apply forallb_forall with(x:=write)in Pairs;[|exact Write].
 destruct(find_read_view_parameter parameters read)as[position|]eqn:Position;[|discriminate].
 destruct(find_read_view_parameter_sound _ _ _ Position)as[ty[PositionFact Memref]].
 destruct(ReadParameters _ _ _ PositionFact)as[value[Value Env]];rewrite Env.
 assert(Signature:nth_error(map snd parameters)position=Some ty)by(rewrite nth_error_map,PositionFact;reflexivity).
 pose proof(ContractArguments.input_contract_argument_type _ _ _ _ _ _ _ _ _ Contract Signature Value)as Typed.
 destruct(typed_memref_parameter_has_view _ _ _ Memref Typed)as[source Layout];rewrite Layout.
 apply Bool.negb_true_iff;apply Nat.eqb_neq.
 eapply checked_inferred_read_write_allocations with(parameters:=parameters)(schema:=schema)(values:=values)(entries:=entries)
 (read_env:=read_env)(write_env:=write_env)(reads:=reads)(writes:=writes)(read:=read)(write:=write)(read_binding:=value)(write_binding:=binding);eassumption.
Qed.

Theorem inferred_caller_store_frames_reads:forall iw cfg parameters schema values entries reads writes read_env write_env write binding args value before after owner,
 input_contract_valid iw cfg(map snd parameters)schema values entries->
 parameter_environment parameters values read_env->parameter_environment parameters values write_env->
 inferred_read_write_separationb parameters schema reads writes=true->In write writes->write_env write=Some binding->
 eval_runtime_memref_store iw cfg owner before binding args value=Returned after->
 fixed_views_memory_agree reads read_env after before.
Proof.
 intros iw cfg parameters schema values entries reads writes read_env write_env write binding args value before after
 owner Contract ReadParameters WriteParameters Checked Write Known Execute.
 destruct(successful_runtime_store_admits_descriptor _ _ _ _ _ _ _ _ Execute)as[destination[Layout Admit]].
 eapply checked_store_preserves_fixed_views;[|exact Execute].
 eapply checked_caller_store_separates_inferred_reads;eassumption.
Qed.

Lemma fixed_views_memory_agree_sym:forall views environment first second,
 fixed_views_memory_agree views environment first second->fixed_views_memory_agree views environment second first.
Proof.
 intros views environment first second Agree id binding view Member Known Layout.
 specialize(Agree _ _ _ Member Known Layout);unfold one_allocation_agreement in Agree|-*.
 destruct(first(view_allocation view)),(second(view_allocation view));try contradiction;auto using allocation_equiv_sym.
Qed.
Lemma fixed_views_memory_agree_trans:forall views environment first second third,
 fixed_views_memory_agree views environment first second->fixed_views_memory_agree views environment second third->
 fixed_views_memory_agree views environment first third.
Proof.
 intros views environment first second third Left Right id binding view Member Known Layout.
 specialize(Left _ _ _ Member Known Layout);specialize(Right _ _ _ Member Known Layout).
 unfold one_allocation_agreement in Left,Right|-*.
 destruct(first(view_allocation view)),(second(view_allocation view)),(third(view_allocation view));
 try contradiction;auto;eapply allocation_equiv_trans;eassumption.
Qed.


From Kcert.Spec.machine Require Import AccessEvents Trace OperationalCommutation.
Definition inferred_write_event_origin parameters values writes event:=
 event_domain event<>GlobalDomain\/
 exists id position view,In id writes/\find_read_view_parameter parameters id=Some position/\
 argument_view values position=Some view/\event_allocation event=view_allocation view.
Definition inferred_trace_write_origins parameters values writes events:=
 Forall(fun event=>match event with
 |MemoryEvent access=>event_mode access=WriteAccess->inferred_write_event_origin parameters values writes access
 |PublicationEvent _=>True end)events.

Theorem checked_inferred_write_origin_avoids_read:forall iw cfg parameters schema values entries reads writes environment read binding source event,
 input_contract_valid iw cfg(map snd parameters)schema values entries->parameter_environment parameters values environment->
 inferred_read_write_separationb parameters schema reads writes=true->In read reads->
 environment read=Some binding->runtime_view_layout binding=Some source->
 inferred_write_event_origin parameters values writes event->
 event_domain event=GlobalDomain->view_allocation source<>event_allocation event.
Proof.
 intros iw cfg parameters schema values entries reads writes environment read binding source event
 Contract Parameters Checked Read Known Layout Origin Global.
 destruct Origin as[Other|[write[position[destination[Write[Found[Argument Identity]]]]]]];[contradiction|].
 unfold inferred_read_write_separationb in Checked.
 apply forallb_forall with(x:=read)in Checked;[|exact Read].
 apply forallb_forall with(x:=write)in Checked;[|exact Write].
 destruct(find_read_view_parameter parameters read)as[first|]eqn:First;[|discriminate].
 rewrite Found in Checked.
 pose proof(inferred_parameter_argument_view _ _ _ _ _ _ _ Parameters First Known Layout)as ReadView.
 rewrite Identity;apply iteration_separation_check_sound in Checked as[Forward|Reverse].
 - destruct(input_contract_separation_fact _ _ _ _ _ _ _ Contract Forward)as[a[b[A[B Different]]]].
   cbn in A,B;rewrite ReadView in A;injection A as <-;rewrite Argument in B;injection B as <-;exact Different.
 - destruct(input_contract_separation_fact _ _ _ _ _ _ _ Contract Reverse)as[a[b[A[B Different]]]].
   cbn in A,B;rewrite Argument in A;injection A as <-;rewrite ReadView in B;injection B as <-;congruence.
Qed.

Theorem inferred_reference_trace_keeps_read_allocation:forall iw cfg parameters schema values entries reads writes environment read binding source,
 input_contract_valid iw cfg(map snd parameters)schema values entries->parameter_environment parameters values environment->
 inferred_read_write_separationb parameters schema reads writes=true->In read reads->
 environment read=Some binding->runtime_view_layout binding=Some source->
 forall events,inferred_trace_write_origins parameters values writes events->forall initial final allocation,
 reference_trace iw cfg initial events final->initial(view_allocation source)=Some allocation->allocation_domain allocation=GlobalDomain->
 final(view_allocation source)=initial(view_allocation source).
Proof.
 intros iw cfg parameters schema values entries reads writes environment read binding source
 Contract Parameters Checked Read Known Layout events Roles.
 induction Roles as[|event events Origin Roles IH];intros initial final allocation Execute Present Global.
 - inversion Execute;reflexivity.
 - inversion Execute as[|before middle after event' following Head Tail];subst.
   inversion Head as[before access Valid Load|before written access Valid Effect|before publication];subst.
   + eapply IH;eassumption.
   + assert(Different:view_allocation source<>event_allocation access).
     { destruct(event_domain access)eqn:Domain.
       - eapply checked_inferred_write_origin_avoids_read;
         [exact Contract|exact Parameters|exact Checked|exact Read|exact Known|exact Layout|apply Origin;exact(proj1 Effect)|exact Domain].
       - intros Equal;destruct Valid as[actual[Lookup[ActualDomain Rest]]].
         rewrite <-Equal,Present in Lookup;injection Lookup as Same;subst actual;congruence.
       - intros Equal;destruct Valid as[actual[Lookup[ActualDomain Rest]]].
         rewrite <-Equal,Present in Lookup;injection Lookup as Same;subst actual;congruence. }
     pose proof(write_event_frame_other _ _ _ _ _ Effect Different)as Frame.
     rewrite(IH middle final allocation Tail ltac:(rewrite Frame;exact Present)Global);exact Frame.
   + eapply IH;eassumption.
Qed.

Theorem checked_reference_trace_frames_inferred_reads:forall iw cfg parameters schema values entries reads writes environment events initial final,
 input_contract_valid iw cfg(map snd parameters)schema values entries->parameter_environment parameters values environment->
 direct_read_view_parametersb parameters reads=true->inferred_read_write_separationb parameters schema reads writes=true->
 caller_allocations_present entries initial->inferred_trace_write_origins parameters values writes events->
 reference_trace iw cfg initial events final->fixed_views_memory_agree reads environment final initial.
Proof.
 intros iw cfg parameters schema values entries reads writes environment events initial final
 Contract Parameters Direct Checked Caller Roles Execute id binding view Read Known Layout.
 destruct(checked_parameter_read_view _ _ _ _ _ _ _ _ _ Contract Parameters Direct Read)as[actual[descriptor[Binding[Descriptor Valid]]]].
 rewrite Known in Binding;injection Binding as Same;subst actual;rewrite Layout in Descriptor;injection Descriptor as Same;subst descriptor.
 destruct Valid as[Space[Admit[allocation[Present Live]]]].
 destruct(admit_descriptor_sound _ _ _ _ Admit)as[_[actual[Actual[_[Domain Rest]]]]].
 rewrite Present in Actual;injection Actual as Same;subst actual.
 assert(Global:allocation_domain allocation=GlobalDomain).
 { rewrite Space in Domain;destruct(allocation_domain allocation);cbn in Domain;congruence. }
 assert(Initial:initial(view_allocation view)=Some allocation)by(apply Caller;exact Present).
 assert(Kept:final(view_allocation view)=initial(view_allocation view)).
 { eapply inferred_reference_trace_keeps_read_allocation;
 [exact Contract|exact Parameters|exact Checked|exact Read|exact Known|exact Layout|exact Roles|exact Execute|exact Initial|exact Global]. }
 unfold one_allocation_agreement;rewrite Kept,Initial;apply allocation_equiv_refl.
Qed.

From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import Interleaving Barrier.
Theorem checked_collective_run_frames_inferred_reads:forall parameters schema values entries reads writes environment schedule initial final events,
 input_contract_valid(launch_index_width(settings_limits(collective_settings initial)))(settings_memory(collective_settings initial))
 (map snd parameters)schema values entries->parameter_environment parameters values environment->
 direct_read_view_parametersb parameters reads=true->inferred_read_write_separationb parameters schema reads writes=true->
 caller_allocations_present entries(collective_memory initial)->inferred_trace_write_origins parameters values writes events->
 run_trace schedule initial=Returned(final,events)->
 fixed_views_memory_agree reads environment(collective_memory final)(collective_memory initial).
Proof.
 intros;eapply checked_reference_trace_frames_inferred_reads;
 [exact H|exact H0|exact H1|exact H2|exact H3|exact H4|eapply run_trace_reference_memory;exact H5].
Qed.
