(** Checked source reads retain their original allocation provenance.
    The checker uses existing caller separation clauses and original parameter
    positions. No caller supplies a memory-frame or read-event callback. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory RuntimeTypes.
From Kcert.Spec.machine Require Import ByteMemory Memref AccessEvents KernelArguments OperationalReplay.
From Kcert.Spec.problem Require Import InputContract FloatingObservation NumericalObservation.
From Kcert.Analyses Require Import execution.IterationFootprints execution.IterationControl execution.IterationIndependence base.InputFacts readonly.ReadonlyPrefixReadSetTransport memory.NumericalOutputStore.
Import ListNotations.
Open Scope Z_scope.

Definition direct_parameter_reads_separatedb parameters schema output instructions :=
 forallb(fun id=>match find_iteration_view parameters id with
 | Some(position,_,_)=>iteration_separation_check schema position output
 | None=>false end)(readonly_prefix_views instructions).

Lemma parameter_environment_argument_view:forall parameters values environment id position width extent binding view,
 parameter_environment parameters values environment ->
 find_iteration_view parameters id=Some(position,width,extent)->
 environment id=Some binding ->runtime_view_layout binding=Some view ->
 argument_view values position=Some view.
Proof.
 intros parameters values environment id position width extent binding view Parameters Found Known Layout.
 destruct(find_iteration_view_sound _ _ _ _ _ Found)as[ty[Position Shape]].
 destruct(Parameters _ _ _ Position)as[actual[Value Env]].
 rewrite Known in Env;inversion Env;subst actual.
 unfold argument_view;rewrite Value;destruct binding;exact Layout.
Qed.

Lemma checked_parameter_read_allocation:forall iw cfg signature schema values entries parameters environment output output_view
 instructions id binding args value event source context,
 input_contract_valid iw cfg signature schema values entries ->
 parameter_environment parameters values environment ->
 argument_view values output=Some output_view ->
 direct_parameter_reads_separatedb parameters schema output instructions=true ->
 In id(readonly_prefix_views instructions)->environment id=Some binding ->
 traced_runtime_memref_load iw cfg context source binding args=Returned(value,event) ->
 event_allocation event<>view_allocation output_view.
Proof.
 intros iw cfg signature schema values entries parameters environment output output_view instructions
 id binding args value event source context Contract Parameters Output Checked Member Known Load.
 unfold direct_parameter_reads_separatedb in Checked;apply forallb_forall with(x:=id)in Checked;[|exact Member].
 destruct(find_iteration_view parameters id)as[[[position width]extent]|]eqn:Found;[|discriminate].
 destruct(traced_runtime_load_origin _ _ _ _ _ _ _ _ Load)as[view[container[Layout[Recorded Converted]]]].
 pose proof(parameter_environment_argument_view _ _ _ _ _ _ _ _ _ Parameters Found Known Layout)as Input.
 destruct(traced_memref_load_faithful _ _ _ _ _ _ _ _ Recorded)as[_[_[_[Allocation _]]]].
 apply iteration_separation_check_sound in Checked as[Forward|Reverse].
 - destruct(input_contract_separation_fact _ _ _ _ _ _ _ Contract Forward)as[first[second[A[B Different]]]].
   cbn in A,B;rewrite Input in A;inversion A;subst first;rewrite Output in B;inversion B;subst second;congruence.
 - destruct(input_contract_separation_fact _ _ _ _ _ _ _ Contract Reverse)as[first[second[A[B Different]]]].
   cbn in A,B;rewrite Output in A;inversion A;subst first;rewrite Input in B;inversion B;subst second;congruence.
Qed.

(** The execution access context is independent of the caller signature. *)
Theorem checked_direct_parameter_read_outside:forall iw cfg signature schema values entries parameters environment output output_view
 instructions id binding args value event source context slots address,
 input_contract_valid iw cfg signature schema values entries ->
 parameter_environment parameters values environment ->argument_view values output=Some output_view ->
 direct_parameter_reads_separatedb parameters schema output instructions=true ->
 (forall slot,In slot slots ->output_allocation slot=view_allocation output_view)->
 In id(readonly_prefix_views instructions)->environment id=Some binding ->
 traced_runtime_memref_load iw cfg context source binding args=Returned(value,event) ->
 ~floating_output_byte slots(event_allocation event)address.
Proof.
 intros iw cfg signature schema values entries parameters environment output output_view instructions id binding args value event source context slots address
 Contract Parameters Output Checked Slots Member Known Load [slot[Present[Allocation Range]]].
 pose proof(checked_parameter_read_allocation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   Contract Parameters Output Checked Member Known Load)as Different.
 apply Different;rewrite <-Allocation;apply Slots;exact Present.
Qed.

Theorem budgeted_checked_parameter_prefix_reads:forall order slots budget iw cfg signature schema values entries parameters
 environment output output_view instructions context source candidate,
 input_contract_valid iw cfg signature schema values entries ->
 parameter_environment parameters values environment ->argument_view values output=Some output_view ->
 direct_parameter_reads_separatedb parameters schema output instructions=true ->
 (forall slot,In slot slots ->output_allocation slot=view_allocation output_view)->
 budgeted_memory_observation order slots budget source candidate ->
 prefix_load_memory_agreement iw cfg context instructions environment source candidate.
Proof.
 intros order slots budget iw cfg signature schema values entries parameters environment output output_view instructions context source candidate
 Contract Parameters Output Checked Slots Observation.
 eapply budgeted_observation_prefix_reads;[exact Observation|].
 intros id binding args value event Member Known Load address Range.
 eapply checked_direct_parameter_read_outside;eassumption.
Qed.

Theorem framed_checked_parameter_prefix_reads:forall slots iw cfg signature schema values entries parameters
 environment output output_view instructions context source candidate,
 input_contract_valid iw cfg signature schema values entries ->
 parameter_environment parameters values environment ->argument_view values output=Some output_view ->
 direct_parameter_reads_separatedb parameters schema output instructions=true ->
 (forall slot,In slot slots ->output_allocation slot=view_allocation output_view)->
 memory_headers_equiv source candidate ->memory_framing slots source candidate ->
 prefix_load_memory_agreement iw cfg context instructions environment source candidate.
Proof.
 intros slots iw cfg signature schema values entries parameters environment output output_view instructions context source candidate
 Contract Parameters Output Checked Slots Headers Frame.
 eapply framed_memory_prefix_reads;[exact Headers|exact Frame|].
 intros id binding args value event Member Known Load address Range.
 eapply checked_direct_parameter_read_outside;eassumption.
Qed.
