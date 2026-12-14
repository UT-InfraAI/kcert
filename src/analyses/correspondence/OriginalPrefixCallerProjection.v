(** Actual original input reads lift from caller-only numerical observations
    to full candidate memory with owned scratch. Existing separation discharges
    the read frame; output cells may still be uninitialized. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR RuntimeBinding RuntimeMemory RuntimeStructured.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext FiniteMemory MemoryEquivalence AddressBinding.
From Kcert.Spec.problem Require Import InputContract FloatingObservation NumericalObservation.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixReadSetTransport prefix.PrefixExecution memory.DirectParameterReadFraming memory.NumericalOutputStore execution.IterationControl execution.IterationFootprints.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Analyses Require Import readonly.ReadonlyGlobalPrefixContext.
From Kcert.Analyses Require Import readonly.ReadonlyAllocationLocalTransport.
Import ListNotations.

Lemma readonly_view_is_an_instruction_read:forall instruction id,
 In id(readonly_prefix_load_views instruction)->In id(readonly_prefix_read_ids instruction).
Proof. intros instruction id Member;destruct instruction;cbn in *;try contradiction;destruct Member as[<-|[]];cbn;auto. Qed.
Lemma remove_read_results_retains:forall results ids id,
 In id ids ->~In id results ->In id(fold_right remove_read_id ids results).
Proof.
 induction results as[|head rest IH];intros ids id Member Separate;[exact Member|].
 cbn[fold_right];apply remove_read_id_spec;split.
 - apply IH;[exact Member|intro Inside;apply Separate;right;exact Inside].
 - intro Equal;subst;apply Separate;left;reflexivity.
Qed.
Lemma readonly_view_required_ids:forall instructions observations id,
 In id(readonly_prefix_views instructions)->~In id(readonly_prefix_results instructions)->
 In id(readonly_prefix_required_ids instructions observations).
Proof.
 induction instructions as[|instruction following IH];intros observations id Member Separate;[contradiction|].
 unfold readonly_prefix_views in Member;cbn[flat_map]in Member;apply in_app_or in Member as[Head|Tail].
 - cbn[readonly_prefix_required_ids];apply in_or_app;left;apply readonly_view_is_an_instruction_read;exact Head.
 - cbn[readonly_prefix_required_ids];apply in_or_app;right;apply remove_read_results_retains.
   + apply IH;[exact Tail|intro Changed;apply Separate;unfold readonly_prefix_results;cbn;apply in_or_app;right;exact Changed].
   + intro Changed;apply Separate;unfold readonly_prefix_results;cbn;apply in_or_app;left;exact Changed.
Qed.

Lemma checked_original_view_agreement:forall instructions observations first second,
 readonly_prefix_checkb instructions=true ->
 environments_agree_on(readonly_prefix_required_ids instructions observations)first second ->
 forall id,In id(readonly_prefix_views instructions)->first id=second id.
Proof.
 intros instructions observations first second Checked Agree id Member.
 destruct(readonly_prefix_checkb_sound _ Checked)as[Supported[Distinct Separate]].
 apply Agree;apply readonly_view_required_ids;[exact Member|apply Separate;exact Member].
Qed.

Lemma checked_direct_parameter_caller_allocation:forall iw cfg signature schema values entries parameters env instructions id binding view,
 input_contract_valid iw cfg signature schema values entries ->parameter_environment parameters values env ->
 direct_parameter_loadsb parameters instructions=true ->In id(readonly_prefix_views instructions)->
 env id=Some binding ->runtime_view_layout binding=Some view ->
 existsb(fun entry=>Nat.eqb(view_allocation view)(entry_identity entry))entries=true.
Proof.
 intros iw cfg signature schema values entries parameters env instructions id binding view Contract Parameters Checked Member Known Layout.
 unfold direct_parameter_loadsb in Checked;apply forallb_forall with(x:=id)in Checked;[|exact Member].
 destruct(find_iteration_view parameters id)as[[[position width]extent]|]eqn:Found;[|discriminate].
 destruct(find_iteration_view_sound _ _ _ _ _ Found)as[ty[Position Shape]].
 destruct(Parameters _ _ _ Position)as[actual[Value Env]];rewrite Known in Env;inversion Env;subst actual.
 destruct Contract as[_[_[_[Callers _]]]].
 apply Forall_forall with(x:=binding)in Callers;[|eapply nth_error_In;exact Value].
 destruct binding;cbn[runtime_view_layout]in Layout;try discriminate.
 all: inversion Layout;subst view;
 destruct Callers as[_[_[allocation[Allocation Live]]]];
 destruct(lookup_allocation_entry _ _ _ Allocation)as[entry[Entry[Identity Object]]];
 apply existsb_exists;exists entry;split.
 all: try exact Entry;apply Nat.eqb_eq;symmetry;exact Identity.
Qed.

Theorem checked_original_projection_load_allocations:forall iw cfg signature schema values entries parameters first second instructions observations memory,
 input_contract_valid iw cfg signature schema values entries ->parameter_environment parameters values first ->
 direct_parameter_loadsb parameters instructions=true ->readonly_prefix_checkb instructions=true ->
 environments_agree_on(readonly_prefix_required_ids instructions observations)first second ->
 prefix_load_allocations_agree instructions second(owned_caller_projection entries memory)memory.
Proof.
 intros iw cfg signature schema values entries parameters first second instructions observations memory Contract Parameters Direct Checked Agree
 id binding view Member Known Layout.
 assert(Original:first id=Some binding).
 { rewrite(checked_original_view_agreement _ _ _ _ Checked Agree id Member);exact Known. }
 pose proof(checked_direct_parameter_caller_allocation _ _ _ _ _ _ _ _ _ _ _ _ Contract Parameters Direct Member Original Layout)as Present.
 unfold one_allocation_agreement,owned_caller_projection;rewrite Present.
 destruct(memory(view_allocation view));[apply allocation_equiv_refl|exact I].
Qed.

Lemma separated_direct_loads_are_direct:forall parameters schema output instructions,
 direct_parameter_reads_separatedb parameters schema output instructions=true ->direct_parameter_loadsb parameters instructions=true.
Proof.
 intros parameters schema output instructions Checked;unfold direct_parameter_loadsb,direct_parameter_reads_separatedb in *.
 apply forallb_forall;intros id Member;apply forallb_forall with(x:=id)in Checked;[|exact Member].
 destruct(find_iteration_view parameters id);[reflexivity|discriminate].
Qed.

Theorem checked_original_prefix_owned_projection_transport:forall iw cfg signature schema values entries parameters
 instructions first second source candidate observations fuel source_context candidate_context remaining local final
 output output_view slots,
 input_contract_valid iw cfg signature schema values entries ->parameter_environment parameters values first ->
 readonly_prefix_checkb instructions=true ->
 check_execution_context iw source_context=Returned tt ->check_execution_context iw candidate_context=Returned tt ->
 environments_agree_on(readonly_prefix_required_ids instructions observations)first second ->
 prefix_results_fresh instructions second ->argument_view values output=Some output_view ->
 direct_parameter_reads_separatedb parameters schema output instructions=true ->
 (forall slot,In slot slots ->output_allocation slot=view_allocation output_view)->
 memory_headers_equiv source(owned_caller_projection entries candidate)->
 memory_framing slots source(owned_caller_projection entries candidate)->
 eval_instruction_prefix fuel iw cfg source_context instructions first source=Returned(remaining,(local,final))->
 final=source /\exists after,
 eval_instruction_prefix fuel iw cfg candidate_context instructions second candidate=Returned(remaining,(after,candidate)) /\
 environments_agree_on observations local after.
Proof.
 intros iw cfg signature schema values entries parameters instructions first second source candidate observations fuel source_context candidate_context
 remaining local final output output_view slots Contract Parameters Checked SourceContext CandidateContext Agree Fresh Output Separated Slots Headers Frame Execute.
 pose proof(separated_direct_loads_are_direct _ _ _ _ Separated)as Direct.
 pose proof(checked_direct_parameter_global_views _ _ _ _ _ _ _ _ _ Contract Parameters Direct)as Global.
 pose proof(framed_checked_parameter_prefix_reads slots iw cfg signature schema values entries parameters first output output_view instructions
 (execution_access_context candidate_context)source(owned_caller_projection entries candidate)
 Contract Parameters Output Separated Slots Headers Frame)as Reads.
 destruct(checked_readonly_prefix_cross_context_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ Checked SourceContext CandidateContext
 Global Agree Fresh(memory_headers_equiv_runtime_headers _ _ Headers)Reads Execute)
 as[SourceFrame[after[Projected After]]].
 pose proof(checked_original_projection_load_allocations iw cfg signature schema values entries parameters first second instructions observations candidate Contract Parameters Direct Checked Agree)
 as AllocationFrame.
 destruct(checked_readonly_prefix_allocation_transport _ _ _ _ _ _ _ _ _ _ _ Checked AllocationFrame Projected)
 as[ProjectedFrame Native].
 split;[exact SourceFrame|];exists after;auto.
Qed.

Theorem checked_original_prefix_owned_budget_transport:forall order budget iw cfg signature schema values entries parameters
 instructions first second source candidate observations fuel source_context candidate_context remaining local final
 output output_view slots,
 input_contract_valid iw cfg signature schema values entries ->parameter_environment parameters values first ->
 readonly_prefix_checkb instructions=true ->
 check_execution_context iw source_context=Returned tt ->check_execution_context iw candidate_context=Returned tt ->
 environments_agree_on(readonly_prefix_required_ids instructions observations)first second ->
 prefix_results_fresh instructions second ->argument_view values output=Some output_view ->
 direct_parameter_reads_separatedb parameters schema output instructions=true ->
 (forall slot,In slot slots ->output_allocation slot=view_allocation output_view)->
 budgeted_memory_observation order slots budget source(owned_caller_projection entries candidate)->
 eval_instruction_prefix fuel iw cfg source_context instructions first source=Returned(remaining,(local,final))->
 final=source /\exists after,
 eval_instruction_prefix fuel iw cfg candidate_context instructions second candidate=Returned(remaining,(after,candidate)) /\
 environments_agree_on observations local after.
Proof.
 intros order budget iw cfg signature schema values entries parameters instructions first second source candidate observations fuel source_context candidate_context
 remaining local final output output_view slots Contract Parameters Checked SourceContext CandidateContext Agree Fresh Output Separated Slots
 Observe Execute.
 assert(Headers:memory_headers_equiv source(owned_caller_projection entries candidate)).
 { eapply budgeted_observation_headers;exact Observe. }
 assert(Frame:memory_framing slots source(owned_caller_projection entries candidate)).
 { destruct Observe as[_[Exact|[_[Frame Rest]]]];[|exact Frame].
   intros id address Outside;specialize(Exact id);
   destruct(source id),((owned_caller_projection entries candidate)id);try contradiction;[exact(proj2 Exact address)|exact I]. }
 eapply checked_original_prefix_owned_projection_transport with(source_context:=source_context);eassumption.
Qed.
