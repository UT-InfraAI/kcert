(** Static original admission, generated-ID disjointness, and existing caller
    separation construct the canonical local coupling. No request provides its
    read-frame or raw-operand laws. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR StaticStructured
 SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext Memref AddressBinding.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Spec.problem Require Import InputContract FloatingObservation NumericalObservation.
From Kcert.Analyses Require Import halfdot.HalfDotForm prefix.PrefixExecution halfdot.GuardedHalfDotSyntax halfdot.GuardedHalfDotOutput halfdot.GuardedHalfDotLoopCoupling readonly.ReadonlyPrefixReadSetTransport execution.StructuredBindingFrame execution.IterationControl admission.AdmissionCertificate memory.NumericalOutputStore memory.DirectParameterReadFraming.
From Kcert.Domains.halfdot Require Import PairedOutputStoreLoop ProcessedOutputReadFraming.
From Kcert.Analyses Require Import execution.RuntimeResultReadFrames.
From Kcert.Domains.halfdot Require Import HalfDotReferenceAdmission.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixAdmissionFacts.
From Kcert.Domains.halfdot Require Import ReachedGuardedDotConstructorCoupling.
Import ListNotations.
Open Scope Z_scope.

Definition guarded_dot_original_reads shape:=readonly_prefix_required_ids(half_dot_prefix(guarded_loop_form shape))
 [half_dot_left(half_dot_suffix(guarded_loop_form shape));half_dot_right(half_dot_suffix(guarded_loop_form shape))].
Definition guarded_dot_original_results shape:=readonly_prefix_results(half_dot_prefix(guarded_loop_form shape)).
Definition guarded_dot_parent_additions guard ids:=runtime_prefix_result_ids(guarded_half_dot_output_constants guard ids)++
 [guarded_output_fast_half ids;guarded_output_fast_valid ids;guarded_output_wrapper_induction ids;guarded_output_wrapper_carry ids].
Definition guarded_dot_read_modifications shape guard ids:=
 [half_dot_carry(half_dot_suffix(guarded_loop_form shape));guarded_dot_valid_carry guard]++guarded_dot_parent_additions guard ids.
Definition guarded_dot_result_modifications shape guard ids:=
 guarded_loop_induction shape::guarded_dot_read_modifications shape guard ids.
Definition guarded_dot_read_frameb shape guard ids:=
 result_ids_disjointb(guarded_dot_original_reads shape)(guarded_dot_read_modifications shape guard ids)&&
 result_ids_disjointb(guarded_dot_original_results shape)(guarded_dot_result_modifications shape guard ids).

Record checked_guarded_dot_reference iw facts shape guard ids upper:={
 guarded_dot_reference:checked_half_dot_reference iw facts(guarded_loop_induction shape)
 (half_dot_carry(half_dot_suffix(guarded_loop_form shape)))upper(guarded_loop_form shape);
 guarded_dot_parent_results_absent:readonly_prefix_results_absentb facts(half_dot_prefix(guarded_loop_form shape))=true;
 guarded_dot_static_read_frame:guarded_dot_read_frameb shape guard ids=true
}.

Definition certify_guarded_dot_reference(rules:list admission_rule) iw facts shape guard ids upper:
 option(checked_guarded_dot_reference iw facts shape guard ids upper).
Proof.
 destruct(certify_half_dot_reference rules iw facts(guarded_loop_induction shape)
 (half_dot_carry(half_dot_suffix(guarded_loop_form shape)))upper(guarded_loop_form shape))as[reference|];[|exact None].
 destruct(readonly_prefix_results_absentb facts(half_dot_prefix(guarded_loop_form shape)))eqn:Absent;[|exact None].
 destruct(guarded_dot_read_frameb shape guard ids)eqn:Frame;[|exact None].
 exact(Some{|guarded_dot_reference:=reference;guarded_dot_parent_results_absent:=Absent;guarded_dot_static_read_frame:=Frame|}).
Defined.

Lemma guarded_dot_checked_reads_unmodified:forall iw facts shape guard ids upper
 (checked:checked_guarded_dot_reference iw facts shape guard ids upper),
 forall id,In id(guarded_dot_original_reads shape)->~In id(guarded_dot_read_modifications shape guard ids).
Proof.
 intros iw facts shape guard ids upper checked;pose proof(guarded_dot_static_read_frame _ _ _ _ _ _ checked)as Frame.
 unfold guarded_dot_read_frameb in Frame;apply Bool.andb_true_iff in Frame as[Reads _].
 apply result_ids_disjointb_sound;exact Reads.
Qed.
Lemma guarded_dot_checked_results_unmodified:forall iw facts shape guard ids upper
 (checked:checked_guarded_dot_reference iw facts shape guard ids upper),
 forall id,In id(guarded_dot_original_results shape)->~In id(guarded_dot_result_modifications shape guard ids).
Proof.
 intros iw facts shape guard ids upper checked;pose proof(guarded_dot_static_read_frame _ _ _ _ _ _ checked)as Frame.
 unfold guarded_dot_read_frameb in Frame;apply Bool.andb_true_iff in Frame as[_ Results].
 apply result_ids_disjointb_sound;exact Results.
Qed.

Lemma generated_guarded_parent_frame:forall iw cfg context(shape:guarded_half_dot_loop_shape)guard ids fuel parent memory fast_fuel constants,
 eval_instruction_prefix fuel iw cfg context(guarded_half_dot_output_constants guard ids)parent memory=
 Returned(S fast_fuel,(constants,memory))->
 forall id,~In id(guarded_dot_parent_additions guard ids)->constants id=parent id.
Proof.
 intros iw cfg context shape guard ids fuel parent memory fast_fuel constants Execute id Excluded.
 eapply actual_prefix_outside_results;[exact Execute|].
 intro Member;apply Excluded;unfold guarded_dot_parent_additions;apply in_or_app;left;exact Member.
Qed.

Lemma generated_guarded_fallback_frame:forall iw cfg context shape guard ids fuel parent memory fast_fuel constants fast_parent half wrapper,
 eval_instruction_prefix fuel iw cfg context(guarded_half_dot_output_constants guard ids)parent memory=
 Returned(S fast_fuel,(constants,memory))->
 eval_instruction_in_context iw cfg context fast_fuel(eval_region_in_context fast_fuel iw cfg context)
 (guarded_half_dot_fast_loop shape guard ids)constants memory=Returned(fast_parent,memory)->
 bind_runtime_values fast_parent[guarded_output_wrapper_induction ids;guarded_output_wrapper_carry ids]
 [ScalarBinding(make_bits iw Index 0);half]=Returned wrapper->
 forall id,~In id(guarded_dot_parent_additions guard ids)->wrapper id=parent id.
Proof.
 intros iw cfg context shape guard ids fuel parent memory fast_fuel constants fast_parent half wrapper Prefix Fast Wrapper id Excluded.
 rewrite(bind_runtime_values_outside_ids _ _ _ _ Wrapper id
  ltac:(intro Member;apply Excluded;unfold guarded_dot_parent_additions;apply in_or_app;right;cbn in Member|-*;tauto)).
 rewrite(actual_instruction_outside_results _ _ _ _ _ _ _ _ _ _ Fast id
  ltac:(intro Member;apply Excluded;unfold guarded_half_dot_fast_loop,instruction_result_ids in Member;
  unfold guarded_dot_parent_additions;apply in_or_app;right;cbn in Member|-*;tauto)).
 exact(generated_guarded_parent_frame iw cfg context shape guard ids fuel parent memory fast_fuel constants Prefix id Excluded).
Qed.

Theorem checked_guarded_dot_fast_environment:forall iw facts shape guard ids upper
 (checked:checked_guarded_dot_reference iw facts shape guard ids upper)
 cfg context base source_parent candidate_first source_memory candidate_memory source_fuel candidate_fuel
 fast_fuel constants index source_seed half_seed valid original candidate,
 check_execution_context iw context=Returned tt ->
 admission_environment_models iw cfg(execution_access_context context)base facts source_parent ->
 memory_initialized_extension base source_memory ->
 environments_agree_on(guarded_dot_original_reads shape++guarded_dot_original_results shape)source_parent candidate_first ->
 eval_instruction_prefix candidate_fuel iw cfg context(guarded_half_dot_output_constants guard ids)candidate_first candidate_memory=
 Returned(S fast_fuel,(constants,candidate_memory))->0<=index<upper ->
 bind_runtime_values source_parent[guarded_loop_induction shape;half_dot_carry(half_dot_suffix(guarded_loop_form shape))]
 [ScalarBinding(make_bits iw Index index);source_seed]=Returned original->
 bind_runtime_values constants[guarded_loop_induction shape;half_dot_carry(half_dot_suffix(guarded_loop_form shape));guarded_dot_valid_carry guard]
 [ScalarBinding(make_bits iw Index index);FloatingBinding(FloatBits Binary16 half_seed);guarded_dot_flag_binding valid]=Returned candidate->
 environments_agree_on(guarded_dot_original_reads shape)original candidate /\
 prefix_results_fresh(half_dot_prefix(guarded_loop_form shape))candidate /\
 original_half_prefix_raw source_fuel iw cfg context(guarded_loop_form shape)original source_memory.
Proof.
 intros iw facts shape guard ids upper checked cfg context base source_parent candidate_first source_memory candidate_memory
 source_fuel candidate_fuel fast_fuel constants index source_seed half_seed valid original candidate
 Context Model Memory Agree Prefix Range Source Candidate.
 pose proof(guarded_dot_checked_reads_unmodified _ _ _ _ _ _ checked)as Reads.
 pose proof(guarded_dot_checked_results_unmodified _ _ _ _ _ _ checked)as Results.
 assert(Parents:environments_agree_on(guarded_dot_original_reads shape)source_parent constants).
 { intros id Member;rewrite(generated_guarded_parent_frame iw cfg context shape guard ids candidate_fuel candidate_first candidate_memory
 fast_fuel constants Prefix id ltac:(intro Modified;apply(Reads id Member);unfold guarded_dot_read_modifications;apply in_or_app;right;exact Modified)).
 apply Agree,in_or_app;left;exact Member. }
 split.
 - eapply paired_runtime_head_readset;[exact Parents| |exact Source|exact Candidate].
   intros id Member Inside;apply(Reads id Member);unfold guarded_dot_read_modifications;apply in_or_app;left.
   cbn in Inside|-*;tauto.
 - split.
   + intros id Member.
     rewrite(bind_runtime_values_outside_ids _ _ _ _ Candidate id
      ltac:(intro Modified;apply(Results id Member);unfold guarded_dot_result_modifications,guarded_dot_read_modifications;
       cbn in Modified|-*;tauto)).
     rewrite(generated_guarded_parent_frame iw cfg context shape guard ids candidate_fuel candidate_first candidate_memory
      fast_fuel constants Prefix id ltac:(intro Modified;apply(Results id Member);
      unfold guarded_dot_result_modifications,guarded_dot_read_modifications;cbn in Modified|-*;tauto)).
     rewrite<-(Agree id ltac:(apply in_or_app;right;exact Member)).
     eapply admitted_readonly_prefix_results_fresh;[exact Model|exact(guarded_dot_parent_results_absent _ _ _ _ _ _ checked)|exact Member].
   + eapply admitted_reached_half_dot_prefix_raw;[exact(guarded_dot_reference _ _ _ _ _ _ checked)|exact Context|exact Model|exact Memory|exact Range|exact Source].
Qed.

Theorem checked_guarded_dot_fallback_environment:forall iw facts shape guard ids upper
 (checked:checked_guarded_dot_reference iw facts shape guard ids upper)
 cfg context base source_parent candidate_first(source_memory:byte_memory)candidate_memory candidate_fuel
 fast_fuel constants fast_parent half wrapper index seed original repeated,
 admission_environment_models iw cfg(execution_access_context context)base facts source_parent ->
 environments_agree_on(guarded_dot_original_reads shape++guarded_dot_original_results shape)source_parent candidate_first ->
 eval_instruction_prefix candidate_fuel iw cfg context(guarded_half_dot_output_constants guard ids)candidate_first candidate_memory=
 Returned(S fast_fuel,(constants,candidate_memory))->
 eval_instruction_in_context iw cfg context fast_fuel(eval_region_in_context fast_fuel iw cfg context)
 (guarded_half_dot_fast_loop shape guard ids)constants candidate_memory=Returned(fast_parent,candidate_memory)->
 bind_runtime_values fast_parent[guarded_output_wrapper_induction ids;guarded_output_wrapper_carry ids]
 [ScalarBinding(make_bits iw Index 0);half]=Returned wrapper->
 bind_runtime_values source_parent[guarded_loop_induction shape;half_dot_carry(half_dot_suffix(guarded_loop_form shape))]
 [ScalarBinding(make_bits iw Index index);seed]=Returned original->
 bind_runtime_values wrapper[guarded_loop_induction shape;half_dot_carry(half_dot_suffix(guarded_loop_form shape))]
 [ScalarBinding(make_bits iw Index index);seed]=Returned repeated->
 environments_agree_on(guarded_dot_original_reads shape)original repeated /\
 prefix_results_fresh(half_dot_prefix(guarded_loop_form shape))repeated.
Proof.
 intros iw facts shape guard ids upper checked cfg context base source_parent candidate_first source_memory candidate_memory candidate_fuel
 fast_fuel constants fast_parent half wrapper index seed original repeated Model Agree Prefix Fast Wrapper Source Repeated.
 pose proof(guarded_dot_checked_reads_unmodified _ _ _ _ _ _ checked)as Reads.
 pose proof(guarded_dot_checked_results_unmodified _ _ _ _ _ _ checked)as Results.
 assert(Parents:environments_agree_on(guarded_dot_original_reads shape)source_parent wrapper).
 { intros id Member;rewrite(generated_guarded_fallback_frame iw cfg context shape guard ids candidate_fuel candidate_first candidate_memory
 fast_fuel constants fast_parent half wrapper Prefix Fast Wrapper id
 ltac:(intro Modified;apply(Reads id Member);unfold guarded_dot_read_modifications;apply in_or_app;right;exact Modified)).
 apply Agree,in_or_app;left;exact Member. }
 split.
 - eapply paired_runtime_head_readset;[exact Parents| |exact Source|exact Repeated].
   intros id Member Inside;apply(Reads id Member);unfold guarded_dot_read_modifications;apply in_or_app;left;cbn in Inside|-*;tauto.
 - intros id Member.
   rewrite(bind_runtime_values_outside_ids _ _ _ _ Repeated id
    ltac:(intro Modified;apply(Results id Member);unfold guarded_dot_result_modifications,guarded_dot_read_modifications;
    cbn in Modified|-*;tauto)).
   rewrite(generated_guarded_fallback_frame iw cfg context shape guard ids candidate_fuel candidate_first candidate_memory
    fast_fuel constants fast_parent half wrapper Prefix Fast Wrapper id
    ltac:(intro Modified;apply(Results id Member);unfold guarded_dot_result_modifications,guarded_dot_read_modifications;
    cbn in Modified|-*;tauto)).
   rewrite<-(Agree id ltac:(apply in_or_app;right;exact Member)).
   eapply admitted_readonly_prefix_results_fresh;[exact Model|exact(guarded_dot_parent_results_absent _ _ _ _ _ _ checked)|exact Member].
Qed.

Theorem admitted_processed_guarded_dot_coupling:forall iw facts shape guard ids upper
 (checked:checked_guarded_dot_reference iw facts shape guard ids upper)
 cfg context base source_parent candidate_first source_memory candidate_memory source_fuel candidate_fuel
 signature schema values entries parameters output output_view budget initial_source initial_candidate slots format offset index,
 check_execution_context iw context=Returned tt ->
 admission_environment_models iw cfg(execution_access_context context)base facts source_parent ->
 memory_initialized_extension base source_memory ->
 environments_agree_on(guarded_dot_original_reads shape++guarded_dot_original_results shape)source_parent candidate_first ->
 input_contract_valid iw cfg signature schema values entries ->
 parameter_environment parameters values source_parent ->argument_view values output=Some output_view ->
 direct_parameter_reads_separatedb parameters schema output(half_dot_prefix(guarded_loop_form shape))=true ->
 processed_slots_before format(view_allocation output_view)offset index slots ->
 processed_output_memory(config_byte_order cfg)budget initial_source initial_candidate slots source_memory candidate_memory ->
 reached_guarded_dot_constructor_coupling shape guard ids source_fuel candidate_fuel iw cfg context
 source_parent candidate_first source_memory candidate_memory upper.
Proof.
 intros iw facts shape guard ids upper checked cfg context base source_parent candidate_first source_memory candidate_memory source_fuel candidate_fuel
 signature schema values entries parameters output output_view budget initial_source initial_candidate slots format offset index
 Context Model Memory Agree Contract Parameters Output Separated Before Prior.
 assert(Headers:memory_headers_equal source_memory candidate_memory).
 { apply memory_headers_equiv_runtime_headers;eapply budgeted_observation_headers;exact(proj1 Prior). }
 constructor.
 - intros fast_fuel constants Prefix iv Range source_seed half_seed valid original candidate Source Candidate.
   destruct(checked_guarded_dot_fast_environment iw facts shape guard ids upper checked cfg context base
    source_parent candidate_first source_memory candidate_memory source_fuel candidate_fuel
    fast_fuel constants iv source_seed half_seed valid original candidate
    Context Model Memory Agree Prefix Range Source Candidate)as[Reads[Fresh Raw]].
   split;[exact Reads|]. split;[exact Fresh|]. split;[exact Raw|]. split;[exact Headers|].
   eapply processed_checked_source_candidate_reads;[exact Contract| |exact Output|exact Separated|exact Before|exact Prior].
   eapply parameter_environment_preserved;[eapply bind_runtime_values_preserves_existing;exact Source|exact Parameters].
 - intros fast_fuel constants fast_parent half wrapper Prefix Fast Wrapper iv Range seed original repeated Source Repeated.
   destruct(checked_guarded_dot_fallback_environment iw facts shape guard ids upper checked cfg context base
    source_parent candidate_first source_memory candidate_memory candidate_fuel fast_fuel constants fast_parent half wrapper
    iv seed original repeated Model Agree Prefix Fast Wrapper Source Repeated)as[Reads Fresh].
   split;[exact Reads|]. split;[exact Fresh|]. split;[exact Headers|].
   eapply processed_checked_source_candidate_reads;[exact Contract| |exact Output|exact Separated|exact Before|exact Prior].
   eapply parameter_environment_preserved;[eapply bind_runtime_values_preserves_existing;exact Source|exact Parameters].
Qed.

Theorem reached_guarded_dot_coupling_at_smaller_upper:forall shape guard ids source_fuel candidate_fuel iw cfg context
 source_parent candidate_first source_memory candidate_memory checked_upper actual_upper,
 actual_upper<=checked_upper ->
 reached_guarded_dot_constructor_coupling shape guard ids source_fuel candidate_fuel iw cfg context
 source_parent candidate_first source_memory candidate_memory checked_upper ->
 reached_guarded_dot_constructor_coupling shape guard ids source_fuel candidate_fuel iw cfg context
 source_parent candidate_first source_memory candidate_memory actual_upper.
Proof.
 intros shape guard ids source_fuel candidate_fuel iw cfg context source_parent candidate_first source_memory candidate_memory
 checked_upper actual_upper Bound Coupling;constructor.
 - intros fast_fuel constants Prefix index Range source_seed half_seed valid original candidate Source Candidate.
   eapply reached_constructor_fast_locals;[exact Coupling|exact Prefix| |exact Source|exact Candidate].
   lia.
 - intros fast_fuel constants fast_parent half wrapper Prefix Fast Wrapper index Range seed original repeated Source Repeated.
   eapply reached_constructor_fallback_locals;[exact Coupling|exact Prefix|exact Fast|exact Wrapper| |exact Source|exact Repeated].
   lia.
Qed.

From Kcert.Domains.halfdot Require Import ProcessedOutputInitialization.
Theorem compiled_processed_guarded_dot_coupling:forall iw facts shape guard ids upper
 (checked:checked_guarded_dot_reference iw facts shape guard ids upper)
 cfg context source_parent candidate_first source_memory candidate_memory source_fuel candidate_fuel
 signature schema values entries parameters output output_view budget initial_source initial_candidate slots format offset index,
 check_execution_context iw context=Returned tt ->
 admission_environment_models iw cfg(execution_access_context context)initial_source facts source_parent ->
 environments_agree_on(guarded_dot_original_reads shape++guarded_dot_original_results shape)source_parent candidate_first ->
 input_contract_valid iw cfg signature schema values entries ->
 parameter_environment parameters values source_parent ->argument_view values output=Some output_view ->
 direct_parameter_reads_separatedb parameters schema output(half_dot_prefix(guarded_loop_form shape))=true ->
 processed_slots_before format(view_allocation output_view)offset index slots ->
 processed_output_memory(config_byte_order cfg)budget initial_source initial_candidate slots source_memory candidate_memory ->
 reached_guarded_dot_constructor_coupling shape guard ids source_fuel candidate_fuel iw cfg context
 source_parent candidate_first source_memory candidate_memory upper.
Proof.
 intros iw facts shape guard ids upper checked cfg context source_parent candidate_first source_memory candidate_memory source_fuel candidate_fuel
 signature schema values entries parameters output output_view budget initial_source initial_candidate slots format offset index
 Context Model Agree Contract Parameters Output Separated Before Prior.
 exact(admitted_processed_guarded_dot_coupling iw facts shape guard ids upper checked cfg context initial_source
 source_parent candidate_first source_memory candidate_memory source_fuel candidate_fuel signature schema values entries parameters
 output output_view budget initial_source initial_candidate slots format offset index Context Model
 (processed_source_preserves_initialization _ _ _ _ _ _ _ Prior)Agree Contract Parameters Output Separated Before Prior).
Qed.
