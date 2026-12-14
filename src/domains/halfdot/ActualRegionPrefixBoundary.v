(** Actual successful region prefixes reach their recorded tail in the thread model. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Domains.halfdot Require Import CanonicalOutputSyntax LeaderDecodedSyntax.
Import ListNotations.
Lemma actual_successful_region_has_checked_context:forall fuel iw cfg context expected types region env memory values final,
 eval_region_in_context fuel iw cfg context expected types region env memory=Returned(values,final)->
 check_execution_context iw context=Returned tt.
Proof.
 intros fuel iw cfg context expected types region env memory values final Run.
 destruct fuel;cbn[eval_region_in_context]in Run;
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason]eqn:Context;
 cbn[bind_execution]in Run;try discriminate;reflexivity.
Qed.
Lemma actual_successful_instruction_reaches_tail:forall iw cfg context fuel expected types instruction following env memory continuation local final,
 check_execution_context iw context=Returned tt->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory=Returned(local,final)->
 thread_execution iw cfg context(ThreadRunning expected types(RegionDo instruction following)env continuation)memory
 (ThreadRunning expected types following local continuation)final.
Proof.
 intros;eapply instruction_thread_execution;[exact H| |exact H0].
 unfold region_thread_correspondence;intros;eapply eval_region_thread_execution;eassumption.
Qed.
Theorem actual_canonical_three_instructions_reach_following:forall iw cfg context ids original following
 leader_fuel test_fuel choice_fuel parent leader_parent selected_parent after memory continuation,
 check_execution_context iw context=Returned tt->
 eval_instruction_in_context iw cfg context leader_fuel(eval_region_in_context leader_fuel iw cfg context)
 (leader_decoded_for(output_lower_id ids)(output_upper_id ids)(output_stride_id ids)(output_zero_id ids)(output_one_word_id ids)
 (output_leader_result_id ids)(output_leader_flag_id ids)(output_leader_ids ids))parent memory=Returned(leader_parent,memory)->
 eval_instruction_in_context iw cfg context test_fuel(eval_region_in_context test_fuel iw cfg context)
 (canonical_output_test ids)leader_parent memory=Returned(selected_parent,memory)->
 eval_instruction_in_context iw cfg context choice_fuel(eval_region_in_context choice_fuel iw cfg context)
 (canonical_output_choice ids original)selected_parent memory=Returned(after,memory)->
 thread_execution iw cfg context(ThreadRunning YieldExit[](canonical_output_leader ids original following)parent continuation)memory
 (ThreadRunning YieldExit[]following after continuation)memory.
Proof.
 intros iw cfg context ids original following leader_fuel test_fuel choice_fuel parent leader_parent selected_parent after memory continuation Context Leader Test Choice.
 unfold canonical_output_leader.
 eapply thread_execution_trans;[eapply actual_successful_instruction_reaches_tail;[exact Context|exact Leader]|].
 eapply thread_execution_trans;[eapply actual_successful_instruction_reaches_tail;[exact Context|exact Test]|].
 eapply actual_successful_instruction_reaches_tail;[exact Context|exact Choice].
Qed.
