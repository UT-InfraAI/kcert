(** Reuse compiler-owned workgroup construction to witness every preparation in
    an admitted terminal grid stage. No barrier execution is needed here. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes NormalizedStructured NormalizedDeclarations ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments StaticScratch StaticAttributions
 LaunchContext Interleaving AttributedInvocation CompactParticipants NormalizedInvocation.
From Kcert.Spec.problem Require Import InputContract GridSourceRefinement.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Analyses.base Require Import ContractInitialization.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch.
From Kcert.Framework Require Import SourceFamily GridSourceStage.
Import ListNotations.

Definition rnn_grid_plan shape : source_launch_plan :=
 {|source_plan_shape:=shape;source_plan_participants:=CompleteLaunchParticipants;source_plan_dynamic:=0|}.

Theorem rnn_grid_preparation_total : forall target source selector shape schema
 (plan:owned_candidate_plan (baseline_settings target shape) source selector),
 let kernel:=owned_candidate_kernel _ _ _ plan in
 NoDup (map fst (decoded_function_parameters kernel)) ->
 forallb (fun p=>serial_argument_type (snd p)) (decoded_function_parameters kernel)=true ->
 check_target_program target (decoded_body (decoded_function_region kernel)) (decoded_function_parameters kernel)
   (decoded_function_attributions kernel)=true ->
 forall input,launch_caller_contract target kernel schema input ->
 exists instances prepared,prepare_grid_invocation target source selector (grid_launch_input (rnn_grid_plan shape) input instances)=Returned prepared.
Proof.
 intros target source selector shape schema plan kernel IDs Types Target input [values[entries[-> [Contract Globals]]]].
 pose proof (contract_finite_memory_checked _ _ _ _ _ _ Contract) as Finite.
 assert (Len:length (decoded_function_parameters kernel)=length values).
 { destruct Contract as [T _];pose proof (Forall2_length T) as E;rewrite length_map in E;exact E. }
 destruct (attach_arguments_complete _ _ Len) as [args Attach].
 pose proof (contract_attached_arguments_checked _ _ _ _ _ _ _ Contract IDs Types Attach) as Args.
 set (realized:=realize_owned_candidate _ _ _ plan entries Finite Globals).
 set (ins:=realized_owned_instances _ _ _ realized).
 pose proof (realized_owned_extension _ _ _ realized) as Scratch;pose proof (realized_owned_coverage _ _ _ realized) as Coverage.
 fold ins in Scratch,Coverage.
 assert (Fresh:forall d,In d (decoded_function_attributions kernel) -> argument_environment args (attribution_identity d)=None).
 { eapply owned_parameters_fresh;[exact (owned_candidate_parameters _ _ _ plan)|exact Attach]. }
 destruct (owned_attributed_participants_complete _ _ _ args _ _ Coverage Fresh) as [ps Participants].
 exists ins,(kernel,ps,listed_memory (invocation_entries entries ins)).
 unfold prepare_grid_invocation;fold (source_contract_index target).
 pose proof (owned_candidate_decode _ _ _ plan) as Decode.
 change (decode_normalized_module (source_contract_index target) source=Some (owned_candidate_module _ _ _ plan)) in Decode.
 rewrite Decode,(owned_candidate_selected _ _ _ plan);fold kernel.
 cbn [grid_launch_input rnn_grid_plan serial_input input_shape input_contexts input_values input_caller input_instances source_plan_shape source_plan_contexts source_plan_participants].
 pose proof (owned_candidate_launch _ _ _ plan) as Launch;change (function_launch_check kernel shape=true) in Launch.
 change (check_scratch_extension (source_contract_memory target) entries (invocation_reservations ins)=true) in Scratch.
 change (check_attribution_coverage (source_contract_index target) (source_contract_memory target) (decoded_function_attributions kernel) ins
 (invocation_owners (materialize_participants shape CompleteLaunchParticipants))=true) in Coverage.
 change (check_finite_memory (source_contract_memory target) entries=true) in Finite.
 change (check_arguments (source_contract_index target) (source_contract_memory target) (listed_memory entries) args=true) in Args.
 change (attributed_participants (materialize_participants shape CompleteLaunchParticipants) args (decoded_function_attributions kernel) ins=Returned ps) in Participants.
 change (settings_memory (baseline_settings target shape)) with (source_contract_memory target);change (source_plan_contexts (rnn_grid_plan shape)) with (materialize_participants shape CompleteLaunchParticipants);rewrite Target,Launch,Globals,Finite,Scratch,Coverage;cbn [andb].
 rewrite Attach;cbn [bind_execution];rewrite Args,Participants;reflexivity.
Qed.

From Kcert.Framework Require Import SourceInputContract SourceAdmission.
Definition rnn_owned_grid_admission target first second selector schema shape
 (before:checked_serial_source target first selector schema)
 (plan:owned_candidate_plan (baseline_settings target shape) second selector)
 (Signature:decoded_function_parameters (owned_candidate_kernel _ _ _ plan)=
  decoded_function_parameters (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before)))
 (Target:check_target_program target (decoded_body (decoded_function_region (owned_candidate_kernel _ _ _ plan)))
  (decoded_function_parameters (owned_candidate_kernel _ _ _ plan)) (decoded_function_attributions (owned_candidate_kernel _ _ _ plan))=true)
 : admitted_grid_source target second selector schema.
Proof.
 pose (kernel:=owned_candidate_kernel _ _ _ plan);fold kernel in Signature,Target.
 pose (sk:=serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before));fold sk in Signature.
 assert (Witness:inhabited_input_contract (source_contract_index target) (source_contract_memory target)
   (map snd (decoded_function_parameters kernel)) schema).
 { rewrite Signature;exact (serial_plan_witness _ _ _ _ (serial_source_plan _ _ _ _ before)). }
 refine {|grid_source_contract:={|contract_decoded_module:=owned_candidate_module _ _ _ plan;contract_decoded_kernel:=kernel;
  contract_module_decoded:=owned_candidate_decode _ _ _ plan;contract_kernel_selected:=owned_candidate_selected _ _ _ plan;
  contract_inhabited:=Witness|};grid_source_plan:=rnn_grid_plan shape|}.
 - destruct (serial_source_contract_nonempty _ _ _ _ before) as [input[values[entries[Eq[Contract Globals]]]]].
   exists input,values,entries;split;[exact Eq|split;[|exact Globals]].
   unfold decoded_input_contract;cbn [contract_decoded_kernel];rewrite Signature;exact Contract.
 - intros input Caller;destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ before)) as [_ [IDs [Types _]]].
   eapply (rnn_grid_preparation_total target second selector shape schema plan);[fold kernel;rewrite Signature;exact IDs|fold kernel;rewrite Signature;exact Types|exact Target|exact Caller].
Defined.
