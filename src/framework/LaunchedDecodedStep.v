(** Exact decoded-identity rewrites after a source launch mapping.
    Reuse the original launch plan and phase certificate only after comparing
    every decoded field consumed by preparation and execution. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.machine Require Import NormalizedInvocation Interleaving SourceInitialization.
From Kcert.Framework Require Import SourceInputContract SourceContractTransport SourceLaunch SourcePass OwnedDecodedTransport.

Section Transport.
Context target first second selector schema
 (before:admitted_launch_source target first selector schema)
 (after:checked_source_input_contract target second selector schema).
Let old:=launch_source_contract _ _ _ _ before.
Hypothesis Equal:decoded_kernel_runtime (contract_decoded_kernel _ _ _ _ old)=
 decoded_kernel_runtime (contract_decoded_kernel _ _ _ _ after).
Lemma launched_decoded_parameters :
 decoded_function_parameters (contract_decoded_kernel _ _ _ _ old)=
 decoded_function_parameters (contract_decoded_kernel _ _ _ _ after).
Proof. unfold decoded_kernel_runtime in Equal;injection Equal;intros;assumption. Qed.
Lemma launched_decoded_callers : forall input,
 launch_caller_contract target (contract_decoded_kernel _ _ _ _ old) schema input <->
 launch_caller_contract target (contract_decoded_kernel _ _ _ _ after) schema input.
Proof. intros;unfold launch_caller_contract,decoded_input_contract;rewrite launched_decoded_parameters;reflexivity. Qed.
Lemma launched_decoded_initials : forall input,
 prepared_initial_outcome (prepare_source_invocation target first selector
   (source_launch_input (launch_source_plan _ _ _ _ before) input))=
 prepared_initial_outcome (prepare_source_invocation target second selector
   (source_launch_input (launch_source_plan _ _ _ _ before) input)).
Proof.
 intros;eapply decoded_kernel_prepares_same_initial;
 [exact (contract_module_decoded _ _ _ _ old)|exact (contract_module_decoded _ _ _ _ after)|
  exact (contract_kernel_selected _ _ _ _ old)|exact (contract_kernel_selected _ _ _ _ after)|exact Equal].
Qed.
Definition transport_launched_decoded_stage : admitted_launch_source target second selector schema.
Proof.
 refine {|launch_source_contract:=after;launch_source_plan:=launch_source_plan _ _ _ _ before|}.
 - destruct (launch_source_nonempty _ _ _ _ before) as [input Caller].
   exists input;apply (proj1 (launched_decoded_callers input));exact Caller.
 - intros input Caller.
   apply (proj2 (launched_decoded_callers input)) in Caller.
   destruct (launch_source_initialization _ _ _ _ before input Caller) as [prior Prepared].
   pose proof (launched_decoded_initials input) as Same;rewrite Prepared in Same.
   destruct (prepare_source_invocation target second selector
     (source_launch_input (launch_source_plan _ _ _ _ before) input)) as [next| | | |] eqn:Next;
     cbn [prepared_initial_outcome bind_execution] in Same;try discriminate.
   exists next;reflexivity.
 - intros input next Caller Prepared.
   apply (proj2 (launched_decoded_callers input)) in Caller.
   destruct (launch_source_initialization _ _ _ _ before input Caller) as [prior Previous].
   pose proof (launched_decoded_initials input) as Same;rewrite Previous,Prepared in Same.
   cbn [prepared_initial_outcome bind_execution] in Same;injection Same as Initial.
   rewrite <-Initial;exact (launch_source_proofs _ _ _ _ before input prior Caller Previous).
Defined.
Theorem transport_launched_decoded_refines :
 source_stage_refines _ _ _ _ _ (LaunchedSourceStage before) (LaunchedSourceStage transport_launched_decoded_stage).
Proof.
 intros input memory Caller [next [schedule [final [events [Prepared [Run [Finished Result]]]]]]].
 destruct (launch_source_initialization _ _ _ _ before input Caller) as [prior Previous].
 pose proof (launched_decoded_initials input) as Same.
 change (prepare_source_invocation target second selector
   (source_launch_input (launch_source_plan _ _ _ _ before) input)=Returned next) in Prepared.
 rewrite Previous,Prepared in Same;cbn [prepared_initial_outcome bind_execution] in Same;injection Same as Initial.
 exists prior,schedule,final,events;split;[exact Previous|];split;[rewrite Initial;exact Run|].
 split;[exact Finished|exact Result].
Qed.
End Transport.

Definition certify_launched_decoded_step target source selector schema
 (before:admitted_launch_source target source selector schema) (next:normalized_module)
 : option (source_step target source selector schema (LaunchedSourceStage before)).
Proof.
 destruct (transport_source_input_contract target source next selector schema
   (launch_source_contract _ _ _ _ before)) as [after|];[|exact None].
 destruct (decoded_kernel_runtime_eq_dec
   (contract_decoded_kernel _ _ _ _ (launch_source_contract _ _ _ _ before))
   (contract_decoded_kernel _ _ _ _ after)) as [Equal|];[|exact None].
 refine (Some {|step_source:=next;step_checked:=LaunchedSourceStage
   (transport_launched_decoded_stage _ _ _ _ _ before after Equal)|}).
 - exact (launched_decoded_parameters _ _ _ _ _ before after Equal).
 - exact (transport_launched_decoded_refines _ _ _ _ _ before after Equal).
Defined.
