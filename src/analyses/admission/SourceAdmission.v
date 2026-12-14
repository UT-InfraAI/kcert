(** * Checked source execution under a data-only input contract.
    Initial SSA facts and sufficient fuel are generated, not caller assertions.
    This portable layer precedes launch and binary resource binding. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality FiniteMemory KernelArguments LaunchContext
  ThreadStep ThreadCorrespondence MemoryFraming.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.ArgumentAdmission admission.AdmissionCertificate admission.AdmissionRegistry.
Import ListNotations.

Definition source_execution_check iw cfg schema parameters body : option (admission_facts*N) :=
  match derive_parameter_facts iw cfg schema 0 parameters with
  | Some facts=>match source_region_admission iw ReturnExit facts body with
      | AdmissionAccepted checked=>Some (facts,region_admission_budget _ _ _ _ checked) | AdmissionRejected _=>None end
  | None=>None end.

Definition source_execution_diagnostic iw cfg schema parameters body : option admission_rejection :=
  match derive_parameter_facts iw cfg schema 0 parameters with
  | None=>Some {|admission_rejection_path:=[];admission_rejection_reason:="parameter-facts-rejected"|}
  | Some facts=>match source_region_admission iw ReturnExit facts body with
    | AdmissionAccepted _=>None | AdmissionRejected failure=>Some failure end end.

Theorem source_execution_diagnostic_agrees : forall iw cfg schema parameters body,
  source_execution_check iw cfg schema parameters body=None <->
    exists failure,source_execution_diagnostic iw cfg schema parameters body=Some failure.
Proof.
  intros;unfold source_execution_check,source_execution_diagnostic.
  destruct (derive_parameter_facts iw cfg schema 0 parameters) as [facts|];[|split;intro;[eexists;reflexivity|reflexivity]].
  destruct (source_region_admission iw ReturnExit facts body) as [checked|failure].
  - split;[discriminate|intros [rejection E];discriminate].
  - split;intro;[eexists;reflexivity|reflexivity].
Qed.

Record checked_source_execution iw cfg schema parameters body := {
  source_initial_facts:admission_facts;
  source_execution_budget:N;
  source_facts_generated:derive_parameter_facts iw cfg schema 0 parameters=Some source_initial_facts;
  source_body_checked:region_admission iw ReturnExit source_initial_facts body;
  source_budget_checked:region_admission_budget _ _ _ _ source_body_checked=source_execution_budget;
}.
Definition source_execution_fuel iw cfg schema parameters body
  (checked:checked_source_execution iw cfg schema parameters body) :=
  N.to_nat (source_execution_budget _ _ _ _ _ checked).
Definition certify_source_execution iw cfg schema parameters body : option (checked_source_execution iw cfg schema parameters body).
Proof.
  destruct (derive_parameter_facts iw cfg schema 0 parameters) as [facts|] eqn:Efacts;[|exact None].
  destruct (source_region_admission iw ReturnExit facts body) as [checked|failure];[|exact None].
  exact (Some {|source_initial_facts:=facts;source_execution_budget:=region_admission_budget _ _ _ _ checked;
    source_facts_generated:=Efacts;source_body_checked:=checked;source_budget_checked:=eq_refl|}).
Defined.

Theorem source_execution_total : forall iw cfg schema parameters body
  (checked:checked_source_execution iw cfg schema parameters body) context values entries arguments,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  attach_arguments parameters values=Returned arguments ->
  check_execution_context iw context=Returned tt ->
  exists final,eval_region_in_context (source_execution_fuel _ _ _ _ _ checked) iw cfg context ReturnExit []
    body (argument_environment arguments) (listed_memory entries)=Returned ([],final) /\
    memory_initialized_extension (listed_memory entries) final.
Proof.
  intros iw cfg schema parameters body checked context values entries arguments Hi Earguments Hcontext.
  eapply (region_admission_total _ _ _ _ (source_body_checked _ _ _ _ _ checked));
    [exact Hcontext| |apply memory_initialized_extension_refl|].
  - eapply generated_argument_environment;[exact Hi|exact Earguments|apply source_facts_generated].
  - rewrite source_budget_checked;apply Nat.le_refl.
Qed.

Theorem source_execution_thread_complete : forall iw cfg schema parameters body
  (checked:checked_source_execution iw cfg schema parameters body) context values entries arguments,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  attach_arguments parameters values=Returned arguments ->
  check_execution_context iw context=Returned tt ->
  exists final,thread_execution iw cfg context (initial_thread_control body (argument_environment arguments))
    (listed_memory entries) ThreadFinished final /\ memory_initialized_extension (listed_memory entries) final.
Proof.
  intros iw cfg schema parameters body checked context values entries arguments Hi Earguments Hcontext.
  destruct (source_execution_total _ _ _ _ _ checked _ _ _ _ Hi Earguments Hcontext) as [final [E Hmemory]].
  exists final;split;[|exact Hmemory].
  eapply eval_region_thread_execution;[exact E|reflexivity].
Qed.

Theorem source_execution_total_with_frame : forall iw cfg schema parameters body
  (checked:checked_source_execution iw cfg schema parameters body) context values entries arguments,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  attach_arguments parameters values=Returned arguments -> check_execution_context iw context=Returned tt ->
  exists final,eval_region_in_context (source_execution_fuel _ _ _ _ _ checked) iw cfg context ReturnExit []
    body (argument_environment arguments) (listed_memory entries)=Returned ([],final) /\
    memory_initialized_extension (listed_memory entries) final /\ readonly_memory_frame (listed_memory entries) final.
Proof.
  intros iw cfg schema parameters body checked context values entries arguments Hi Earguments Hcontext.
  destruct (source_execution_total _ _ _ _ _ checked _ _ _ _ Hi Earguments Hcontext) as [final [E Hinitialized]].
  exists final;split;[exact E|split;[exact Hinitialized|]].
  eapply region_readonly_frame;[apply readonly_memory_frame_refl|exact E].
Qed.
