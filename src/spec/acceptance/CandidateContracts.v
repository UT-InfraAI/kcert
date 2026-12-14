(** * Conditional native acceptance for a candidate's logical caller problem
    Launch adaptation preserves caller data. Independent external contracts
    remain premises for the selected binary and physical execution. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory AttributedInvocation NormalizedInvocation.
From Kcert.Spec.problem Require Import BaselineSource BaselinePass.
From Kcert.Spec.acceptance Require Import BaselineContracts.
Theorem candidate_native_acceptance : forall problem (candidate:baseline_candidate problem)
  pipeline raw serialized wrapped backend binary device normalizer abi_bound device_trace device_behavior inspected_binary
  (obligations:baseline_external_contracts (candidate_target _ candidate) (candidate_source _ candidate)
    (candidate_selector _ candidate) (candidate_dynamic _ candidate) (candidate_digest _ candidate) (candidate_receipt _ candidate)
    (adapted_contract problem (candidate_adapter _ candidate)) pipeline raw serialized wrapped backend binary device
    normalizer abi_bound device_trace device_behavior inspected_binary),
  forall input call output,problem_input_contract problem input ->
  native_call_bound (candidate_selector _ candidate) (adapt_launch (candidate_adapter _ candidate) input) (candidate_dynamic _ candidate) call ->
  abi_bound (adapt_launch (candidate_adapter _ candidate) input) call ->
  device (candidate_digest _ candidate) call (listed_memory (input_caller input)) output ->
  problem_output_spec problem input (caller_result input output).
Proof.
  intros problem candidate pipeline raw serialized wrapped backend binary device normalizer abi_bound device_trace device_behavior inspected_binary
    obligations input call output Hi Hcall Habi Hdevice.
  pose proof (adapt_caller (candidate_adapter _ candidate) input) as Ecaller.
  rewrite <- Ecaller in Hdevice.
  pose proof (baseline_native_acceptance _ _ _ _ _ _ (adapted_problem problem (candidate_adapter _ candidate))
    (candidate_family _ candidate) _ _ _ _ _ _ _ _ _ _ _ _ obligations (candidate_refinement _ candidate) _ _ _
    ltac:(exists input;split;[exact Hi|reflexivity]) Hcall Habi Hdevice) as Hresult.
  specialize (Hresult input Hi eq_refl);rewrite adapted_caller_result in Hresult;exact Hresult.
Qed.
Theorem candidate_native_fair_acceptance : forall (Run:Type) problem (candidate:baseline_candidate problem)
  pipeline raw serialized wrapped backend binary device normalizer abi_bound device_trace device_behavior inspected_binary
  (obligations:baseline_external_contracts (candidate_target _ candidate) (candidate_source _ candidate)
    (candidate_selector _ candidate) (candidate_dynamic _ candidate) (candidate_digest _ candidate) (candidate_receipt _ candidate)
    (adapted_contract problem (candidate_adapter _ candidate)) pipeline raw serialized wrapped backend binary device
    normalizer abi_bound device_trace device_behavior inspected_binary)
  (runs:_->native_call->byte_memory->Run->Prop) fair finishes,
  physical_progress_contract (candidate_selector _ candidate) (candidate_dynamic _ candidate) (candidate_digest _ candidate)
    (adapted_contract problem (candidate_adapter _ candidate)) abi_bound runs fair finishes device ->
  forall input call run,problem_input_contract problem input ->
  native_call_bound (candidate_selector _ candidate) (adapt_launch (candidate_adapter _ candidate) input) (candidate_dynamic _ candidate) call ->
  abi_bound (adapt_launch (candidate_adapter _ candidate) input) call ->
  runs (candidate_digest _ candidate) call (listed_memory (input_caller input)) run -> fair run ->
  exists output,finishes run output /\ problem_output_spec problem input (caller_result input output).
Proof.
  intros Run problem candidate pipeline raw serialized wrapped backend binary device normalizer abi_bound device_trace device_behavior inspected_binary
    obligations runs fair finishes Hprogress input call run Hi Hcall Habi Hrun Hfair.
  pose proof (adapt_caller (candidate_adapter _ candidate) input) as Ecaller;rewrite <- Ecaller in Hrun.
  destruct (Hprogress _ _ _ ltac:(exists input;split;[exact Hi|reflexivity]) Hcall Habi Hrun Hfair)
    as [output [Hfinished Hdevice]].
  exists output;split;[exact Hfinished|].
  eapply candidate_native_acceptance;[exact obligations|exact Hi|exact Hcall|exact Habi|].
  rewrite <- Ecaller;exact Hdevice.
Qed.
