(** * Source-bound error function expansion under existing native choices.
    Every permitted trace of either decoded straight path, including
    arbitrary alpha-renaming, returns that path's graph result under some
    per-site choices, together with the branch flag of the shared prefix.
    On the path the flag selects, the result is exactly the declared
    [fp32-erf-approx/v1] result. No error-function or approximate device
    instruction is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits FloatingCompute FloatingResult FloatingOps
 FloatingSoftware FloatingScalarChoices FloatingChoicePatch FloatingApproxSoftware FloatingErfSoftware RuntimeBinding
 RuntimeTypes RuntimeStructured ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Spec.target Require Import Floating.
From Kcert.Spec.problem Require Import SoftwareArithmeticContract.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingErfAccuracy FloatingSoftwareContract.
From Kcert.Analyses.software Require Import FloatingNativeChoices SoftwareRegionSteps SoftwareChoiceExecution
 SoftwareChoiceRealization SoftwareChoiceRenaming FP32ErfExpansion.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.base Require Import BoundedEnvironment.
Import ListNotations.

Lemma software_erfa_flag_bits : forall iw raw,
 make_bits iw (Integer W1) (software_erfa_flag raw)=Bits (Integer W1) (software_erfa_flag raw).
Proof. intros iw raw;unfold software_erfa_flag;destruct (_ <? _)%Z;destruct iw;reflexivity. Qed.
(** The small path computes the declared result when its flag is set. *)
Theorem software_erfa_small_selected : forall choices raw,
 floating_raw_valid Binary32 raw -> software_erfa_flag raw=1%Z ->
 fp32_erf_approx raw=Some (fp32_erf_small_graph choices raw).
Proof.
 intros choices raw Valid Flag;unfold software_erfa_flag in Flag.
 destruct (raw mod 2147483648 <? 1065353216)%Z eqn:Small;[|discriminate].
 unfold fp32_erf_approx;rewrite (proj2 (floating_raw_validb_spec _ _) Valid).
 unfold fp32_erf_approx_graph;rewrite Small.
 rewrite (fp32_erf_small_choice_exact choices raw Valid ltac:(apply Z.ltb_lt;exact Small));reflexivity.
Qed.
Theorem software_erfa_large_selected : forall choices raw,
 floating_raw_valid Binary32 raw -> software_erfa_flag raw=0%Z ->
 fp32_erf_approx raw=Some (fp32_erf_large_graph choices raw).
Proof.
 intros choices raw Valid Flag;unfold software_erfa_flag in Flag.
 destruct (raw mod 2147483648 <? 1065353216)%Z eqn:Small;[discriminate|].
 unfold fp32_erf_approx;rewrite (proj2 (floating_raw_validb_spec _ _) Valid).
 unfold fp32_erf_approx_graph;rewrite Small.
 rewrite (fp32_erf_large_choice_exact choices raw Valid ltac:(apply Z.ltb_ge;exact Small));reflexivity.
Qed.

Theorem software_erfa_small_choice_capture_exact : forall choices iw raw env,
 floating_raw_valid Binary32 raw -> software_erfa_flag raw=1%Z ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<68)%nat -> env id=None) ->
 exists result,software_choice_results choices iw software_erfa_small_instructions [21;6] env=
 Returned [FloatingBinding (FloatBits Binary32 result);ScalarBinding (Bits (Integer W1) 1%Z)] /\
 fp32_erf_approx raw=Some result.
Proof.
 intros choices iw raw env Valid Flag Input Fresh.
 exists (fp32_erf_small_graph choices raw);split.
 - rewrite (software_erfa_small_choice_capture_execution choices iw raw env Valid Input Fresh).
   rewrite software_erfa_flag_bits,Flag;reflexivity.
 - apply software_erfa_small_selected;assumption.
Qed.
Theorem software_erfa_large_choice_capture_exact : forall choices iw raw env,
 floating_raw_valid Binary32 raw -> software_erfa_flag raw=0%Z ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<68)%nat -> env id=None) ->
 exists result,software_choice_results choices iw software_erfa_large_instructions [67;6] env=
 Returned [FloatingBinding (FloatBits Binary32 result);ScalarBinding (Bits (Integer W1) 0%Z)] /\
 fp32_erf_approx raw=Some result.
Proof.
 intros choices iw raw env Valid Flag Input Fresh.
 exists (fp32_erf_large_graph choices raw);split.
 - rewrite (software_erfa_large_choice_capture_execution choices iw raw env Valid Input Fresh).
   rewrite software_erfa_flag_bits,Flag;reflexivity.
 - apply software_erfa_large_selected;assumption.
Qed.
Theorem software_erfa_choice_capture_scalar_contract : forall choices iw raw env,
 floating_raw_valid Binary32 raw ->
 reference_finite Binary32 (reference_from_bits Binary32 raw)=true ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<68)%nat -> env id=None) ->
 exists result,(software_choice_results choices iw software_erfa_small_instructions [21;6] env=
   Returned [FloatingBinding (FloatBits Binary32 result);ScalarBinding (Bits (Integer W1) 1%Z)] \/
  software_choice_results choices iw software_erfa_large_instructions [67;6] env=
   Returned [FloatingBinding (FloatBits Binary32 result);ScalarBinding (Bits (Integer W1) 0%Z)]) /\
 software_scalar_contract_bound (declared_software_scalar_contract SoftwareFP32ErfApproxV1) raw result.
Proof.
 intros choices iw raw env Valid Finite Input Fresh.
 assert (Flag:software_erfa_flag raw=1%Z \/ software_erfa_flag raw=0%Z) by
  (unfold software_erfa_flag;destruct (_ <? _)%Z;[left|right];reflexivity).
 destruct Flag as [Flag|Flag].
 - destruct (software_erfa_small_choice_capture_exact choices iw raw env Valid Flag Input Fresh) as [result [Executed Computed]].
   exists result;split;[left;exact Executed|].
   eapply (declared_software_scalar_contract_sound SoftwareFP32ErfApproxV1);[exact Valid|exact Finite|exact Computed].
 - destruct (software_erfa_large_choice_capture_exact choices iw raw env Valid Flag Input Fresh) as [result [Executed Computed]].
   exists result;split;[right;exact Executed|].
   eapply (declared_software_scalar_contract_sound SoftwareFP32ErfApproxV1);[exact Valid|exact Finite|exact Computed].
Qed.

(** Every permitted trace of each path. *)
Theorem software_erfa_small_every_permitted_trace : forall iw raw env final,
 floating_raw_valid Binary32 raw ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<68)%nat -> env id=None) ->
 software_permitted_sequence iw software_erfa_small_instructions env final ->
 exists choices,lookup_bindings final [21;6]=
 Returned [FloatingBinding (FloatBits Binary32 (fp32_erf_small_graph choices raw));
  ScalarBinding (Bits (Integer W1) (software_erfa_flag raw))].
Proof.
 intros iw raw env final Valid Input Fresh Trace.
 destruct (software_permitted_sequence_realize iw software_erfa_small_instructions env final Trace
  software_erfa_small_instructions_realizable software_erfa_small_instruction_sites_unique fp32_reference_choices)
  as [choices [Actual _]].
 pose proof (software_erfa_small_choice_capture_execution choices iw raw env Valid Input Fresh) as Executed.
 unfold software_choice_results in Executed;rewrite Actual in Executed;cbn [bind_execution] in Executed.
 exists choices;rewrite Executed,software_erfa_flag_bits;reflexivity.
Qed.
Theorem software_erfa_large_every_permitted_trace : forall iw raw env final,
 floating_raw_valid Binary32 raw ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<68)%nat -> env id=None) ->
 software_permitted_sequence iw software_erfa_large_instructions env final ->
 exists choices,lookup_bindings final [67;6]=
 Returned [FloatingBinding (FloatBits Binary32 (fp32_erf_large_graph choices raw));
  ScalarBinding (Bits (Integer W1) (software_erfa_flag raw))].
Proof.
 intros iw raw env final Valid Input Fresh Trace.
 destruct (software_permitted_sequence_realize iw software_erfa_large_instructions env final Trace
  software_erfa_large_instructions_realizable software_erfa_large_instruction_sites_unique fp32_reference_choices)
  as [choices [Actual _]].
 pose proof (software_erfa_large_choice_capture_execution choices iw raw env Valid Input Fresh) as Executed.
 unfold software_choice_results in Executed;rewrite Actual in Executed;cbn [bind_execution] in Executed.
 exists choices;rewrite Executed,software_erfa_flag_bits;reflexivity.
Qed.
Theorem software_erfa_small_every_renamed_trace : forall iw rename renamed raw env final,
 vector_renaming_injective 68 rename ->
 rename_software_instructions rename software_erfa_small_instructions=Some renamed ->
 floating_raw_valid Binary32 raw ->
 env (rename 0)=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<68)%nat -> env (rename id)=None) ->
 software_permitted_sequence iw renamed env final ->
 exists choices,lookup_bindings final [rename 21;rename 6]=
 Returned [FloatingBinding (FloatBits Binary32 (fp32_erf_small_graph choices raw));
  ScalarBinding (Bits (Integer W1) (software_erfa_flag raw))].
Proof.
 intros iw rename renamed raw env final Injective Rename Valid Input Fresh Trace.
 destruct (software_permitted_sequence_inverse_rename software_erfa_small_instructions 68 rename iw renamed
  (fun id=>env(rename id)) env final Injective ltac:(intros id Range;reflexivity)
  software_erfa_small_instructions_realizable software_erfa_small_instruction_ids_bounded Rename Trace)
 as [before [Canonical Agreement]].
 destruct (software_erfa_small_every_permitted_trace iw raw (fun id=>env(rename id)) before Valid Input Fresh Canonical)
 as [choices Output].
 exists choices.
 change (lookup_bindings final (map rename [21;6])=Returned [FloatingBinding (FloatBits Binary32 (fp32_erf_small_graph choices raw));
  ScalarBinding (Bits (Integer W1) (software_erfa_flag raw))]).
 rewrite vector_lookup_bindings_renamed.
 rewrite <-(bounded_lookup_bindings [21;6] 68 before (fun id=>final(rename id)) Agreement ltac:(repeat constructor;lia)).
 assumption.
Qed.
Theorem software_erfa_large_every_renamed_trace : forall iw rename renamed raw env final,
 vector_renaming_injective 68 rename ->
 rename_software_instructions rename software_erfa_large_instructions=Some renamed ->
 floating_raw_valid Binary32 raw ->
 env (rename 0)=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<68)%nat -> env (rename id)=None) ->
 software_permitted_sequence iw renamed env final ->
 exists choices,lookup_bindings final [rename 67;rename 6]=
 Returned [FloatingBinding (FloatBits Binary32 (fp32_erf_large_graph choices raw));
  ScalarBinding (Bits (Integer W1) (software_erfa_flag raw))].
Proof.
 intros iw rename renamed raw env final Injective Rename Valid Input Fresh Trace.
 destruct (software_permitted_sequence_inverse_rename software_erfa_large_instructions 68 rename iw renamed
  (fun id=>env(rename id)) env final Injective ltac:(intros id Range;reflexivity)
  software_erfa_large_instructions_realizable software_erfa_large_instruction_ids_bounded Rename Trace)
 as [before [Canonical Agreement]].
 destruct (software_erfa_large_every_permitted_trace iw raw (fun id=>env(rename id)) before Valid Input Fresh Canonical)
 as [choices Output].
 exists choices.
 change (lookup_bindings final (map rename [67;6])=Returned [FloatingBinding (FloatBits Binary32 (fp32_erf_large_graph choices raw));
  ScalarBinding (Bits (Integer W1) (software_erfa_flag raw))]).
 rewrite vector_lookup_bindings_renamed.
 rewrite <-(bounded_lookup_bindings [67;6] 68 before (fun id=>final(rename id)) Agreement ltac:(repeat constructor;lia)).
 assumption.
Qed.

(** The branch the printed flag selects returns the declared result. *)
Theorem software_erfa_small_branch_exact : forall iw rename renamed raw env final actual,
 vector_renaming_injective 68 rename ->
 rename_software_instructions rename software_erfa_small_instructions=Some renamed ->
 floating_raw_valid Binary32 raw ->
 env (rename 0)=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<68)%nat -> env (rename id)=None) ->
 software_permitted_sequence iw renamed env final ->
 lookup_bindings final [rename 6]=Returned [ScalarBinding (Bits (Integer W1) 1%Z)] ->
 lookup_bindings final [rename 21]=Returned [actual] ->
 exists result,actual=FloatingBinding (FloatBits Binary32 result) /\ fp32_erf_approx raw=Some result.
Proof.
 intros iw rename renamed raw env final actual Injective Rename Valid Input Fresh Trace Flag Output.
 destruct (software_erfa_small_every_renamed_trace iw rename renamed raw env final Injective Rename Valid Input Fresh Trace)
  as [choices Both].
 cbn [lookup_bindings] in Both,Flag,Output.
 destruct (final (rename 21)) as [first|];[|discriminate].
 destruct (final (rename 6)) as [second|];[|discriminate].
 cbn [bind_execution] in Both,Flag,Output.
 injection Both as First Second;injection Flag as FlagEq;injection Output as OutputEq.
 rewrite Second in FlagEq;injection FlagEq as FlagValue.
 exists (fp32_erf_small_graph choices raw);split;[rewrite <-OutputEq,First;reflexivity|].
 apply software_erfa_small_selected;assumption.
Qed.
Theorem software_erfa_large_branch_exact : forall iw rename renamed raw env final actual,
 vector_renaming_injective 68 rename ->
 rename_software_instructions rename software_erfa_large_instructions=Some renamed ->
 floating_raw_valid Binary32 raw ->
 env (rename 0)=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<68)%nat -> env (rename id)=None) ->
 software_permitted_sequence iw renamed env final ->
 lookup_bindings final [rename 6]=Returned [ScalarBinding (Bits (Integer W1) 0%Z)] ->
 lookup_bindings final [rename 67]=Returned [actual] ->
 exists result,actual=FloatingBinding (FloatBits Binary32 result) /\ fp32_erf_approx raw=Some result.
Proof.
 intros iw rename renamed raw env final actual Injective Rename Valid Input Fresh Trace Flag Output.
 destruct (software_erfa_large_every_renamed_trace iw rename renamed raw env final Injective Rename Valid Input Fresh Trace)
  as [choices Both].
 cbn [lookup_bindings] in Both,Flag,Output.
 destruct (final (rename 67)) as [first|];[|discriminate].
 destruct (final (rename 6)) as [second|];[|discriminate].
 cbn [bind_execution] in Both,Flag,Output.
 injection Both as First Second;injection Flag as FlagEq;injection Output as OutputEq.
 rewrite Second in FlagEq;injection FlagEq as FlagValue.
 exists (fp32_erf_large_graph choices raw);split;[rewrite <-OutputEq,First;reflexivity|].
 apply software_erfa_large_selected;assumption.
Qed.
