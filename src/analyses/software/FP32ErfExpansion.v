(** * Actual typed SSA expansion of the declared error function.
    Each straight path [prefix ++ body] is executed under arbitrary per-site
    FP32 arithmetic choices; it returns its body result and the branch flag
    computed by the shared prefix. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingCompute FloatingOps
 FloatingBitcast FloatingScalarChoices FloatingChoicePatch FloatingApproxSoftware FloatingErfSoftware
 FloatingExpExpansionTrace RuntimeBinding RuntimeTypes ExecutionOutcome StaticTypes RuntimeStructured StructuredIR
 NormalizedPrimitive NormalizedVector NormalizedSoftwareErf.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.software Require Import FloatingSoftwareExecution SoftwareRegionSteps SoftwareChoiceExecution
 SoftwareChoiceRealization SoftwareApproxSteps.
From Kcert.Analyses.execution Require Import BoundedStraightRegion PrimitiveRegionRenaming.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.base Require Import BoundedEnvironment.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
Import ListNotations.
Open Scope nat_scope.

Ltac software_erf_valid := repeat (first [assumption|apply fp32_word_wrap_valid|apply fp32_choice_fma_valid
 |apply fp32_choice_binary_valid|(apply fp32_constant_valid;lia)
 |match goal with |- floating_raw_valid _ (if ?b then _ else _)=>destruct b end]).
Ltac software_erf_eval := first
 [ eapply software_choice_fma;software_erf_valid
 | eapply software_choice_binary;software_erf_valid
 | eapply software_choice_transport_returned;[reflexivity|first
    [ eapply eval_software_to_word;software_erf_valid
    | eapply eval_software_from_word;software_erf_valid
    | eapply eval_floating_constant_bits;software_erf_valid
    | eapply eval_software_flag_select;software_erf_valid ]] ].
Ltac software_erf_scalar_eval := first
 [ eapply eval_software_word_constant_bits;software_erf_valid
 | eapply eval_software_word_add;software_erf_valid
 | eapply eval_software_word_and;software_erf_valid
 | eapply eval_software_word_compare;software_erf_valid ].
Ltac software_erf_step input fresh := first
 [ erewrite software_choice_floating_step_at;
   [|cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?input;reflexivity
    |software_erf_eval|cbn [software_bind Nat.eqb];apply fresh;lia]
 | erewrite software_choice_scalar_step_at;
   [|cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?input;reflexivity
    |software_erf_scalar_eval|cbn [software_bind Nat.eqb];apply fresh;lia] ].

Definition software_erf_type_environment : type_environment :=
 fun id=>if Nat.eqb id 0 then Some (FloatingType Binary32) else None.
Definition software_erfa_input_environment raw : runtime_environment :=
 fun id=>if Nat.eqb id 0 then Some (FloatingBinding (FloatBits Binary32 raw)) else None.
Definition software_erfa_flag raw : Z := if (raw mod 2147483648 <? 1065353216)%Z then 1%Z else 0%Z.

(** ** The small path: input 0, flag 6, output 21. *)
Definition software_erfa_small_decoded :=
 decode_normalized_primitive_sequence Index64 software_erf_type_environment software_erf_small_path.
Theorem software_erfa_small_decoded_defined : exists instructions final,software_erfa_small_decoded=Some(instructions,final).
Proof. vm_compute;eexists;eexists;reflexivity. Qed.
Definition software_erfa_small_instructions :=
 match software_erfa_small_decoded with Some(instructions,_)=>instructions|None=>[]end.
Theorem software_erfa_small_instructions_length : List.length software_erfa_small_instructions=20.
Proof. vm_compute;reflexivity. Qed.
Theorem software_erfa_small_choice_capture_execution : forall choices iw raw env,
 floating_raw_valid Binary32 raw ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<68)%nat -> env id=None) ->
 software_choice_results choices iw software_erfa_small_instructions [21;6] env=
 Returned [FloatingBinding (FloatBits Binary32 (fp32_erf_small_graph choices raw));
  ScalarBinding (make_bits iw (Integer W1) (software_erfa_flag raw))].
Proof.
 intros choices iw raw env Valid Input Fresh.
 let program:=eval vm_compute in software_erfa_small_instructions in change (
 software_choice_results choices iw program [21;6] env=Returned [FloatingBinding (FloatBits Binary32 (fp32_erf_small_graph choices raw));
  ScalarBinding (make_bits iw (Integer W1) (software_erfa_flag raw))]).
 repeat software_erf_step Input Fresh.
 unfold software_choice_results;cbn [software_choice_sequence bind_execution lookup_bindings software_bind Nat.eqb].
 unfold fp32_erf_small_graph,fp32_erf_small_poly,software_erfa_flag;cbv zeta;cbn [compare_bits].
 rewrite (fp32_word_magnitude raw Valid).
 destruct (raw mod 2147483648 <? 1065353216)%Z;reflexivity.
Qed.

(** ** The large path: input 0, flag 6, output 67. *)
Definition software_erfa_large_decoded :=
 decode_normalized_primitive_sequence Index64 software_erf_type_environment software_erf_large_path.
Theorem software_erfa_large_decoded_defined : exists instructions final,software_erfa_large_decoded=Some(instructions,final).
Proof. vm_compute;eexists;eexists;reflexivity. Qed.
Definition software_erfa_large_instructions :=
 match software_erfa_large_decoded with Some(instructions,_)=>instructions|None=>[]end.
Theorem software_erfa_large_instructions_length : List.length software_erfa_large_instructions=51.
Proof. vm_compute;reflexivity. Qed.
Theorem software_erfa_large_choice_capture_execution : forall choices iw raw env,
 floating_raw_valid Binary32 raw ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<68)%nat -> env id=None) ->
 software_choice_results choices iw software_erfa_large_instructions [67;6] env=
 Returned [FloatingBinding (FloatBits Binary32 (fp32_erf_large_graph choices raw));
  ScalarBinding (make_bits iw (Integer W1) (software_erfa_flag raw))].
Proof.
 intros choices iw raw env Valid Input Fresh.
 let program:=eval vm_compute in software_erfa_large_instructions in change (
 software_choice_results choices iw program [67;6] env=Returned [FloatingBinding (FloatBits Binary32 (fp32_erf_large_graph choices raw));
  ScalarBinding (make_bits iw (Integer W1) (software_erfa_flag raw))]).
 repeat software_erf_step Input Fresh.
 unfold software_choice_results;cbn [software_choice_sequence bind_execution lookup_bindings software_bind Nat.eqb].
 unfold fp32_erf_large_graph,fp32_erf_large_poly,software_erfa_flag;cbv zeta;cbn [compare_bits].
 rewrite (fp32_word_magnitude raw Valid),(fp32_word_sign raw Valid).
 reflexivity.
Qed.

(** ** Instruction facts used by the native coupling. *)
Theorem software_erfa_small_instructions_realizable :
 Forall SoftwareChoiceRealization.software_instruction_realizable software_erfa_small_instructions.
Proof. vm_compute;repeat constructor. Qed.
Theorem software_erfa_small_instruction_sites_unique :
 NoDup (map SoftwareChoiceRealization.software_instruction_site software_erfa_small_instructions).
Proof.
 let ids:=eval vm_compute in (map SoftwareChoiceRealization.software_instruction_site software_erfa_small_instructions) in
 change (NoDup (nodup Nat.eq_dec ids));apply NoDup_nodup.
Qed.
Theorem software_erfa_small_instruction_ids_bounded :
 Forall (BodyCorrespondence.bounded_elementwise_instruction 68) software_erfa_small_instructions.
Proof.
 apply Forall_forall;intros instruction Member.
 apply BodyCorrespondence.bounded_elementwise_instructionb_sound.
 assert (Checked:forallb (BodyCorrespondence.bounded_elementwise_instructionb 68) software_erfa_small_instructions=true)
  by (vm_compute;reflexivity).
 rewrite forallb_forall in Checked;apply Checked;assumption.
Qed.
Theorem software_erfa_large_instructions_realizable :
 Forall SoftwareChoiceRealization.software_instruction_realizable software_erfa_large_instructions.
Proof. vm_compute;repeat constructor. Qed.
Theorem software_erfa_large_instruction_sites_unique :
 NoDup (map SoftwareChoiceRealization.software_instruction_site software_erfa_large_instructions).
Proof.
 let ids:=eval vm_compute in (map SoftwareChoiceRealization.software_instruction_site software_erfa_large_instructions) in
 change (NoDup (nodup Nat.eq_dec ids));apply NoDup_nodup.
Qed.
Theorem software_erfa_large_instruction_ids_bounded :
 Forall (BodyCorrespondence.bounded_elementwise_instruction 68) software_erfa_large_instructions.
Proof.
 apply Forall_forall;intros instruction Member.
 apply BodyCorrespondence.bounded_elementwise_instructionb_sound.
 assert (Checked:forallb (BodyCorrespondence.bounded_elementwise_instructionb 68) software_erfa_large_instructions=true)
  by (vm_compute;reflexivity).
 rewrite forallb_forall in Checked;apply Checked;assumption.
Qed.

(** The reference execution of each path from the canonical input frame. *)
Theorem software_erfa_small_choice_execution : forall choices iw raw,
 floating_raw_valid Binary32 raw ->
 software_choice_results choices iw software_erfa_small_instructions [21;6] (software_erfa_input_environment raw)=
 Returned [FloatingBinding (FloatBits Binary32 (fp32_erf_small_graph choices raw));
  ScalarBinding (make_bits iw (Integer W1) (software_erfa_flag raw))].
Proof.
 intros choices iw raw Valid;apply software_erfa_small_choice_capture_execution;[exact Valid|reflexivity|].
 intros id Range;unfold software_erfa_input_environment;destruct (Nat.eqb id 0) eqn:Equal;
  [apply Nat.eqb_eq in Equal;lia|reflexivity].
Qed.
Theorem software_erfa_large_choice_execution : forall choices iw raw,
 floating_raw_valid Binary32 raw ->
 software_choice_results choices iw software_erfa_large_instructions [67;6] (software_erfa_input_environment raw)=
 Returned [FloatingBinding (FloatBits Binary32 (fp32_erf_large_graph choices raw));
  ScalarBinding (make_bits iw (Integer W1) (software_erfa_flag raw))].
Proof.
 intros choices iw raw Valid;apply software_erfa_large_choice_capture_execution;[exact Valid|reflexivity|].
 intros id Range;unfold software_erfa_input_environment;destruct (Nat.eqb id 0) eqn:Equal;
  [apply Nat.eqb_eq in Equal;lia|reflexivity].
Qed.
