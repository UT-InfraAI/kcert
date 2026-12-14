(** * Actual typed SSA expansions of the declared logarithms.
    The graphs are executed under arbitrary per-site FP32 arithmetic choices;
    the reference choices give the ordinary region execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingCompute FloatingOps
 FloatingBitcast FloatingScalarChoices FloatingChoicePatch FloatingApproxSoftware FloatingLogSoftware
 FloatingExpExpansionTrace RuntimeBinding RuntimeTypes ExecutionOutcome StaticTypes RuntimeStructured StructuredIR
 NormalizedPrimitive NormalizedVector NormalizedSoftwareLog.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.software Require Import FloatingSoftwareExecution SoftwareRegionSteps SoftwareChoiceExecution
 SoftwareChoiceRealization SoftwareApproxSteps.
From Kcert.Analyses.execution Require Import BoundedStraightRegion PrimitiveRegionRenaming.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.base Require Import BoundedEnvironment.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
Import ListNotations.
Open Scope nat_scope.

(** Arithmetic right shift of a 32-bit word by 23. *)
Lemma software_signed_bits_word : forall iw raw,floating_raw_valid Binary32 raw ->
 signed_bits iw (Integer W32) raw=fp32_signed_word raw.
Proof.
 intros iw raw Valid;unfold floating_raw_valid in Valid;change (floating_capacity Binary32) with 4294967296%Z in Valid.
 unfold signed_bits,normalize_bits,fp32_signed_word.
 replace (scalar_modulus iw (Integer W32)) with 4294967296%Z by (destruct iw;reflexivity).
 replace (scalar_half iw (Integer W32)) with 2147483648%Z by (destruct iw;reflexivity).
 rewrite Z.mod_small by lia.
 destruct (Z.leb_spec 2147483648 raw);destruct (Z.geb_spec raw 2147483648);lia.
Qed.
Theorem eval_software_word_shift_right23 : forall iw first,
 floating_raw_valid Binary32 first ->
 eval_scalar iw (software_word_binary ShiftRightS) [Bits (Integer W32) first;Bits (Integer W32) 23]=
 Returned (Bits (Integer W32) (fp32_word_wrap (Z.shiftr (fp32_signed_word first) 23))).
Proof.
 intros iw first First;rewrite software_word_binary_eval by (try assumption;try (destruct iw;reflexivity);apply fp32_constant_valid;lia).
 assert (Small:(23 <? Z.of_nat (scalar_bits iw (Integer W32)))%Z=true) by (destruct iw;reflexivity).
 cbn [eval_binary_payload];rewrite Small;cbn [bind_execution pack_scalar].
 rewrite software_signed_bits_word by exact First.
 rewrite software_word_make_bits;reflexivity.
Qed.

Ltac software_log_valid := repeat (first [assumption|apply fp32_word_wrap_valid|apply fp32_choice_fma_valid
 |apply fp32_choice_binary_valid|(apply fp32_constant_valid;lia)
 |match goal with |- floating_raw_valid _ (if ?b then _ else _)=>destruct b end]).
Ltac software_log_eval := first
 [ eapply software_choice_fma;software_log_valid
 | eapply software_choice_binary;software_log_valid
 | eapply software_choice_transport_returned;[reflexivity|first
    [ eapply eval_software_to_word;software_log_valid
    | eapply eval_software_from_word;software_log_valid
    | eapply eval_floating_constant_bits;software_log_valid
    | eapply eval_software_flag_select;software_log_valid ]] ].
Ltac software_log_scalar_eval := first
 [ eapply eval_software_word_constant_bits;software_log_valid
 | eapply eval_software_word_add;software_log_valid
 | eapply eval_software_word_subtract;software_log_valid
 | eapply eval_software_word_and;software_log_valid
 | eapply eval_software_word_shift23;software_log_valid
 | eapply eval_software_word_shift_right23;software_log_valid
 | eapply eval_software_word_compare;software_log_valid ].
Ltac software_log_step input fresh := first
 [ erewrite software_choice_floating_step_at;
   [|cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?input;reflexivity
    |software_log_eval|cbn [software_bind Nat.eqb];apply fresh;lia]
 | erewrite software_choice_scalar_step_at;
   [|cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?input;reflexivity
    |software_log_scalar_eval|cbn [software_bind Nat.eqb];apply fresh;lia] ].

Definition software_log_type_environment : type_environment :=
 fun id=>if Nat.eqb id 0 then Some (FloatingType Binary32) else None.
Definition software_loga_input_environment raw : runtime_environment :=
 fun id=>if Nat.eqb id 0 then Some (FloatingBinding (FloatBits Binary32 raw)) else None.
Definition software_log1pa_input_environment raw : runtime_environment :=
 fun id=>if Nat.eqb id 0 then Some (FloatingBinding (FloatBits Binary32 raw)) else None.

(** ** [fp32-log-approx/v1]: input 0, output 1, locals 2..55. *)
Definition software_loga_decoded :=
 decode_normalized_primitive_sequence Index64 software_log_type_environment software_log_approx_expansion.
Theorem software_loga_decoded_defined : exists instructions final,software_loga_decoded=Some(instructions,final).
Proof. vm_compute;eexists;eexists;reflexivity. Qed.
Definition software_loga_instructions :=
 match software_loga_decoded with Some(instructions,_)=>instructions|None=>[]end.
Definition software_loga_region := fold_right RegionDo (RegionEnd YieldExit [1]) software_loga_instructions.
Theorem software_loga_region_bounded : bounded_straight_value_regionb 56 software_loga_region=true.
Proof. vm_compute;reflexivity. Qed.
Theorem software_loga_identity_rename :
 rename_primitive_value_region (fun id=>id) software_loga_region=Some software_loga_region.
Proof. vm_compute;reflexivity. Qed.
Theorem software_loga_instructions_length : List.length software_loga_instructions=55.
Proof. vm_compute;reflexivity. Qed.
Theorem software_loga_choice_capture_execution : forall choices iw raw env,
 floating_raw_valid Binary32 raw ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<56)%nat -> env id=None) ->
 exists result,software_choice_results choices iw software_loga_instructions [1] env=
 Returned [FloatingBinding (FloatBits Binary32 result)] /\ result=fp32_log_approx_graph choices raw.
Proof.
 intros choices iw raw env Valid Input Fresh.
 let program:=eval vm_compute in software_loga_instructions in change (exists result,
 software_choice_results choices iw program [1] env=Returned [FloatingBinding (FloatBits Binary32 result)] /\
 result=fp32_log_approx_graph choices raw).
 eexists;split.
 - repeat software_log_step Input Fresh.
   unfold software_choice_results;cbn [software_choice_sequence bind_execution lookup_bindings software_bind Nat.eqb];
    reflexivity.
 - unfold fp32_log_approx_graph,fp32_log_poly,fp32_log_exponent_word,fp32_log_mantissa,fp32_log_exponent;
    cbv zeta;cbn [compare_bits].
   rewrite (fp32_word_magnitude raw Valid);reflexivity.
Qed.

(** ** [fp32-log1p-approx/v1]: input 0, output 1, locals 2..58. *)
Definition software_log1pa_decoded :=
 decode_normalized_primitive_sequence Index64 software_log_type_environment software_log1p_approx_expansion.
Theorem software_log1pa_decoded_defined : exists instructions final,software_log1pa_decoded=Some(instructions,final).
Proof. vm_compute;eexists;eexists;reflexivity. Qed.
Definition software_log1pa_instructions :=
 match software_log1pa_decoded with Some(instructions,_)=>instructions|None=>[]end.
Definition software_log1pa_region := fold_right RegionDo (RegionEnd YieldExit [1]) software_log1pa_instructions.
Theorem software_log1pa_region_bounded : bounded_straight_value_regionb 59 software_log1pa_region=true.
Proof. vm_compute;reflexivity. Qed.
Theorem software_log1pa_identity_rename :
 rename_primitive_value_region (fun id=>id) software_log1pa_region=Some software_log1pa_region.
Proof. vm_compute;reflexivity. Qed.
Theorem software_log1pa_instructions_length : List.length software_log1pa_instructions=58.
Proof. vm_compute;reflexivity. Qed.
Theorem software_log1pa_choice_capture_execution : forall choices iw raw env,
 floating_raw_valid Binary32 raw ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<59)%nat -> env id=None) ->
 exists result,software_choice_results choices iw software_log1pa_instructions [1] env=
 Returned [FloatingBinding (FloatBits Binary32 result)] /\ result=fp32_log1p_approx_graph choices raw.
Proof.
 intros choices iw raw env Valid Input Fresh.
 let program:=eval vm_compute in software_log1pa_instructions in change (exists result,
 software_choice_results choices iw program [1] env=Returned [FloatingBinding (FloatBits Binary32 result)] /\
 result=fp32_log1p_approx_graph choices raw).
 eexists;split.
 - repeat software_log_step Input Fresh.
   unfold software_choice_results;cbn [software_choice_sequence bind_execution lookup_bindings software_bind Nat.eqb];
    reflexivity.
 - unfold fp32_log1p_approx_graph,fp32_log_poly,fp32_log_exponent_word,fp32_log_mantissa,fp32_log_exponent;
    cbv zeta;cbn [compare_bits].
   rewrite (fp32_word_magnitude raw Valid);reflexivity.
Qed.
Theorem software_loga_choice_execution : forall choices iw raw,
 floating_raw_valid Binary32 raw ->
 software_choice_results choices iw software_loga_instructions [1] (software_loga_input_environment raw)=
 Returned [FloatingBinding (FloatBits Binary32 (fp32_log_approx_graph choices raw))].
Proof.
 intros choices iw raw Valid.
 destruct (software_loga_choice_capture_execution choices iw raw (software_loga_input_environment raw) Valid
  eq_refl ltac:(intros id Range;unfold software_loga_input_environment;
   destruct (Nat.eqb id 0) eqn:Equal;[apply Nat.eqb_eq in Equal;lia|reflexivity])) as [result [Executed ->]].
 exact Executed.
Qed.
Theorem software_loga_instructions_realizable :
 Forall SoftwareChoiceRealization.software_instruction_realizable software_loga_instructions.
Proof. vm_compute;repeat constructor. Qed.
Theorem software_loga_instruction_sites_unique :
 NoDup (map SoftwareChoiceRealization.software_instruction_site software_loga_instructions).
Proof.
 let ids:=eval vm_compute in (map SoftwareChoiceRealization.software_instruction_site software_loga_instructions) in
 change (NoDup (nodup Nat.eq_dec ids));apply NoDup_nodup.
Qed.
Theorem software_loga_instruction_ids_bounded :
 Forall (BodyCorrespondence.bounded_elementwise_instruction 56) software_loga_instructions.
Proof.
 apply Forall_forall;intros instruction Member.
 apply BodyCorrespondence.bounded_elementwise_instructionb_sound.
 assert (Checked:forallb (BodyCorrespondence.bounded_elementwise_instructionb 56) software_loga_instructions=true)
  by (vm_compute;reflexivity).
 rewrite forallb_forall in Checked;apply Checked;assumption.
Qed.
Theorem software_loga_choice_permitted : forall choices iw raw,
 floating_raw_valid Binary32 raw ->
 exists final,software_permitted_sequence iw software_loga_instructions (software_loga_input_environment raw) final /\
 lookup_bindings final [1]=Returned [FloatingBinding (FloatBits Binary32 (fp32_log_approx_graph choices raw))].
Proof.
 intros choices iw raw Valid.
 pose proof (software_loga_choice_execution choices iw raw Valid) as Executed.
 unfold software_choice_results in Executed.
 destruct (software_choice_sequence choices iw software_loga_instructions (software_loga_input_environment raw))
  as [final| | | |] eqn:Sequence;cbn [bind_execution] in Executed;try discriminate.
 exists final;split;[eapply software_choice_sequence_permitted;exact Sequence|exact Executed].
Qed.

(** Reference execution of the actual decoded region and its private frame. *)
Theorem software_loga_canonical_execution : forall raw cfg context memory,
 floating_raw_valid Binary32 raw -> check_execution_context Index64 context=Returned tt ->
 exists result,eval_region_in_context 60 Index64 cfg context YieldExit [FloatingType Binary32]
 software_loga_region (software_loga_input_environment raw) memory=
 Returned ([FloatingBinding (FloatBits Binary32 result)],memory) /\ fp32_log_approx raw=Some result.
Proof.
 intros raw cfg context memory Valid Context.
 pose proof (software_loga_choice_execution fp32_reference_choices Index64 raw Valid) as Executed.
 unfold software_choice_results in Executed.
 destruct (software_choice_sequence fp32_reference_choices Index64 software_loga_instructions
  (software_loga_input_environment raw)) as [final| | | |] eqn:Sequence;cbn [bind_execution] in Executed;try discriminate.
 exists (fp32_log_approx_graph fp32_reference_choices raw);split.
 - unfold software_loga_region;rewrite (software_reference_region software_loga_instructions 60 Index64 cfg context
    [FloatingType Binary32] [1] (software_loga_input_environment raw) memory final Context
    software_loga_instructions_realizable Sequence ltac:(rewrite software_loga_instructions_length;lia)).
   rewrite Executed;cbn [bind_execution].
   pose proof (fp32_log_approx_graph_valid fp32_reference_choices raw Valid) as ResultValid.
   apply floating_raw_validb_spec in ResultValid.
   cbn [check_runtime_region_result check_typed_region_result runtime_arguments_check runtime_binding_check
     floating_value_format floating_value_validb floating_format_eqb bind_execution andb].
   rewrite ResultValid;reflexivity.
 - unfold fp32_log_approx;rewrite (proj2 (floating_raw_validb_spec _ _) Valid);reflexivity.
Qed.
Theorem software_loga_canonical_result : forall raw result cfg context memory,
 floating_raw_valid Binary32 raw -> fp32_log_approx raw=Some result ->
 check_execution_context Index64 context=Returned tt ->
 eval_region_in_context 60 Index64 cfg context YieldExit [FloatingType Binary32]
 software_loga_region (software_loga_input_environment raw) memory=
 Returned ([FloatingBinding (FloatBits Binary32 result)],memory).
Proof.
 intros raw result cfg context memory Valid Computed Context.
 destruct (software_loga_canonical_execution raw cfg context memory Valid Context) as [actual [Executed Expected]].
 rewrite Computed in Expected;injection Expected as Equal;subst;assumption.
Qed.
Theorem software_loga_capture_execution : forall raw result cfg context memory env,
 floating_raw_valid Binary32 raw -> fp32_log_approx raw=Some result ->
 check_execution_context Index64 context=Returned tt ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<56)%nat -> env id=None) ->
 eval_region_in_context 60 Index64 cfg context YieldExit [FloatingType Binary32]
 software_loga_region env memory=Returned ([FloatingBinding (FloatBits Binary32 result)],memory).
Proof.
 intros raw result cfg context memory env Valid Computed Context Input Fresh.
 eapply renamed_primitive_value_region with (bound:=56) (rename:=fun id=>id)
   (body:=software_loga_region) (first:=software_loga_input_environment raw).
 - exact Context.
 - unfold vector_renaming_injective;auto.
 - unfold vector_renamed_environment,environments_agree_below;intros id Bound.
   unfold software_loga_input_environment;destruct (Nat.eqb id 0) eqn:Zero.
   + apply Nat.eqb_eq in Zero;subst;symmetry;assumption.
   + apply Nat.eqb_neq in Zero;symmetry;apply Fresh;lia.
 - exact software_loga_region_bounded.
 - exact software_loga_identity_rename.
 - apply software_loga_canonical_result;assumption.
Qed.
Definition software_loga_true_environment raw :=
 software_bind (software_loga_input_environment raw) 56 (ScalarBinding (Bits (Integer W1) 1%Z)).
Definition software_loga_wrapper := IfInstruction 56 [1] [FloatingType Binary32]
 software_loga_region (RegionEnd YieldExit [0]).
Theorem software_loga_wrapper_execution : forall raw result cfg context memory,
 floating_raw_valid Binary32 raw -> fp32_log_approx raw=Some result ->
 check_execution_context Index64 context=Returned tt ->
 eval_instruction_in_context Index64 cfg context 60 (eval_region_in_context 60 Index64 cfg context)
 software_loga_wrapper (software_loga_true_environment raw) memory=
 Returned (software_bind (software_loga_true_environment raw) 1 (FloatingBinding (FloatBits Binary32 result)),memory).
Proof.
 intros raw result cfg context memory Valid Computed Context.
 assert (Core:eval_region_in_context 60 Index64 cfg context YieldExit [FloatingType Binary32]
  software_loga_region (software_loga_true_environment raw) memory=
  Returned ([FloatingBinding (FloatBits Binary32 result)],memory)).
 { apply software_loga_capture_execution with (raw:=raw);try assumption.
   - reflexivity.
   - intros id Range;unfold software_loga_true_environment,software_bind,software_loga_input_environment.
     assert (NotTrue:Nat.eqb id 56=false) by (apply Nat.eqb_neq;lia).
     assert (NotInput:Nat.eqb id 0=false) by (apply Nat.eqb_neq;lia).
     rewrite NotTrue,NotInput;reflexivity. }
 unfold software_loga_wrapper;unfold eval_instruction_in_context at 1.
 rewrite Context;cbn [bind_execution].
 change (lookup_scalar (software_loga_true_environment raw) 56) with (Returned (Bits (Integer W1) 1%Z)).
 cbn [bind_execution];rewrite software_true_if,Core.
 pose proof (fp32_log_approx_valid _ _ Computed) as ResultValid.
 apply floating_raw_validb_spec in ResultValid.
 cbn [check_runtime_region_result check_typed_region_result runtime_arguments_check runtime_binding_check
  floating_value_format floating_value_validb floating_format_eqb bind_execution andb].
 rewrite ResultValid;cbn [bind_instruction_results bind_runtime_values bind_execution bind_fresh
   software_loga_true_environment software_loga_input_environment software_bind Nat.eqb];reflexivity.
Qed.
Theorem software_loga_wrapper_frame : forall raw result cfg context memory final after,
 floating_raw_valid Binary32 raw -> fp32_log_approx raw=Some result ->
 check_execution_context Index64 context=Returned tt ->
 eval_instruction_in_context Index64 cfg context 60 (eval_region_in_context 60 Index64 cfg context)
 software_loga_wrapper (software_loga_true_environment raw) memory=Returned(final,after) ->
 after=memory /\ forall id,id<>1 -> final id=software_loga_true_environment raw id.
Proof.
 intros raw result cfg context memory final after Valid Computed Context Executed.
 rewrite (software_loga_wrapper_execution raw result cfg context memory Valid Computed Context) in Executed.
 injection Executed as <- <-;split;[reflexivity|].
 intros id Different;unfold software_bind.
 rewrite (proj2 (Nat.eqb_neq id 1) Different);reflexivity.
Qed.

Theorem software_log1pa_choice_execution : forall choices iw raw,
 floating_raw_valid Binary32 raw ->
 software_choice_results choices iw software_log1pa_instructions [1] (software_log1pa_input_environment raw)=
 Returned [FloatingBinding (FloatBits Binary32 (fp32_log1p_approx_graph choices raw))].
Proof.
 intros choices iw raw Valid.
 destruct (software_log1pa_choice_capture_execution choices iw raw (software_log1pa_input_environment raw) Valid
  eq_refl ltac:(intros id Range;unfold software_log1pa_input_environment;
   destruct (Nat.eqb id 0) eqn:Equal;[apply Nat.eqb_eq in Equal;lia|reflexivity])) as [result [Executed ->]].
 exact Executed.
Qed.
Theorem software_log1pa_instructions_realizable :
 Forall SoftwareChoiceRealization.software_instruction_realizable software_log1pa_instructions.
Proof. vm_compute;repeat constructor. Qed.
Theorem software_log1pa_instruction_sites_unique :
 NoDup (map SoftwareChoiceRealization.software_instruction_site software_log1pa_instructions).
Proof.
 let ids:=eval vm_compute in (map SoftwareChoiceRealization.software_instruction_site software_log1pa_instructions) in
 change (NoDup (nodup Nat.eq_dec ids));apply NoDup_nodup.
Qed.
Theorem software_log1pa_instruction_ids_bounded :
 Forall (BodyCorrespondence.bounded_elementwise_instruction 59) software_log1pa_instructions.
Proof.
 apply Forall_forall;intros instruction Member.
 apply BodyCorrespondence.bounded_elementwise_instructionb_sound.
 assert (Checked:forallb (BodyCorrespondence.bounded_elementwise_instructionb 59) software_log1pa_instructions=true)
  by (vm_compute;reflexivity).
 rewrite forallb_forall in Checked;apply Checked;assumption.
Qed.
Theorem software_log1pa_choice_permitted : forall choices iw raw,
 floating_raw_valid Binary32 raw ->
 exists final,software_permitted_sequence iw software_log1pa_instructions (software_log1pa_input_environment raw) final /\
 lookup_bindings final [1]=Returned [FloatingBinding (FloatBits Binary32 (fp32_log1p_approx_graph choices raw))].
Proof.
 intros choices iw raw Valid.
 pose proof (software_log1pa_choice_execution choices iw raw Valid) as Executed.
 unfold software_choice_results in Executed.
 destruct (software_choice_sequence choices iw software_log1pa_instructions (software_log1pa_input_environment raw))
  as [final| | | |] eqn:Sequence;cbn [bind_execution] in Executed;try discriminate.
 exists final;split;[eapply software_choice_sequence_permitted;exact Sequence|exact Executed].
Qed.

(** Reference execution of the actual decoded region and its private frame. *)
Theorem software_log1pa_canonical_execution : forall raw cfg context memory,
 floating_raw_valid Binary32 raw -> check_execution_context Index64 context=Returned tt ->
 exists result,eval_region_in_context 63 Index64 cfg context YieldExit [FloatingType Binary32]
 software_log1pa_region (software_log1pa_input_environment raw) memory=
 Returned ([FloatingBinding (FloatBits Binary32 result)],memory) /\ fp32_log1p_approx raw=Some result.
Proof.
 intros raw cfg context memory Valid Context.
 pose proof (software_log1pa_choice_execution fp32_reference_choices Index64 raw Valid) as Executed.
 unfold software_choice_results in Executed.
 destruct (software_choice_sequence fp32_reference_choices Index64 software_log1pa_instructions
  (software_log1pa_input_environment raw)) as [final| | | |] eqn:Sequence;cbn [bind_execution] in Executed;try discriminate.
 exists (fp32_log1p_approx_graph fp32_reference_choices raw);split.
 - unfold software_log1pa_region;rewrite (software_reference_region software_log1pa_instructions 63 Index64 cfg context
    [FloatingType Binary32] [1] (software_log1pa_input_environment raw) memory final Context
    software_log1pa_instructions_realizable Sequence ltac:(rewrite software_log1pa_instructions_length;lia)).
   rewrite Executed;cbn [bind_execution].
   pose proof (fp32_log1p_approx_graph_valid fp32_reference_choices raw Valid) as ResultValid.
   apply floating_raw_validb_spec in ResultValid.
   cbn [check_runtime_region_result check_typed_region_result runtime_arguments_check runtime_binding_check
     floating_value_format floating_value_validb floating_format_eqb bind_execution andb].
   rewrite ResultValid;reflexivity.
 - unfold fp32_log1p_approx;rewrite (proj2 (floating_raw_validb_spec _ _) Valid);reflexivity.
Qed.
Theorem software_log1pa_canonical_result : forall raw result cfg context memory,
 floating_raw_valid Binary32 raw -> fp32_log1p_approx raw=Some result ->
 check_execution_context Index64 context=Returned tt ->
 eval_region_in_context 63 Index64 cfg context YieldExit [FloatingType Binary32]
 software_log1pa_region (software_log1pa_input_environment raw) memory=
 Returned ([FloatingBinding (FloatBits Binary32 result)],memory).
Proof.
 intros raw result cfg context memory Valid Computed Context.
 destruct (software_log1pa_canonical_execution raw cfg context memory Valid Context) as [actual [Executed Expected]].
 rewrite Computed in Expected;injection Expected as Equal;subst;assumption.
Qed.
Theorem software_log1pa_capture_execution : forall raw result cfg context memory env,
 floating_raw_valid Binary32 raw -> fp32_log1p_approx raw=Some result ->
 check_execution_context Index64 context=Returned tt ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<59)%nat -> env id=None) ->
 eval_region_in_context 63 Index64 cfg context YieldExit [FloatingType Binary32]
 software_log1pa_region env memory=Returned ([FloatingBinding (FloatBits Binary32 result)],memory).
Proof.
 intros raw result cfg context memory env Valid Computed Context Input Fresh.
 eapply renamed_primitive_value_region with (bound:=59) (rename:=fun id=>id)
   (body:=software_log1pa_region) (first:=software_log1pa_input_environment raw).
 - exact Context.
 - unfold vector_renaming_injective;auto.
 - unfold vector_renamed_environment,environments_agree_below;intros id Bound.
   unfold software_log1pa_input_environment;destruct (Nat.eqb id 0) eqn:Zero.
   + apply Nat.eqb_eq in Zero;subst;symmetry;assumption.
   + apply Nat.eqb_neq in Zero;symmetry;apply Fresh;lia.
 - exact software_log1pa_region_bounded.
 - exact software_log1pa_identity_rename.
 - apply software_log1pa_canonical_result;assumption.
Qed.
Definition software_log1pa_true_environment raw :=
 software_bind (software_log1pa_input_environment raw) 59 (ScalarBinding (Bits (Integer W1) 1%Z)).
Definition software_log1pa_wrapper := IfInstruction 59 [1] [FloatingType Binary32]
 software_log1pa_region (RegionEnd YieldExit [0]).
Theorem software_log1pa_wrapper_execution : forall raw result cfg context memory,
 floating_raw_valid Binary32 raw -> fp32_log1p_approx raw=Some result ->
 check_execution_context Index64 context=Returned tt ->
 eval_instruction_in_context Index64 cfg context 63 (eval_region_in_context 63 Index64 cfg context)
 software_log1pa_wrapper (software_log1pa_true_environment raw) memory=
 Returned (software_bind (software_log1pa_true_environment raw) 1 (FloatingBinding (FloatBits Binary32 result)),memory).
Proof.
 intros raw result cfg context memory Valid Computed Context.
 assert (Core:eval_region_in_context 63 Index64 cfg context YieldExit [FloatingType Binary32]
  software_log1pa_region (software_log1pa_true_environment raw) memory=
  Returned ([FloatingBinding (FloatBits Binary32 result)],memory)).
 { apply software_log1pa_capture_execution with (raw:=raw);try assumption.
   - reflexivity.
   - intros id Range;unfold software_log1pa_true_environment,software_bind,software_log1pa_input_environment.
     assert (NotTrue:Nat.eqb id 59=false) by (apply Nat.eqb_neq;lia).
     assert (NotInput:Nat.eqb id 0=false) by (apply Nat.eqb_neq;lia).
     rewrite NotTrue,NotInput;reflexivity. }
 unfold software_log1pa_wrapper;unfold eval_instruction_in_context at 1.
 rewrite Context;cbn [bind_execution].
 change (lookup_scalar (software_log1pa_true_environment raw) 59) with (Returned (Bits (Integer W1) 1%Z)).
 cbn [bind_execution];rewrite software_true_if,Core.
 pose proof (fp32_log1p_approx_valid _ _ Computed) as ResultValid.
 apply floating_raw_validb_spec in ResultValid.
 cbn [check_runtime_region_result check_typed_region_result runtime_arguments_check runtime_binding_check
  floating_value_format floating_value_validb floating_format_eqb bind_execution andb].
 rewrite ResultValid;cbn [bind_instruction_results bind_runtime_values bind_execution bind_fresh
   software_log1pa_true_environment software_log1pa_input_environment software_bind Nat.eqb];reflexivity.
Qed.
Theorem software_log1pa_wrapper_frame : forall raw result cfg context memory final after,
 floating_raw_valid Binary32 raw -> fp32_log1p_approx raw=Some result ->
 check_execution_context Index64 context=Returned tt ->
 eval_instruction_in_context Index64 cfg context 63 (eval_region_in_context 63 Index64 cfg context)
 software_log1pa_wrapper (software_log1pa_true_environment raw) memory=Returned(final,after) ->
 after=memory /\ forall id,id<>1 -> final id=software_log1pa_true_environment raw id.
Proof.
 intros raw result cfg context memory final after Valid Computed Context Executed.
 rewrite (software_log1pa_wrapper_execution raw result cfg context memory Valid Computed Context) in Executed.
 injection Executed as <- <-;split;[reflexivity|].
 intros id Different;unfold software_bind.
 rewrite (proj2 (Nat.eqb_neq id 1) Different);reflexivity.
Qed.
