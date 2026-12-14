(** * Generic exact steps for straight software expansions.
    Word instructions execute exactly; the reference-choice interpreter of a
    straight realizable sequence equals the ordinary region execution. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes
 FloatingBits FloatingCompute FloatingOps FloatingBitcast FloatingScalarChoices FloatingChoicePatch
 FloatingApproxSoftware FloatingExpExpansionTrace RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.software Require Import FloatingSoftwareExecution SoftwareRegionSteps SoftwareChoiceExecution
 SoftwareChoiceRealization.
Import ListNotations.
Open Scope Z_scope.

Theorem software_choice_scalar_step_at : forall choices iw result operation operands next outputs env args value,
 lookup_scalars env operands=Returned args -> eval_scalar iw operation args=Returned value -> env result=None ->
 software_choice_results choices iw (ScalarInstruction result operation operands::next) outputs env=
 software_choice_results choices iw next outputs (software_bind env result (ScalarBinding value)).
Proof.
 intros;unfold software_choice_results;cbn [software_choice_sequence software_choice_instruction].
 rewrite H;cbn [bind_execution];rewrite H0;cbn [bind_execution];unfold bind_fresh;rewrite H1;reflexivity.
Qed.
Theorem software_choice_floating_step_at : forall choices iw result operation operands next outputs env args value,
 lookup_bindings env operands=Returned args -> software_choice_floating choices iw result operation args=Returned value ->
 env result=None ->
 software_choice_results choices iw (FloatingInstruction result operation operands::next) outputs env=
 software_choice_results choices iw next outputs (software_bind env result value).
Proof.
 intros;unfold software_choice_results;cbn [software_choice_sequence software_choice_instruction].
 rewrite H;cbn [bind_execution];rewrite H0;cbn [bind_execution];unfold bind_fresh;rewrite H1;reflexivity.
Qed.

Lemma software_word_value_valid : forall iw raw,
 floating_raw_valid Binary32 raw -> value_wfb iw (Bits (Integer W32) raw)=true.
Proof.
 intros iw raw Valid;apply value_wfb_spec;change (0<=raw<scalar_modulus iw (Integer W32)).
 change W32 with (floating_bitcast_width Binary32);rewrite floating_bitcast_capacity;assumption.
Qed.
Lemma software_word_make_bits : forall iw value,
 make_bits iw (Integer W32) value=Bits (Integer W32) (fp32_word_wrap value).
Proof. intros [] value;reflexivity. Qed.
Lemma software_word_binary_eval : forall iw code first second,
 validate_scalar_operation iw (software_word_binary code)=true ->
 floating_raw_valid Binary32 first -> floating_raw_valid Binary32 second ->
 eval_scalar iw (software_word_binary code) [Bits (Integer W32) first;Bits (Integer W32) second]=
 bind_execution (eval_binary_payload iw (Integer W32) code (PayloadBits first) (PayloadBits second))
  (fun payload=>Returned (pack_scalar iw (Integer W32) payload)).
Proof.
 intros iw code first second Schema First Second;unfold eval_scalar;rewrite Schema.
 cbn [scalar_arguments_check software_word_binary scalar_operands value_type].
 rewrite (software_word_value_valid iw first First),(software_word_value_valid iw second Second).
 reflexivity.
Qed.
Theorem eval_software_word_add : forall iw first second,
 floating_raw_valid Binary32 first -> floating_raw_valid Binary32 second ->
 eval_scalar iw (software_word_binary Add) [Bits (Integer W32) first;Bits (Integer W32) second]=
 Returned (Bits (Integer W32) (fp32_word_wrap (first+second))).
Proof.
 intros;rewrite software_word_binary_eval by (try assumption;destruct iw;reflexivity);cbn [eval_binary_payload bind_execution pack_scalar].
 rewrite software_word_make_bits;reflexivity.
Qed.
Theorem eval_software_word_subtract : forall iw first second,
 floating_raw_valid Binary32 first -> floating_raw_valid Binary32 second ->
 eval_scalar iw (software_word_binary Sub) [Bits (Integer W32) first;Bits (Integer W32) second]=
 Returned (Bits (Integer W32) (fp32_word_wrap (first-second))).
Proof.
 intros;rewrite software_word_binary_eval by (try assumption;destruct iw;reflexivity);cbn [eval_binary_payload bind_execution pack_scalar].
 rewrite software_word_make_bits;reflexivity.
Qed.
Theorem eval_software_word_and : forall iw first second,
 floating_raw_valid Binary32 first -> floating_raw_valid Binary32 second ->
 eval_scalar iw (software_word_binary And) [Bits (Integer W32) first;Bits (Integer W32) second]=
 Returned (Bits (Integer W32) (fp32_word_wrap (Z.land first second))).
Proof.
 intros;rewrite software_word_binary_eval by (try assumption;destruct iw;reflexivity);cbn [eval_binary_payload bind_execution pack_scalar].
 rewrite software_word_make_bits;reflexivity.
Qed.
Theorem eval_software_word_or : forall iw first second,
 floating_raw_valid Binary32 first -> floating_raw_valid Binary32 second ->
 eval_scalar iw (software_word_binary Or) [Bits (Integer W32) first;Bits (Integer W32) second]=
 Returned (Bits (Integer W32) (fp32_word_wrap (Z.lor first second))).
Proof.
 intros;rewrite software_word_binary_eval by (try assumption;destruct iw;reflexivity);cbn [eval_binary_payload bind_execution pack_scalar].
 rewrite software_word_make_bits;reflexivity.
Qed.
Theorem eval_software_word_shift23 : forall iw first,
 floating_raw_valid Binary32 first ->
 eval_scalar iw (software_word_binary ShiftLeft) [Bits (Integer W32) first;Bits (Integer W32) 23]=
 Returned (Bits (Integer W32) (fp32_word_wrap (Z.shiftl first 23))).
Proof.
 intros iw first First;rewrite software_word_binary_eval by (try assumption;try (destruct iw;reflexivity);apply fp32_constant_valid;lia).
 assert (Small:23 <? Z.of_nat (scalar_bits iw (Integer W32))=true) by (destruct iw;reflexivity).
 cbn [eval_binary_payload];rewrite Small;cbn [bind_execution pack_scalar].
 rewrite software_word_make_bits;reflexivity.
Qed.
Theorem eval_software_word_constant_bits : forall iw raw,
 floating_raw_valid Binary32 raw ->
 eval_scalar iw (software_word_constant raw) []=Returned (Bits (Integer W32) raw).
Proof.
 intros iw raw Valid;rewrite eval_software_word_constant by assumption.
 rewrite software_word_make_bits;f_equal;f_equal;unfold fp32_word_wrap;apply Z.mod_small;exact Valid.
Qed.
Theorem eval_software_from_word : forall iw raw,
 floating_raw_valid Binary32 raw ->
 eval_floating iw (FloatBitcast true Binary32) [ScalarBinding (Bits (Integer W32) raw)]=
 Returned (FloatingBinding (FloatBits Binary32 raw)).
Proof. intros iw raw Valid;exact (eval_floating_from_word_bits iw Binary32 raw Valid). Qed.
Theorem eval_software_to_word : forall iw raw,
 floating_raw_valid Binary32 raw ->
 eval_floating iw (FloatBitcast false Binary32) [FloatingBinding (FloatBits Binary32 raw)]=
 Returned (ScalarBinding (Bits (Integer W32) raw)).
Proof. intros iw raw Valid;exact (eval_floating_to_word_bits iw Binary32 raw Valid). Qed.
Theorem eval_software_flag_select : forall iw (condition:bool) yes no,
 floating_raw_valid Binary32 yes -> floating_raw_valid Binary32 no ->
 eval_floating iw (FloatSelect Binary32)
 [ScalarBinding (make_bits iw (Integer W1) (if condition then 1 else 0));
  FloatingBinding (FloatBits Binary32 yes);FloatingBinding (FloatBits Binary32 no)]=
 Returned (FloatingBinding (FloatBits Binary32 (if condition then yes else no))).
Proof. intros;apply eval_software_select;assumption. Qed.

(** Integer facts used by the expansions. *)
Lemma fp32_word_wrap_small : forall value,0<=value<4294967296 -> fp32_word_wrap value=value.
Proof. intros;unfold fp32_word_wrap;apply Z.mod_small;assumption. Qed.
Lemma fp32_word_magnitude : forall raw,floating_raw_valid Binary32 raw ->
 fp32_word_wrap (Z.land raw 2147483647)=raw mod 2147483648.
Proof.
 intros raw Valid;rewrite fp32_exp_sign_mask.
 apply fp32_word_wrap_small;pose proof (Z.mod_pos_bound raw 2147483648 ltac:(lia));lia.
Qed.
Lemma fp32_word_sign : forall raw,floating_raw_valid Binary32 raw ->
 fp32_word_wrap (Z.land raw 2147483648)=raw-raw mod 2147483648.
Proof.
 intros raw Valid;unfold floating_raw_valid in Valid;change (floating_capacity Binary32) with 4294967296 in Valid.
 assert (Split:Z.land raw 2147483648=raw-Z.land raw 2147483647).
 { assert (Bits:raw=Z.lor (Z.land raw 2147483648) (Z.land raw 2147483647)).
   { rewrite <-Z.land_lor_distr_r;change (Z.lor 2147483648 2147483647) with (Z.ones 32).
     rewrite Z.land_ones by lia;symmetry;apply Z.mod_small;lia. }
   assert (Disjoint:Z.land (Z.land raw 2147483648) (Z.land raw 2147483647)=0).
   { rewrite Z.land_assoc,(Z.land_comm (Z.land raw 2147483648)),Z.land_assoc,Z.land_diag.
     rewrite <-Z.land_assoc;change (Z.land 2147483648 2147483647) with 0;apply Z.land_0_r. }
   rewrite <-(Z.lxor_lor _ _ Disjoint) in Bits.
   assert (Sum:Z.land raw 2147483648+Z.land raw 2147483647=raw).
   { rewrite Z.add_nocarry_lxor by exact Disjoint;symmetry;exact Bits. }
   lia. }
 rewrite Split,fp32_exp_sign_mask;apply fp32_word_wrap_small.
 pose proof (Z.mod_pos_bound raw 2147483648 ltac:(lia)) as Bound.
 pose proof (Z.div_mod raw 2147483648 ltac:(lia)) as Decomposition.
 assert (Quotient:0<=raw/2147483648<2) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
 nia.
Qed.
Lemma fp32_word_sign_cases : forall raw,floating_raw_valid Binary32 raw ->
 raw-raw mod 2147483648=0 \/ raw-raw mod 2147483648=2147483648.
Proof.
 intros raw Valid;unfold floating_raw_valid in Valid;change (floating_capacity Binary32) with 4294967296 in Valid.
 pose proof (Z.div_mod raw 2147483648 ltac:(lia)) as Decomposition.
 assert (Quotient:0<=raw/2147483648<2) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
 assert (raw/2147483648=0 \/ raw/2147483648=1) as [Q|Q] by lia;rewrite Q in Decomposition;lia.
Qed.
Lemma fp32_word_sign_infinity : forall raw,floating_raw_valid Binary32 raw ->
 fp32_word_wrap (Z.lor (raw-raw mod 2147483648) 2139095040)=raw-raw mod 2147483648+2139095040.
Proof.
 intros raw Valid;destruct (fp32_word_sign_cases raw Valid) as [Sign|Sign];rewrite Sign;reflexivity.
Qed.
Lemma fp32_word_signed_ge : forall iw raw bound,
 floating_raw_valid Binary32 raw -> 0<=bound<2147483648 ->
 compare_bits iw (Integer W32) SGe raw bound=(bound <=? raw) && (raw <? 2147483648).
Proof.
 intros iw raw bound Valid Bound;unfold floating_raw_valid in Valid;change (floating_capacity Binary32) with 4294967296 in Valid.
 unfold compare_bits,signed_bits,normalize_bits.
 replace (scalar_modulus iw (Integer W32)) with 4294967296 by (destruct iw;reflexivity).
 replace (scalar_half iw (Integer W32)) with 2147483648 by (destruct iw;reflexivity).
 rewrite (Z.mod_small raw) by lia;rewrite (Z.mod_small bound) by lia.
 destruct (raw >=? 2147483648) eqn:High;destruct (bound >=? 2147483648) eqn:BoundHigh;
  try (rewrite Z.geb_leb in BoundHigh;apply Z.leb_le in BoundHigh;lia).
 - rewrite Z.geb_leb in High;apply Z.leb_le in High.
   rewrite (proj2 (Z.leb_gt bound (raw-4294967296)) ltac:(lia)),(proj2 (Z.ltb_ge raw 2147483648) ltac:(lia)).
   rewrite Bool.andb_false_r;reflexivity.
 - rewrite Z.geb_leb in High;apply Z.leb_gt in High.
   rewrite (proj2 (Z.ltb_lt raw 2147483648) ltac:(lia)),Bool.andb_true_r;reflexivity.
Qed.

(** The reference-choice interpreter is the ordinary straight region execution. *)
Theorem software_reference_floating_exact : forall iw site operation args value,
 software_floating_realizable operation ->
 software_choice_floating fp32_reference_choices iw site operation args=Returned value ->
 eval_floating iw operation args=Returned value.
Proof.
 intros iw site operation args value Eligible Computed.
 destruct operation;cbn [software_floating_realizable] in Eligible;
  try (rewrite software_choice_transport in Computed by exact Eligible;exact Computed).
 - destruct format,rounding;cbn [software_floating_realizable] in Eligible;
    try (rewrite software_choice_transport in Computed by exact Eligible;exact Computed);try discriminate.
   cbn [software_choice_floating] in Computed.
   destruct (software_fp32_binary_inputs args) as [[first second]|] eqn:Inputs;[|exact Computed].
   destruct (floating_raw_validb Binary32 first && floating_raw_validb Binary32 second) eqn:Valid;[|discriminate].
   apply software_fp32_binary_inputs_exact in Inputs;subst args.
   apply Bool.andb_true_iff in Valid as [First Second];apply floating_raw_validb_spec in First,Second.
   destruct (floating_compute_binary_total Binary32 NearestEven operation first second First Second) as [reference Reference].
   rewrite (eval_floating_binary_bits iw Binary32 NearestEven operation first second reference First Second Reference).
   injection Computed as <-;cbn [fp32_choice_binary fp32_reference_choices];unfold fp32_reference_binary.
   rewrite Reference;reflexivity.
 - destruct format,rounding;cbn [software_floating_realizable] in Eligible;
    try (rewrite software_choice_transport in Computed by exact Eligible;exact Computed);try discriminate.
   cbn [software_choice_floating] in Computed.
   destruct (software_fp32_fma_inputs args) as [[[first second] third]|] eqn:Inputs;[|exact Computed].
   destruct (floating_raw_validb Binary32 first && floating_raw_validb Binary32 second &&
    floating_raw_validb Binary32 third) eqn:Valid;[|discriminate].
   apply software_fp32_fma_inputs_exact in Inputs;subst args.
   repeat rewrite Bool.andb_true_iff in Valid;destruct Valid as [[First Second] Third].
   apply floating_raw_validb_spec in First,Second,Third.
   destruct (floating_compute_fma_total Binary32 NearestEven first second third First Second Third) as [reference Reference].
   rewrite (eval_floating_fma_bits iw Binary32 NearestEven first second third reference First Second Third Reference).
   injection Computed as <-;cbn [fp32_choice_fma fp32_reference_choices];unfold fp32_reference_fma.
   rewrite Reference;reflexivity.
Qed.
Theorem software_reference_region : forall instructions fuel iw cfg context types outputs env memory final,
 check_execution_context iw context=Returned tt ->
 Forall software_instruction_realizable instructions ->
 software_choice_sequence fp32_reference_choices iw instructions env=Returned final ->
 (List.length instructions<fuel)%nat ->
 eval_region_in_context fuel iw cfg context YieldExit types
  (fold_right RegionDo (RegionEnd YieldExit outputs) instructions) env memory=
 check_runtime_region_result iw types
  (bind_execution (lookup_bindings final outputs) (fun values=>Returned(values,memory))).
Proof.
 induction instructions as [|instruction following IH];intros fuel iw cfg context types outputs env memory final
  Context Eligible Sequence Fuel.
 - cbn in Sequence;injection Sequence as <-.
   destruct fuel as [|fuel];[cbn in Fuel;lia|].
   cbn [fold_right eval_region_in_context];rewrite Context;cbn [bind_execution exit_eqb];reflexivity.
 - inversion Eligible as [|? ? Head Tail];subst.
   destruct fuel as [|fuel];[cbn in Fuel;lia|].
   cbn [software_choice_sequence] in Sequence.
   destruct (software_choice_instruction fp32_reference_choices iw instruction env) as [local| | | |] eqn:Step;
    cbn [bind_execution] in Sequence;try discriminate.
   assert (Instruction:eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
     instruction env memory=Returned(local,memory)).
   { destruct instruction;cbn [software_instruction_realizable] in Head;try contradiction.
     - cbn [software_choice_instruction] in Step;unfold eval_instruction_in_context;rewrite Context;
        cbn [bind_execution].
       destruct (lookup_scalars env operands) as [args| | | |];cbn [bind_execution] in Step|-*;try discriminate.
       destruct (eval_scalar iw operation args) as [value| | | |];cbn [bind_execution] in Step|-*;try discriminate.
       rewrite Step;reflexivity.
     - cbn [software_choice_instruction] in Step;unfold eval_instruction_in_context;rewrite Context;
        cbn [bind_execution].
       destruct (lookup_bindings env operands) as [args| | | |];cbn [bind_execution] in Step|-*;try discriminate.
       destruct (software_choice_floating fp32_reference_choices iw result operation args) as [value| | | |] eqn:Eval;
        cbn [bind_execution] in Step;try discriminate.
       rewrite (eval_floating_in_reference _ _ _ _ _ (software_reference_floating_exact iw result operation args value Head Eval));cbn [bind_execution].
       rewrite Step;reflexivity. }
   cbn [fold_right eval_region_in_context];rewrite Context;cbn [bind_execution].
   rewrite Instruction;cbn [bind_execution].
   apply IH;try assumption;cbn [List.length] in Fuel;lia.
Qed.
