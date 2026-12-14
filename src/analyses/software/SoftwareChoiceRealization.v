(** * Every finite permitted straight trace has constructive per-site choices.
    No choice axiom is used: a finite trace patches an exact implementation at
    its observed operand tuples. Distinct SSA result identifiers are the sites. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingCompute FloatingResult FloatingOps
 FloatingScalarChoices FloatingChoicePatch RuntimeBinding RuntimeTypes ExecutionOutcome StructuredIR.
From Kcert.Analyses.software Require Import FloatingSoftwareExecution SoftwareChoiceExecution.
Import ListNotations.
Lemma software_fp32_binding_checked : forall iw binding,
 runtime_binding_check iw (FloatingType Binary32) binding=true ->
 exists value,binding=FloatingBinding value /\ floating_value_format value=Binary32 /\ floating_value_valid value.
Proof.
 intros iw [value|descriptor|value|format descriptor] Checked;try discriminate.
 exists value;split;[reflexivity|exact (proj1 (runtime_floating_binding_spec iw Binary32 value) Checked)].
Qed.
Lemma software_fp32_binary_bindings : forall iw args,
 runtime_arguments_check iw [FloatingType Binary32;FloatingType Binary32] args=true ->
 exists first second,args=[FloatingBinding first;FloatingBinding second] /\
 floating_value_format first=Binary32 /\ floating_value_valid first /\
 floating_value_format second=Binary32 /\ floating_value_valid second.
Proof.
 intros iw args Checked;pose proof (runtime_arguments_length _ _ _ Checked) as Length.
 destruct args as [|a [|b rest]];cbn in Length;try lia.
 destruct rest;cbn in Length;[|lia].
 cbn [runtime_arguments_check] in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as [A [B _]].
 destruct (software_fp32_binding_checked _ _ A) as [first [-> [First FirstValid]]].
 destruct (software_fp32_binding_checked _ _ B) as [second [-> [Second SecondValid]]].
 exists first,second;repeat split;assumption||reflexivity.
Qed.
Lemma software_fp32_fma_bindings : forall iw args,
 runtime_arguments_check iw [FloatingType Binary32;FloatingType Binary32;FloatingType Binary32] args=true ->
 exists first second third,args=[FloatingBinding first;FloatingBinding second;FloatingBinding third] /\
 floating_value_format first=Binary32 /\ floating_value_valid first /\
 floating_value_format second=Binary32 /\ floating_value_valid second /\
 floating_value_format third=Binary32 /\ floating_value_valid third.
Proof.
 intros iw args Checked;pose proof (runtime_arguments_length _ _ _ Checked) as Length.
 destruct args as [|a [|b [|c rest]]];cbn in Length;try lia.
 destruct rest;cbn in Length;[|lia].
 cbn [runtime_arguments_check] in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as [A [B [C _]]].
 destruct (software_fp32_binding_checked _ _ A) as [first [-> [First FirstValid]]].
 destruct (software_fp32_binding_checked _ _ B) as [second [-> [Second SecondValid]]].
 destruct (software_fp32_binding_checked _ _ C) as [third [-> [Third ThirdValid]]].
 exists first,second,third;repeat split;assumption||reflexivity.
Qed.
Lemma software_poison_payload_exact : forall iw operation args actual,
 floating_operation_result operation=FloatingType Binary32 ->
 eval_floating_payload iw operation args=Returned (FloatingBinding (FloatPoison Binary32)) ->
 floating_operation_outcome iw operation args actual -> eval_floating iw operation args=Returned actual.
Proof.
 intros iw operation args actual ResultType Payload [reference [Eval Outcome]].
 pose proof Eval as Original;unfold eval_floating in Eval.
 destruct (floating_operation_check operation && runtime_arguments_check iw (floating_operation_operands operation) args);
 cbn [bind_execution] in Eval;[|discriminate].
 rewrite Payload in Eval;cbn [bind_execution] in Eval;rewrite ResultType in Eval.
 cbn [runtime_binding_check floating_value_format floating_value_validb floating_format_eqb] in Eval.
 injection Eval as <-;destruct (floating_operation_arithmetic operation);
 cbn [floating_binding_result] in Outcome;subst actual;exact Original.
Qed.
Definition software_floating_realizable operation : Prop := match operation with
 | FloatBinary Binary32 NearestEven _ | FloatFMA Binary32 NearestEven=>True
 | _=>floating_operation_arithmetic operation=false end.
Theorem software_floating_realize : forall base iw site operation args actual,
 software_floating_realizable operation -> floating_operation_outcome iw operation args actual ->
 exists choices,software_choice_floating choices iw site operation args=Returned actual /\
 forall other,other<>site -> fp32_choices_agree_at choices base other.
Proof.
 intros base iw site operation args actual Eligible Outcome.
 destruct (floating_operation_arithmetic operation) eqn:Arithmetic.
 - destruct operation;try discriminate.
   all:try (destruct format,rounding;try discriminate).
   + pose proof Outcome as Whole;destruct Outcome as [reference [Eval Result]].
     destruct (eval_floating_requires_checked_inputs _ _ _ _ Eval) as [_ Inputs].
     apply runtime_arguments_check_spec in Inputs.
     destruct (software_fp32_binary_bindings _ _ Inputs) as [first [second [Args [First [FirstValid [Second SecondValid]]]]]].
     subst args;destruct first as [format first|format];destruct second as [format' second|format'];
      cbn [floating_value_format floating_value_valid] in *;subst format format'.
     all:try solve [exists base;split;[cbn [software_choice_floating software_fp32_binary_inputs software_fp32_fma_inputs software_fp32_raw];eapply software_poison_payload_exact;[reflexivity|reflexivity|exact Whole]|intros;apply fp32_choices_agree_refl]].
     destruct (floating_compute_binary_total Binary32 NearestEven operation first second FirstValid SecondValid) as [expected Computed].
     rewrite (eval_floating_binary_bits iw Binary32 NearestEven operation first second expected FirstValid SecondValid Computed) in Eval.
     injection Eval as <-.
     destruct actual as [value|descriptor|[format raw|format]|format descriptor];cbn [floating_binding_result] in Result;try contradiction;try discriminate.
     destruct Result as [Format Coupled];subst format.
     assert (Permitted:forall value,floating_compute_binary Binary32 NearestEven operation first second=Some value ->
       floating_result_equiv Binary32 value raw).
     { intros value Equal;rewrite Computed in Equal;injection Equal as <-;exact Coupled. }
     exists (fp32_patch_binary base site operation first second raw Permitted);split.
     * rewrite software_choice_binary by assumption;rewrite fp32_patch_binary_here;reflexivity.
     * apply fp32_patch_binary_other.
   + pose proof Outcome as Whole;destruct Outcome as [reference [Eval Result]].
     destruct (eval_floating_requires_checked_inputs _ _ _ _ Eval) as [_ Inputs].
     apply runtime_arguments_check_spec in Inputs.
     destruct (software_fp32_fma_bindings _ _ Inputs) as [first [second [third [Args [First [FirstValid [Second [SecondValid [Third ThirdValid]]]]]]]]].
     subst args;destruct first as [format first|format];destruct second as [format' second|format'];
      destruct third as [format'' third|format''];cbn [floating_value_format floating_value_valid] in *;subst format format' format''.
     all:try solve [exists base;split;[cbn [software_choice_floating software_fp32_binary_inputs software_fp32_fma_inputs software_fp32_raw];eapply software_poison_payload_exact;[reflexivity|reflexivity|exact Whole]|intros;apply fp32_choices_agree_refl]].
     destruct (floating_compute_fma_total Binary32 NearestEven first second third FirstValid SecondValid ThirdValid) as [expected Computed].
     rewrite (eval_floating_fma_bits iw Binary32 NearestEven first second third expected FirstValid SecondValid ThirdValid Computed) in Eval.
     injection Eval as <-.
     destruct actual as [value|descriptor|[format raw|format]|format descriptor];cbn [floating_binding_result] in Result;try contradiction;try discriminate.
     destruct Result as [Format Coupled];subst format.
     assert (Permitted:forall value,floating_compute_fma Binary32 NearestEven first second third=Some value ->
       floating_result_equiv Binary32 value raw).
     { intros value Equal;rewrite Computed in Equal;injection Equal as <-;exact Coupled. }
     exists (fp32_patch_fma base site first second third raw Permitted);split.
     * rewrite software_choice_fma by assumption;rewrite fp32_patch_fma_here;reflexivity.
     * apply fp32_patch_fma_other.
 - exists base;split;[|intros;apply fp32_choices_agree_refl].
   rewrite software_choice_transport by assumption.
   destruct Outcome as [reference [Eval Result]];rewrite Arithmetic in Result;subst;assumption.
Qed.
Theorem software_choice_floating_ext : forall first second iw site operation args,
 fp32_choices_agree_at first second site ->
 software_choice_floating first iw site operation args=software_choice_floating second iw site operation args.
Proof.
 intros first second iw site operation args [Binary FMA];unfold software_choice_floating.
 destruct operation;try reflexivity;destruct format,rounding;try reflexivity.
 - destruct (software_fp32_binary_inputs args) as [[a b]|];[|reflexivity];rewrite Binary;reflexivity.
 - destruct (software_fp32_fma_inputs args) as [[[a b] c]|];[|reflexivity];rewrite FMA;reflexivity.
Qed.
Definition software_instruction_site instruction := match instruction with
 | ScalarInstruction id _ _ | FloatingInstruction id _ _=>id | _=>0%nat end.
Definition software_instruction_realizable instruction := match instruction with
 | ScalarInstruction _ _ _=>True | FloatingInstruction _ operation _=>software_floating_realizable operation | _=>False end.
Theorem software_choice_instruction_ext : forall first second iw instruction env,
 fp32_choices_agree_at first second (software_instruction_site instruction) ->
 software_choice_instruction first iw instruction env=software_choice_instruction second iw instruction env.
Proof.
 intros first second iw instruction env Agreement;destruct instruction;try reflexivity.
 cbn [software_instruction_site] in Agreement;cbn [software_choice_instruction].
 destruct (lookup_bindings env operands) as [args| | | |];cbn [bind_execution];try reflexivity.
 rewrite (software_choice_floating_ext _ _ iw result operation args Agreement);reflexivity.
Qed.
Theorem software_choice_sequence_ext : forall instructions first second iw env,
 (forall site,In site (map software_instruction_site instructions) -> fp32_choices_agree_at first second site) ->
 software_choice_sequence first iw instructions env=software_choice_sequence second iw instructions env.
Proof.
 induction instructions as [|instruction next IH];intros first second iw env Agreement;[reflexivity|].
 cbn [software_choice_sequence];rewrite (software_choice_instruction_ext first second iw instruction env (Agreement _ (or_introl eq_refl))).
 destruct (software_choice_instruction second iw instruction env) as [local| | | |];cbn [bind_execution];try reflexivity.
 apply IH;intros site Member;apply Agreement;right;assumption.
Qed.
Theorem software_permitted_sequence_realize : forall iw instructions env final,
 software_permitted_sequence iw instructions env final ->
 Forall software_instruction_realizable instructions -> NoDup (map software_instruction_site instructions) ->
 forall base,exists choices,software_choice_sequence choices iw instructions env=Returned final /\
 (forall site,~In site (map software_instruction_site instructions) -> fp32_choices_agree_at choices base site).
Proof.
 intros iw instructions env final Permitted;induction Permitted;intros Eligible Unique base.
 - exists base;split;[reflexivity|intros;apply fp32_choices_agree_refl].
 - inversion Eligible as [|? ? Head Tail];subst;inversion Unique as [|? ? Outside TailUnique];subst.
   destruct (IHPermitted Tail TailUnique base) as [choices [Executed Unchanged]].
   exists choices;split.
   + cbn [software_choice_sequence software_choice_instruction];rewrite H;cbn [bind_execution].
     rewrite H0;cbn [bind_execution];rewrite H1;cbn [bind_execution];assumption.
   + intros site NotIn;apply Unchanged;intros Member;apply NotIn;right;assumption.
 - inversion Eligible as [|? ? Head Tail];subst;inversion Unique as [|? ? Outside TailUnique];subst.
   destruct (IHPermitted Tail TailUnique base) as [later [Executed Unchanged]].
   destruct (software_floating_realize later iw result operation args value Head H0) as [choices [Step Other]].
   exists choices;split.
   + cbn [software_choice_sequence software_choice_instruction];rewrite H;cbn [bind_execution].
     rewrite Step;cbn [bind_execution];rewrite H1;cbn [bind_execution].
     rewrite (software_choice_sequence_ext next choices later iw local);[exact Executed|].
     intros site Member;apply Other;intros Equal;subst site;apply Outside;assumption.
   + intros site NotIn;eapply fp32_choices_agree_trans.
     * apply Other;intros Equal;subst site;apply NotIn;left;reflexivity.
     * apply Unchanged;intros Member;apply NotIn;right;assumption.
Qed.
