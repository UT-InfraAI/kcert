(** Bind the actual dynamic group and shift calculations to every lane. The
    finite test covers lane identity only. Exact admission facts establish
    freshness for actual executions; caller numerical inputs are arbitrary. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PurePrefix PrefixExecution.
From Kcert.Analyses.base Require Import FiniteLaneCaptures.
From Kcert.Domains.halfdot Require Import LaneCapturePrograms.
From Kcert.Forms.distribute_carries Require Import AdmissionCarryEntry.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Forms.distribute_carries Require Import IndependentCarryComponents.
Import ListNotations.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Definition independent_group_formula:lane_capture_formula:={|capture_scale:=1;capture_divisor:=4;capture_offset:=0|}.
Definition independent_shift_formula:lane_capture_formula:={|capture_scale:=4;capture_divisor:=4;capture_offset:=0|}.

(** Formula inference proposes data only. The full lane-program and actual
    source-literal checks below certify every lane before a pass is accepted. *)
Definition independent_probe_capture iw tid result ty instructions lane:option Z:=
 match eval_pure_prefix iw lane_program_context instructions(lane_program_environment tid lane)with
 |Returned environment=>match environment result with
   |Some(ScalarBinding(Bits actual bits))=>if scalar_type_eqb actual ty then Some bits else None
   |_=>None end
 |_=>None end.
Definition independent_infer_capture_formula iw tid result ty instructions:lane_capture_formula:=
 match independent_probe_capture iw tid result ty instructions 0 with
 |None=>{|capture_scale:=0;capture_divisor:=1;capture_offset:=0|}
 |Some offset=>match find(fun lane=>match independent_probe_capture iw tid result ty instructions lane with
   |Some value=>negb(Z.eqb value offset)|None=>false end)(seq 1 31)with
   |None=>{|capture_scale:=0;capture_divisor:=1;capture_offset:=offset|}
   |Some lane=>match independent_probe_capture iw tid result ty instructions lane with
     |Some value=>{|capture_scale:=value-offset;capture_divisor:=Z.of_nat lane;capture_offset:=offset|}
     |None=>{|capture_scale:=0;capture_divisor:=1;capture_offset:=offset|}end end end.
Lemma independent_small_index_bits:forall iw z,0<=z<=1024->make_bits iw Index z=Bits Index z.
Proof.
 intros iw z Range;unfold make_bits,normalize_bits;f_equal;apply Z.mod_small;
 unfold scalar_modulus;destruct iw;cbn;lia.
Qed.
Record checked_independent_worker_captures iw tid(lanes:nat)roles facts instructions:={
 independent_capture_group:checked_lane_program iw tid(independent_worker_group roles)Index(independent_worker_group_formula roles)lanes instructions;
 independent_capture_shift:checked_lane_program iw tid(independent_worker_shift roles)(Integer W32)(independent_worker_shift_formula roles)lanes instructions;
 independent_capture_scalar:forallb scalar_capture_instructionb instructions=true;
 independent_capture_fresh:admission_absent_idsb facts(readonly_prefix_results instructions)=true;
 independent_capture_width:source_lane_literalb instructions Index(independent_worker_width roles)(Z.of_nat lanes)=true;
 independent_capture_elements:source_lane_literalb instructions Index(independent_worker_elements roles)32=true
}.
Definition certify_independent_worker_captures iw tid lanes roles facts instructions:
 option(checked_independent_worker_captures iw tid lanes roles facts instructions).
Proof.
 destruct(certify_lane_program iw tid(independent_worker_group roles)Index(independent_worker_group_formula roles)lanes instructions)as[Group|];[|exact None].
 destruct(certify_lane_program iw tid(independent_worker_shift roles)(Integer W32)(independent_worker_shift_formula roles)lanes instructions)as[Shift|];[|exact None].
 destruct(forallb scalar_capture_instructionb instructions)eqn:Scalar;[|exact None].
 destruct(admission_absent_idsb facts(readonly_prefix_results instructions))eqn:Fresh;[|exact None].
 destruct(source_lane_literalb instructions Index(independent_worker_width roles)(Z.of_nat lanes))eqn:Width;[|exact None].
 destruct(source_lane_literalb instructions Index(independent_worker_elements roles)32)eqn:Elements;[|exact None].
 exact(Some{|independent_capture_group:=Group;independent_capture_shift:=Shift;independent_capture_scalar:=Scalar;
   independent_capture_fresh:=Fresh;independent_capture_width:=Width;independent_capture_elements:=Elements|}).
Defined.
Theorem actual_independent_worker_captures:forall iw tid lanes roles facts instructions
 (checked:checked_independent_worker_captures iw tid lanes roles facts instructions)lane cfg context base environment memory fuel remaining after final,
 (lanes<=1024)%nat->(lane<lanes)%nat->check_execution_context iw context=Returned tt->
 admission_environment_models iw cfg(execution_access_context context)base facts environment->
 environment tid=Some(ScalarBinding(Bits Index(Z.of_nat lane)))->
 eval_instruction_prefix fuel iw cfg context instructions environment memory=Returned(remaining,(after,final))->
 after(independent_worker_group roles)=Some(ScalarBinding(Bits Index(independent_worker_group_value roles lane)))/\
 after(independent_worker_shift roles)=Some(ScalarBinding(Bits(Integer W32)(independent_worker_shift_value roles lane)))/\
 after(independent_worker_width roles)=Some(ScalarBinding(Bits Index(Z.of_nat lanes)))/\
 after(independent_worker_elements roles)=Some(ScalarBinding(Bits Index 32))/\final=memory.
Proof.
 intros iw tid lanes roles facts instructions checked lane cfg context base environment memory fuel remaining after final Lanes Lane Context Models Tid Actual.
 assert(Fresh:prefix_results_fresh instructions environment).
 { intros id Inside;eapply checked_admission_absent_ids;
   [exact(independent_capture_fresh _ _ _ _ _ _ checked)|exact Models|exact Inside]. }
 destruct(checked_lane_program_actual_value iw tid(independent_worker_group roles)Index(independent_worker_group_formula roles)lanes instructions
   (independent_capture_group _ _ _ _ _ _ checked)lane cfg context environment memory fuel remaining after final
   Lane Context Tid Fresh Actual)as[Group Memory].
 destruct(checked_lane_program_actual_value iw tid(independent_worker_shift roles)(Integer W32)(independent_worker_shift_formula roles)lanes instructions
   (independent_capture_shift _ _ _ _ _ _ checked)lane cfg context environment memory fuel remaining after final
   Lane Context Tid Fresh Actual)as[Shift OtherMemory].
 destruct(scalar_capture_prefix_properties _ (independent_capture_scalar _ _ _ _ _ _ checked))as[Pure Rest].
 pose proof(proj1(actual_pure_instruction_prefix instructions fuel iw cfg context environment memory remaining after final Pure Actual))as ActualPure.
 pose proof(scalar_prefix_literal_runtime instructions iw context environment after(independent_worker_width roles)Index(Z.of_nat lanes)
   (source_lane_literalb_sound _ _ _ _(independent_capture_width _ _ _ _ _ _ checked))ActualPure)as Width.
 pose proof(scalar_prefix_literal_runtime instructions iw context environment after(independent_worker_elements roles)Index 32
   (source_lane_literalb_sound _ _ _ _(independent_capture_elements _ _ _ _ _ _ checked))ActualPure)as Elements.
 assert(WidthBits:make_bits iw Index(Z.of_nat lanes)=Bits Index(Z.of_nat lanes)).
 { apply independent_small_index_bits;lia. }
 assert(ElementsBits:make_bits iw Index 32=Bits Index 32)by(destruct iw;reflexivity).
 rewrite WidthBits in Width;rewrite ElementsBits in Elements.
 exact(conj Group(conj Shift(conj Width(conj Elements Memory)))).
Qed.

End OutputProfile.
