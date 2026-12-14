(** * Exact FMA transport at a decoded serial-source loop path.
    The checker compares loop headers and every unaffected instruction. The
    explicit scalar law covers the recognized widening/product/add suffix. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar StructuredIR RegionEquivalence ExecutionOutcome.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotFmaExecution execution.StructuredEquality memory.StoreSchedulingCheck.
Import ListNotations.
Definition half_dot_fma_body_check carry first second :=
  match describe_half_dot_body carry first with
  | Some form=>structured_region_equalb second (half_dot_fma_form_region form)
  | None=>false end.
Theorem half_dot_fma_body_check_outcomes : forall carry first second,
  half_dot_fma_body_check carry first second=true -> forall iw fuel cfg context env memory,
  half_dot_fma_operation_law iw ->
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32] first env memory=
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32] second env memory.
Proof.
  intros carry first second Checked iw fuel cfg context env memory Law.
  unfold half_dot_fma_body_check in Checked.
  destruct (describe_half_dot_body carry first) as [form|] eqn:Describe;[|discriminate].
  apply structured_region_equalb_spec in Checked;subst second.
  destruct (describe_half_dot_body_checked _ _ _ Describe) as [-> [Tail _]].
  apply half_dot_fma_form_outcomes;assumption.
Qed.
Definition half_dot_fma_instruction_check first second := match first,second with
  | ForInstruction lower upper step induction [carry] [_] [_] [FloatingType Binary32] body,
    ForInstruction next_lower next_upper next_step next_induction next_arguments next_initial next_results next_types next_body=>
      scheduling_for_header_check first second && half_dot_fma_body_check carry body next_body
  | _,_=>false end.
Theorem half_dot_fma_instruction_check_outcomes : forall first second,
  half_dot_fma_instruction_check first second=true -> forall iw fuel cfg context env memory,
  half_dot_fma_operation_law iw ->
  eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) first env memory=
  eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) second env memory.
Proof.
  intros first second Checked iw fuel cfg context env memory Law.
  destruct first;cbn [half_dot_fma_instruction_check] in Checked;try discriminate.
  destruct arguments as [|carry [|extra tail]],initial as [|seedid [|extra' tail']],results as [|resultid [|extra'' tail'']],
    types as [|ty [|extra''' tail''']];try discriminate.
  all:destruct ty;try discriminate;destruct format;try discriminate.
  destruct second;try discriminate.
  cbn [half_dot_fma_instruction_check] in Checked;apply Bool.andb_true_iff in Checked as [Header Body].
  destruct (scheduling_for_header_check_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Header)
    as [-> [-> [-> [-> [-> [-> [-> Etypes]]]]]]].
  rewrite <-Etypes.
  apply for_body_equivalent;intros;eapply half_dot_fma_body_check_outcomes;eassumption.
Qed.
Fixpoint half_dot_fma_path_check path first second {struct first} := match path,first,second with
  | [0%nat],RegionDo instruction following,RegionDo replaced next=>
      half_dot_fma_instruction_check instruction replaced && structured_region_equalb following next
  | 0%nat::position::rest,RegionDo (ForInstruction lower upper step induction arguments initial results types body) following,
      RegionDo (ForInstruction next_lower next_upper next_step next_induction next_arguments next_initial next_results next_types next_body) next=>
      scheduling_for_header_check (ForInstruction lower upper step induction arguments initial results types body)
        (ForInstruction next_lower next_upper next_step next_induction next_arguments next_initial next_results next_types next_body) &&
      half_dot_fma_path_check (position::rest) body next_body && structured_region_equalb following next
  | S position::rest,RegionDo instruction following,RegionDo replaced next=>
      structured_region_equalb (RegionDo instruction scheduling_empty) (RegionDo replaced scheduling_empty) &&
      half_dot_fma_path_check (position::rest) following next
  | _,_,_=>false end.
Theorem half_dot_fma_path_check_outcomes : forall first path second,
  half_dot_fma_path_check path first second=true -> forall iw fuel cfg context expected types env memory,
  half_dot_fma_operation_law iw ->
  eval_region_in_context fuel iw cfg context expected types first env memory=
  eval_region_in_context fuel iw cfg context expected types second env memory.
Proof.
  fix IH 1;intros first path second Checked iw fuel cfg context expected types env memory Law.
  destruct path as [|[|position] rest];[destruct first;discriminate| |].
  - destruct rest as [|position rest].
    + destruct first as [kind ids|instruction following];[discriminate|].
      destruct second as [kind ids|replaced next];[discriminate|].
      cbn [half_dot_fma_path_check] in Checked;apply Bool.andb_true_iff in Checked as [Head Tail].
      apply structured_region_equalb_spec in Tail;subst next.
      destruct fuel as [|fuel];cbn [eval_region_in_context];
        destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution];try reflexivity.
      rewrite (half_dot_fma_instruction_check_outcomes _ _ Head _ _ _ _ _ _ Law);reflexivity.
    + destruct first as [kind ids|instruction following];[discriminate|];destruct instruction;try discriminate.
      destruct second as [kind ids|replaced next];[discriminate|];destruct replaced;try discriminate.
      cbn [half_dot_fma_path_check] in Checked;repeat rewrite Bool.andb_true_iff in Checked.
      destruct Checked as [[Header Body] Tail].
      apply structured_region_equalb_spec in Tail;subst next.
      destruct (scheduling_for_header_check_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Header)
        as [-> [-> [-> [-> [-> [-> [-> ->]]]]]]].
      destruct fuel as [|fuel];cbn [eval_region_in_context];
        destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution];try reflexivity.
      rewrite (for_body_equivalent iw cfg context fuel (eval_region_in_context fuel iw cfg context)
        (eval_region_in_context fuel iw cfg context) lower0 upper0 step0 induction0 arguments0 initial0 results0 types1
        body body0 env memory ltac:(intros;eapply IH;[exact Body|exact Law]));reflexivity.
  - destruct first as [kind ids|instruction following];[discriminate|].
    destruct second as [kind ids|replaced next];[discriminate|].
    cbn [half_dot_fma_path_check] in Checked;apply Bool.andb_true_iff in Checked as [Head Tail].
    apply structured_region_equalb_spec in Head;inversion Head;subst replaced.
    destruct fuel as [|fuel];cbn [eval_region_in_context];
      destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution];try reflexivity.
    destruct (eval_instruction_in_context iw cfg context fuel _ instruction env memory)
      as [[local state]|reason| |reason|reason];cbn [bind_execution];try reflexivity.
    eapply IH;[exact Tail|exact Law].
Qed.
Theorem half_dot_fma_path_check_complete : forall first path second,
  half_dot_fma_path_check path first second=true -> forall iw fuel cfg context expected types env memory out final,
  half_dot_fma_operation_law iw ->
  eval_region_in_context fuel iw cfg context expected types first env memory=Returned (out,final) ->
  eval_region_in_context fuel iw cfg context expected types second env memory=Returned (out,final).
Proof. intros;rewrite <-(half_dot_fma_path_check_outcomes _ _ _ H _ _ _ _ _ _ _ _ H0);exact H1. Qed.
