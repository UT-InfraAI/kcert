(** * Caller-derived premises for generic store scheduling.
    Separation clauses refer to argument positions. The source signature
    supplies SSA identifiers. Fresh bindings preserve those argument views. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.InputFacts execution.IterationControl execution.IterationIndependence base.ArithmeticObservation prefix.PurePrefix rewrite.SequenceScheduling.
Import ListNotations.

Lemma scheduling_argument_view : forall parameters values env id position,
  arithmetic_parameter_position id parameters=Some position -> parameter_environment parameters values env ->
  forall descriptor,argument_view values position=Some descriptor ->
  exists binding,lookup_runtime_view env id=Returned binding /\ runtime_view_layout binding=Some descriptor.
Proof.
  intros parameters values env id position Hposition Henv descriptor Hview.
  destruct (arithmetic_parameter_position_member _ _ _ Hposition) as [ty Hparameter].
  destruct (Henv _ _ _ Hparameter) as [value [Evalue Eenv]].
  unfold argument_view in Hview;rewrite Evalue in Hview.
  destruct value;try discriminate;inversion Hview;subst descriptor.
  all:(eexists;split;[unfold lookup_runtime_view;rewrite Eenv;reflexivity|reflexivity]).
Qed.
Definition store_crossing_check parameters schema write instruction :=
  pure_prefix_instruction instruction || match instruction with
  | LoadInstruction _ read _=>match arithmetic_parameter_position write parameters,arithmetic_parameter_position read parameters with
      | Some write_position,Some read_position=>iteration_separation_check schema write_position read_position
      | _,_=>false end
  | _=>false end.

Theorem store_crossing_check_sound : forall parameters schema write value indices instruction,
  store_crossing_check parameters schema write instruction=true ->
  forall iw cfg values entries,input_contract_valid iw cfg (map snd parameters) schema values entries ->
  store_crossing_safe (parameter_environment parameters values) write value indices instruction.
Proof.
  intros parameters schema write value indices instruction Hcheck iw cfg values entries Hcontract.
  unfold store_crossing_check in Hcheck;apply Bool.orb_true_iff in Hcheck as [Hpure|Hload].
  - apply pure_store_crossing_safe;exact Hpure.
  - destruct instruction;try discriminate.
    destruct (arithmetic_parameter_position write parameters) as [write_position|] eqn:Ewrite;[|discriminate].
    destruct (arithmetic_parameter_position view parameters) as [read_position|] eqn:Eread;[|discriminate].
    apply iteration_separation_check_sound in Hload.
    apply separated_load_store_crossing_safe;intros env Henv.
    destruct Hload as [Hin|Hin];
      destruct (input_contract_separation_fact _ _ _ _ _ _ _ Hcontract Hin) as [left [right [El [Er Hd]]]];
      cbn [fst snd] in El,Er.
    + destruct (scheduling_argument_view _ _ _ _ _ Ewrite Henv _ El) as [wb [Ew Hw]].
      destruct (scheduling_argument_view _ _ _ _ _ Eread Henv _ Er) as [rb [Eread' Hr]].
      exists wb,left,rb,right;repeat split;try assumption;congruence.
    + destruct (scheduling_argument_view _ _ _ _ _ Ewrite Henv _ Er) as [wb [Ew Hw]].
      destruct (scheduling_argument_view _ _ _ _ _ Eread Henv _ El) as [rb [Eread' Hr]].
      exists wb,right,rb,left;repeat split;assumption.
Qed.
