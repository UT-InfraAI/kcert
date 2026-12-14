(** * Check an adjacent store move at a decoded source path.
    The checker compares all other instructions and loop metadata. Caller
    clauses supply the allocation premise. Complete executions supply access
    success. A failed check does not construct a transformation certificate. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StaticTypes StructuredIR RegionEquivalence.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.RegionComparison execution.IterationControl rewrite.SequenceScheduling memory.StoreSchedulingFacts.
Import ListNotations.

Definition scheduling_empty := RegionEnd YieldExit [].
Definition scheduling_for_header instruction := match instruction with
  | ForInstruction lower upper step induction arguments initial results types _=>
      ForInstruction lower upper step induction arguments initial results types scheduling_empty
  | _=>instruction end.
Definition scheduling_instruction_check first second :=
  region_equivalence_check (RegionDo first scheduling_empty) (RegionDo second scheduling_empty).
Definition scheduling_for_header_check first second :=
  scheduling_instruction_check (scheduling_for_header first) (scheduling_for_header second).

Lemma scheduling_instruction_check_sound : forall first second,
  scheduling_instruction_check first second=true -> forall P following next,
  regions_scheduled P following next -> regions_scheduled P (RegionDo first following) (RegionDo second next).
Proof.
  intros first second H P following next Hnext.
  apply region_equivalence_check_sound in H.
  inversion H;subst.
  - eapply ScheduledPrimitive;eassumption.
  - eapply ScheduledFor;[apply equivalent_regions_scheduled;assumption|exact Hnext].
Qed.
Lemma scheduling_for_header_check_sound : forall lower upper step induction arguments initial results types body
    next_lower next_upper next_step next_induction next_arguments next_initial next_results next_types next_body,
  scheduling_for_header_check (ForInstruction lower upper step induction arguments initial results types body)
    (ForInstruction next_lower next_upper next_step next_induction next_arguments next_initial next_results next_types next_body)=true ->
  lower=next_lower /\ upper=next_upper /\ step=next_step /\ induction=next_induction /\ arguments=next_arguments /\
    initial=next_initial /\ results=next_results /\ types=next_types.
Proof.
  intros;cbn [scheduling_for_header_check scheduling_instruction_check scheduling_for_header region_equivalence_check] in H.
  repeat rewrite Bool.andb_true_iff in H.
  repeat match goal with Hpair:_ /\ _ |- _=>destruct Hpair end.
  repeat match goal with
    | Heq:Nat.eqb _ _=true |- _=>apply Nat.eqb_eq in Heq;subst
    | Heq:nat_list_eqb _ _=true |- _=>apply nat_list_eqb_spec in Heq;subst
    | Heq:list_equalb runtime_type_eqb _ _=true |- _=>apply (list_equalb_spec _ _ runtime_type_eqb_spec) in Heq;subst end.
  repeat split;reflexivity.
Qed.

Fixpoint store_scheduling_path_check parameters schema path first second {struct first} :=
  match path,first,second with
  | [0%nat],RegionDo (StoreInstruction view value indices) (RegionDo instruction following),
      RegionDo moved (RegionDo stored next)=>
      store_crossing_check parameters schema view instruction &&
      primitive_equivalence_check instruction moved &&
      primitive_equivalence_check (StoreInstruction view value indices) stored &&
      region_equivalence_check following next
  | 0%nat::position::rest,RegionDo (ForInstruction lower upper step induction arguments initial results types body) following,
      RegionDo (ForInstruction next_lower next_upper next_step next_induction next_arguments next_initial next_results next_types next_body) next=>
      scheduling_for_header_check (ForInstruction lower upper step induction arguments initial results types body)
        (ForInstruction next_lower next_upper next_step next_induction next_arguments next_initial next_results next_types next_body) &&
      store_scheduling_path_check parameters schema (position::rest) body next_body && region_equivalence_check following next
  | S position::rest,RegionDo instruction following,RegionDo moved next=>
      scheduling_instruction_check instruction moved && store_scheduling_path_check parameters schema (position::rest) following next
  | _,_,_=>false end.

Theorem store_scheduling_path_check_sound : forall first parameters schema path second,
  store_scheduling_path_check parameters schema path first second=true ->
  forall iw cfg values entries,input_contract_valid iw cfg (map snd parameters) schema values entries ->
  regions_scheduled (parameter_environment parameters values) first second.
Proof.
  fix IH 1;intros first parameters schema path second H iw cfg values entries Hcontract.
  destruct path as [|[|position] rest];[destruct first;discriminate| |].
  - destruct rest as [|position rest].
    + destruct first as [kind ids|instruction following];[discriminate|].
      destruct instruction;try discriminate.
      destruct following as [kind ids|cross following];[discriminate|].
      destruct second as [kind ids|moved next];[discriminate|].
      destruct next as [kind ids|stored next];[discriminate|].
      cbn [store_scheduling_path_check] in H;repeat rewrite Bool.andb_true_iff in H.
      destruct H as [[[Hcross Hmoved] Hstored] Htail].
      destruct (primitive_equivalence_check_sound _ _ Hmoved) as [Hp [Hq Emoved]].
      destruct (primitive_equivalence_check_sound _ _ Hstored) as [_ [_ Estored]].
      eapply ScheduledTrans with (middle:=RegionDo cross (RegionDo (StoreInstruction view value indices) next)).
      * eapply ScheduledStore.
        -- eapply store_crossing_check_sound;eassumption.
        -- apply equivalent_regions_scheduled;apply region_equivalence_check_sound;exact Htail.
      * eapply ScheduledPrimitive;[exact Emoved|].
        eapply ScheduledPrimitive;[exact Estored|constructor].
    + destruct first as [kind ids|instruction following];[discriminate|].
      destruct instruction;try discriminate.
      destruct second as [kind ids|moved next];[discriminate|].
      destruct moved;try discriminate.
      cbn [store_scheduling_path_check] in H;repeat rewrite Bool.andb_true_iff in H.
      destruct H as [[Hheaders Hbody] Htail].
      destruct (scheduling_for_header_check_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hheaders)
        as [-> [-> [-> [-> [-> [-> [-> ->]]]]]]].
      eapply ScheduledFor.
      * eapply IH;eassumption.
      * apply equivalent_regions_scheduled;apply region_equivalence_check_sound;exact Htail.
  - destruct first as [kind ids|instruction following];[discriminate|].
    destruct second as [kind ids|moved next];[discriminate|].
    cbn [store_scheduling_path_check] in H;apply Bool.andb_true_iff in H as [Hhead Htail].
    apply scheduling_instruction_check_sound;[exact Hhead|].
    eapply IH;eassumption.
Qed.
