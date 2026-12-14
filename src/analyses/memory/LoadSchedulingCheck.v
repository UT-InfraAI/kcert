(** * Check one adjacent leftward load move at a decoded scalar path.
    Every other instruction and loop header retains checked correspondence.
    SSA dependencies supply the complete scheduling premise. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR RegionEquivalence.
From Kcert.Analyses Require Import execution.RegionComparison memory.StoreSchedulingCheck readonly.ReadonlyScheduling memory.LoadScheduling.
Import ListNotations.
Definition readonly_crossing_check (load_only:bool) instruction following :=
  readonly_independence_check instruction following &&
  (if load_only then match following with LoadInstruction _ _ _=>true | _=>false end else true).
Lemma load_scheduling_instruction_check_sound : forall first second,
  scheduling_instruction_check first second=true -> forall following next,
  regions_load_scheduled following next -> regions_load_scheduled (RegionDo first following) (RegionDo second next).
Proof.
  intros first second H following next Hnext;apply region_equivalence_check_sound in H;inversion H;subst.
  - eapply LoadScheduledPrimitive;eassumption.
  - eapply LoadScheduledFor;[apply LoadScheduledEquivalent;assumption|exact Hnext].
Qed.
Fixpoint readonly_scheduling_path_check load_only path first second {struct first} := match path,first,second with
  | [0%nat],RegionDo instruction (RegionDo following tail),RegionDo moved (RegionDo previous next)=>
      readonly_crossing_check load_only instruction following && primitive_equivalence_check following moved &&
      primitive_equivalence_check instruction previous && region_equivalence_check tail next
  | 0%nat::position::rest,RegionDo (ForInstruction lower upper step induction arguments initial results types body) following,
      RegionDo (ForInstruction next_lower next_upper next_step next_induction next_arguments next_initial next_results next_types next_body) next=>
      scheduling_for_header_check (ForInstruction lower upper step induction arguments initial results types body)
        (ForInstruction next_lower next_upper next_step next_induction next_arguments next_initial next_results next_types next_body) &&
      readonly_scheduling_path_check load_only (position::rest) body next_body && region_equivalence_check following next
  | S position::rest,RegionDo instruction following,RegionDo moved next=>
      scheduling_instruction_check instruction moved && readonly_scheduling_path_check load_only (position::rest) following next
  | _,_,_=>false end.
Theorem readonly_scheduling_path_check_sound : forall first load_only path second,
  readonly_scheduling_path_check load_only path first second=true -> regions_load_scheduled first second.
Proof.
  fix IH 1;intros first load_only path second H;destruct path as [|[|position] rest];[destruct first;discriminate| |].
  - destruct rest as [|position rest].
    + destruct first as [kind ids|instruction following];[discriminate|].
      destruct following as [kind ids|cross tail];[discriminate|].
      destruct second as [kind ids|moved following];[discriminate|].
      destruct following as [kind ids|previous next];[discriminate|].
      cbn [readonly_scheduling_path_check] in H;repeat rewrite Bool.andb_true_iff in H;destruct H as [[[Hcross Hmoved] Hprevious] Htail].
      assert (Hind:readonly_independence_check instruction cross=true) by (apply Bool.andb_true_iff in Hcross;exact (proj1 Hcross)).
      destruct (primitive_equivalence_check_sound _ _ Hmoved) as [Hp [Hq Emoved]].
      destruct (primitive_equivalence_check_sound _ _ Hprevious) as [Ha [Hb Eprevious]].
      eapply LoadScheduledTrans with (middle:=RegionDo cross (RegionDo instruction next)).
      * eapply LoadScheduledSwap;[exact Hind|apply LoadScheduledEquivalent;apply region_equivalence_check_sound;exact Htail].
      * eapply LoadScheduledPrimitive;[exact Emoved|].
        eapply LoadScheduledPrimitive;[exact Eprevious|apply LoadScheduledIdentity].
    + destruct first as [kind ids|instruction following];[discriminate|];destruct instruction;try discriminate.
      destruct second as [kind ids|moved next];[discriminate|];destruct moved;try discriminate.
      cbn [readonly_scheduling_path_check] in H;repeat rewrite Bool.andb_true_iff in H;destruct H as [[Hheaders Hbody] Htail].
      destruct (scheduling_for_header_check_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hheaders)
        as [-> [-> [-> [-> [-> [-> [-> ->]]]]]]].
      eapply LoadScheduledFor;[eapply IH;exact Hbody|apply LoadScheduledEquivalent;apply region_equivalence_check_sound;exact Htail].
  - destruct first as [kind ids|instruction following];[discriminate|].
    destruct second as [kind ids|moved next];[discriminate|].
    cbn [readonly_scheduling_path_check] in H;apply Bool.andb_true_iff in H as [Hhead Htail].
    apply load_scheduling_instruction_check_sound;[exact Hhead|eapply IH;exact Htail].
Qed.

Definition load_scheduling_path_check := readonly_scheduling_path_check true.
Theorem load_scheduling_path_check_sound : forall first path second,
  load_scheduling_path_check path first second=true -> regions_load_scheduled first second.
Proof. intros;eapply readonly_scheduling_path_check_sound;exact H. Qed.
