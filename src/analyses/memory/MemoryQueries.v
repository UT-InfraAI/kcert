(** * Initialized-read and byte-footprint analyses.
    Admission facts justify actual loads; trace intervals justify exact framing.
    Witness data never substitutes for checker soundness. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding SequenceAdmission.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext AccessEvents Trace TraceFraming Barrier.
From Kcert.Analyses Require Import base.AnalysisInterface.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Record initialized_read_query := {read_query_view:nat;read_query_index:nat}.
Definition initialized_read_predicate facts query (_:unit) : Prop := exists width extent writable,
  admission_lookup facts (read_query_view query)=Some (AdmissionView width extent true writable) /\
  admission_index_check facts (read_query_index query) extent=true.
Definition initialized_read_check facts query (_:unit) := match admission_lookup facts (read_query_view query) with
  | Some (AdmissionView _ extent true _)=>if admission_index_check facts (read_query_index query) extent
      then WitnessProved else WitnessViolated
  | _=>WitnessUnproved end.
Definition initialized_reads_analysis : analysis_module admission_facts.
Proof.
  refine {|analysis_query:=initialized_read_query;analysis_witness:=unit;analysis_name:="memory.initialized-read";analysis_version:=1;
    analysis_predicate:=initialized_read_predicate;analysis_check:=initialized_read_check|}.
  - intros facts query witness E;unfold initialized_read_check in E.
    destruct (admission_lookup facts (read_query_view query)) as [[ty|lo hi|width extent readable writable|format|format extent readable writable|constant_width constant_literal|range_width range_lower range_upper]|] eqn:Eview;try discriminate.
    destruct readable;[|discriminate];destruct (admission_index_check _ _ _) eqn:Eindex;[|discriminate].
    exists width,extent,writable;split;assumption.
  - intros facts query witness E [width [extent [writable [Eview Eindex]]]];unfold initialized_read_check in E.
    rewrite Eview,Eindex in E;discriminate.
Defined.
Theorem initialized_reads_analysis_loads : forall iw cfg ctx base facts env query witness,
  analysis_predicate _ initialized_reads_analysis facts query witness ->
  admission_environment_models iw cfg ctx base facts env ->
  exists view index bits,env (read_query_view query)=Some (MemrefBinding view) /\
    env (read_query_index query)=Some (ScalarBinding (Bits Index index)) /\
    eval_memref_load iw cfg ctx base view [Bits Index index]=Returned (make_bits iw (storage_type (view_element view)) bits).
Proof.
  intros iw cfg ctx base facts env query witness [width [extent [writable [Eview Eindex]]]] Henv.
  destruct (admission_index_sound _ _ _ _ _ _ _ _ Eindex Henv) as [index [Elookup [Hvalid Hrange]]].
  specialize (Henv (read_query_view query));rewrite Eview in Henv.
  destruct Henv as [binding [Ebinding [view [Eviewbinding [Ewidth [Hread Hwrite]]]]]];subst binding.
  destruct (Hread index Hrange eq_refl) as [bits Eload];exists view,index,bits;split;[exact Ebinding|];split;[exact Elookup|].
  rewrite Ewidth;exact Eload.
Qed.
Record byte_footprint_query := {footprint_allocation:nat;footprint_offset:Z}.
Definition byte_footprint_predicate (events:list machine_event) query (_:unit) : Prop :=
  Forall (machine_event_avoids_byte (footprint_allocation query) (footprint_offset query)) events.
Definition access_avoids_byte_check id offset event := match event_mode event with
  | ReadAccess=>true | WriteAccess=>negb (Nat.eqb id (event_allocation event)) ||
    (offset <? event_offset event) || (event_offset event+Z.of_nat (List.length (event_bytes event))<=?offset) end.
Lemma access_avoids_byte_check_spec : forall id offset event,
  access_avoids_byte_check id offset event=true <-> access_avoids_byte id offset event.
Proof.
  intros id offset [owner mode allocation domain base start width value bytes];destruct mode;
    unfold access_avoids_byte_check,access_avoids_byte;cbn.
  - tauto.
  - rewrite !Bool.orb_true_iff,Bool.negb_true_iff,Nat.eqb_neq,Z.ltb_lt,Z.leb_le;intuition discriminate.
Qed.
Definition footprint_event_check query event := match event with
  | MemoryEvent access=>access_avoids_byte_check (footprint_allocation query) (footprint_offset query) access
  | PublicationEvent _=>true end.
Lemma footprint_event_check_spec : forall query event,
  footprint_event_check query event=true <-> machine_event_avoids_byte (footprint_allocation query) (footprint_offset query) event.
Proof. intros query [access|publication];cbn;[apply access_avoids_byte_check_spec|tauto]. Qed.
Definition byte_footprint_check events query (_:unit) := if forallb (footprint_event_check query) events then WitnessProved else WitnessViolated.
Definition byte_footprints_analysis : analysis_module (list machine_event).
Proof.
  refine {|analysis_query:=byte_footprint_query;analysis_witness:=unit;analysis_name:="memory.trace-byte-frame";analysis_version:=1;
    analysis_predicate:=byte_footprint_predicate;analysis_check:=byte_footprint_check|}.
  - intros events query witness E;unfold byte_footprint_check in E;destruct (forallb _ _) eqn:Echeck;[|discriminate].
    unfold byte_footprint_predicate;rewrite Forall_forall;intros event Hin;apply footprint_event_check_spec.
    apply (proj1 (forallb_forall _ _) Echeck);exact Hin.
  - intros events query witness E H;unfold byte_footprint_check in E;destruct (forallb _ _) eqn:Echeck;[discriminate|].
    assert (Etrue:forallb (footprint_event_check query) events=true).
    { rewrite forallb_forall;intros event Hin;apply footprint_event_check_spec;apply (proj1 (Forall_forall _ _) H);exact Hin. }
    congruence.
Defined.
Theorem byte_footprints_analysis_frames : forall schedule initial next events query witness,
  run_trace schedule initial=Returned (next,events) -> analysis_predicate _ byte_footprints_analysis events query witness ->
  memory_cell (collective_memory next) (footprint_allocation query) (footprint_offset query)=
    memory_cell (collective_memory initial) (footprint_allocation query) (footprint_offset query).
Proof. intros;eapply actual_trace_frames_byte;eassumption. Qed.
