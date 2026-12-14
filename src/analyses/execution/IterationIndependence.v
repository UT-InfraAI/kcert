(** * Checked independence of distinct direct elementwise iterations.
    Caller separation clauses permit accesses through different argument views.
    Same-argument accesses use disjoint byte intervals at distinct indices. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StaticTypes StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref FiniteMemory ThreadStep AccessEvents Trace Ordering
  AddressBinding ReferenceVisibility OperationalCommutation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.AnalysisInterface base.InputFacts memory.RankOneAccess execution.IterationFootprints.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Open Scope list_scope.

Definition iteration_separation_check schema first second :=
  existsb (fun pair=>
    (Nat.eqb first (fst pair) && Nat.eqb second (snd pair)) ||
    (Nat.eqb second (fst pair) && Nat.eqb first (snd pair))) (contract_separations schema).
Theorem iteration_separation_check_sound : forall schema first second,
  iteration_separation_check schema first second=true ->
  In (first,second) (contract_separations schema) \/ In (second,first) (contract_separations schema).
Proof.
  intros schema first second H;apply existsb_exists in H as [[left right] [Hin Heq]].
  cbn in Heq;rewrite Bool.orb_true_iff,!Bool.andb_true_iff,!Nat.eqb_eq in Heq.
  destruct Heq as [[-> ->]|[-> ->]];auto.
Qed.
Definition iteration_pair_check schema first second :=
  match iteration_mode first,iteration_mode second with
  | ReadAccess,ReadAccess=>true
  | _,_=>if Nat.eqb (iteration_argument first) (iteration_argument second)
      then iteration_indexed first && iteration_indexed second && storage_eqb (iteration_width first) (iteration_width second)
      else iteration_separation_check schema (iteration_argument first) (iteration_argument second)
  end.

Theorem same_argument_iteration_events_do_not_conflict : forall memory values first second i j a b,
  iteration_argument first=iteration_argument second -> iteration_width first=iteration_width second ->
  iteration_indexed first=true -> iteration_indexed second=true -> i<>j ->
  iteration_event_matches values i first a -> iteration_event_matches values j second b ->
  event_within_memory memory a -> event_within_memory memory b -> ~byte_conflict a b.
Proof.
  intros memory values first second i j a b Harg Hwidth Hindexa Hindexb Hindices
    [va [Hva [Hida [Hmodea [Hwa Hoa]]]]] [vb [Hvb [Hidb [Hmodeb [Hwb Hob]]]]]
    [allocationa [Hma [Hla [Hda [Hba [Hloa Hhia]]]]]]
    [allocationb [Hmb [Hlb [Hdb [Hbb [Hlob Hhib]]]]]].
  rewrite Hindexa in Hoa;rewrite Hindexb in Hob.
  rewrite Harg in Hva;rewrite Hvb in Hva;inversion Hva;subst va.
  assert (Hids:event_allocation a=event_allocation b) by congruence.
  rewrite Hids,Hmb in Hma;inversion Hma;subst allocationa.
  intros [_ [[Hbefore Hafter] _]];unfold event_end,event_address in Hbefore,Hafter.
  rewrite ?Hba,?Hbb,?Hoa,?Hob,?Hwa,?Hwb,?Hwidth in Hbefore,Hafter.
  rewrite Hwb in Hbefore;rewrite Hwa,Hwidth in Hafter.
  pose proof (storage_bytes_positive (iteration_width second)) as Hpositive.
  destruct (Z_lt_ge_dec i j);nia.
Qed.

Theorem iteration_pair_check_sound : forall iw cfg signature schema values entries first second i j a b,
  input_contract_valid iw cfg signature schema values entries -> iteration_pair_check schema first second=true -> i<>j ->
  iteration_event_matches values i first a -> iteration_event_matches values j second b ->
  event_within_memory (listed_memory entries) a -> event_within_memory (listed_memory entries) b -> ~byte_conflict a b.
Proof.
  intros iw cfg signature schema values entries first second i j a b Hi Hcheck Hindices Ha Hb Hma Hmb.
  unfold iteration_pair_check in Hcheck;destruct (iteration_mode first) eqn:Efirst;destruct (iteration_mode second) eqn:Esecond.
  1:{ eapply reads_do_not_conflict;[destruct Ha as [view [_ [_ [Hmode _]]]]|destruct Hb as [view [_ [_ [Hmode _]]]]];congruence. }
  all:destruct (Nat.eqb (iteration_argument first) (iteration_argument second)) eqn:Eargs.
  all:try (apply Nat.eqb_eq in Eargs;
    apply Bool.andb_true_iff in Hcheck as [Hindexed Hwidth];
    apply Bool.andb_true_iff in Hindexed as [Hindexa Hindexb];apply storage_eqb_spec in Hwidth;
    eapply same_argument_iteration_events_do_not_conflict;eassumption).
  all:apply iteration_separation_check_sound in Hcheck;destruct Hcheck as [Hsep|Hsep].
  all:destruct Ha as [va [Hva [Hida Hresta]]];destruct Hb as [vb [Hvb [Hidb Hrestb]]].
  all:try (eapply input_contract_events_do_not_conflict with (pair:=(iteration_argument first,iteration_argument second));
    [exact Hi|exact Hsep|exists va;auto|exists vb;auto|exact Hma|exact Hmb]).
  all:intros Hbad;apply (input_contract_events_do_not_conflict _ _ _ _ _ _
    (iteration_argument second,iteration_argument first) b a Hi Hsep
    (ex_intro _ vb (conj Hvb Hidb)) (ex_intro _ va (conj Hva Hida)) Hmb Hma);
    apply byte_conflict_symmetric;exact Hbad.
Qed.

Definition iteration_footprints_check schema footprints :=
  forallb (fun first=>forallb (iteration_pair_check schema first) footprints) footprints.
Definition iteration_footprints_independent (parameters:list (nat*runtime_type)) schema footprints : Prop :=
  forall iw cfg values entries i j first second a b,
    input_contract_valid iw cfg (map snd parameters) schema values entries ->
    In first footprints -> In second footprints -> i<>j ->
    iteration_event_matches values i first a -> iteration_event_matches values j second b ->
    event_within_memory (listed_memory entries) a -> event_within_memory (listed_memory entries) b -> ~byte_conflict a b.
Theorem iteration_footprints_check_sound : forall parameters schema footprints,
  iteration_footprints_check schema footprints=true -> iteration_footprints_independent parameters schema footprints.
Proof.
  intros parameters schema footprints Hcheck iw cfg values entries i j first second a b Hi Hfirst Hsecond Hindices Ha Hb Hma Hmb.
  unfold iteration_footprints_check in Hcheck;apply forallb_forall with (x:=first) in Hcheck;[|exact Hfirst].
  apply forallb_forall with (x:=second) in Hcheck;[|exact Hsecond].
  eapply iteration_pair_check_sound;eassumption.
Qed.

Record iteration_subject := {
  iteration_parameters:list (nat*runtime_type);
  iteration_schema:input_contract_schema;
  iteration_instruction:structured_instruction;
}.
Definition loop_iteration_footprints subject := match iteration_instruction subject with
  | ForInstruction _ _ _ induction [] [] [] [] body=>
      region_iteration_footprints (iteration_parameters subject) induction body
  | _=>None end.
Definition iteration_independence_check subject (_:unit) (_:unit) :=
  match loop_iteration_footprints subject with
  | Some footprints=>if iteration_footprints_check (iteration_schema subject) footprints then WitnessProved else WitnessUnproved
  | None=>WitnessUnproved end.
Definition iteration_independence_predicate subject (_:unit) (_:unit) :=
  exists footprints,loop_iteration_footprints subject=Some footprints /\
    iteration_footprints_independent (iteration_parameters subject) (iteration_schema subject) footprints.
Definition iteration_independence_analysis : analysis_module iteration_subject.
Proof.
  refine {|analysis_query:=unit;analysis_witness:=unit;analysis_name:="memory.iteration-independence";
    analysis_version:=2;analysis_predicate:=iteration_independence_predicate;analysis_check:=iteration_independence_check|}.
  - intros subject query witness E;unfold iteration_independence_check in E.
    destruct (loop_iteration_footprints subject) as [footprints|] eqn:Efoot;[|discriminate].
    destruct (iteration_footprints_check _ _) eqn:Echeck;[|discriminate].
    exists footprints;split;[exact Efoot|];apply iteration_footprints_check_sound;exact Echeck.
  - intros subject query witness E;unfold iteration_independence_check in E.
    destruct (loop_iteration_footprints subject);[destruct (iteration_footprints_check _ _)|];discriminate.
Defined.

Theorem iteration_access_within_caller : forall iw cfg original memory context control event,
  memory_headers_equal original memory -> thread_access iw cfg context control memory=Returned (Some event) ->
  event_within_memory original event.
Proof.
  intros iw cfg original memory context control event Hheaders Haccess.
  pose proof (proj1 (thread_access_valid _ _ _ _ _ _ Haccess)) as Hvalid.
  apply (event_valid_headers_equal _ _ memory original event (memory_headers_equal_sym _ _ Hheaders)) in Hvalid.
  destruct Hvalid as [allocation [Ha [Hd [Hb [Hallocation [Haccess_valid Hrest]]]]]].
  destruct Haccess_valid as [Hl [_ [_ [Ho [Hsize _]]]]].
  exists allocation;repeat split;assumption.
Qed.

(** The consumer uses actual accesses from any two checked body instructions.
    Environment and allocation-header premises are maintained by execution.
    Admission, progress, coverage, and launch legality are separate obligations. *)
Theorem checked_loop_iteration_accesses_nonconflicting : forall parameters schema lower upper step induction body
    iw cfg values entries i j first second first_context second_context
    expected types first_following second_following first_env second_env first_continuation second_continuation
    first_memory second_memory a b,
  iteration_independence_check
    {|iteration_parameters:=parameters;iteration_schema:=schema;
      iteration_instruction:=ForInstruction lower upper step induction [] [] [] [] body|} tt tt=WitnessProved ->
  input_contract_valid iw cfg (map snd parameters) schema values entries -> i<>j ->
  iteration_instruction_in first body -> iteration_instruction_in second body ->
  iteration_environment parameters values induction i first_env -> iteration_environment parameters values induction j second_env ->
  thread_access iw cfg first_context (ThreadRunning expected types (RegionDo first first_following) first_env first_continuation)
    first_memory=Returned (Some a) ->
  thread_access iw cfg second_context (ThreadRunning expected types (RegionDo second second_following) second_env second_continuation)
    second_memory=Returned (Some b) ->
  memory_headers_equal (listed_memory entries) first_memory -> memory_headers_equal (listed_memory entries) second_memory ->
  observations_nonconflicting (Some a) (Some b).
Proof.
  intros parameters schema lower upper step induction body iw cfg values entries i j first second first_context second_context
    expected types first_following second_following first_env second_env first_continuation second_continuation
    first_memory second_memory a b Hcheck Hi Hindices Hfirst Hsecond Hfirst_env Hsecond_env Efirst Esecond Hheaders_first Hheaders_second.
  apply (analysis_check_sound _ iteration_independence_analysis) in Hcheck.
  destruct Hcheck as [footprints [Hfoot Hsound]];cbn [loop_iteration_footprints] in Hfoot.
  destruct (region_iteration_event _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Hfoot Hfirst Hfirst_env Efirst)
    as [first_footprint [Hfa Hmatcha]].
  destruct (region_iteration_event _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Hfoot Hsecond Hsecond_env Esecond)
    as [second_footprint [Hfb Hmatchb]].
  apply (Hsound iw cfg values entries i j first_footprint second_footprint a b
    Hi Hfa Hfb Hindices Hmatcha Hmatchb).
  - exact (iteration_access_within_caller iw cfg _ first_memory first_context _ a Hheaders_first Efirst).
  - exact (iteration_access_within_caller iw cfg _ second_memory second_context _ b Hheaders_second Esecond).
Qed.
