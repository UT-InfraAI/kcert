(** Ordered composition of checked source stages with different declared
    numerical relations over one caller memory (#417).

    A mixed stage pairs a checked pipeline component with
    - [mixed_stage_result]: the observable memories its implementation may
      produce on one stage caller, and
    - [mixed_stage_relation]: the declared relation of such a result to the
      original source outcome of that stage on the same caller memory.

    [mixed_stage_sound] is the per-stage obligation. Every result on an
    accepted caller is related to a source outcome on the memory the stage
    actually read, and it is an initialized extension of that memory: it keeps
    every allocation header and every initialized byte. This is the
    caller-memory frame that keeps every later stage's contract valid.

    [mixed_pipeline_chained] proves that every pipeline result chains the
    declared relations: each stage's contract (permissions, bounds, alignment,
    separation and scalar ranges) holds on the memory it reads, and its result
    is related to its own source run on that memory. An exact stage relates by
    byte equality, so a chain of exact stages is the composed source run. A
    later budget stage therefore keeps its budget relative to the exact
    intermediate ([mixed_chain_exact_prefix]). The exact stage instance needs
    no hypothesis; every other instance states its own (for example
    numerics/output/Tf32PipelineStage.v). *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence MemoryTotality FiniteMemory
  KernelArguments Invocation NormalizedInvocation LaunchContext SerialInvocation.
From Kcert.Analyses Require Import memory.InitializedCallerTransport.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch
  SourcePass SourceApi SourcePipeline.
Import ListNotations.

Record mixed_pipeline_stage target := {
  mixed_stage_component:source_pipeline_component target;
  mixed_stage_result:list runtime_binding->list allocation_entry->byte_memory->Prop;
  mixed_stage_relation:list runtime_binding->list allocation_entry->byte_memory->byte_memory->Prop;
  (* the data condition under which the implementation is known to finish on a caller ([True] for most stages;
     a guarded TF32 mma.sync stage needs its operand words zero or normal, #1026) *)
  mixed_stage_condition:list runtime_binding->list allocation_entry->Prop;
}.
Arguments mixed_stage_component {target}.
Arguments mixed_stage_result {target}.
Arguments mixed_stage_relation {target}.
Arguments mixed_stage_condition {target}.

Definition mixed_stage_sound target (stage:mixed_pipeline_stage target) : Prop :=
  forall values entries result,
  pipeline_component_callers target (mixed_stage_component stage) values entries ->
  mixed_stage_condition stage values entries ->
  mixed_stage_result stage values entries result ->
  exists source,pipeline_component_outcome target false (mixed_stage_component stage) values entries source /\
    mixed_stage_relation stage values entries source result /\
    memory_initialized_extension (listed_memory entries) result.
Definition mixed_stage_progress target (stage:mixed_pipeline_stage target) : Prop :=
  forall values entries,pipeline_component_callers target (mixed_stage_component stage) values entries ->
  mixed_stage_condition stage values entries ->
  exists result,mixed_stage_result stage values entries result.
Definition mixed_components target (stages:list(mixed_pipeline_stage target)) :=
  map mixed_stage_component stages.

(** The pipeline result: each stage's implementation runs on the memory left by
    its predecessors. *)
Inductive mixed_pipeline_outcome target :
  list(mixed_pipeline_stage target)->list(list runtime_binding)->list allocation_entry->byte_memory->Prop :=
 | MixedPipelineEnd : forall entries memory,
     byte_memory_equiv (listed_memory entries) memory ->
     mixed_pipeline_outcome target [] [] entries memory
 | MixedPipelineStep : forall stage rest arguments following entries middle memory,
     mixed_stage_result stage arguments entries middle ->
     mixed_pipeline_outcome target rest following (refreshed_entries middle entries) memory ->
     mixed_pipeline_outcome target (stage::rest) (arguments::following) entries memory.

(** The stage conditions along every run: each stage's data condition holds on the memory it reads. *)
Inductive mixed_pipeline_conditions target :
  list(mixed_pipeline_stage target)->list(list runtime_binding)->list allocation_entry->Prop :=
 | MixedConditionsEnd : forall entries,mixed_pipeline_conditions target [] [] entries
 | MixedConditionsStep : forall stage rest arguments following entries,
     mixed_stage_condition stage arguments entries ->
     (forall middle,mixed_stage_result stage arguments entries middle ->
       mixed_pipeline_conditions target rest following (refreshed_entries middle entries)) ->
     mixed_pipeline_conditions target (stage::rest) (arguments::following) entries.

(** The chained declared relation. *)
Inductive mixed_pipeline_chain target :
  list(mixed_pipeline_stage target)->list(list runtime_binding)->list allocation_entry->byte_memory->Prop :=
 | MixedChainEnd : forall entries memory,
     byte_memory_equiv (listed_memory entries) memory ->
     mixed_pipeline_chain target [] [] entries memory
 | MixedChainStep : forall stage rest arguments following entries source middle memory,
     pipeline_component_callers target (mixed_stage_component stage) arguments entries ->
     pipeline_component_outcome target false (mixed_stage_component stage) arguments entries source ->
     mixed_stage_relation stage arguments entries source middle ->
     memory_initialized_extension (listed_memory entries) middle ->
     mixed_pipeline_chain target rest following (refreshed_entries middle entries) memory ->
     mixed_pipeline_chain target (stage::rest) (arguments::following) entries memory.

Theorem mixed_pipeline_chained : forall target stages values entries memory,
  Forall (mixed_stage_sound target) stages ->
  source_pipeline_callers target (mixed_components target stages) values entries ->
  mixed_pipeline_conditions target stages values entries ->
  mixed_pipeline_outcome target stages values entries memory ->
  mixed_pipeline_chain target stages values entries memory.
Proof.
  intros target stages values entries memory Sound Valid Conditions Outcome;revert Sound Valid Conditions;induction Outcome;
    intros Sound Valid Conditions.
  - apply MixedChainEnd;exact H.
  - inversion Sound as [|? ? First RestSound];subst.
    inversion Conditions as [|? ? ? ? ? Here Later];subst.
    destruct Valid as [Caller Rest].
    destruct (First _ _ _ Caller Here H) as [source [Source [Related Extension]]].
    eapply MixedChainStep;[exact Caller|exact Source|exact Related|exact Extension|].
    apply IHOutcome;[exact RestSound| |exact (Later _ H)].
    eapply pipeline_callers_refresh;[exact Rest|exact Extension].
Qed.

Theorem mixed_pipeline_complete : forall target stages values entries,
  Forall (mixed_stage_sound target) stages -> Forall (mixed_stage_progress target) stages ->
  source_pipeline_callers target (mixed_components target stages) values entries ->
  mixed_pipeline_conditions target stages values entries ->
  exists memory,mixed_pipeline_outcome target stages values entries memory.
Proof.
  intros target stages;induction stages as [|stage rest IH];intros [|arguments following] entries Sound Progress Valid Conditions;
    try contradiction.
  - exists (listed_memory entries);apply MixedPipelineEnd,byte_memory_equiv_refl.
  - inversion Sound as [|? ? First RestSound];inversion Progress as [|? ? Runs RestProgress];subst.
    inversion Conditions as [|? ? ? ? ? Here Later];subst.
    destruct Valid as [Caller Rest].
    destruct (Runs _ _ Caller Here) as [middle Result].
    destruct (First _ _ _ Caller Here Result) as [_ [_ [_ Extension]]].
    destruct (IH following (refreshed_entries middle entries) RestSound RestProgress
      (pipeline_callers_refresh _ _ _ _ _ Rest Extension) (Later _ Result)) as [memory Following].
    exists memory;eapply MixedPipelineStep;eassumption.
Qed.

(** ** The exact stage: the scheduled candidate, related by byte equality. *)
Definition exact_mixed_stage target (component:source_pipeline_component target) : mixed_pipeline_stage target :=
  {|mixed_stage_component:=component;
    mixed_stage_result:=pipeline_component_outcome target true component;
    mixed_stage_relation:=fun _ _ source result=>byte_memory_equiv source result;
    mixed_stage_condition:=fun _ _=>True|}.

Theorem exact_mixed_stage_sound : forall target component,
  mixed_stage_sound target (exact_mixed_stage target component).
Proof.
  intros target component values entries result Caller _ Result;cbn in Result|-*.
  pose proof (pipeline_component_exact _ _ _ _ _ Caller Result) as Original.
  exists result;split;[exact Original|split;[apply byte_memory_equiv_refl|]].
  eapply pipeline_original_initialized_extension;eassumption.
Qed.
Theorem exact_mixed_stage_progress : forall target component,
  mixed_stage_progress target (exact_mixed_stage target component).
Proof.
  intros target component values entries Caller _.
  apply(proj1(source_stage_same_signature _ _ _ _ _
    (pipeline_original_stage target component)(pipeline_current_stage target component)
    (stage_parameters _ _ _ _ _ (pipeline_handle _ component))(serial_input values entries)))in Caller.
  exact (source_stage_outcome_exists _ _ _ _ _ _ Caller).
Qed.

(** An all-exact mixed pipeline is the existing exact pipeline: its results
    are the candidate outcomes, and its chain is the composed source run. *)
Theorem exact_mixed_pipeline_outcome : forall target components values entries memory,
  mixed_pipeline_outcome target (map (exact_mixed_stage target) components) values entries memory <->
  source_pipeline_outcome target true components values entries memory.
Proof.
  intros target components;induction components as [|component rest IH];intros values entries memory;split;intros Outcome.
  - inversion Outcome;subst;apply SourcePipelineEnd;assumption.
  - inversion Outcome;subst;apply MixedPipelineEnd;assumption.
  - inversion Outcome as [|stage ? arguments following ? middle ? Result Rest];subst;cbn in Result.
    eapply SourcePipelineStep;[exact Result|apply IH;exact Rest].
  - inversion Outcome as [|? ? arguments following ? middle ? Result Rest];subst.
    eapply MixedPipelineStep;[exact Result|apply IH;exact Rest].
Qed.
Lemma pipeline_component_outcome_equiv : forall target candidate component values entries first second,
  pipeline_component_outcome target candidate component values entries first -> byte_memory_equiv first second ->
  pipeline_component_outcome target candidate component values entries second.
Proof.
  intros target [|] component values entries first second Outcome Equal;unfold pipeline_component_outcome in *;
  destruct Outcome as [prepared [schedule [final [events [Prepare [Run [Finished Result]]]]]]];
  exists prepared,schedule,final,events;repeat split;try assumption;eapply byte_memory_equiv_trans;eassumption.
Qed.
Theorem exact_mixed_chain_source : forall target components values entries memory,
  mixed_pipeline_chain target (map (exact_mixed_stage target) components) values entries memory ->
  source_pipeline_outcome target false components values entries memory.
Proof.
  intros target components;induction components as [|component rest IH];intros values entries memory Chain;
    inversion Chain as [? ? End|stage ? arguments following ? source middle ? Caller Source Related Extension Rest];
    subst;[apply SourcePipelineEnd;exact End|].
  cbn in Related.
  eapply SourcePipelineStep;[eapply pipeline_component_outcome_equiv;eassumption|apply IH;exact Rest].
Qed.

(** ** Exact prefixes. A stage run after an exact prefix reads the memory of
    the composed exact source prefix. *)
Inductive source_pipeline_run target candidate :
  list(source_pipeline_component target)->list(list runtime_binding)->list allocation_entry->list allocation_entry->Prop :=
 | SourcePipelineRunEnd : forall entries,source_pipeline_run target candidate [] [] entries entries
 | SourcePipelineRunStep : forall component rest arguments following entries middle final,
     pipeline_component_outcome target candidate component arguments entries middle ->
     source_pipeline_run target candidate rest following (refreshed_entries middle entries) final ->
     source_pipeline_run target candidate (component::rest) (arguments::following) entries final.

Theorem mixed_chain_exact_prefix : forall target prefix stages values following entries memory,
  List.length values=List.length prefix ->
  mixed_pipeline_chain target (map (exact_mixed_stage target) prefix++stages) (values++following) entries memory ->
  exists intermediate,source_pipeline_run target false prefix values entries intermediate /\
    mixed_pipeline_chain target stages following intermediate memory.
Proof.
  intros target prefix;induction prefix as [|component rest IH];intros stages [|arguments values] following entries memory Length Chain;
    try discriminate.
  - exists entries;split;[apply SourcePipelineRunEnd|exact Chain].
  - cbn in Length;injection Length as Length.
    cbn in Chain;inversion Chain as [|stage ? ? ? ? source middle ? Caller Source Related Extension Following];subst.
    cbn in Related.
    destruct (IH _ _ _ _ _ Length Following) as [intermediate [Run Rest]].
    exists intermediate;split;[|exact Rest].
    eapply SourcePipelineRunStep;[eapply pipeline_component_outcome_equiv;eassumption|exact Run].
Qed.

(** ** Declared producers of budget-stage inputs.
    A budget stage names the producer of every caller view it reads: an
    untouched caller argument, or the last earlier stage that binds the same
    pipeline argument, which must be exact. *)
Inductive source_pipeline_producer :=
 | PipelineProducerUndeclared
 | PipelineProducerCaller
 | PipelineProducerStage (stage:nat).
Definition pipeline_binds (argument:nat) (bindings:list source_pipeline_argument) :=
  existsb (fun binding=>match binding with PipelineArgument position=>Nat.eqb position argument | PipelineIndex _=>false end) bindings.
(** [earlier] lists each earlier stage's exactness and relevant bindings,
    in order. A policy-specific checker can record just the published output
    of a budget stage whose relation frames every other caller view. *)
Definition pipeline_producer_checkb (earlier:list(bool*list source_pipeline_argument)) binding producer :=
  match binding,producer with
  | PipelineArgument argument,PipelineProducerCaller=>forallb (fun stage=>negb (pipeline_binds argument (snd stage))) earlier
  | PipelineArgument argument,PipelineProducerStage stage=>
      match nth_error earlier stage with
      | Some (exact,bindings)=>exact && pipeline_binds argument bindings &&
          forallb (fun later=>negb (pipeline_binds argument (snd later))) (skipn (S stage) earlier)
      | None=>false end
  | _,_=>false end.

Theorem pipeline_producer_caller_untouched : forall earlier argument,
  pipeline_producer_checkb earlier (PipelineArgument argument) PipelineProducerCaller=true ->
  forall exact bindings,In (exact,bindings) earlier -> pipeline_binds argument bindings=false.
Proof.
  intros earlier argument Check exact bindings Member;cbn in Check.
  rewrite forallb_forall in Check;specialize (Check _ Member);cbn in Check.
  apply Bool.negb_true_iff;exact Check.
Qed.
Theorem pipeline_producer_stage_last_exact : forall earlier argument stage,
  pipeline_producer_checkb earlier (PipelineArgument argument) (PipelineProducerStage stage)=true ->
  exists bindings,nth_error earlier stage=Some (true,bindings) /\ pipeline_binds argument bindings=true /\
    forall exact later,In (exact,later) (skipn (S stage) earlier) -> pipeline_binds argument later=false.
Proof.
  intros earlier argument stage Check;cbn in Check.
  destruct (nth_error earlier stage) as [[exact bindings]|];[|discriminate].
  apply Bool.andb_true_iff in Check as [[Exact Binds]%Bool.andb_true_iff Later].
  subst exact;exists bindings;split;[reflexivity|split;[exact Binds|]].
  intros exact later Member;rewrite forallb_forall in Later;specialize (Later _ Member);cbn in Later.
  apply Bool.negb_true_iff;exact Later.
Qed.
Theorem pipeline_producer_undeclared_refused : forall earlier binding,
  pipeline_producer_checkb earlier binding PipelineProducerUndeclared=false.
Proof. intros earlier [position|value];reflexivity. Qed.
