(** * Extensible checked passes over the existing source-relative candidate interface.
    Concrete rewrites and their proofs belong to registered modules.
    This engine imports no concrete pass, benchmark, or GPU profile. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.problem Require Import BaselinePass SourceRefinement.
Import ListNotations.
Open Scope string_scope.

Inductive compiler_stage := NormalizedGpuStage | LoweredGpuStage.
Definition compiler_stage_eqb first second := match first,second with
  | NormalizedGpuStage,NormalizedGpuStage | LoweredGpuStage,LoweredGpuStage=>true | _,_=>false end.
Lemma compiler_stage_eqb_spec : forall first second,compiler_stage_eqb first second=true <-> first=second.
Proof. intros [] [];cbn;intuition congruence. Qed.

Record pass_parameters := {
  parameter_sites:list nat;
  parameter_integers:list Z;
  parameter_strings:list string;
}.
Record pass_request := {
  requested_pass:string;
  requested_version:nat;
  requested_stage:compiler_stage;
  requested_parameters:pass_parameters;
}.

Record source_candidate (problem:normalized_source_problem) := {
  source_candidate_stage:compiler_stage;
  source_candidate_program:modeled_program;
  source_candidate_family:program_family (source_contract problem) source_candidate_program;
  source_candidate_refinement:program_refines (source_policy problem) (source_contract problem)
    (source_program problem) source_candidate_program;
}.
Definition initial_candidate problem (admission:source_admission problem) : source_candidate problem :=
  {|source_candidate_stage:=NormalizedGpuStage;source_candidate_program:=source_program problem;source_candidate_family:=source_family _ admission;
    source_candidate_refinement:=program_refines_reflexive _ _ _ (source_observations_defined _ admission)|}.
Definition source_candidate_baseline problem admission (candidate:source_candidate problem) :=
  source_relative_candidate problem admission (source_candidate_program _ candidate)
    (source_candidate_family _ candidate) (source_candidate_refinement _ candidate).

Record proved_pass (problem:normalized_source_problem) := {
  pass_name:string;
  pass_version:nat;
  pass_stage:compiler_stage;
  pass_check:modeled_program->pass_parameters->bool;
  pass_rewrite:modeled_program->pass_parameters->option modeled_program;
  pass_preserves:forall current parameters next,
    program_family (source_contract problem) current -> pass_check current parameters=true ->
    pass_rewrite current parameters=Some next ->
    program_family (source_contract problem) next;
  pass_refines:forall current parameters next,
    program_family (source_contract problem) current -> pass_check current parameters=true ->
    pass_rewrite current parameters=Some next ->
    program_refines (source_policy problem) (source_contract problem) current next;
}.

Inductive pass_rejection :=
  | UnknownPass
  | WrongPassVersion
  | WrongCompilerStage
  | UnprovedPassPremise
  | RewriteRejected
  | StalePassCandidate.
Inductive pass_result :=
  | PassAccepted (program:modeled_program)
  | PassRejected (reason:pass_rejection).

Definition compose_checked_pass problem (extension:proved_pass problem) (current:source_candidate problem) parameters
  (Hcheck:pass_check _ extension (source_candidate_program _ current) parameters=true)
  next (Hrewrite:pass_rewrite _ extension (source_candidate_program _ current) parameters=Some next)
  : source_candidate problem :=
  {|source_candidate_stage:=source_candidate_stage _ current;source_candidate_program:=next;
    source_candidate_family:=pass_preserves _ extension _ _ _ (source_candidate_family _ current) Hcheck Hrewrite;
    source_candidate_refinement:=program_refines_transitive _ _ _ _ _
      (source_candidate_refinement _ current)
      (pass_refines _ extension _ _ _ (source_candidate_family _ current) Hcheck Hrewrite)|}.

Inductive extension_result (A:Type) := ExtensionAccepted (value:A) | ExtensionRejected (reason:pass_rejection).
Arguments ExtensionAccepted {A} _.
Arguments ExtensionRejected {A} _.

(** The source and binary stages share request routing. Evidence construction
    remains the responsibility of each registered, proved extension. *)
Definition route_pass_request {A:Type} name version stage current_stage request (run:pass_parameters->extension_result A) :=
  if String.eqb (requested_pass request) name then
    if Nat.eqb (requested_version request) version then
      if compiler_stage_eqb (requested_stage request) stage && compiler_stage_eqb current_stage stage then
        run (requested_parameters request)
      else ExtensionRejected WrongCompilerStage
    else ExtensionRejected WrongPassVersion
  else ExtensionRejected UnknownPass.

Definition apply_proved_pass problem (extension:proved_pass problem) (current:source_candidate problem) request :=
  match route_pass_request (pass_name _ extension) (pass_version _ extension) (pass_stage _ extension)
    (source_candidate_stage _ current) request (fun parameters=>
      if pass_check _ extension (source_candidate_program _ current) parameters then
        match pass_rewrite _ extension (source_candidate_program _ current) parameters with
        | Some next=>ExtensionAccepted next | None=>ExtensionRejected RewriteRejected end
      else ExtensionRejected UnprovedPassPremise) with
  | ExtensionAccepted next=>PassAccepted next | ExtensionRejected reason=>PassRejected reason end.

Theorem accepted_pass_binding : forall problem extension current request next,
  apply_proved_pass problem extension current request=PassAccepted next ->
  requested_pass request=pass_name _ extension /\ requested_version request=pass_version _ extension /\
  requested_stage request=pass_stage _ extension /\ source_candidate_stage _ current=pass_stage _ extension /\
  pass_check _ extension (source_candidate_program _ current) (requested_parameters request)=true /\
  pass_rewrite _ extension (source_candidate_program _ current) (requested_parameters request)=
    Some next.
Proof.
  intros problem extension current request next E;unfold apply_proved_pass,route_pass_request in E.
  destruct (String.eqb _ _) eqn:Ename;[|discriminate].
  destruct (Nat.eqb _ _) eqn:Eversion;[|discriminate].
  destruct (compiler_stage_eqb _ _ && compiler_stage_eqb _ _) eqn:Estages;[|discriminate].
  destruct (pass_check _ _ _ _) eqn:Echeck;[|discriminate].
  destruct (pass_rewrite _ _ _ _) as [rewritten|] eqn:Erewrite;[|discriminate].
  inversion E;subst next.
  apply String.eqb_eq in Ename;apply Nat.eqb_eq in Eversion.
  apply Bool.andb_true_iff in Estages as [Estage Ecurrent];apply compiler_stage_eqb_spec in Estage,Ecurrent.
  repeat split;assumption.
Qed.

Fixpoint lookup_proved_pass problem (registry:list (proved_pass problem)) name := match registry with
  | []=>None | extension::rest=>if String.eqb name (pass_name _ extension) then Some extension
      else lookup_proved_pass problem rest name end.
Definition apply_registered_pass problem registry current request :=
  match lookup_proved_pass problem registry (requested_pass request) with
  | Some extension=>apply_proved_pass problem extension current request
  | None=>PassRejected UnknownPass end.

Definition certify_accepted_pass problem extension current request next
  (E:apply_proved_pass problem extension current request=PassAccepted next) : source_candidate problem :=
  let evidence:=accepted_pass_binding problem extension current request next E in
  compose_checked_pass problem extension current (requested_parameters request)
    (proj1 (proj2 (proj2 (proj2 (proj2 evidence))))) next (proj2 (proj2 (proj2 (proj2 (proj2 evidence))))).

Theorem accepted_pass_certificate : forall problem extension current request next,
  apply_proved_pass problem extension current request=PassAccepted next ->
  program_family (source_contract problem) next /\
  program_refines (source_policy problem) (source_contract problem) (source_program problem) next.
Proof.
  intros problem extension current request next E.
  pose (candidate:=certify_accepted_pass problem extension current request next E).
  split;[exact (source_candidate_family _ candidate)|exact (source_candidate_refinement _ candidate)].
Qed.
