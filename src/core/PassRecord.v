(** * One record per registered compiler pass.
    A pass has one name, version and stage. Its rule says how it acts on each
    stage constructor: an exact pass runs on serial and launched source stages
    and may add a rule for owned stages, and a tracked pass supplies the whole
    tracked extension. Strict exact passes and numerical passes are kept in
    separate lists so that the strict workflow depends on no numerical axiom. Every catalog is generated from one list of records, so
    names, versions and order cannot diverge between catalogs. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourcePass SourceApi SourceNumericalContext.
From Kcert.Framework Require Import SourceCatalog TrackedExecutionCatalog.
From Kcert.Core Require Import NestedNumericalInitialization.
Import ListNotations.

Definition exact_source_rule := forall target selector schema,source_extension target selector schema.
Definition owned_source_rule := forall target(session:source_session target)policy relations
  (context:@source_numerical_context target session policy relations),owned_stage_rule context.
Definition tracked_source_rule := forall target session bound(initialized:compiled_nested_initialization target session bound),
  tracked_execution_extension(initialized_nested_context target session bound initialized).

Definition exact_step_source_rule := forall target(session:source_session target),@exact_step_rule target session.

(** An exact-step pass takes exact steps in any tracked context. Its nested
    flag says whether nested half-dot sessions offer it as well as exact ones. *)
Inductive pass_rule :=
| ExactPass (exact:exact_source_rule)(owned:option owned_source_rule)
| ExactStepPass (nested:bool)(prepare:exact_step_source_rule)
| TrackedPass (tracked:tracked_source_rule).

Record kdsl_pass := {
  kdsl_pass_name:string;
  kdsl_pass_version:nat;
  kdsl_pass_stage:compiler_stage;
  kdsl_pass_rule:pass_rule
}.

Definition pass_entry(pass:kdsl_pass):source_catalog_entry:=
  {|catalog_entry_name:=kdsl_pass_name pass;catalog_entry_version:=kdsl_pass_version pass;
    catalog_entry_stage:=kdsl_pass_stage pass|}.

(** The record supplies the registered identity of every generated extension. *)
Definition named_source_extension pass target selector schema(extension:source_extension target selector schema)
  :source_extension target selector schema:=
  {|source_extension_name:=kdsl_pass_name pass;source_extension_version:=kdsl_pass_version pass;
    source_extension_stage:=kdsl_pass_stage pass;source_extension_apply:=source_extension_apply _ _ _ extension|}.
Definition named_tracked_extension pass {target session policy relations}
  {context:@source_numerical_context target session policy relations}(extension:tracked_execution_extension context)
  :tracked_execution_extension context:=
  {|tracked_extension_name:=kdsl_pass_name pass;tracked_extension_version:=kdsl_pass_version pass;
    tracked_extension_stage:=kdsl_pass_stage pass;tracked_extension_apply:=tracked_extension_apply _ extension|}.

Definition exact_pass_extensions(passes:list kdsl_pass)target selector schema:=
  flat_map(fun pass=>match kdsl_pass_rule pass with
    |ExactPass exact _=>[named_source_extension pass _ _ _(exact target selector schema)]
    |_=>[] end)passes.

(** The extension of a pass in an arbitrary tracked context; nested-only passes have none. *)
Definition context_pass_extension(pass:kdsl_pass){target session policy relations}
  (context:@source_numerical_context target session policy relations):option(tracked_execution_extension context):=
  match kdsl_pass_rule pass with
  |ExactPass exact owned=>
    let lifted:=lift_tracked_legacy_exact_extension context
      (named_source_extension pass _ _ _(exact target(session_selector _ session)(session_schema _ session)))in
    Some match owned with
    |Some rule=>with_owned_stage_rule _ lifted(rule _ _ _ _ context)
    |None=>lifted end
  |ExactStepPass _ prepare=>Some(named_tracked_extension pass(exact_step_extension context(kdsl_pass_name pass)(kdsl_pass_version pass)(prepare target session)))
  |TrackedPass _=>None
  end.
Definition context_pass_extensions(passes:list kdsl_pass){target session policy relations}
  (context:@source_numerical_context target session policy relations):=
  flat_map(fun pass=>match context_pass_extension pass context with Some extension=>[extension]|None=>[] end)passes.

(** The extension of a pass in a nested half-dot session. *)
Definition tracked_pass_extension(pass:kdsl_pass)target session bound(initialized:compiled_nested_initialization target session bound)
  :option(tracked_execution_extension(initialized_nested_context target session bound initialized)):=
  match kdsl_pass_rule pass with
  |TrackedPass tracked=>Some(named_tracked_extension pass(tracked target session bound initialized))
  |ExactStepPass false _=>None
  |_=>context_pass_extension pass(initialized_nested_context target session bound initialized)
  end.
Definition tracked_pass_extensions(passes:list kdsl_pass)target session bound initialized:=
  flat_map(fun pass=>match tracked_pass_extension pass target session bound initialized with
    Some extension=>[extension]|None=>[] end)passes.

Definition nested_passb(pass:kdsl_pass):=match kdsl_pass_rule pass with ExactStepPass nested _=>nested|_=>true end.
Definition context_passb(pass:kdsl_pass):=match kdsl_pass_rule pass with TrackedPass _=>false|_=>true end.

(** Every generated catalog describes its passes by their records. *)
Lemma tracked_pass_extension_entry:forall pass target session bound initialized,
  map(tracked_extension_entry _)(match tracked_pass_extension pass target session bound initialized with
    Some extension=>[extension]|None=>[] end)=if nested_passb pass then [pass_entry pass] else [].
Proof.
  intros;unfold tracked_pass_extension,context_pass_extension,nested_passb.
  destruct(kdsl_pass_rule pass)as[? []|[] ?|?];reflexivity.
Qed.
Theorem tracked_pass_descriptions:forall passes target session bound initialized,
  map(tracked_extension_entry _)(tracked_pass_extensions passes target session bound initialized)=map pass_entry(filter nested_passb passes).
Proof.
  induction passes as[|pass passes IH];intros;[reflexivity|].
  unfold tracked_pass_extensions in *;cbn[flat_map filter];rewrite map_app,tracked_pass_extension_entry,IH.
  destruct(nested_passb pass);reflexivity.
Qed.
Lemma context_pass_extension_entry:forall pass target session policy relations
  (context:@source_numerical_context target session policy relations),
  map(tracked_extension_entry _)(match context_pass_extension pass context with Some extension=>[extension]|None=>[] end)=
  if context_passb pass then [pass_entry pass] else [].
Proof. intros;unfold context_pass_extension,context_passb;destruct(kdsl_pass_rule pass)as[? []|? ?|?];reflexivity. Qed.
Theorem context_pass_descriptions:forall passes target session policy relations
  (context:@source_numerical_context target session policy relations),
  map(tracked_extension_entry _)(context_pass_extensions passes context)=map pass_entry(filter context_passb passes).
Proof.
  induction passes as[|pass passes IH];intros;[reflexivity|].
  unfold context_pass_extensions in *;cbn[flat_map filter];rewrite map_app,context_pass_extension_entry,IH.
  destruct(context_passb pass);reflexivity.
Qed.
Theorem exact_pass_descriptions:forall passes target selector schema,
  source_catalog_descriptions target selector schema(exact_pass_extensions passes target selector schema)=
  map pass_entry(filter(fun pass=>match kdsl_pass_rule pass with ExactPass _ _=>true|_=>false end)passes).
Proof.
  induction passes as[|pass passes IH];intros;[reflexivity|].
  cbn[exact_pass_extensions flat_map filter];destruct(kdsl_pass_rule pass);cbn;try f_equal;apply IH.
Qed.

(** A catalog proves that each record agrees with the identity its form declares. *)
Definition exact_identities_agree(passes:list kdsl_pass):=forall target selector schema,
  Forall(fun pass=>match kdsl_pass_rule pass with
    |ExactPass exact _=>source_catalog_entry_of target selector schema(exact target selector schema)=pass_entry pass
    |_=>True end)passes.
Definition tracked_identities_agree(passes:list kdsl_pass):=forall target session bound initialized,
  Forall(fun pass=>match kdsl_pass_rule pass with
    |TrackedPass tracked=>tracked_extension_entry _(tracked target session bound initialized)=pass_entry pass
    |_=>True end)passes.
