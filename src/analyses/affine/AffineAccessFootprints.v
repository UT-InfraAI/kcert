(** * Affine access certificates at the actual instruction position.
    The recursive query updates SSA facts before it visits the next instruction.
    Accepted events reuse the shared rank-one address and caller-layout proofs. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.IterationFootprints execution.IterationControl memory.IndexProvenance mapping.NestedIndexOwnership.
Import ListNotations.
Open Scope Z_scope.

Record affine_access_footprint := {
  affine_access_identity:nat;
  affine_access_expression:affine_index;
  affine_access_slot:iteration_footprint
}.
Definition affine_access_certificate parameters facts view indices mode := match indices with
  | [id]=>match affine_lookup facts id,direct_iteration_footprint parameters id view [id] mode with
      | Some expression,Some slot=>Some
          {|affine_access_identity:=id;affine_access_expression:=expression;affine_access_slot:=slot|}
      | _,_=>None end
  | _=>None end.
Definition instruction_affine_footprints parameters facts instruction := match instruction with
  | ScalarInstruction _ _ _ | FloatingInstruction _ _ _=>Some []
  | LoadInstruction _ view indices=>match affine_access_certificate parameters facts view indices ReadAccess with
      | Some footprint=>Some [footprint] | None=>None end
  | StoreInstruction view _ indices=>match affine_access_certificate parameters facts view indices WriteAccess with
      | Some footprint=>Some [footprint] | None=>None end
  | _=>None end.
Fixpoint region_affine_footprints parameters facts body := match body with
  | RegionEnd YieldExit []=>Some []
  | RegionDo instruction next=>match instruction_affine_footprints parameters facts instruction,
      region_affine_footprints parameters (affine_instruction_facts facts instruction) next with
      | Some head,Some tail=>Some (head++tail) | _,_=>None end
  | _=>None end.

Lemma affine_access_certificate_sound : forall parameters facts view indices mode footprint,
  affine_access_certificate parameters facts view indices mode=Some footprint ->
  indices=[affine_access_identity footprint] /\
  affine_lookup facts (affine_access_identity footprint)=Some (affine_access_expression footprint) /\
  direct_iteration_footprint parameters (affine_access_identity footprint) view indices mode=Some (affine_access_slot footprint).
Proof.
  intros parameters facts view [|id [|other rest]] mode footprint E;cbn [affine_access_certificate] in E;try discriminate.
  destruct (affine_lookup facts id) as [expression|] eqn:Hlookup;[|discriminate].
  destruct (direct_iteration_footprint parameters id view [id] mode) as [slot|] eqn:Hslot;[|discriminate].
  inversion E;subst;cbn;auto.
Qed.
Lemma affine_access_certificate_indexed : forall parameters facts view indices mode footprint,
  affine_access_certificate parameters facts view indices mode=Some footprint ->
  iteration_indexed (affine_access_slot footprint)=true.
Proof.
  intros parameters facts view indices mode footprint H.
  destruct (affine_access_certificate_sound _ _ _ _ _ _ H) as [_ [_ Hslot]].
  eapply direct_iteration_footprint_indexed;exact Hslot.
Qed.
Lemma instruction_affine_event_certificate : forall parameters facts instruction footprints iw cfg context expected types following env rest memory event,
  instruction_affine_footprints parameters facts instruction=Some footprints ->
  thread_access iw cfg context (ThreadRunning expected types (RegionDo instruction following) env rest) memory=Returned (Some event) ->
  exists footprint,In footprint footprints /\
    affine_lookup facts (affine_access_identity footprint)=Some (affine_access_expression footprint) /\
    instruction_iteration_footprints parameters (affine_access_identity footprint) instruction=Some [affine_access_slot footprint].
Proof.
  intros parameters facts instruction footprints iw cfg context expected types following env rest memory event Hcheck E.
  destruct instruction;cbn [thread_access] in E;try discriminate.
  all:cbn [instruction_affine_footprints] in Hcheck;
    destruct (affine_access_certificate _ _ _ _ _) as [footprint|] eqn:Hcertificate;try discriminate;
    inversion Hcheck;subst footprints;
    destruct (affine_access_certificate_sound _ _ _ _ _ _ Hcertificate) as [Hindices [Hlookup Hslot]].
  all:exists footprint;split;[left;reflexivity|split;[exact Hlookup|]];
    cbn [instruction_iteration_footprints];try unfold load_iteration_footprint;rewrite Hslot;reflexivity.
Qed.
Theorem instruction_affine_event : forall iw cfg parameters schema values entries row column facts instruction footprints
    context expected types following env rest memory event,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  parameter_environment parameters values env -> affine_environment_models iw row column facts env ->
  instruction_affine_footprints parameters facts instruction=Some footprints ->
  (forall footprint,In footprint footprints ->
    0<=affine_value (affine_access_expression footprint) row column<scalar_modulus iw Index) ->
  thread_access iw cfg context (ThreadRunning expected types (RegionDo instruction following) env rest) memory=Returned (Some event) ->
  exists footprint,In footprint footprints /\
    iteration_event_matches values (affine_value (affine_access_expression footprint) row column) (affine_access_slot footprint) event.
Proof.
  intros iw cfg parameters schema values entries row column facts instruction footprints context expected types following env rest memory event
    Hinput Hparameters Hmodels Hcheck Hrange E.
  destruct (instruction_affine_event_certificate _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcheck E)
    as [footprint [Hin [Hlookup Hcertificate]]].
  assert (Henv:iteration_environment parameters values (affine_access_identity footprint)
    (affine_value (affine_access_expression footprint) row column) env).
  { split;[exact Hparameters|eapply affine_fact_exact_index;[exact Hmodels|exact Hlookup|apply Hrange;exact Hin]]. }
  destruct (instruction_iteration_event _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hinput Hcertificate Henv E)
    as [slot [Hslot Hmatches]].
  destruct Hslot as [Hequal|Hfalse];[subst slot|contradiction].
  exists footprint;auto.
Qed.

Theorem region_affine_footprints_suffix : forall done suffix parameters facts footprints,
  region_affine_footprints parameters facts (fold_right RegionDo suffix done)=Some footprints ->
  exists tail,
    region_affine_footprints parameters (affine_prefix_facts facts done) suffix=Some tail /\
    (forall footprint,In footprint tail -> In footprint footprints).
Proof.
  induction done as [|instruction rest IH];intros suffix parameters facts footprints E.
  - exists footprints;split;[exact E|auto].
  - cbn [fold_right region_affine_footprints] in E.
    destruct (instruction_affine_footprints _ _ _) as [head|] eqn:Hhead;[|discriminate].
    destruct (region_affine_footprints _ _ _) as [next|] eqn:Hnext;[|discriminate].
    inversion E;subst footprints.
    destruct (IH _ _ _ _ Hnext) as [tail [Htail Hin]].
    exists tail;split;[exact Htail|].
    intros footprint Hmember;apply in_or_app;right;apply Hin;exact Hmember.
Qed.
Theorem region_affine_event_at_prefix : forall done iw cfg parameters schema values entries row column facts body footprints instruction following
    context expected types env rest memory event,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  body=fold_right RegionDo (RegionDo instruction following) done ->
  region_affine_footprints parameters facts body=Some footprints -> parameter_environment parameters values env ->
  affine_environment_models iw row column (affine_prefix_facts facts done) env ->
  (forall footprint,In footprint footprints ->
    0<=affine_value (affine_access_expression footprint) row column<scalar_modulus iw Index) ->
  thread_access iw cfg context (ThreadRunning expected types (RegionDo instruction following) env rest) memory=Returned (Some event) ->
  exists footprint,In footprint footprints /\
    iteration_event_matches values (affine_value (affine_access_expression footprint) row column) (affine_access_slot footprint) event.
Proof.
  intros done iw cfg parameters schema values entries row column facts body footprints instruction following context expected types env rest memory event
    Hinput Hbody Hcheck Hparameters Hmodels Hrange E.
  rewrite Hbody in Hcheck.
  destruct (region_affine_footprints_suffix _ _ _ _ _ Hcheck) as [tail [Htail Hin]].
  cbn [region_affine_footprints] in Htail.
  destruct (instruction_affine_footprints _ _ _) as [head|] eqn:Hhead;[|discriminate].
  destruct (region_affine_footprints parameters
    (affine_instruction_facts (affine_prefix_facts facts done) instruction) following) as [next|] eqn:Hnext;[|discriminate].
  inversion Htail;subst tail.
  assert (Hmember:forall footprint,In footprint head -> In footprint footprints).
  { intros footprint H;apply Hin;apply in_or_app;left;exact H. }
  destruct (instruction_affine_event iw cfg parameters schema values entries row column
    (affine_prefix_facts facts done) instruction head context expected types following env rest memory event Hinput Hparameters Hmodels Hhead
    ltac:(intros footprint H;apply Hrange;apply Hmember;exact H) E) as [footprint [H Hmatches]].
  exists footprint;split;[apply Hmember;exact H|exact Hmatches].
Qed.


(** A setup prefix can be followed by a loop in the running program. The
    footprint query uses the leaf list and does not depend on that continuation. *)
Theorem list_affine_event_at_prefix : forall done remaining iw cfg parameters schema values entries row column facts
    instructions footprints instruction following context expected types env rest memory event,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  instructions=done++instruction::remaining ->
  region_affine_footprints parameters facts (fold_right RegionDo (RegionEnd YieldExit []) instructions)=Some footprints ->
  parameter_environment parameters values env -> affine_environment_models iw row column (affine_prefix_facts facts done) env ->
  (forall footprint,In footprint footprints ->
    0<=affine_value (affine_access_expression footprint) row column<scalar_modulus iw Index) ->
  thread_access iw cfg context (ThreadRunning expected types (RegionDo instruction following) env rest) memory=Returned (Some event) ->
  exists footprint,In footprint footprints /\
    iteration_event_matches values (affine_value (affine_access_expression footprint) row column) (affine_access_slot footprint) event.
Proof.
  intros done remaining iw cfg parameters schema values entries row column facts instructions footprints instruction following
    context expected types env rest memory event Hi Einstructions Hcheck Hparameters Hmodels Hrange Eevent.
  rewrite Einstructions,fold_right_app in Hcheck.
  destruct (region_affine_footprints_suffix _ _ _ _ _ Hcheck) as [tail [Htail Hin]].
  cbn [fold_right region_affine_footprints] in Htail.
  destruct (instruction_affine_footprints parameters (affine_prefix_facts facts done) instruction) as [head|] eqn:Hhead;[|discriminate].
  destruct (region_affine_footprints parameters (affine_instruction_facts (affine_prefix_facts facts done) instruction)
    (fold_right RegionDo (RegionEnd YieldExit []) remaining)) as [next|] eqn:Hnext;[|discriminate].
  inversion Htail;subst tail.
  assert (Hmember:forall footprint,In footprint head -> In footprint footprints).
  { intros footprint H;apply Hin;apply in_or_app;left;exact H. }
  destruct (instruction_affine_event iw cfg parameters schema values entries row column
    (affine_prefix_facts facts done) instruction head context expected types following env rest memory event Hi Hparameters Hmodels Hhead
    ltac:(intros footprint H;apply Hrange;apply Hmember;exact H) Eevent) as [footprint [H Hmatches]].
  exists footprint;split;[apply Hmember;exact H|exact Hmatches].
Qed.
