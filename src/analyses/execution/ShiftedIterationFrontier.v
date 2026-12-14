(** * Shifted grid-stride owners use the shared iteration frontier.
    A nonzero loop base permutes owner residues without changing coverage.
    Inactive starts retain the existing saved-region boundary. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep SingleThread FixedViews Interleaving.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.IterationFrontier correspondence.SerialIterationContinuation correspondence.CanonicalIterationContinuation.
Import ListNotations.
Open Scope Z_scope.

Definition shifted_iteration_owner base stride owner := (base+owner) mod stride.

Theorem shifted_iteration_owner_bounds : forall base stride owner,
  0<stride -> 0<=shifted_iteration_owner base stride owner<stride.
Proof. intros;unfold shifted_iteration_owner;apply Z.mod_pos_bound;assumption. Qed.

Theorem shifted_iteration_frontier_initial : forall base stride owner,
  0<stride -> 0<=owner<stride ->
  iteration_frontier base (shifted_iteration_owner base stride owner) stride=base+owner.
Proof.
  intros base stride owner Hstride Howner;eapply iteration_frontier_unique.
  - exact Hstride.
  - apply shifted_iteration_owner_bounds;exact Hstride.
  - lia.
  - reflexivity.
Qed.

Theorem shifted_iteration_owner_injective : forall base stride first second,
  0<stride -> 0<=first<stride -> 0<=second<stride ->
  shifted_iteration_owner base stride first=shifted_iteration_owner base stride second -> first=second.
Proof.
  intros base stride first second Hstride Hfirst Hsecond E.
  assert (Hsame:base+first=base+second).
  { eapply bounded_residue_unique with (stride:=stride) (lower:=base);[exact Hstride|lia|lia|exact E]. }
  lia.
Qed.

Theorem shifted_iteration_owner_preimage : forall base stride residue,
  0<stride -> 0<=residue<stride ->
  0<=(residue-base) mod stride<stride /\
    shifted_iteration_owner base stride ((residue-base) mod stride)=residue.
Proof.
  intros base stride residue Hstride Hresidue;split;[apply Z.mod_pos_bound;exact Hstride|].
  unfold shifted_iteration_owner;change (iteration_frontier base residue stride mod stride=residue).
  apply iteration_frontier_residue;assumption.
Qed.

Theorem shifted_iteration_owners_nodup : forall base stride owners,
  0<stride -> NoDup owners -> Forall (fun owner=>0<=owner<stride) owners ->
  NoDup (map (shifted_iteration_owner base stride) owners).
Proof.
  intros base stride owners Hstride Hunique;induction Hunique as [|owner owners Habsent Hunique IH];intros Hbounds.
  - constructor.
  - inversion Hbounds as [|head tail Howner Htail];subst head tail;cbn [map];constructor.
    + intros Hin;apply in_map_iff in Hin as [other [Eother Hother]].
      assert (Hother_bounds:0<=other<stride) by (apply (proj1 (Forall_forall _ _) Htail);exact Hother).
      assert (E:other=owner) by (eapply shifted_iteration_owner_injective;eassumption).
      subst other;contradiction.
    + apply IH;exact Htail.
Qed.

Theorem shifted_iteration_owners_complete : forall base stride owners,
  0<stride -> (forall owner,0<=owner<stride -> In owner owners) ->
  forall residue,0<=residue<stride -> In residue (map (shifted_iteration_owner base stride) owners).
Proof.
  intros base stride owners Hstride Hcomplete residue Hresidue.
  destruct (shifted_iteration_owner_preimage base stride residue Hstride Hresidue) as [Hbounds E].
  apply in_map_iff;exists ((residue-base) mod stride);split;[exact E|apply Hcomplete;exact Hbounds].
Qed.

Theorem shifted_iteration_frontier_inactive : forall base upper stride owner,
  0<stride -> 0<=owner<stride -> upper<=base ->
  upper<=iteration_frontier base (shifted_iteration_owner base stride owner) stride.
Proof. intros;rewrite shifted_iteration_frontier_initial by assumption;lia. Qed.

Theorem shifted_tail_enter_boundary : forall iw parent following rest induction body base upper stride owner control,
  0<=owner -> upper<=base ->
  enter_loop iw (iteration_parent_continuation parent following) induction [] [] body
    (base+owner) upper stride [] rest=Returned control ->
  control=ThreadRunning ReturnExit [] following parent rest.
Proof.
  intros iw parent following rest induction body base upper stride owner control Howner Hbound E.
  eapply (continuation_enter_loop_boundary iw parent following rest induction body (base+owner) upper stride control);[lia|exact E].
Qed.

Theorem shifted_tail_canonical_participant : forall bound settings P first following rest induction body physical_owner base upper stride
    context parent control,
  0<stride ->
  check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
  0<=physical_owner context<stride -> environments_agree_below bound first parent -> control_views P control ->
  enter_loop (launch_index_width (settings_limits settings)) (iteration_parent_continuation parent following)
    induction [] [] body (base+physical_owner context) upper stride [] rest=Returned control ->
  canonical_continuation_participant bound settings P first following rest induction body
    (fun context=>shifted_iteration_owner base stride (physical_owner context)) upper stride base (single_thread context control).
Proof.
  intros bound settings P first following rest induction body physical_owner base upper stride context parent control
    Hstride Hcontext Howner Hparent Hviews Eenter.
  exists context,parent,control;split;[reflexivity|];split;[exact Hcontext|];split.
  - apply shifted_iteration_owner_bounds;exact Hstride.
  - split;[exact Hparent|];split;[exact Hviews|].
    rewrite shifted_iteration_frontier_initial by assumption;exact Eenter.
Qed.
