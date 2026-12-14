(** * Computable scope checks used by the kernel certificate.
    Scoped renaming facts are monotone in the scope, so a certificate over
    an explicit identity list gives the predicate scopes of the simulation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import StructuredIR.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax ScopedPrefix RowSimulation.
Import ListNotations.

Fixpoint scoped_region_mono (first second:nat->Prop) rename (Sub:forall id,first id -> second id) body renamed {struct body} :
  scoped_structured_region first rename body renamed -> scoped_structured_region second rename body renamed.
Proof.
  destruct body as [kind ids|instruction following],renamed as [kind' ids'|instruction' following'];cbn;try tauto.
  - intros [Kind [Names Inside]];split;[exact Kind|];split;[exact Names|eapply Forall_impl;[exact Sub|exact Inside]].
  - intros [Head Tail];split;[|exact (scoped_region_mono first second rename Sub following following' Tail)].
    destruct instruction as [result operation operands|result view indices|view value indices|
      result view dimension|result source ty|result source offsets sizes steps ty|
      result operation operands|operation operands|condition results types yes no|
      lower upper step induction arguments initial results types nested|result operation operands|name];
    destruct instruction' as [result' operation' operands'|result' view' indices'|view' value' indices'|
      result' view' dimension'|result' source' ty'|result' source' offsets' sizes' steps' ty'|
      result' operation' operands'|operation' operands'|condition' results' types' yes' no'|
      lower' upper' step' induction' arguments' initial' results' types' nested'|result' operation' operands'|name'];
    try (destruct Head as [[ids [Ids Inside]] Renamed];split;[exists ids;split;[exact Ids|eapply Forall_impl;[exact Sub|exact Inside]]|exact Renamed]).
    + destruct Head as [Names [Inside [Yes No]]];split;[exact Names|];split;[eapply Forall_impl;[exact Sub|exact Inside]|].
      split;[exact (scoped_region_mono first second rename Sub yes yes' Yes)|exact (scoped_region_mono first second rename Sub no no' No)].
    + destruct Head as [Names [Inside Body]];split;[exact Names|];split;[eapply Forall_impl;[exact Sub|exact Inside]|].
      exact (scoped_region_mono first second rename Sub nested nested' Body).
Qed.

Definition below_list (base:nat) := seq 0 base.
Lemma below_list_spec : forall base id,In id (below_list base) <-> below base id.
Proof. intros base id;unfold below_list,below;rewrite in_seq;lia. Qed.
Definition post_list (base:nat) (shape:fma_source_shape) := filter (fun id=>negb (Nat.eqb id (shape_fold_result shape))) (seq 0 base).
Lemma post_list_spec : forall base shape id,In id (post_list base shape) <-> post_scope base shape id.
Proof.
  intros base shape id;unfold post_list,post_scope;rewrite filter_In,in_seq,Bool.negb_true_iff,Nat.eqb_neq;lia.
Qed.

Definition certify_scoped_below (base:nat) (instructions:list structured_instruction)
  : option (scoped_prefix (below base) (fun id=>id) instructions instructions) :=
  match certify_scoped_structured_region (below_list base) (fun id=>id) (fma_region_of instructions YieldExit [])
    (fma_region_of instructions YieldExit []) with
  | Some Scoped=>Some (scoped_region_mono _ _ _ (fun id Inside=>proj1 (below_list_spec base id) Inside) _ _ Scoped)
  | None=>None end.
Definition certify_scoped_post (base:nat) (shape:fma_source_shape) (instructions:list structured_instruction)
  : option (scoped_prefix (post_scope base shape) (fun id=>id) instructions instructions) :=
  match certify_scoped_structured_region (post_list base shape) (fun id=>id) (fma_region_of instructions YieldExit [])
    (fma_region_of instructions YieldExit []) with
  | Some Scoped=>Some (scoped_region_mono _ _ _ (fun id Inside=>proj1 (post_list_spec base shape id) Inside) _ _ Scoped)
  | None=>None end.

Definition belowb (base id:nat) := Nat.ltb id base.
Lemma below_ids_sound : forall base ids,forallb (belowb base) ids=true -> Forall (below base) ids.
Proof.
  intros base ids Checked;apply Forall_forall;intros id Inside;rewrite forallb_forall in Checked.
  apply Nat.ltb_lt,Checked,Inside.
Qed.
Definition post_scopeb (base:nat) (shape:fma_source_shape) id :=
  Nat.ltb id base && negb (Nat.eqb id (shape_fold_result shape)).
Lemma post_ids_sound : forall base shape ids,forallb (post_scopeb base shape) ids=true -> Forall (post_scope base shape) ids.
Proof.
  intros base shape ids Checked;apply Forall_forall;intros id Inside;rewrite forallb_forall in Checked.
  specialize (Checked id Inside);unfold post_scopeb in Checked;apply Bool.andb_true_iff in Checked as [Below Other].
  split;[apply Nat.ltb_lt,Below|apply Bool.negb_true_iff,Nat.eqb_neq in Other;exact Other].
Qed.
Definition memberb (id:nat) (ids:list nat) := existsb (Nat.eqb id) ids.
Lemma memberb_spec : forall id ids,memberb id ids=true <-> In id ids.
Proof.
  intros id ids;unfold memberb;rewrite existsb_exists;split.
  - intros [x [Inside Same]];apply Nat.eqb_eq in Same;subst;exact Inside.
  - intros Inside;exists id;split;[exact Inside|apply Nat.eqb_refl].
Qed.
Lemma memberb_false : forall id ids,memberb id ids=false -> ~In id ids.
Proof. intros id ids Absent Inside;apply memberb_spec in Inside;congruence. Qed.
