(** Publications of completed convolution workgroups survive all subsequent
    steps.  The same invariant applies to the planar and volumetric machines
    and to stores that reduce channels before publishing a pixel. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.machine Require Import Tf32ConvContraction WgmmaConvContraction WgmmaConvVolume.
Import ListNotations.
Open Scope nat_scope.

Definition wc_schedule_exhausted tiles grid state :=
  forall u,u<2*grid -> tiles<=u/2+wc_progress state u*grid.

Section Publications.
Variable grid tiles:nat.
Variable staged:nat->nat->(nat->Z->Z)->(nat->Z->Z)->Prop.
Variable values:nat->nat->(nat->Z->Z)->(nat->Z->Z)->(nat->nat->Z)->Prop.
Variable outputs:nat->nat->(nat->nat->Z)->list (nat*Z).

Definition wc_publication_history state :=
  forall u k, k<wc_progress state u -> exists value,
    incl (outputs (u/2+k*grid) (u mod 2) value) (wc_log state).

Lemma wc_step_keeps_publications act old next :
  wcv_step_with tiles grid staged values outputs act old next ->
  wc_publication_history old -> wc_publication_history next.
Proof.
  intros Step H. destruct Step as [unit state a b value Unit t half Live Staged Values].
  intros u k K. change (k<wc_set_progress (wc_progress state) unit (S (wc_progress state unit)) u) in K.
  unfold wc_set_progress in K. destruct (Nat.eqb_spec u unit) as [->|Ne].
  - destruct (Nat.eq_dec k (wc_progress state unit)) as [->|Earlier].
    + exists value. intros entry InTile. apply in_or_app;left;apply (proj1 (in_rev _ _));exact InTile.
    + destruct (H unit k ltac:(lia)) as [v Before].
      exists v;intros entry InTile;apply in_or_app;right;apply Before;exact InTile.
  - destruct (H u k K) as [v Before].
    exists v;intros entry InTile;apply in_or_app;right;apply Before;exact InTile.
Qed.

Lemma wc_run_keeps_publications actions start finish :
  wcv_run_with (wcv_step_with tiles grid staged values outputs) actions start finish ->
  wc_publication_history start -> wc_publication_history finish.
Proof.
  intros Run. induction Run;[auto|]. intros History;apply IHRun;eapply wc_step_keeps_publications;eassumption.
Qed.

Theorem wc_finished_owner_publishes actions final index :
  wcv_run_with (wcv_step_with tiles grid staged values outputs) actions wc_initial final ->
  wc_schedule_exhausted tiles grid final ->
  (exists u k,u<2*grid /\ u/2+k*grid<tiles /\ forall value,exists word,
    In (index,word) (outputs (u/2+k*grid) (u mod 2) value)) ->
  exists word,In (index,word) (wc_log final).
Proof.
  intros Run End [u [k [U [Live Owner]]]].
  assert (History:wc_publication_history final).
  { eapply wc_run_keeps_publications;[exact Run|]. intros v j K;inversion K. }
  specialize (End u U).
  assert (K:k<wc_progress final u) by
    (destruct (Compare_dec.le_dec (wc_progress final u) k);[exfalso;nia|lia]).
  destruct (History u k K) as [value Present]. destruct (Owner value) as [word W].
  exists word;apply Present;exact W.
Qed.
End Publications.

Lemma wc_guarded_run_as_publications native s g rows plan grid w x acts start finish :
  wc_run native s g rows plan grid w x acts start finish ->
  wcv_run_with (wcv_step_with (wc_tiles s g rows) grid (wc_staged s g rows plan w x)
    (wc_unit_values native s g rows plan w x) (wc_unit_outputs s g rows)) acts start finish.
Proof.
  intros Run;induction Run;[constructor|]. econstructor;[|exact IHRun].
  destruct H;econstructor;eassumption.
Qed.

Lemma wc_zero_batches s : 0<tg_out_channels s -> tg_active_batches s 0=0.
Proof. intros OC;unfold tg_active_batches;apply Nat.div_small;lia. Qed.

Lemma wc_zero_tiles s g : 0<tg_out_channels s -> wc_tiles s g 0=0 /\ wcv_tiles s 0=0.
Proof.
  intros OC;unfold wc_tiles,wcv_tiles;rewrite wc_zero_batches by exact OC.
  destruct (wc_linear g);split;reflexivity.
Qed.

Lemma wc_run_empty_tiles grid staged values outputs acts final :
  wcv_run_with (wcv_step_with 0 grid staged values outputs) acts wc_initial final ->
  final=wc_initial /\ acts=[].
Proof.
  intros Run;inversion Run;subst;[auto|].
  match goal with H:wcv_step_with _ _ _ _ _ _ _ _ |- _=>inversion H;subst;lia end.
Qed.
