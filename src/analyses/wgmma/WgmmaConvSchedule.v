(** Finite enumeration of all live block-tile ordinals for both consumers. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.machine Require Import WgmmaConvContraction WgmmaConvVolume.
From Kcert.Analyses.wgmma Require Import WgmmaConvFinishedCover.
Import ListNotations.
Open Scope nat_scope.

Section Schedule.
Variables grid tiles:nat.
Variable staged:nat->nat->(nat->Z->Z)->(nat->Z->Z)->Prop.
Variable values:nat->nat->(nat->Z->Z)->(nat->Z->Z)->(nat->nat->Z)->Prop.
Variable outputs:nat->nat->(nat->nat->Z)->list (nat*Z).
Local Notation run := (wcv_run_with (wcv_step_with tiles grid staged values outputs)).
Local Definition ready := forall t h,t<tiles -> h<2 -> exists a b v,staged t h a b /\ values t h a b v.
Lemma wc_runs_append a b start mid final :
  run a start mid -> run b mid final -> run (a++b) start final.
Proof. intros First Second;induction First;[exact Second|]. simpl;econstructor;eauto. Qed.

Lemma wc_finish_unit u fuel : 0<grid -> ready -> u<2*grid -> forall start,
  tiles<=wc_progress start u+fuel -> exists acts final,
    run acts start final /\ tiles<=u/2+wc_progress final u*grid /\
    forall other,other<>u -> wc_progress final other=wc_progress start other.
Proof.
  intros G Ready U;induction fuel as [|fuel IH];intros start Fuel.
  - exists [],start;split;[constructor|];split;[nia|auto].
  - set (t:=u/2+wc_progress start u*grid). destruct (Nat.ltb_spec t tiles) as [Live|End].
    2:{exists [],start;split;[constructor|];split;[exact End|auto]. }
    destruct (Ready t (u mod 2) Live ltac:(apply Nat.mod_upper_bound;lia)) as [a [b [v [Staged Values]]]].
    set (mid:={|wc_progress:=wc_set_progress (wc_progress start) u (S (wc_progress start u));
               wc_log:=rev (outputs t (u mod 2) v)++wc_log start|}).
    assert (M:wc_progress mid u=S (wc_progress start u)) by
      (unfold mid;cbn [wc_progress];unfold wc_set_progress;rewrite Nat.eqb_refl;reflexivity).
    destruct (IH mid ltac:(rewrite M;lia)) as [acts [final [Run [End Others]]]].
    exists (u::acts),final;split.
    + econstructor;[|exact Run]. eapply WcvStep;[exact U|exact Live|exact Staged|exact Values].
    + split;[exact End|]. intros other Ne;rewrite Others by exact Ne;unfold mid;cbn [wc_progress].
      unfold wc_set_progress;rewrite (proj2 (Nat.eqb_neq _ _) Ne);reflexivity.
Qed.

Lemma wc_finish_units n : 0<grid -> ready -> n<=2*grid -> forall start,
  exists acts final,run acts start final /\ (forall u,u<n -> tiles<=u/2+wc_progress final u*grid) /\
    forall u,n<=u -> wc_progress final u=wc_progress start u.
Proof.
  intros G Ready;induction n as [|n IH];intros N start.
  - exists [],start;split;[constructor|];split;[intros;lia|auto].
  - destruct (wc_finish_unit n tiles G Ready ltac:(lia) start ltac:(lia)) as [a [mid [A [End Other]]]].
    destruct (IH ltac:(lia) mid) as [b [final [B [Before After]]]].
    exists (a++b),final;split;[eapply wc_runs_append;eassumption|];split.
    + intros u U;destruct (Nat.eq_dec u n) as [->|Ne];[rewrite After by lia;exact End|apply Before;lia].
    + intros u U;rewrite After by lia;apply Other;lia.
Qed.

Theorem wc_schedule_from_tiles : 0<grid -> ready ->
  exists acts final,run acts wc_initial final /\ wc_schedule_exhausted tiles grid final.
Proof.
  intros G Ready. destruct (wc_finish_units (2*grid) G Ready ltac:(lia) wc_initial)
    as [acts [final [Run [Done _]]]]. exists acts,final;auto.
Qed.
End Schedule.

Lemma wc_publications_as_guarded_run native s g rows plan grid w x acts start finish :
  wcv_run_with (wcv_step_with (wc_tiles s g rows) grid (wc_staged s g rows plan w x)
    (wc_unit_values native s g rows plan w x) (wc_unit_outputs s g rows)) acts start finish ->
  wc_run native s g rows plan grid w x acts start finish.
Proof.
  intros Run;induction Run;[constructor|]. econstructor;[|exact IHRun].
  destruct H;econstructor;eassumption.
Qed.
