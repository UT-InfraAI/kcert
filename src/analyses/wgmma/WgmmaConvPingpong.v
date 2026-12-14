(** Reordering completed half-tiles of the guard-free im2col machine.
    The two halves h of consumer j of physical block b are units 4*b+2*j+h.
    Only the publishing unit's progress selects the staged images and values. *)
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.machine Require Import WgmmaConvContraction WgmmaConvUnguarded.
Import ListNotations.
Open Scope nat_scope.

Lemma wcf_replay_publication : forall native s g rows plan grid w x u a b,
  wcf_step native s g rows plan grid w x u a b ->
  exists entries,
    wc_log b = entries ++ wc_log a /\
    wc_progress b = wc_set_progress (wc_progress a) u (S (wc_progress a u)) /\
    forall a', wc_progress a' u = wc_progress a u ->
      wcf_step native s g rows plan grid w x u a'
        {|wc_log:=entries ++ wc_log a';
          wc_progress:=wc_set_progress (wc_progress a') u (S (wc_progress a' u))|}.
Proof.
  intros * Step. destruct Step as [u a ia ib value Unit tile half Live Staged Values].
  eexists;split;[reflexivity|split;[reflexivity|]].
  intros a' Same.
  unfold tile in *. rewrite <- Same in Live, Staged, Values |- *.
  econstructor;eassumption.
Qed.

(** Adjacent completions of distinct units can trade places in a run. The
    second order publishes the identical entries and advances the same units.
    The log records publication order, so its list order can change. *)
Theorem wcf_swap_publications : forall native s g rows plan grid w x u v a b c,
  u <> v ->
  wcf_step native s g rows plan grid w x u a b ->
  wcf_step native s g rows plan grid w x v b c ->
  exists c', wcf_run native s g rows plan grid w x [v;u] a c' /\
    (forall i,wc_progress c' i = wc_progress c i) /\ Permutation (wc_log c') (wc_log c).
Proof.
  intros * Dist U V.
  destruct (wcf_replay_publication _ _ _ _ _ _ _ _ _ _ _ U) as [eu [Lu [Pu Ru]]].
  destruct (wcf_replay_publication _ _ _ _ _ _ _ _ _ _ _ V) as [ev [Lv [Pv Rv]]].
  assert (UV:Nat.eqb u v=false) by (apply Nat.eqb_neq;assumption).
  assert (VU:Nat.eqb v u=false) by (apply Nat.eqb_neq;congruence).
  specialize (Rv a ltac:(rewrite Pu;unfold wc_set_progress;rewrite VU;reflexivity)).
  match type of Rv with wcf_step _ _ _ _ _ _ _ _ _ _ ?middle =>
    specialize (Ru middle ltac:(cbn;unfold wc_set_progress;rewrite UV;reflexivity)) end.
  eexists;split.
  - econstructor;[exact Rv|econstructor;[exact Ru|constructor]].
  - split.
    + intro i;cbn;rewrite Pv,Pu;unfold wc_set_progress;cbn;rewrite UV,VU.
      destruct (Nat.eqb_spec i u), (Nat.eqb_spec i v);congruence.
    + cbn;rewrite Lv,Lu;apply Permutation_app_swap_app.
Qed.

(** The rest of a run can replay after a swap. All later tile indices are
    selected by progress, and their publication prefixes are identical. *)
Lemma wcf_replay_suffix : forall native s g rows plan grid w x actions a b,
  wcf_run native s g rows plan grid w x actions a b ->
  forall a', (forall i,wc_progress a' i = wc_progress a i) ->
    Permutation (wc_log a') (wc_log a) ->
    exists b', wcf_run native s g rows plan grid w x actions a' b' /\
      (forall i,wc_progress b' i = wc_progress b i) /\ Permutation (wc_log b') (wc_log b).
Proof.
  intros * Run. induction Run as [a|u actions a middle b Step Run IH];intros a' Progress Log.
  - exists a';repeat split;[constructor|assumption|assumption].
  - destruct (wcf_replay_publication _ _ _ _ _ _ _ _ _ _ _ Step) as [entries [L [P Replay]]].
    specialize (Replay a' (Progress u)).
    match type of Replay with wcf_step _ _ _ _ _ _ _ _ _ _ ?m => specialize (IH m) end.
    destruct IH as [b' [Rest [EndP EndL]]].
    + intro i;cbn;rewrite P;unfold wc_set_progress;rewrite (Progress u), (Progress i);reflexivity.
    + cbn;rewrite L;apply Permutation_app_head;assumption.
    + exists b';split;[econstructor;eassumption|split;assumption].
Qed.

Theorem wcf_swap_in_run : forall native s g rows plan grid w x u v actions a b,
  u <> v -> wcf_run native s g rows plan grid w x (u::v::actions) a b ->
  exists b', wcf_run native s g rows plan grid w x (v::u::actions) a b' /\
    (forall i,wc_progress b' i = wc_progress b i) /\ Permutation (wc_log b') (wc_log b).
Proof.
  intros * Dist Run. inversion Run as [|? ? ? m ? U Tail];subst.
  inversion Tail as [|? ? ? n ? V Rest];subst.
  destruct (wcf_swap_publications _ _ _ _ _ _ _ _ _ _ _ _ _ Dist U V) as [n' [Pair [P L]]].
  destruct (wcf_replay_suffix _ _ _ _ _ _ _ _ _ _ _ Rest n' P L) as [b' [Suffix End]].
  exists b';split;[|assumption].
  inversion Pair as [|? ? ? m' ? V' One];subst.
  inversion One as [|? ? ? n'' ? U' Done];subst.
  inversion Done;subst. econstructor;[exact V'|econstructor;eassumption].
Qed.

(** One physical group owns machine block [2*b+j], and publishes its two
    halves separately on machine grid [2*grid]. *)
Lemma wcf_im2col_consumer_unit : forall b grid j h count,
  b<grid -> j<2 -> h<2 ->
  let u:=4*b+2*j+h in
  u<2*(2*grid) /\ u/2+count*(2*grid)=2*(b+count*grid)+j /\ u mod 2=h.
Proof.
  intros b grid j h count B J H;cbv zeta.
  replace (4*b+2*j+h) with (h+(2*b+j)*2) by lia.
  rewrite Nat.div_add, Nat.Div0.mod_add, Nat.div_small, Nat.mod_small by lia.
  repeat split;lia.
Qed.
