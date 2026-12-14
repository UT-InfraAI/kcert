(** Index forms of block-cooperative row reductions (#1687): simplification,
    the move to the row space, bounds and 4-word accesses. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith.ZArith Lia.
From Kcert.Core Require Import CtaRowReduceSyntax CtaRowReducePlan.
Local Open Scope Z_scope.

Lemma rr_plus_eval : forall a b g s c,rr_index_eval (rr_plus a b) g s c=rr_index_eval a g s c+rr_index_eval b g s c.
Proof. intros [] [] ? ? ?;cbn [rr_plus rr_index_eval];ring. Qed.
Lemma rr_times_eval : forall a m g s c,rr_index_eval (rr_times a m) g s c=rr_index_eval a g s c*m.
Proof. intros [] ? ? ? ?;cbn [rr_times rr_index_eval];ring. Qed.

Lemma rr_index_nonnegative : forall space e g s c,rr_in_space space g s c->rr_index_nonnegativeb e=true->0<=rr_index_eval e g s c.
Proof.
  intros space e g s c [G [S C]];induction e as [g' s' c' k|a IHa b IHb|a IHa m|a IHa d|a IHa d];cbn;intros Checked;
    repeat rewrite andb_true_iff in Checked.
  - destruct Checked as [[[A B] D] E];apply Z.leb_le in A,B,D,E;nia.
  - destruct Checked as [A B];specialize (IHa A);specialize (IHb B);lia.
  - destruct Checked as [A B];specialize (IHa A);apply Z.leb_le in B;nia.
  - destruct Checked as [A B];specialize (IHa A);apply Z.ltb_lt in B;apply Z.div_pos;lia.
  - destruct Checked as [A B];apply Z.ltb_lt in B;apply Z.mod_pos_bound;lia.
Qed.
Lemma rr_index_bounded : forall space e g s c,rr_in_space space g s c->rr_index_nonnegativeb e=true->
  rr_index_eval e g s c<=rr_index_upper space e.
Proof.
  intros space e g s c Space;pose proof Space as [G [S C]];induction e as [g' s' c' k|a IHa b IHb|a IHa m|a IHa d|a IHa d];cbn;intros Checked;
    repeat rewrite andb_true_iff in Checked.
  - destruct Checked as [[[A B] D] E];apply Z.leb_le in A,B,D,E.
    assert (g'*g<=g'*(rrs_groups space-1)) by (apply Z.mul_le_mono_nonneg_l;lia).
    assert (s'*s<=s'*(rrs_subs space-1)) by (apply Z.mul_le_mono_nonneg_l;lia).
    assert (c'*c<=c'*(rrs_columns space-1)) by (apply Z.mul_le_mono_nonneg_l;lia);lia.
  - destruct Checked as [A B];specialize (IHa A);specialize (IHb B);lia.
  - destruct Checked as [A B];specialize (IHa A);apply Z.leb_le in B;apply Z.mul_le_mono_nonneg_r;lia.
  - destruct Checked as [A B];specialize (IHa A);apply Z.ltb_lt in B;apply Z.div_le_mono;lia.
  - destruct Checked as [A B];apply Z.ltb_lt in B;pose proof (Z.mod_pos_bound (rr_index_eval a g s c) d);lia.
Qed.

Lemma rr_split_part : forall d a,0<d->0<=a->a=d*rr_high d a+rr_low d a /\ 0<=rr_low d a /\ 0<=rr_high d a.
Proof.
  intros d a D A;unfold rr_high,rr_low;destruct (Z.eqb_spec (a mod d) 0) as [Whole|_];[|lia].
  pose proof (Z.div_mod a d ltac:(lia));pose proof (Z.div_pos a d);lia.
Qed.
Lemma rr_split_eval : forall space d e high low g s c,rr_in_space space g s c->0<d->rr_index_nonnegativeb e=true->
  rr_split space d e=Some (high,low)->
  rr_index_eval high g s c=rr_index_eval e g s c/d /\ rr_index_eval low g s c=rr_index_eval e g s c mod d.
Proof.
  intros space d e high low g s c Space D Checked Split;destruct e as [g' s' c' k| | | |];try discriminate;cbn [rr_split] in Split.
  destruct (rr_index_upper space _ <? d) eqn:Bound;[|discriminate];apply Z.ltb_lt in Bound;injection Split as <- <-.
  cbn [rr_index_nonnegativeb] in Checked;repeat rewrite andb_true_iff in Checked;destruct Checked as [[[A B] C] K].
  apply Z.leb_le in A,B,C,K.
  destruct (rr_split_part d g' D A) as [EG [LG _]],(rr_split_part d s' D B) as [ES [LS _]],(rr_split_part d c' D C) as [EC [LC _]].
  pose proof (Z.div_mod k d ltac:(lia)) as EK;pose proof (Z.mod_pos_bound k d D) as LK.
  set (low:=RrLinear (rr_low d g') (rr_low d s') (rr_low d c') (k mod d)) in *.
  assert (Low:rr_index_nonnegativeb low=true).
  { unfold low;cbn;repeat rewrite andb_true_iff;repeat split;apply Z.leb_le;lia. }
  pose proof (rr_index_nonnegative _ _ _ _ _ Space Low) as Floor;pose proof (rr_index_bounded _ _ _ _ _ Space Low) as Top.
  assert (Whole:rr_index_eval (RrLinear g' s' c' k) g s c=
    d*rr_index_eval (RrLinear (rr_high d g') (rr_high d s') (rr_high d c') (k/d)) g s c+rr_index_eval low g s c).
  { unfold low;cbn [rr_index_eval];rewrite EG at 1;rewrite ES at 1;rewrite EC at 1;rewrite EK at 1;ring. }
  split;[apply Z.div_unique with (rr_index_eval low g s c);[left;lia|exact Whole]|].
  apply Z.mod_unique with (rr_index_eval (RrLinear (rr_high d g') (rr_high d s') (rr_high d c') (k/d)) g s c);[left;lia|exact Whole].
Qed.
Lemma rr_quotient_eval : forall space e d g s c,rr_in_space space g s c->0<d->rr_index_nonnegativeb e=true->
  rr_index_eval (rr_quotient space e d) g s c=rr_index_eval e g s c/d.
Proof.
  intros space e d g s c Space D Checked;unfold rr_quotient;destruct (rr_split space d e) as [[high low]|] eqn:Split;[|reflexivity].
  apply (rr_split_eval _ _ _ _ _ _ _ _ Space D Checked Split).
Qed.
Lemma rr_remainder_eval : forall space e d g s c,rr_in_space space g s c->0<d->rr_index_nonnegativeb e=true->
  rr_index_eval (rr_remainder space e d) g s c=rr_index_eval e g s c mod d.
Proof.
  intros space e d g s c Space D Checked;unfold rr_remainder;destruct (rr_split space d e) as [[high low]|] eqn:Split;[|reflexivity].
  apply (rr_split_eval _ _ _ _ _ _ _ _ Space D Checked Split).
Qed.

(** A form keeps its value in the row space. *)
Theorem rr_to_row_eval : forall subs e row_form g s c,0<=s<subs->rr_to_row subs e=Some row_form->
  rr_index_eval row_form (subs*g+s) 0 c=rr_index_eval e g s c.
Proof.
  intros subs e;induction e as [g' s' c' k|a IHa b IHb|a IHa m|a IHa d|a IHa d];intros row_form g s c Sub Moved;cbn [rr_to_row] in Moved.
  - destruct (Z.eqb_spec subs 1) as [->|_].
    + injection Moved as <-;assert (s=0) by lia;subst s;cbn [rr_index_eval];ring.
    + destruct (Z.eqb_spec g' (subs*s')) as [->|];[|discriminate];injection Moved as <-;cbn [rr_index_eval];ring.
  - destruct (rr_to_row subs a);[|discriminate];destruct (rr_to_row subs b);[|discriminate];injection Moved as <-.
    rewrite rr_plus_eval,(IHa _ g s c Sub eq_refl),(IHb _ g s c Sub eq_refl);reflexivity.
  - destruct (rr_to_row subs a);[|discriminate];injection Moved as <-;rewrite rr_times_eval,(IHa _ g s c Sub eq_refl);reflexivity.
  - destruct (rr_to_row subs a);[|discriminate];injection Moved as <-;cbn;rewrite (IHa _ g s c Sub eq_refl);reflexivity.
  - destruct (rr_to_row subs a);[|discriminate];injection Moved as <-;cbn;rewrite (IHa _ g s c Sub eq_refl);reflexivity.
Qed.

Lemma rr_row_only : forall e g s c c',rr_index_uses_column e=false->rr_index_eval e g s c=rr_index_eval e g s c'.
Proof.
  intros e g s c c';induction e as [g' s' k' k|a IHa b IHb|a IHa m|a IHa d|a IHa d];cbn;intros Row.
  - apply negb_false_iff,Z.eqb_eq in Row;subst;ring.
  - apply orb_false_iff in Row as [A B];rewrite IHa,IHb by assumption;reflexivity.
  - rewrite IHa by exact Row;reflexivity.
  - rewrite IHa by exact Row;reflexivity.
  - rewrite IHa by exact Row;reflexivity.
Qed.

(** A 4-word access: the address of column [c] is a multiple of four when [c]
    is, and the next three words belong to the next three columns. *)
Lemma rr_multiple4_eval : forall e g s c,rr_multiple4b e=true->(rr_index_eval e g s c) mod 4=0 /\
  forall c',rr_index_eval e g s c'=rr_index_eval e g s c.
Proof.
  assert (Four:forall x,x mod 4=0->exists q,x=4*q) by (intros x E;exists (x/4);pose proof (Z.div_mod x 4);lia).
  intros e;induction e as [g' s' c0 k|a IHa b IHb|a IHa m|a IHa d|a IHa d];intros g s c Checked;cbn in Checked;try discriminate;
    repeat rewrite andb_true_iff in Checked.
  - destruct Checked as [[[A B] C] K];apply Z.eqb_eq in A,B,C,K;subst c0.
    destruct (Four _ A) as [qa ->],(Four _ B) as [qb ->],(Four _ K) as [qk ->];cbn [rr_index_eval].
    split;[apply Z.mod_divide;[lia|exists (qa*g+qb*s+qk);ring]|intros;ring].
  - destruct Checked as [A B];destruct (IHa g s c A) as [MA CA],(IHb g s c B) as [MB CB];cbn [rr_index_eval].
    destruct (Four _ MA) as [qa Ea],(Four _ MB) as [qb Eb];split;[rewrite Ea,Eb;apply Z.mod_divide;[lia|exists (qa+qb);ring]|].
    intros c';rewrite CA,CB;reflexivity.
  - destruct Checked as [Row Scale];apply negb_true_iff in Row;cbn [rr_index_eval];split;[|intros c';f_equal;apply rr_row_only;exact Row].
    apply orb_true_iff in Scale as [M|A];[apply Z.eqb_eq in M;destruct (Four _ M) as [q ->]|destruct (IHa g s c A) as [MA _];destruct (Four _ MA) as [q Eq];rewrite Eq];
      apply Z.mod_divide;[lia|eexists (rr_index_eval a g s c*q);ring|lia|exists (q*m);ring].
Qed.
Theorem rr_quad_words : forall e g s c lane,rr_quadb e=true->c mod 4=0->
  (rr_index_eval e g s c) mod 4=0 /\ rr_index_eval e g s (c+lane)=rr_index_eval e g s c+lane.
Proof.
  assert (Four:forall x,x mod 4=0->exists q,x=4*q) by (intros x E;exists (x/4);pose proof (Z.div_mod x 4);lia).
  intros e;induction e as [g' s' c0 k|a IHa b IHb|a IHa m|a IHa d|a IHa d];intros g s c lane Checked Column;cbn in Checked;try discriminate.
  - repeat rewrite andb_true_iff in Checked;destruct Checked as [[[A B] C] K];apply Z.eqb_eq in A,B,C,K;subst c0.
    destruct (Four _ A) as [qa ->],(Four _ B) as [qb ->],(Four _ K) as [qk ->],(Four _ Column) as [qc ->];cbn [rr_index_eval].
    split;[apply Z.mod_divide;[lia|exists (qa*g+qb*s+qc+qk);ring]|ring].
  - cbn [rr_index_eval];apply orb_true_iff in Checked as [Both|Both];apply andb_true_iff in Both as [A B].
    + destruct (IHa g s c lane A Column) as [MA SA],(rr_multiple4_eval b g s c B) as [MB CB].
      destruct (Four _ MA) as [qa Ea],(Four _ MB) as [qb Eb];rewrite SA,(CB (c+lane));split;[rewrite Ea,Eb;apply Z.mod_divide;[lia|exists (qa+qb);ring]|ring].
    + destruct (IHb g s c lane B Column) as [MB SB],(rr_multiple4_eval a g s c A) as [MA CA].
      destruct (Four _ MA) as [qa Ea],(Four _ MB) as [qb Eb];rewrite SB,(CA (c+lane));split;[rewrite Ea,Eb;apply Z.mod_divide;[lia|exists (qa+qb);ring]|ring].
Qed.

(** An accepted caller load stays inside its buffer. *)
Theorem rr_load_inbounds : forall columns rows buffer words index row column,
  rr_load_inboundsb columns rows (buffer,words,index)=true->0<=row<rows->0<=column<columns->
  0<=rr_index_eval index row 0 column<words.
Proof.
  intros columns rows buffer words index row column Checked Row Column;unfold rr_load_inboundsb in Checked;cbn [fst snd] in Checked.
  apply andb_true_iff in Checked as [Positive Bound];apply Z.ltb_lt in Bound.
  assert (Space:rr_in_space {|rrs_groups:=rows;rrs_subs:=1;rrs_columns:=columns|} row 0 column) by (unfold rr_in_space;cbn;lia).
  pose proof (rr_index_nonnegative _ _ _ _ _ Space Positive);pose proof (rr_index_bounded _ _ _ _ _ Space Positive);lia.
Qed.
