(** Finite member-status updates retain the completed prefix and pending
    suffix. The active slot is the only source member that changes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.machine Require Import Barrier.
From Kcert.Analyses Require Import coarsen.CoarsenedCellState coarsen.CoarsenedGroupedPool coarsen.CoarsenedPoolCorrespondence collective.CollectiveThreadExecution.
Import ListNotations.

Fixpoint coarsened_replace_member index(next:barrier_thread)(members:list(option barrier_thread)):=
 match index,members with
 |O,_::following=>Some next::following
 |S n,head::following=>head::coarsened_replace_member n next following
 |_,[]=>[]end.
Lemma coarsened_replace_member_length:forall members index next,
 length(coarsened_replace_member index next members)=length members.
Proof. induction members;intros[] next;cbn;auto. Qed.
Lemma coarsened_replace_member_lookup:forall members index old next,
 nth_error members index=Some(Some old) ->nth_error(coarsened_replace_member index next members)index=Some(Some next).
Proof. induction members;intros[] old next Found;cbn in Found|-*;try discriminate;[reflexivity|eapply IHmembers;exact Found]. Qed.
Lemma coarsened_replace_member_other:forall members index next other,
 other<>index ->nth_error(coarsened_replace_member index next members)other=nth_error members other.
Proof. induction members;intros[] next[] Different;cbn;try reflexivity;try contradiction;apply IHmembers;lia. Qed.

Theorem coarsened_cell_members_update:forall factor pool index member old next,
 0<factor ->(member<Z.to_nat factor)%nat ->nth_error pool(coarsened_source_index factor index member)=Some old ->
 coarsened_cell_members factor(replace_collective(coarsened_source_index factor index member)next pool)index=
 coarsened_replace_member member next(coarsened_cell_members factor pool index).
Proof.
 intros factor pool index member old next Factor Member Found.
 apply nth_error_ext;intro slot.
 destruct(lt_dec slot(Z.to_nat factor))as[Range|Outside].
 - rewrite coarsened_cell_member_lookup by exact Range.
   destruct(Nat.eq_dec slot member)as[<-|Different].
   + rewrite(replace_collective_lookup _ _ _ _ Found).
     symmetry;apply coarsened_replace_member_lookup with(old:=old).
     rewrite coarsened_cell_member_lookup by exact Member;rewrite Found;reflexivity.
   + rewrite coarsened_replace_member_other by exact Different.
     rewrite coarsened_cell_member_lookup by exact Range.
     rewrite replace_collective_frame;[reflexivity|unfold coarsened_source_index;lia].
 - assert(Left:nth_error(coarsened_cell_members factor(replace_collective(coarsened_source_index factor index member)next pool)index)slot=None).
   { apply nth_error_None;rewrite coarsened_cell_members_length;lia. }
   rewrite Left;symmetry;apply nth_error_None;rewrite coarsened_replace_member_length,coarsened_cell_members_length;lia.
Qed.

Theorem coarsened_status_current_update:forall count cursor completed pending members old next,
 coarsened_member_status count cursor completed pending members ->(cursor<count)%nat ->
 nth_error members cursor=Some(Some old) ->
 coarsened_member_status count cursor completed
 (fun member thread=>if Nat.eqb member cursor then thread=next else pending member thread)
 (coarsened_replace_member cursor next members).
Proof.
 intros count cursor completed pending members old next[Length[Cursor Status]]Range Found.
 split;[rewrite coarsened_replace_member_length;exact Length|];split;[exact Cursor|].
 intros member Member;destruct(Nat.eq_dec member cursor)as[<-|Different].
 - exists next;split;[eapply coarsened_replace_member_lookup;exact Found|].
   rewrite Nat.ltb_irrefl,Nat.eqb_refl;reflexivity.
 - destruct(Status member Member)as[thread[Lookup State]].
   exists thread;split;[rewrite coarsened_replace_member_other by exact Different;exact Lookup|].
   rewrite(proj2(Nat.eqb_neq _ _)Different);exact State.
Qed.

Theorem coarsened_status_current_retained:forall count cursor completed pending members old next,
 coarsened_member_status count cursor completed
 (fun member thread=>if Nat.eqb member cursor then thread=old else pending member thread)members ->
 (cursor<count)%nat ->
 coarsened_member_status count cursor completed
 (fun member thread=>if Nat.eqb member cursor then thread=next else pending member thread)
 (coarsened_replace_member cursor next members).
Proof.
 intros count cursor completed pending members old next Status Range.
 destruct Status as[Length[Cursor States]].
 destruct(States cursor Range)as[thread[Lookup State]];rewrite Nat.ltb_irrefl,Nat.eqb_refl in State;subst thread.
 destruct(coarsened_status_current_update count cursor completed
 (fun member thread=>if Nat.eqb member cursor then thread=old else pending member thread)members old next
 ltac:(repeat split;assumption)Range Lookup)as[NewLength[NewCursor NewStates]].
 split;[exact NewLength|];split;[exact NewCursor|].
 intros member Member;destruct(NewStates member Member)as[thread[NewLookup NewState]].
 exists thread;split;[exact NewLookup|].
 destruct(Nat.ltb member cursor);[exact NewState|].
 destruct(Nat.eqb member cursor);exact NewState.
Qed.

Theorem coarsened_status_complete_current:forall count cursor completed pending members old next,
 coarsened_member_status count cursor completed
 (fun member thread=>if Nat.eqb member cursor then thread=old else pending member thread)members ->
 (cursor<count)%nat ->completed cursor next ->
 coarsened_member_status count(S cursor)completed pending(coarsened_replace_member cursor next members).
Proof.
 intros count cursor completed pending members old next[Length[Cursor States]]Range Complete.
 destruct(States cursor Range)as[thread[Lookup State]];rewrite Nat.ltb_irrefl,Nat.eqb_refl in State;subst thread.
 split;[rewrite coarsened_replace_member_length;exact Length|];split;[lia|].
 intros member Member;destruct(Nat.eq_dec member cursor)as[<-|Different].
 - exists next;split;[eapply coarsened_replace_member_lookup;exact Lookup|].
   rewrite(proj2(Nat.ltb_lt member(S member))ltac:(lia));exact Complete.
 - destruct(States member Member)as[thread[OldLookup OldState]].
   exists thread;split;[rewrite coarsened_replace_member_other by exact Different;exact OldLookup|].
   rewrite(proj2(Nat.eqb_neq _ _)Different)in OldState.
   destruct(lt_dec member cursor)as[Before|After].
   + rewrite(proj2(Nat.ltb_lt _ _)Before)in OldState.
     rewrite(proj2(Nat.ltb_lt member(S cursor))ltac:(lia));exact OldState.
   + rewrite(proj2(Nat.ltb_ge member cursor)ltac:(lia))in OldState.
     rewrite(proj2(Nat.ltb_ge member(S cursor))ltac:(lia));exact OldState.
Qed.

Theorem coarsened_status_selected:forall count cursor completed pending members,
 coarsened_member_status count cursor completed pending members ->(cursor<count)%nat ->
 exists thread,nth_error members cursor=Some(Some thread) /\pending cursor thread.
Proof.
 intros count cursor completed pending members[_[_ Status]]Range.
 destruct(Status cursor Range)as[thread[Found State]];rewrite Nat.ltb_irrefl in State;exists thread;auto.
Qed.

Theorem coarsened_status_all_complete:forall count completed pending members,
 coarsened_member_status count count completed pending members ->
 forall member,(member<count)%nat ->exists thread,nth_error members member=Some(Some thread) /\completed member thread.
Proof.
 intros count completed pending members[_[_ Status]]member Range.
 destruct(Status member Range)as[thread[Found State]].
 rewrite(proj2(Nat.ltb_lt _ _)Range)in State;exists thread;auto.
Qed.

Lemma coarsened_replace_member_same:forall members index old,
 nth_error members index=Some(Some old) ->coarsened_replace_member index old members=members.
Proof.
 induction members;intros[] old Found;cbn in Found|-*;try discriminate.
 - injection Found as <-;reflexivity.
 - rewrite(IHmembers _ _ Found);reflexivity.
Qed.

Theorem coarsened_status_focus:forall count cursor completed pending members old,
 coarsened_member_status count cursor completed pending members ->(cursor<count)%nat ->
 nth_error members cursor=Some(Some old) ->
 coarsened_member_status count cursor completed
 (fun member thread=>if Nat.eqb member cursor then thread=old else pending member thread)members.
Proof.
 intros count cursor completed pending members old Status Range Found.
 pose proof(coarsened_status_current_update count cursor completed pending members old old Status Range Found)as Focus.
 rewrite(coarsened_replace_member_same _ _ _ Found)in Focus;exact Focus.
Qed.
