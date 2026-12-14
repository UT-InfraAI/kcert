(** Full tiles plus a static tail and a guarded uniform tile loop visit the
    same ordered tile list for every lane. The step may be any FP32 program. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
Import ListNotations.
Open Scope nat_scope.
Definition source_lane_tiles full tail_lanes lane:=seq 0 full++if lane<?tail_lanes then[full]else[].
Definition guarded_lane_tiles full tail_lanes lane:=
 filter(fun tile=>1024*tile+32*lane+31<?1024*full+32*tail_lanes)
 (seq 0(full+if tail_lanes=?0 then 0 else 1)).
Lemma filter_true_on_members:forall A(predicate:A->bool)items,
 (forall item,In item items->predicate item=true)->filter predicate items=items.
Proof.
 intros A predicate items;induction items as[|head rest IH];intros All;cbn;[reflexivity|].
 rewrite(All head(or_introl eq_refl)),IH;[reflexivity|intros item Member;apply All;right;exact Member].
Qed.
Lemma last_guard_matches_tail_lane:forall full tail_lanes lane,
 (1024*full+32*lane+31<?1024*full+32*tail_lanes)=(lane<?tail_lanes).
Proof.
 intros;destruct(1024*full+32*lane+31<?1024*full+32*tail_lanes)eqn:Guard;
 destruct(lane<?tail_lanes)eqn:Lane;try reflexivity;
 apply Nat.ltb_lt in Guard||apply Nat.ltb_ge in Guard;
 apply Nat.ltb_lt in Lane||apply Nat.ltb_ge in Lane;lia.
Qed.
Theorem guarded_tiles_preserve_lane_order:forall full tail_lanes lane,
 lane<32->guarded_lane_tiles full tail_lanes lane=source_lane_tiles full tail_lanes lane.
Proof.
 intros full tail_lanes lane Lane;unfold guarded_lane_tiles,source_lane_tiles.
 assert(FullTiles:filter(fun tile=>1024*tile+32*lane+31<?1024*full+32*tail_lanes)(seq 0 full)=seq 0 full).
 { apply filter_true_on_members;intros tile Member;apply in_seq in Member;apply Nat.ltb_lt;lia. }
 destruct(tail_lanes=?0)eqn:Empty.
 - apply Nat.eqb_eq in Empty;subst tail_lanes;rewrite !Nat.add_0_r in FullTiles|-*;replace(full+0)with full by lia;rewrite FullTiles.
   assert(EmptyGuard:(lane<?0)=false)by(apply Nat.ltb_ge;lia).
   rewrite EmptyGuard,app_nil_r;reflexivity.
 - rewrite seq_app,filter_app,FullTiles;cbn[seq filter Nat.add].
   rewrite last_guard_matches_tail_lane.
   destruct(lane<?tail_lanes);rewrite ?app_nil_r;reflexivity.
Qed.
Theorem guarded_tiles_preserve_any_ordered_carry:forall A(step:A->nat->A)initial full tail_lanes lane,
 lane<32->fold_left step(guarded_lane_tiles full tail_lanes lane)initial=
 fold_left step(source_lane_tiles full tail_lanes lane)initial.
Proof. intros;rewrite guarded_tiles_preserve_lane_order by exact H;reflexivity. Qed.

Theorem bounded_lane_index_is_exact_when_active:forall groups tile lane,
 32*tile+lane<groups->32*((32*tile+lane)mod groups)=1024*tile+32*lane.
Proof. intros;rewrite Nat.mod_small by exact H;lia. Qed.
