(** Integer ranges used by ordered tile controls and affine callbacks. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar.
From Kcert.Analyses Require Import memory.RankOneAccess.
Import ListNotations.
Open Scope Z_scope.
Lemma tile_group_quotient_bounds : forall rows span,
 0<=rows ->0<span ->0<=rows/span /\ rows/span*span<=rows /\ rows<rows/span*span+span.
Proof.
 intros rows span Rows Span.
 pose proof(Z.div_pos rows span Rows ltac:(lia)).
 pose proof(Z.div_mod rows span ltac:(lia)).
 pose proof(Z.mod_pos_bound rows span Span);nia.
Qed.
Theorem tile_controls_signed_bounds : forall iw width stride lane rows cap,
 0<width ->0<stride ->0<=lane<stride ->0<=rows<cap ->
 cap+stride<scalar_half iw Index ->width*stride<scalar_half iw Index ->
 forall z,In z[0;1;width;stride;width*stride;lane;rows;rows/(width*stride);
 rows/(width*stride)*(width*stride);lane+rows/(width*stride)*(width*stride)]->
 0<=z<scalar_half iw Index.
Proof.
 intros iw width stride lane rows cap Width Stride Lane Rows Cap Span z Member.
 destruct(tile_group_quotient_bounds rows(width*stride)ltac:(lia)ltac:(nia))as[Positive[Prefix Tail]].
 assert(Quotient:rows/(width*stride)<=rows)by nia.
 cbn in Member;repeat destruct Member as[Member|Member];try contradiction;subst z;nia.
Qed.
Theorem tile_controls_well_formed : forall iw width stride lane rows cap,
 0<width ->0<stride ->0<=lane<stride ->0<=rows<cap ->
 cap+stride<scalar_half iw Index ->width*stride<scalar_half iw Index ->
 forall z,In z[0;1;width;stride;width*stride;lane;rows;rows/(width*stride);
 rows/(width*stride)*(width*stride);lane+rows/(width*stride)*(width*stride)]->
 value_well_formed iw(Bits Index z).
Proof.
 intros iw width stride lane rows cap Width Stride Lane Rows Cap Span z Member.
 pose proof(tile_controls_signed_bounds iw width stride lane rows cap Width Stride Lane Rows Cap Span z Member).
 unfold value_well_formed;pose proof(index_half_modulus iw);lia.
Qed.
Theorem tile_affine_signed_bounds : forall iw width stride lane rows cap group offset,
 0<width ->0<stride ->0<=lane<stride ->0<=rows<cap ->
 cap+stride<scalar_half iw Index ->width*stride<scalar_half iw Index ->
 0<=group<rows/(width*stride) ->0<=offset<width ->
 (0<=lane+group*(width*stride)+offset*stride<rows) /\
 (forall z,In z[lane;group;offset;stride;width*stride;group*(width*stride);
 lane+group*(width*stride);offset*stride;lane+group*(width*stride)+offset*stride]->
 0<=z<scalar_half iw Index).
Proof.
 intros iw width stride lane rows cap group offset Width Stride Lane Rows Cap Span Group Offset.
 destruct(tile_group_quotient_bounds rows(width*stride)ltac:(lia)ltac:(nia))as[Positive[Prefix Tail]].
 assert(Last:0<=lane+group*(width*stride)+offset*stride<rows)by nia.
 split;[exact Last|];intros z Member;cbn in Member;repeat destruct Member as[Member|Member];try contradiction;subst z;nia.
Qed.
Theorem tile_affine_well_formed : forall iw width stride lane rows cap group offset,
 0<width ->0<stride ->0<=lane<stride ->0<=rows<cap ->
 cap+stride<scalar_half iw Index ->width*stride<scalar_half iw Index ->
 0<=group<rows/(width*stride) ->0<=offset<width ->
 forall z,In z[lane;group;offset;stride;width*stride;group*(width*stride);
 lane+group*(width*stride);offset*stride;lane+group*(width*stride)+offset*stride]->
 value_well_formed iw(Bits Index z).
Proof.
 intros iw width stride lane rows cap group offset Width Stride Lane Rows Cap Span Group Offset z Member.
 destruct(tile_affine_signed_bounds iw width stride lane rows cap group offset Width Stride Lane Rows Cap Span Group Offset)as[Active Bounds].
 pose proof(Bounds z Member);unfold value_well_formed;pose proof(index_half_modulus iw);lia.
Qed.
