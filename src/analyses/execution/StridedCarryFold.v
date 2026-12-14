(** Projection and regrouping of independent ordered carries.
    No associativity, commutativity, or floating-point law is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
Import ListNotations.
Section Carries.
Context {Tile Lane A:Type}.
Variable step:Tile->Lane->A->A.
Definition update_carries (acc:Lane->A) tile := fun lane=>step tile lane (acc lane).
Theorem independent_carry_projection : forall tiles initial lane,
 fold_left update_carries tiles initial lane =
 fold_left (fun acc tile=>step tile lane acc) tiles (initial lane).
Proof.
 induction tiles as [|tile tiles IH];intros initial lane;cbn;[reflexivity|apply IH].
Qed.
End Carries.
Section OrderedChunks.
Context {I A:Type}.
Variable step:A->I->A.
Theorem flatten_ordered_chunks : forall chunks initial,
 fold_left step (concat chunks) initial =
 fold_left (fun acc items=>fold_left step items acc) chunks initial.
Proof.
 induction chunks as [|chunk chunks IH];intros initial;cbn;[reflexivity|].
 rewrite fold_left_app;apply IH.
Qed.
End OrderedChunks.

(** Contiguous output pairs and physical lane numbering are a bijection. *)
Definition paired_output block warp member := 8*block+2*warp+member.
Theorem paired_output_coverage : forall output,
 paired_output (output/8) ((output mod 8)/2) (output mod 2)=output.
Proof.
 intros output;unfold paired_output.
 pose proof (Nat.div_mod output 8 ltac:(lia)).
 pose proof (Nat.div_mod (output mod 8) 2 ltac:(lia)).
 pose proof (Nat.div_mod output 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound output 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (output mod 8) 2 ltac:(lia)).
 lia.
Qed.
Theorem paired_output_unique : forall b w m b' w' m',
 w<4 -> m<2 -> w'<4 -> m'<2 ->
 paired_output b w m=paired_output b' w' m' -> b=b' /\ w=w' /\ m=m'.
Proof. unfold paired_output;intros;lia. Qed.
Theorem paired_physical_thread_range : forall warp lane,
 warp<4 -> lane<32 -> 32*warp+lane<128.
Proof. intros;lia. Qed.
Theorem guarded_int4_vector_bounds : forall groups tile lane,
 128*tile+4*lane<16*groups -> 128*tile+4*lane+3<16*groups.
Proof. intros;lia. Qed.
Theorem padded_group_metadata_bounds : forall groups tile lane,
 tile<(groups+7)/8 -> lane<32 -> 8*tile+lane/4<8*((groups+7)/8).
Proof.
 intros groups tile lane Tile Lane;pose proof (Nat.div_mod lane 4 ltac:(lia));lia.
Qed.
