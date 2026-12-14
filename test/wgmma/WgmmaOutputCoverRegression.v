(** A three-tile GEMM has a one-row tail.  Keep the same zero words in every
    version, so the negative case can only be distinguished by publication. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import WgmmaTf32Contraction WgmmaWideContraction.
Import ListNotations.
Open Scope nat_scope.

Local Definition shape := Build_wg_shape 129 1 32 160.
Local Definition emitted (work:list (nat*nat)) :=
  map fst (flat_map (fun uk=>wg_tile_outputs shape (ww_unit_tile shape 1 (fst uk) (snd uk))
                          (fun _ _=>0%Z)) work).
Local Definition covered work :=
  let sites:=emitted work in forallb (fun i=>existsb (Nat.eqb i) sites) (seq 0 129).

Example wp_tail_tile_covers : covered [(0,0);(1,0);(0,1)] = true.
Proof. vm_compute;reflexivity. Qed.

Example wp_skipped_tail_tile_fails :
  covered [(0,0);(1,0)] = false /\ existsb (Nat.eqb 128) (emitted [(0,0);(1,0)]) = false.
Proof. vm_compute;auto. Qed.

Local Definition no_results (_:mma_tf32_dot) (_:Z) := False.

Example no_results_respects_every_envelope p : wgmma_tf32_numerical_conformance p no_results.
Proof. intros input actual Guard Missing;contradiction. Qed.

Example no_results_fails_response : ~wgmma_tf32_native_responds no_results.
Proof.
  intros Response;set (zeros:=repeat 0%Z 8).
  assert (V:Forall (floating_raw_valid Binary32) zeros).
  { apply Forall_forall;intros raw I;apply repeat_spec in I;subst;change (0<=0<4294967296)%Z;lia. }
  destruct (Response {|mma_tf32_left:=zeros;mma_tf32_right:=zeros;mma_tf32_accumulator:=0%Z|}
    eq_refl eq_refl V V ltac:(change (0<=0<4294967296)%Z;lia)) as [raw [Missing _]];exact Missing.
Qed.
