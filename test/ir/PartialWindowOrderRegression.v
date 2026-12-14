From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Kcert.Analyses.tiling Require Import PartialWindowOrder.
Import ListNotations.

Example original_K_has_93_windows : partial_window_count 32 2949=93.
Proof. vm_compute;reflexivity. Qed.
Example original_last_window_is_exactly_five_iterations :
  partial_window_indices 32 2949 92=[2944;2945;2946;2947;2948].
Proof. vm_compute;reflexivity. Qed.
Example original_next_window_is_empty : partial_window_indices 32 2949 93=[].
Proof. vm_compute;reflexivity. Qed.
Example original_full_iteration_sequence_preserved :
  partial_window_prefix 32 2949 93=seq 0 2949.
Proof.
  change(partial_window_prefix 32 2949(partial_window_count 32 2949)=seq 0 2949).
  apply partial_windows_complete_exact_order;lia.
Qed.
Example padded_iteration_never_occurs :
  ~In 2949(partial_window_prefix 32 2949 93).
Proof. rewrite original_full_iteration_sequence_preserved;rewrite in_seq;lia. Qed.
Example zero_K_has_no_windows_or_updates :
  partial_window_count 32 0=0 /\ partial_window_prefix 32 0 0=[].
Proof. vm_compute;split;reflexivity. Qed.
Example singleton_tail_is_retained : partial_window_prefix 32 1 1=[0].
Proof. vm_compute;reflexivity. Qed.

(** Distinct arithmetic/effect callbacks each retain their own exact order;
    no equality between FMA and separate mul/add is asserted. *)
Theorem two_independent_callback_consumers : forall(A B:Type)
  (fma_step:A->nat->A)(muladd_step:B->nat->B)fma_seed muladd_seed,
  fold_left fma_step(partial_window_prefix 32 2949 93)fma_seed=
    fold_left fma_step(seq 0 2949)fma_seed /\
  fold_left muladd_step(partial_window_prefix 32 2949 93)muladd_seed=
    fold_left muladd_step(seq 0 2949)muladd_seed.
Proof. intros;rewrite original_full_iteration_sequence_preserved;split;reflexivity. Qed.

Example order_sensitive_callback_retains_state :
  fold_left(fun state index=>10*state+index)(partial_window_prefix 2 3 2)0=12 /\
  fold_left(fun state index=>10*state+index)[0;2;1]0=21.
Proof. vm_compute;split;reflexivity. Qed.
