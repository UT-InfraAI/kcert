(** Numerical refinement for the words written by the native BF16 tile. *)
From Stdlib Require Import Lists.List Sorting.Permutation Sorting.Mergesort Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget.
From Kcert.Spec.target Require Import Baseline MmaEnvelope MmaBFloatNumerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaBFloatNumerics.
From Kcert.Spec.profiles.h100_v0 Require Import MmaBFloatNumerics.
From Kcert.Analyses.ordered_gemm Require Import BFloatDotRecipe.
From Kcert.Analyses.numerics Require Import BFloatDot ReassociatedFmaChains.
Import ListNotations.
Open Scope Z_scope.

(** Row-major output indices in the order of the four registers per lane.
    Hopper repeats the same pattern for the four warps of a warpgroup. *)
Definition bfloat_mma_lane_outputs (thread : nat) : list nat :=
  let lane := (thread mod 32)%nat in
  let row := (thread / 32 * 16 + lane / 4)%nat in
  let col := (lane mod 4 * 2)%nat in
  [(row * 8 + col)%nat; (row * 8 + col + 1)%nat;
   ((row + 8) * 8 + col)%nat; ((row + 8) * 8 + col + 1)%nat].

Definition bfloat_mma_tile_outputs threads :=
  flat_map bfloat_mma_lane_outputs (seq 0 threads).

Lemma bfloat_mma_tile_outputs_perm : forall threads rows,
  (threads = 32%nat /\ rows = 16%nat) \/ (threads = 128%nat /\ rows = 64%nat) ->
  Permutation (bfloat_mma_tile_outputs threads) (seq 0 (rows * 8)).
Proof.
  intros threads rows [[-> ->]|[-> ->]].
  - replace (seq 0 (16 * 8)) with (NatSort.sort (bfloat_mma_tile_outputs 32))
      by (vm_compute; reflexivity).
    apply NatSort.Permuted_sort.
  - replace (seq 0 (64 * 8)) with (NatSort.sort (bfloat_mma_tile_outputs 128))
      by (vm_compute; reflexivity).
    apply NatSort.Permuted_sort.
Qed.

(** Four adjacent CUDA lanes share one output. The lane group strides over
    the output tile and lane zero performs the one publication per output. *)
Definition bfloat_parallel_tile_outputs slots outputs :=
  flat_map (fun slot => map (fun round => (slot + round * slots)%nat) (seq 0 (outputs / slots)))
    (seq 0 slots).

Lemma bfloat_parallel_tile_outputs_perm : forall slots outputs,
  In (slots, outputs) [(8,16)%nat; (8,128)%nat; (32,64)%nat; (32,512)%nat] ->
  Permutation (bfloat_parallel_tile_outputs slots outputs) (seq 0 outputs).
Proof.
  intros slots outputs Shape.
  destruct Shape as [E|[E|[E|[E|[]]]]]; inversion E; subst;
    match goal with
    | |- Permutation ?owned ?serial =>
        replace serial with (NatSort.sort owned) by (vm_compute; reflexivity)
    end;
    apply NatSort.Permuted_sort.
Qed.


Definition bfloat_parallel_tree schedule :=
  match schedule with
  | BFloatTree => JoinNode (JoinNode (JoinLeaf 0) (JoinLeaf 1))
                          (JoinNode (JoinLeaf 2) (JoinLeaf 3))
  | _ => JoinNode (JoinNode (JoinNode (JoinLeaf 0) (JoinLeaf 1)) (JoinLeaf 2)) (JoinLeaf 3)
  end.

Definition bfloat_parallel_word schedule lhs rhs :=
  reassociated_candidate (fun k => (k mod 4)%nat) (bfloat_parallel_tree schedule)
    (map bf16_widen_pair (combine lhs rhs)).

(** The envelope spec of the BF16 instruction of a target. The A100
    [mma.sync] and the Hopper [wgmma] premises both admit zero or normal
    operands only: both devices exceed the envelope on subnormal ones (#1648). *)
Definition bfloat_dot_mma_spec (target : baseline_target) := bf16_mma_normal_spec.

(** [spec] guards the operands of the MMA schedule only. *)
Definition bfloat_dot_cell_budget spec schedule lhs rhs : option Z :=
  match schedule with
  | BFloatMma => option_map bf16_dot_endpoint_budget (bf16_mma_tile_products_for spec lhs rhs)
  | _ => option_map (fun products =>
      reassociated_fma_limit (length products) (2^32 * mma_abs_sum products))
      (bf16_dot_fast_products lhs rhs)
  end.

Theorem bfloat_mma_tile_refines : forall native lhs rhs actual budget,
  mma_numerical_conformance bf16_mma_spec bf16_mma_k16_parameters native ->
  bfloat_dot_cell_budget bf16_mma_spec BFloatMma lhs rhs = Some budget ->
  native {| mma_left := lhs; mma_right := rhs; mma_accumulator := 0 |} actual ->
  floating_budget_equiv Binary32 budget (bf16_serial_dot lhs rhs) actual.
Proof.
  intros native lhs rhs actual budget Conforms Budget Result.
  cbn [bfloat_dot_cell_budget] in Budget.
  change (bf16_mma_tile_products_for bf16_mma_spec lhs rhs) with (bf16_mma_tile_products lhs rhs) in Budget.
  destruct (bf16_mma_tile_products lhs rhs) as [products|] eqn:Selected; [|discriminate].
  injection Budget as <-.
  pose proof (bf16_checked_mma_dot_refines native lhs rhs actual Conforms
    (fun _ _ => Result)) as Refines.
  unfold bf16_checked_mma_dot, bf16_checked_mma_budget in Refines.
  now rewrite Selected in Refines.
Qed.

Theorem bfloat_mma_normal_tile_refines : forall native lhs rhs actual budget,
  mma_numerical_conformance bf16_mma_normal_spec bf16_mma_k16_parameters native ->
  bfloat_dot_cell_budget bf16_mma_normal_spec BFloatMma lhs rhs = Some budget ->
  native {| mma_left := lhs; mma_right := rhs; mma_accumulator := 0 |} actual ->
  floating_budget_equiv Binary32 budget (bf16_serial_dot lhs rhs) actual.
Proof.
  intros native lhs rhs actual budget Conforms Budget Result.
  cbn [bfloat_dot_cell_budget] in Budget; unfold bf16_mma_tile_products_for in Budget.
  destruct (mma_guardb bf16_mma_normal_spec _ _) eqn:Guard; [|discriminate].
  eapply bfloat_mma_tile_refines; [exact (bf16_normal_conformance _ _ Conforms)| |exact (conj Guard Result)].
  cbn [bfloat_dot_cell_budget]; unfold bf16_mma_tile_products_for.
  rewrite (bf16_normal_guard _ _ Guard); exact Budget.
Qed.

Theorem bfloat_target_mma_tile_refines : forall target native lhs rhs actual budget,
  mma_numerical_conformance (bfloat_dot_mma_spec target) bf16_mma_k16_parameters native ->
  bfloat_dot_cell_budget (bfloat_dot_mma_spec target) BFloatMma lhs rhs = Some budget ->
  native {| mma_left := lhs; mma_right := rhs; mma_accumulator := 0 |} actual ->
  floating_budget_equiv Binary32 budget (bf16_serial_dot lhs rhs) actual.
Proof.
  intros target; exact bfloat_mma_normal_tile_refines.
Qed.

Theorem bfloat_parallel_tile_refines : forall spec schedule lhs rhs budget,
  schedule <> BFloatMma ->
  bfloat_dot_cell_budget spec schedule lhs rhs = Some budget ->
  floating_budget_equiv Binary32 budget (bf16_serial_dot lhs rhs)
    (bfloat_parallel_word schedule lhs rhs).
Proof.
  intros spec schedule lhs rhs budget Parallel Budget.
  assert (Leaves : Permutation (join_leaves (bfloat_parallel_tree schedule)) (seq 0 4)).
  { destruct schedule; reflexivity. }
  pose proof (bf16_checked_parallel_dot_refines lhs rhs (fun k => (k mod 4)%nat)
    4 (bfloat_parallel_tree schedule) Leaves (fun i _ => Nat.mod_upper_bound i 4 ltac:(lia))) as Refines.
  destruct schedule; [contradiction| |];
    cbn [bfloat_dot_cell_budget] in Budget;
    destruct (bf16_dot_fast_products lhs rhs) as [products|] eqn:Selected; try discriminate;
    injection Budget as <-;
    unfold bf16_checked_parallel_dot, bf16_checked_parallel_budget in Refines;
    now rewrite Selected in Refines.
Qed.

Theorem a100_bfloat_mma_candidate_refines : forall native lhs rhs actual budget,
  a100_mma_bf16_numerical_conformance native ->
  bfloat_dot_cell_budget bf16_mma_normal_spec BFloatMma lhs rhs = Some budget ->
  native {| mma_left := lhs; mma_right := rhs; mma_accumulator := 0 |} actual ->
  floating_budget_equiv Binary32 budget (bf16_serial_dot lhs rhs) actual.
Proof. exact bfloat_mma_normal_tile_refines. Qed.

Theorem h100_bfloat_wgmma_candidate_refines : forall native lhs rhs actual budget,
  h100_wgmma_bf16_numerical_conformance native ->
  bfloat_dot_cell_budget bf16_mma_normal_spec BFloatMma lhs rhs = Some budget ->
  native {| mma_left := lhs; mma_right := rhs; mma_accumulator := 0 |} actual ->
  floating_budget_equiv Binary32 budget (bf16_serial_dot lhs rhs) actual.
Proof. exact bfloat_mma_normal_tile_refines. Qed.
