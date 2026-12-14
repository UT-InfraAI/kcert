(** * Bridge from the ordered-tile-sync headline to the source output form of
    [core/OrderedTileGemmRefinement.v] (KCert #1649 Phase 1).

    [source_api_ordered_tile_gemm_refinement] (core) states the source's final
    caller memory as
      [subgroup_output_memory memory (view_allocation output_view) allocation
         (warp_fold_reference_cells
            (fun index => encode_integer (config_byte_order cfg) Store32
               (gt_output s A B kact (index / gt_columns s) (index mod gt_columns s)))
            (seq 0 (rows * gt_columns s)) (allocation_cells allocation))]
    with [memory := listed_memory entries] and
    [A := tc_view_words cfg context memory aview],
    [B := tc_view_words cfg context memory bview].
    Forms cannot import core, so this file proves, over the spec/analyses
    definitions core uses:
    - [ots_view_load_word]: the source's load word [tc_load_word] of a flat
      readable initialized FP32 view is the headline's [word_raw cfg (word_bytes ..)];
    - [ots_gt_output_ext]: [gt_output] reads [A] only at [gt_a_index s r k] and
      [B] only at [gt_b_index s r k c], [k < kact];
    - [ots_reference_cells]: [warp_fold_reference_cells] over [seq 0 n] is the
      cell map with the payload's bytes in [[0, 4n)] and the old cells outside;
    - [ots_output_memory_form]: a final memory whose headers are the initial
      ones, which keeps every non-output caller cell, keeps every output cell
      outside [[0, 4n)], and holds [payload g] at every word [g < n], has the
      caller result [subgroup_output_memory (listed_memory caller) out alloc
      (warp_fold_reference_cells payload (seq 0 n) (allocation_cells alloc))].
    Nothing here depends on the candidate body. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory FloatingBits.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref FiniteMemory MemoryEquivalence AddressBinding
  LaunchContext NormalizedInvocation OrderedTileGemm OrderedTileConv.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Analyses.phases Require Import PhaseRun WordMemory WordCells ViewAccess.
From Kcert.Analyses.integer Require Import I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldLaunch.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry.
From Kcert.Analyses.ordered_conv Require Import ConvShape.
From Kcert.Analyses.tf32mma Require Import Tf32SourceIteration Tf32SourceValues.
From Kcert.Forms.ordered_tile_sync Require Import OtsEpGraph OtsNormalized OtsLayout OtsPhaseSteps OtsEpRun OtsPrologue OtsCandidate.
Import ListNotations.
Open Scope Z_scope.

(** ** Source load words *)
Lemma ots_view_load_word : forall cfg context memory view extent allocation index,
  view_facts Index64 cfg memory view extent allocation -> allocation_readable allocation = true ->
  config_alignment cfg Store32 = 4 -> 4 * extent < 2^63 -> initialized_bytes allocation 0 (4 * extent) ->
  0 <= index < extent ->
  tc_load_word cfg context memory view index = word_raw cfg (word_bytes allocation index).
Proof.
  intros cfg context memory view extent allocation index Facts Readable Alignment Extent Initialized Range.
  assert (Half : scalar_half Index64 Index = 2^63) by reflexivity.
  destruct (view_facts_ready Index64 cfg memory view extent allocation (execution_access_context context) ReadAccess
    Facts Readable Alignment ltac:(rewrite Half; exact Extent)) as [actual [Ready _]].
  assert (Same : actual = allocation).
  { pose proof (ready_found _ _ _ _ _ _ _ _ Ready) as F; destruct Facts as [F' _]; rewrite F' in F; injection F as ->; reflexivity. }
  subst actual.
  destruct (initialized_words memory (view_allocation view) allocation extent index (proj1 Facts) Initialized Range)
    as [allocation' [Found' Read]].
  rewrite (proj1 Facts) in Found'; injection Found' as <-.
  unfold tc_load_word, eval_runtime_memref_load.
  rewrite (flat_traced_load Index64 cfg _ memory view extent allocation index _ Ready Range Read).
  reflexivity.
Qed.

Corollary ots_view_words : forall cfg context memory view extent allocation (i : nat),
  view_facts Index64 cfg memory view extent allocation -> allocation_readable allocation = true ->
  config_alignment cfg Store32 = 4 -> 4 * extent < 2^63 -> initialized_bytes allocation 0 (4 * extent) ->
  Z.of_nat i < extent ->
  tc_view_words cfg context memory view i = word_raw cfg (word_bytes allocation (Z.of_nat i)).
Proof. intros; unfold tc_view_words; eapply ots_view_load_word; eauto; lia. Qed.

(** ** Outputs read only their row of [A] and column of [B] *)
Lemma ots_fold_left_ext : forall (f g : Z -> nat -> Z) (l : list nat) acc,
  (forall acc k, In k l -> f acc k = g acc k) -> fold_left f l acc = fold_left g l acc.
Proof.
  intros f g l; induction l as [|k l IH]; intros acc Same; cbn; [reflexivity|].
  rewrite Same by (left; reflexivity); apply IH; intros; apply Same; right; assumption.
Qed.

Lemma ots_gt_output_ext : forall s (A A' B B' : nat -> Z) kact r c,
  (forall k, (k < kact)%nat -> A (gt_a_index s r k) = A' (gt_a_index s r k)) ->
  (forall k, (k < kact)%nat -> B (gt_b_index s r k c) = B' (gt_b_index s r k c)) ->
  gt_output s A B kact r c = gt_output s A' B' kact r c.
Proof.
  intros s A A' B B' kact r c SameA SameB.
  unfold gt_output, gt_chain; destruct (gt_keepb _ _ _); [|reflexivity].
  apply ots_fold_left_ext; intros acc k Inside; apply in_seq in Inside.
  rewrite SameA, SameB by lia; reflexivity.
Qed.

Lemma ots_a_row_bound : forall plan r k, ots_layout_ok plan -> (r < gt_rows_cap (ots_shape plan))%nat -> (k < gt_pitch (ots_shape plan))%nat ->
  (gt_a_index (ots_shape plan) r k < ots_a_words plan)%nat.
Proof.
  intros plan r k Layout Row K; unfold ots_layout_ok in Layout; unfold ots_a_words; destruct (ots_conv plan) as [cs|].
  - pose proof (ocs_oc _ (oco_facts _ _ Layout)) as Channels; pose proof (oco_shape _ _ Layout) as Shape.
    assert (Ops : gt_operands (ots_shape plan) = oc_layout cs) by (rewrite Shape; reflexivity).
    assert (Pitch : gt_pitch (ots_shape plan) = oc_terms cs) by (rewrite Shape; reflexivity).
    unfold gt_a_index; rewrite Ops, Pitch in *; cbn [oc_layout gt_a_transposed gt_a_batched gt_a_batch_stride gt_batch_rows].
    rewrite Nat.mul_0_r; apply gt_mixed; [apply Nat.mod_upper_bound; lia | exact K].
  - rewrite (ots_gemm_a_index _ _ r k Layout); apply gt_mixed; assumption.
Qed.

(** ** Reference cells *)
Lemma ots_rev_seq_succ : forall n, rev (seq 0 (S n)) = n :: rev (seq 0 n).
Proof. intros n; rewrite seq_S, rev_app_distr; reflexivity. Qed.

Lemma ots_reference_cells_rev : forall (payload : nat -> list Z) n cells address,
  (forall g, (g < n)%nat -> length (payload g) = 4%nat) ->
  warp_fold_reference_cells payload (rev (seq 0 n)) cells address =
    if (0 <=? address) && (address <? 4 * Z.of_nat n)
    then nth_error (payload (Z.to_nat (address / 4))) (Z.to_nat (address mod 4)) else cells address.
Proof.
  intros payload n cells address; induction n as [|n IH]; intros Length.
  - cbn [rev seq warp_fold_reference_cells].
    replace ((0 <=? address) && (address <? 4 * Z.of_nat 0)) with false; [reflexivity|].
    symmetry; apply Bool.andb_false_iff; destruct (Z.leb_spec 0 address);
      [right; apply Z.ltb_ge; lia | left; reflexivity].
  - rewrite ots_rev_seq_succ; cbn [warp_fold_reference_cells].
    unfold write_bytes at 1; rewrite (Length n) by lia; change (Z.of_nat 4) with 4.
    rewrite IH by (intros; apply Length; lia); rewrite Nat2Z.inj_succ.
    destruct (Z.leb_spec (4 * Z.of_nat n) address), (Z.ltb_spec address (4 * Z.of_nat n + 4)),
      (Z.leb_spec 0 address), (Z.ltb_spec address (4 * Z.succ (Z.of_nat n))), (Z.ltb_spec address (4 * Z.of_nat n));
      cbn [andb]; try (exfalso; lia); try reflexivity.
    all: assert (D : address / 4 = Z.of_nat n) by (symmetry; apply Z.div_unique with (r := address - 4 * Z.of_nat n); lia);
      rewrite D, Nat2Z.id, (Z.mod_eq address 4) by lia; rewrite D; reflexivity.
Qed.

Lemma ots_reference_cells : forall (payload : nat -> list Z) n cells address,
  (forall g, (g < n)%nat -> length (payload g) = 4%nat) ->
  warp_fold_reference_cells payload (seq 0 n) cells address =
    if (0 <=? address) && (address <? 4 * Z.of_nat n)
    then nth_error (payload (Z.to_nat (address / 4))) (Z.to_nat (address mod 4)) else cells address.
Proof.
  intros payload n cells address Length.
  rewrite <- ots_reference_cells_rev by exact Length.
  assert (Perm : forall l : list nat, (forall g, In g l -> (g < n)%nat) ->
    forall cells address, warp_fold_reference_cells payload l cells address =
      warp_fold_reference_cells (fun g => if Nat.ltb g n then payload g else [0;0;0;0]) l cells address).
  { induction l as [|h l IHl]; intros Inside cells' address'; cbn [warp_fold_reference_cells]; [reflexivity|].
    replace (Nat.ltb h n) with true by (symmetry; apply Nat.ltb_lt; apply Inside; left; reflexivity).
    apply warp_fold_write_cells_equiv; intros; apply IHl; intros; apply Inside; right; assumption. }
  rewrite !Perm by (intros g Inside; first [apply in_seq in Inside | apply in_rev, in_seq in Inside]; lia).
  apply warp_fold_reference_cells_permutation; [|apply Permutation.Permutation_rev].
  intros g; destruct (Nat.ltb g n) eqn:B; [apply Length; apply Nat.ltb_lt; exact B | reflexivity].
Qed.

(** ** Caller identities *)
Lemma ots_caller_listed : forall (entries : list allocation_entry) id,
  existsb (fun entry => Nat.eqb id (entry_identity entry)) entries = true <-> listed_memory entries id <> None.
Proof.
  induction entries as [|entry entries IH]; intros id; unfold listed_memory; cbn.
  - split; [discriminate | intros H; exfalso; apply H; reflexivity].
  - destruct (Nat.eqb id (entry_identity entry)); cbn; [split; [discriminate | reflexivity] | apply IH].
Qed.

(** ** The output memory form *)
Section Form.
Variable input : normalized_invocation_input.
Local Notation caller := (input_caller input).
Variables (initial final : byte_memory) (out : nat) (alloc : byte_allocation) (n : nat) (payload : nat -> list Z).
Hypothesis kept : forall id allocation, listed_memory caller id = Some allocation -> initial id = Some allocation.
Hypothesis found : listed_memory caller out = Some alloc.
Hypothesis headers : memory_headers_equal initial final.
Hypothesis untouched : forall id offset, id <> out -> listed_memory caller id <> None ->
  phase_cell final id offset = phase_cell initial id offset.
Hypothesis outside : forall offset, (offset < 0 \/ 4 * Z.of_nat n <= offset) ->
  phase_cell final out offset = phase_cell initial out offset.
Hypothesis words : forall g, (g < n)%nat -> word_at final out (Z.of_nat g) (payload g).

Lemma ots_payload_length : forall g, (g < n)%nat -> length (payload g) = 4%nat.
Proof. intros g G; destruct (word_at_cells _ _ _ _ (words g G)) as [_ [L _]]; exact L. Qed.

Theorem ots_output_memory_form :
  byte_memory_equiv (caller_result input final)
    (subgroup_output_memory (listed_memory caller) out alloc
      (warp_fold_reference_cells payload (seq 0 n) (allocation_cells alloc))).
Proof.
  apply cells_byte_memory_equiv.
  - intros id; unfold caller_result, subgroup_output_memory.
    destruct (existsb _ caller) eqn:Caller.
    + apply ots_caller_listed in Caller.
      destruct (listed_memory caller id) as [a|] eqn:Listed; [|contradiction].
      rewrite <- (headers id), (kept id a Listed).
      destruct (Nat.eq_dec id out) as [->|Other].
      * rewrite replace_allocation_same; rewrite found in Listed; injection Listed as ->; reflexivity.
      * rewrite replace_allocation_other by exact Other; rewrite Listed; reflexivity.
    + assert (None_id : listed_memory caller id = None).
      { destruct (listed_memory caller id) eqn:L; [|reflexivity].
        exfalso; assert (Ex : existsb (fun entry => Nat.eqb id (entry_identity entry)) caller = true)
          by (apply ots_caller_listed; rewrite L; discriminate); congruence. }
      assert (Other : id <> out) by (intros ->; congruence).
      rewrite replace_allocation_other by exact Other; rewrite None_id; reflexivity.
  - intros id offset.
    assert (Cell : forall memory, phase_cell (caller_result input memory) id offset =
      if existsb (fun entry => Nat.eqb id (entry_identity entry)) caller then phase_cell memory id offset else None)
      by (intros memory; unfold phase_cell, caller_result; destruct (existsb _ _); reflexivity).
    rewrite Cell; unfold subgroup_output_memory.
    destruct (existsb _ caller) eqn:Caller.
    + apply ots_caller_listed in Caller.
      destruct (listed_memory caller id) as [a|] eqn:Listed; [|contradiction].
      destruct (Nat.eq_dec id out) as [->|Other].
      * unfold phase_cell at 2; rewrite replace_allocation_same; cbn [allocation_cells with_cells].
        rewrite ots_reference_cells by exact ots_payload_length.
        destruct ((0 <=? offset) && (offset <? 4 * Z.of_nat n)) eqn:Inside.
        -- apply Bool.andb_true_iff in Inside as [L U]; apply Z.leb_le in L; apply Z.ltb_lt in U.
           set (g := Z.to_nat (offset / 4)); set (j := Z.to_nat (offset mod 4)).
           assert (G : (g < n)%nat) by (unfold g; apply Nat2Z.inj_lt; rewrite Z2Nat.id by (apply Z.div_pos; lia);
             apply Z.div_lt_upper_bound; lia).
           assert (J : (j < 4)%nat) by (unfold j; pose proof (Z.mod_pos_bound offset 4); lia).
           destruct (word_at_cells _ _ _ _ (words g G)) as [_ [_ [_ Cells]]].
           replace offset with (4 * Z.of_nat g + Z.of_nat j) at 1
             by (unfold g, j; rewrite !Z2Nat.id by (try apply Z.div_pos; try apply Z.mod_pos_bound; lia); symmetry; apply Z.div_mod; lia).
           exact (Cells j J).
        -- rewrite outside by (rewrite Bool.andb_false_iff, Z.leb_gt, Z.ltb_ge in Inside; lia).
           unfold phase_cell; rewrite (kept out alloc found); reflexivity.
      * unfold phase_cell at 2; rewrite replace_allocation_other by exact Other.
        rewrite untouched by (try exact Other; rewrite Listed; discriminate).
        unfold phase_cell; rewrite (kept id a Listed), Listed; reflexivity.
    + assert (None_id : listed_memory caller id = None).
      { destruct (listed_memory caller id) eqn:L; [|reflexivity].
        exfalso; assert (Ex : existsb (fun entry => Nat.eqb id (entry_identity entry)) caller = true)
          by (apply ots_caller_listed; rewrite L; discriminate); congruence. }
      assert (Other : id <> out) by (intros ->; congruence).
      unfold phase_cell; rewrite replace_allocation_other by exact Other; rewrite None_id; reflexivity.
Qed.
End Form.

(** ** The epilogue over a word view
    [ots_ep_apply plan D r val] is the epilogue word of output row [r] with
    the epilogue view read as the word function [D]; the headline's
    [ots_ep_out] is it at the view's byte words. *)
Definition ots_ep_apply (plan : ots_plan) (D : nat -> Z) (r : nat) (val : Z) : Z :=
  match ots_ep_on plan with
  | None => val
  | Some (ep, cs) => ote_word ep val (D (r mod oc_out_channels cs)%nat)
  end.

Lemma ots_ep_out_apply : forall plan cfg D_bytes r val,
  ots_ep_out plan cfg D_bytes r val = ots_ep_apply plan (fun i => word_raw cfg (D_bytes i)) r val.
Proof. intros; reflexivity. Qed.

(** ** The headline's conclusions in core's output form
    [A_raw]/[B_raw] are the headline's operand words; the output memory is the
    one [source_api_ordered_tile_gemm_refinement] states for the source, with
    the source's own load words [tc_view_words cfg context (listed_memory caller) _]. *)
Theorem ots_core_output_form : forall cfg context (input : normalized_invocation_input) (initial final : byte_memory) plan
  (va vb vc vd : memref_descriptor) (alloc_a alloc_b alloc_c alloc_d : byte_allocation) a_extent b_extent d_extent (rows kact : nat),
  let s := ots_shape plan in
  let caller := input_caller input in
  let N := gt_columns s in
  let A_raw := fun i : nat => word_raw cfg (word_bytes alloc_a (Z.of_nat i)) in
  let B_raw := fun i : nat => word_raw cfg (word_bytes alloc_b (Z.of_nat (ots_b_phys plan i))) in
  let D_bytes := fun i : nat => word_bytes alloc_d (Z.of_nat i) in
  ots_layout_ok plan -> ots_count_ok plan kact ->
  (rows <= gt_rows_cap s)%nat -> (kact <= gt_pitch s)%nat ->
  Z.of_nat (ots_a_words plan) <= a_extent -> Z.of_nat (ots_b_size plan kact) <= b_extent ->
  config_alignment cfg Store32 = 4 -> 4 * a_extent < 2^63 -> 4 * b_extent < 2^63 ->
  view_facts Index64 cfg (listed_memory caller) va a_extent alloc_a -> allocation_readable alloc_a = true ->
  initialized_bytes alloc_a 0 (4 * a_extent) ->
  view_facts Index64 cfg (listed_memory caller) vb b_extent alloc_b -> allocation_readable alloc_b = true ->
  initialized_bytes alloc_b 0 (4 * b_extent) ->
  Z.of_nat (ots_d_words plan) <= d_extent -> 4 * d_extent < 2^63 ->
  (ots_ep_on plan <> None -> view_facts Index64 cfg (listed_memory caller) vd d_extent alloc_d) ->
  (ots_ep_on plan <> None -> allocation_readable alloc_d = true) ->
  (ots_ep_on plan <> None -> initialized_bytes alloc_d 0 (4 * d_extent)) ->
  listed_memory caller (view_allocation vc) = Some alloc_c ->
  (forall id allocation, listed_memory caller id = Some allocation -> initial id = Some allocation) ->
  memory_headers_equal initial final ->
  (forall r c, (r < rows)%nat -> (c < N)%nat ->
     word_at final (view_allocation vc) (Z.of_nat (r * N + c)) (flat_store_bytes cfg (ots_ep_out plan cfg D_bytes r (gt_output s A_raw B_raw kact r c)))) ->
  (forall id offset, id <> view_allocation vc -> listed_memory caller id <> None ->
     phase_cell final id offset = phase_cell initial id offset) ->
  (forall offset, (offset < 0 \/ 4 * Z.of_nat (rows * N) <= offset) ->
     phase_cell final (view_allocation vc) offset = phase_cell initial (view_allocation vc) offset) ->
  byte_memory_equiv (caller_result input final)
    (subgroup_output_memory (listed_memory caller) (view_allocation vc) alloc_c
      (warp_fold_reference_cells (fun index => encode_integer (config_byte_order cfg) Store32
         (ots_ep_apply plan (tc_view_words cfg context (listed_memory caller) vd) (index / N)
           (gt_output s (tc_view_words cfg context (listed_memory caller) va) (ots_b_operand plan (tc_view_words cfg context (listed_memory caller) vb))
              kact (index / N) (index mod N))))
         (seq 0 (rows * N)) (allocation_cells alloc_c))).
Proof.
  intros cfg context input initial final plan va vb vc vd alloc_a alloc_b alloc_c alloc_d a_extent b_extent d_extent rows kact s caller N A_raw B_raw D_bytes
    Ops Counted Rows Count AExtent BExtent Alignment ABound BBound AFacts AReadable AInit BFacts BReadable BInit
    DExtent DBound DFacts DReadable DInit Found Kept Headers
    Words Untouched Outside.
  apply (ots_output_memory_form input initial final (view_allocation vc) alloc_c (rows * N)); try assumption.
  - intros g G.
    assert (Positive : (0 < N)%nat) by (destruct (Nat.eq_dec N 0) as [E|E]; [rewrite E, Nat.mul_0_r in G; lia | lia]).
    set (r := (g / N)%nat); set (c := (g mod N)%nat).
    assert (R : (r < rows)%nat) by (unfold r; apply Nat.Div0.div_lt_upper_bound; lia).
    assert (C : (c < N)%nat) by (unfold c; apply Nat.mod_upper_bound; lia).
    assert (Split : g = (r * N + c)%nat) by (unfold r, c; rewrite Nat.mul_comm; apply Nat.div_mod_eq).
    rewrite Split at 1.
    replace (encode_integer (config_byte_order cfg) Store32 _) with (flat_store_bytes cfg (ots_ep_out plan cfg D_bytes r (gt_output s A_raw B_raw kact r c)));
      [exact (Words r c R C)|].
    unfold flat_store_bytes; f_equal; rewrite ots_ep_out_apply; unfold ots_ep_apply.
    assert (Same : gt_output s A_raw B_raw kact r c =
      gt_output s (tc_view_words cfg context (listed_memory caller) va) (ots_b_operand plan (tc_view_words cfg context (listed_memory caller) vb)) kact r c).
    2: { destruct (ots_ep_on plan) as [[ep cs]|] eqn:On; [|exact Same]. rewrite Same; f_equal.
         assert (On' : ots_ep_on plan <> None) by (rewrite On; discriminate).
         destruct (ots_ep_on_some plan ep cs On) as [_ [Conv _]].
         pose proof (ots_conv_channels_pos plan cs Ops Conv) as Pos.
         pose proof (Nat.mod_upper_bound r (oc_out_channels cs) ltac:(lia)) as Lt.
         pose proof (DFacts ltac:(first [discriminate | exact On'])) as DF.
         pose proof (DReadable ltac:(first [discriminate | exact On'])) as DR.
         pose proof (DInit ltac:(first [discriminate | exact On'])) as DI.
         unfold D_bytes; symmetry; apply (ots_view_words cfg context _ vd d_extent alloc_d); try assumption.
         unfold ots_d_words in DExtent; rewrite On in DExtent; lia. }
    apply ots_gt_output_ext.
    + intros k K; unfold A_raw; symmetry; apply (ots_view_words cfg context _ va a_extent alloc_a); try assumption.
      pose proof (ots_a_row_bound plan r k Ops ltac:(fold s; lia) ltac:(fold s; lia)) as Bound; fold s in Bound; lia.
    + intros k K; unfold B_raw, ots_b_operand; symmetry; apply (ots_view_words cfg context _ vb b_extent alloc_b); try assumption.
      pose proof (ots_b_phys_bound plan Ops kact _ (ots_b_index_bound plan Ops kact r k c Counted ltac:(fold s; lia) K C)) as Bound; fold s in Bound; lia.
Qed.
