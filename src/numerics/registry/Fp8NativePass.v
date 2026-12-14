(** Terminal, caller-conditional blockwise-scaled E4M3 native pass (#1549).
    The checked source mapper supplies the signature and output ownership.
    The budget receipt reads the admitted caller's operands and scales in
    source coordinates. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory FloatingBits FloatingValue FloatingNumericalBudget ExecutionOutcome.
From Kcert.Spec.machine Require Import Memref FiniteMemory SerialInvocation LaunchContext.
From Kcert.Spec.target Require Import Baseline MmaEnvelope MmaFp8Numerics.
From Kcert.Framework Require Import SourceApi SourceFamily SourceCatalog SourcePass.
From Kcert.Analyses.ordered_gemm Require Import Fp8BlockRecipe.
From Kcert.Forms.fp8_block Require Import Extension.
From Kcert.Analyses.numerics Require Import Fp8BlockDot.
From Kcert.Numerics.registry Require Import BFloatNativePass.
Import ListNotations.
Open Scope Z_scope.

Definition fp8_native_policy : string := "fp8-block-gemm-native/v1"%string.

Definition fp8_native_layout_registry target (session : source_session target) :=
  [fp8_block_extension target (session_selector _ session) (session_schema _ session)].

Definition fp8_native_descriptions target session :=
  source_catalog_api_descriptions target session (fp8_native_layout_registry target session).

Definition fp8_native_apply_layout target session :=
  source_catalog_api_apply target session (fp8_native_layout_registry target session).

Definition fp8_native_load target entries format view (position : nat) : option Z :=
  match eval_runtime_memref_load (source_contract_index target) (source_contract_memory target)
    (physical_access_context serial_launch_context) (listed_memory entries)
    (FloatingMemrefBinding format view) [Bits Index (Z.of_nat position)] with
  | Returned (FloatingBinding (FloatBits _ word)) => Some word
  | _ => None
  end.

(** Row [row] of a K-contiguous E4M3 operand with [k] entries per row. *)
Definition fp8_native_words target entries view k (row : nat) : option (list Z) :=
  bfloat_collect (fun position => fp8_native_load target entries Float8E4M3FN view (row * k + position))
    (seq 0 k).

Definition fp8_native_scales target entries view blocks : option (list Z) :=
  bfloat_collect (fun position => fp8_native_load target entries Binary32 view position) (seq 0 blocks).

(** The K-blocks of one output cell. *)
Definition fp8_cell_blocks blocks (lhs rhs scales : list Z) : list (list Z * list Z * Z) :=
  map (fun block =>
    (firstn fp8_block_terms (skipn (block * fp8_block_terms) lhs),
     firstn fp8_block_terms (skipn (block * fp8_block_terms) rhs),
     nth block scales 0)) (seq 0 blocks).

Definition fp8_native_arguments (values : list runtime_binding) :=
  match values with
  | [FloatingMemrefBinding Float8E4M3FN a; FloatingMemrefBinding Float8E4M3FN b;
     FloatingMemrefBinding Binary32 s; FloatingMemrefBinding Binary32 output;
     ScalarBinding (Bits Index active)] => Some (a, b, s, output, active)
  | _ => None
  end.

Lemma fp8_native_arguments_sound : forall values a b s output active,
  fp8_native_arguments values = Some (a, b, s, output, active) ->
  values = [FloatingMemrefBinding Float8E4M3FN a; FloatingMemrefBinding Float8E4M3FN b;
    FloatingMemrefBinding Binary32 s; FloatingMemrefBinding Binary32 output;
    ScalarBinding (Bits Index active)].
Proof.
  intros values a b s output active H. unfold fp8_native_arguments in H.
  repeat match type of H with
  | match ?x with _ => _ end = Some _ => destruct x; try discriminate H
  end.
  injection H as <- <- <- <- <-. reflexivity.
Qed.

Definition fp8_native_cell blocks output lhs rhs scales (cell : nat * nat) :=
  let '(row, col) := cell in
  match nth_error lhs row, nth_error rhs col with
  | Some left_words, Some right_words =>
    option_map (fun budget =>
      (view_allocation output, 4 * (view_offset output + Z.of_nat row * fp8_block_columns + Z.of_nat col), budget))
      (fp8_block_cell_budget (fp8_cell_blocks blocks left_words right_words scales))
  | _, _ => None
  end.

Definition fp8_native_output_budgets target session (layout : source_handle target session)
    values entries evidence : option (list (nat * Z * Z)) :=
  if source_api_input_check_evidence target session layout values entries evidence then
    match fp8_block_target target, fp8_native_arguments values with
    | Some rows, Some (a, b, s, output, active) =>
      match fp8_block_shape rows (source_api_native_origin target session) with
      | Some blocks =>
        if (0 <=? active) && (active <=? rows) then
          if active =? 0 then Some [] else
          let k := (blocks * fp8_block_terms)%nat in
          let rows := seq 0 (Z.to_nat active) in
          let cols := seq 0 (Z.to_nat fp8_block_columns) in
          match bfloat_collect (fp8_native_words target entries a k) rows,
                bfloat_collect (fp8_native_words target entries b k) cols,
                fp8_native_scales target entries s blocks with
          | Some lhs, Some rhs, Some scales =>
            bfloat_collect (fp8_native_cell blocks output lhs rhs scales)
              (flat_map (fun row => map (fun col => (row, col)) cols) rows)
          | _, _, _ => None
          end
        else None
      | None => None
      end
    | _, _ => None
    end
  else None.

Theorem fp8_native_cell_budget_sound : forall blocks output lhs rhs scales row col slot,
  fp8_native_cell blocks output lhs rhs scales (row, col) = Some slot ->
  exists left_words right_words budget,
    nth_error lhs row = Some left_words /\ nth_error rhs col = Some right_words /\
    fp8_block_cell_budget (fp8_cell_blocks blocks left_words right_words scales) = Some budget /\
    slot = (view_allocation output,
      4 * (view_offset output + Z.of_nat row * fp8_block_columns + Z.of_nat col), budget).
Proof.
  intros blocks output lhs rhs scales row col slot Checked.
  unfold fp8_native_cell in Checked.
  destruct (nth_error lhs row) as [left_words|] eqn:Left,
           (nth_error rhs col) as [right_words|] eqn:Right; try discriminate.
  destruct (fp8_block_cell_budget (fp8_cell_blocks blocks left_words right_words scales)) as [budget|] eqn:Budget;
    cbn in Checked; [|discriminate].
  injection Checked as <-. eauto 10.
Qed.

(** Lift the hardware relation to the addresses the checked caller
    observes: each stored word is the source's FP32 epilogue applied to the
    scalar results of the zero-seeded block instructions. *)
Definition fp8_native_caller_output target session values entries native (actual : nat -> Z -> Z) :=
  forall rows blocks a b s output active row col lhs rhs scales,
    fp8_block_target target = Some rows ->
    fp8_block_shape rows (source_api_native_origin target session) = Some blocks ->
    values = [FloatingMemrefBinding Float8E4M3FN a; FloatingMemrefBinding Float8E4M3FN b;
      FloatingMemrefBinding Binary32 s; FloatingMemrefBinding Binary32 output;
      ScalarBinding (Bits Index active)] ->
    In row (seq 0 (Z.to_nat active)) -> In col (seq 0 (Z.to_nat fp8_block_columns)) ->
    fp8_native_words target entries a (blocks * fp8_block_terms) row = Some lhs ->
    fp8_native_words target entries b (blocks * fp8_block_terms) col = Some rhs ->
    fp8_native_scales target entries s blocks = Some scales ->
    exists partials,
      Forall2 (fun block d => native (fp8_block_input block) d) (fp8_cell_blocks blocks lhs rhs scales) partials /\
      actual (view_allocation output)
        (4 * (view_offset output + Z.of_nat row * fp8_block_columns + Z.of_nat col)) =
      fp8_block_native partials (fp8_cell_blocks blocks lhs rhs scales).

Definition fp8_native_reference_at target session values entries id offset cell :=
  exists rows blocks a b s output active row col lhs rhs scales,
    fp8_block_target target = Some rows /\
    fp8_block_shape rows (source_api_native_origin target session) = Some blocks /\
    values = [FloatingMemrefBinding Float8E4M3FN a; FloatingMemrefBinding Float8E4M3FN b;
      FloatingMemrefBinding Binary32 s; FloatingMemrefBinding Binary32 output;
      ScalarBinding (Bits Index active)] /\
    In row (seq 0 (Z.to_nat active)) /\ In col (seq 0 (Z.to_nat fp8_block_columns)) /\
    fp8_native_words target entries a (blocks * fp8_block_terms) row = Some lhs /\
    fp8_native_words target entries b (blocks * fp8_block_terms) col = Some rhs /\
    fp8_native_scales target entries s blocks = Some scales /\
    cell = fp8_cell_blocks blocks lhs rhs scales /\
    id = view_allocation output /\
    offset = 4 * (view_offset output + Z.of_nat row * fp8_block_columns + Z.of_nat col).

Theorem fp8_native_receipt_refines : forall target session layout values entries evidence
    native actual slots id offset budget,
  fp8_mma_numerical_conformance e4m3_mma_spec fp8_mma_k32_parameters e4m3_mma_cap_parameters native ->
  fp8_native_output_budgets target session layout values entries evidence = Some slots ->
  fp8_native_caller_output target session values entries native actual ->
  In (id, offset, budget) slots ->
  exists cell, fp8_native_reference_at target session values entries id offset cell /\
    floating_budget_equiv Binary32 budget (fp8_block_source cell) (actual id offset).
Proof.
  intros target session layout values entries evidence native actual slots id offset budget
    Conforms Receipt Native Member.
  unfold fp8_native_output_budgets in Receipt. cbv zeta in Receipt.
  destruct (source_api_input_check_evidence _ _ _ _ _ _); [|discriminate].
  destruct (fp8_block_target target) as [rows|] eqn:Target; [|discriminate].
  destruct (fp8_native_arguments values) as [[[[[a b] s] output] active]|] eqn:Arguments; [|discriminate].
  pose proof (fp8_native_arguments_sound _ _ _ _ _ _ Arguments) as Values.
  destruct (fp8_block_shape rows _) as [blocks|] eqn:Shape; [|discriminate].
  destruct ((0 <=? active) && (active <=? rows)); [|discriminate].
  destruct (active =? 0).
  { injection Receipt as <-; contradiction. }
  destruct (bfloat_collect (fp8_native_words target entries a _) _) as [lefts|] eqn:Lefts; [|discriminate].
  destruct (bfloat_collect (fp8_native_words target entries b _) _) as [rights|] eqn:Rights; [|discriminate].
  destruct (fp8_native_scales target entries s blocks) as [scales|] eqn:Scales; [|discriminate].
  destruct (bfloat_collect_in _ _ _ _ _ _ Receipt Member) as [[row col] [Cell Checked]].
  apply in_flat_map in Cell as [row2 [Row Cell]].
  apply in_map_iff in Cell as [col2 [Pair Col]]; injection Pair as -> ->.
  destruct (fp8_native_cell_budget_sound _ _ _ _ _ _ _ _ Checked)
    as [lhs [rhs [limit [Left [Right [Selected Position]]]]]].
  injection Position as -> -> ->.
  destruct (bfloat_collect_nth _ _ _ _ _ _ _ Lefts Left) as [i [I LoadL]].
  destruct (bfloat_collect_nth _ _ _ _ _ _ _ Rights Right) as [j [J LoadR]].
  pose proof Row as RowIn. pose proof Col as ColIn.
  apply in_seq in Row, Col.
  assert (R : Nat.ltb row (Z.to_nat active) = true) by (apply Nat.ltb_lt; lia).
  assert (C : Nat.ltb col (Z.to_nat fp8_block_columns) = true) by (apply Nat.ltb_lt; lia).
  rewrite nth_error_seq, R in I.
  rewrite nth_error_seq, C in J.
  injection I as <-; injection J as <-.
  destruct (Native rows blocks a b s output active row col lhs rhs scales Target Shape Values
    RowIn ColIn LoadL LoadR Scales) as [partials [Partials Word]].
  exists (fp8_cell_blocks blocks lhs rhs scales); split.
  { exists rows, blocks, a, b, s, output, active, row, col, lhs, rhs, scales.
    repeat split; assumption || reflexivity. }
  match goal with |- context [actual ?i ?o] =>
    replace (actual i o) with (fp8_block_native partials (fp8_cell_blocks blocks lhs rhs scales))
      by (symmetry; exact Word) end.
  exact (fp8_block_cell_refines native _ partials limit Conforms Selected Partials).
Qed.
