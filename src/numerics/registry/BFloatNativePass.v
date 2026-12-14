(** Terminal, caller-conditional BF16 native passes. The checked source
    mapper supplies the signature and output ownership. The budget receipt
    reads the admitted caller's operands in source coordinates. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory FloatingBits FloatingValue FloatingNumericalBudget ExecutionOutcome.
From Kcert.Spec.machine Require Import Memref FiniteMemory SerialInvocation LaunchContext.
From Kcert.Spec.target Require Import Baseline MmaEnvelope MmaBFloatNumerics.
From Kcert.Framework Require Import SourceApi SourceFamily SourceCatalog SourcePass.
From Kcert.Analyses.ordered_gemm Require Import BFloatDotRecipe.
From Kcert.Forms.bfloat_dot Require Import Extension.
From Kcert.Analyses.numerics Require Import BFloatDot.
From Kcert.Numerics.output Require Import BFloatDotNativeRefinement.
Import ListNotations.
Open Scope Z_scope.

Definition bfloat_native_policy : string := "bf16-dot-native/v1"%string.

Definition bfloat_native_schedules := [BFloatMma; BFloatLinear; BFloatTree].

Definition bfloat_native_layout_registry target (session : source_session target) :=
  map (fun schedule => bfloat_dot_extension schedule target (session_selector _ session)
    (session_schema _ session)) bfloat_native_schedules.

Definition bfloat_native_descriptions target session :=
  source_catalog_api_descriptions target session (bfloat_native_layout_registry target session).

Definition bfloat_native_apply_layout target session :=
  source_catalog_api_apply target session (bfloat_native_layout_registry target session).

Fixpoint bfloat_collect {A B : Type} (f : A -> option B) (values : list A) : option (list B) :=
  match values with
  | [] => Some []
  | value :: rest =>
    match f value, bfloat_collect f rest with
    | Some item, Some tail => Some (item :: tail)
    | _, _ => None
    end
  end.

Lemma bfloat_collect_in : forall A B (f : A -> option B) values result item,
  bfloat_collect f values = Some result -> In item result ->
  exists value, In value values /\ f value = Some item.
Proof.
  intros A B f values; induction values as [|value rest IH]; intros result item Collected Member.
  - injection Collected as <-; contradiction.
  - cbn in Collected. destruct (f value) as [head|] eqn:Head; [|discriminate].
    destruct (bfloat_collect f rest) as [tail|] eqn:Tail; [|discriminate].
    injection Collected as <-. destruct Member as [<-|Member].
    + exists value; split; [left; reflexivity|exact Head].
    + destruct (IH tail item eq_refl Member) as [input [InRest At]].
      exists input; split; [right; exact InRest|exact At].
Qed.

Definition bfloat_native_words target entries view (row : nat) : option (list Z) :=
  bfloat_collect (fun k =>
    match eval_runtime_memref_load (source_contract_index target) (source_contract_memory target)
      (physical_access_context serial_launch_context) (listed_memory entries)
      (FloatingMemrefBinding BFloat16 view) [Bits Index (Z.of_nat (row * 16 + k))] with
    | Returned (FloatingBinding (FloatBits BFloat16 word)) => Some word
    | _ => None
    end) (seq 0 16).

Definition bfloat_native_cell spec schedule output columns lhs rhs (cell : nat * nat) :=
  let '(row,col) := cell in
  match nth_error lhs row, nth_error rhs col with
  | Some left_words, Some right_words =>
    option_map (fun budget =>
      (view_allocation output, 4 * (view_offset output + Z.of_nat row * columns + Z.of_nat col), budget))
      (bfloat_dot_cell_budget spec schedule left_words right_words)
  | _, _ => None
  end.

Definition bfloat_native_output_budgets target session (layout : source_handle target session)
    schedule values entries evidence : option (list (nat * Z * Z)) :=
  if source_api_input_check_evidence target session layout values entries evidence then
    match bfloat_dot_target target, values with
    | Some rows, [FloatingMemrefBinding BFloat16 a; FloatingMemrefBinding BFloat16 b;
         FloatingMemrefBinding Binary32 output; ScalarBinding (Bits Index active)] =>
      match bfloat_dot_columns schedule rows (source_api_native_origin target session) with
      | Some columns =>
        if (0 <=? active) && (active <=? rows) then
          if active =? 0 then Some [] else
          let rows := seq 0 (Z.to_nat active) in
          let cols := seq 0 (Z.to_nat columns) in
          match bfloat_collect (bfloat_native_words target entries a) rows,
                bfloat_collect (bfloat_native_words target entries b) cols with
          | Some lhs, Some rhs =>
            bfloat_collect (bfloat_native_cell (bfloat_dot_mma_spec target) schedule output columns lhs rhs)
              (flat_map (fun row => map (fun col => (row,col)) cols) rows)
          | _, _ => None
          end
        else None
      | None => None
      end
    | _, _ => None
    end
  else None.

Theorem bfloat_native_cell_budget_sound : forall spec schedule output columns lhs rhs row col slot,
  bfloat_native_cell spec schedule output columns lhs rhs (row,col) = Some slot ->
  exists left_words right_words budget,
    nth_error lhs row = Some left_words /\ nth_error rhs col = Some right_words /\
    bfloat_dot_cell_budget spec schedule left_words right_words = Some budget /\
    slot = (view_allocation output, 4 * (view_offset output + Z.of_nat row * columns + Z.of_nat col), budget).
Proof.
  intros spec schedule output columns lhs rhs row col slot Checked.
  unfold bfloat_native_cell in Checked.
  destruct (nth_error lhs row) as [left_words|] eqn:Left,
           (nth_error rhs col) as [right_words|] eqn:Right; try discriminate.
  destruct (bfloat_dot_cell_budget spec schedule left_words right_words) as [budget|] eqn:Budget;
    cbn in Checked; [|discriminate].
  injection Checked as <-. eauto 10.
Qed.

Lemma bfloat_collect_nth : forall A B (f : A -> option B) inputs outputs index output,
  bfloat_collect f inputs = Some outputs -> nth_error outputs index = Some output ->
  exists input, nth_error inputs index = Some input /\ f input = Some output.
Proof.
  intros A B f inputs; induction inputs as [|input rest IH]; intros outputs [|index] output Collected At.
  - injection Collected as <-; discriminate.
  - injection Collected as <-; now rewrite nth_error_nil in At.
  - cbn in Collected. destruct (f input) as [head|] eqn:Head; [|discriminate].
    destruct (bfloat_collect f rest) as [tail|]; [|discriminate].
    injection Collected as <-. cbn in At; injection At as <-.
    exists input; split; reflexivity || assumption.
  - cbn in Collected. destruct (f input); [|discriminate].
    destruct (bfloat_collect f rest) as [tail|]; [|discriminate].
    injection Collected as <-. now apply (IH tail index output eq_refl).
Qed.

(** Lift the hardware/warp relation to the addresses the checked caller
    actually observes. For MMA [native] is the scalar accumulator relation of
    the target instruction. For a parallel reduction the word is the
    four-lane FMA/join value from the emitted lane assignment. *)
Definition bfloat_native_caller_output target session schedule values entries
    native (actual : nat -> Z -> Z) :=
  forall rows columns a b output active row col lhs rhs,
    bfloat_dot_target target = Some rows ->
    bfloat_dot_columns schedule rows (source_api_native_origin target session) = Some columns ->
    values = [FloatingMemrefBinding BFloat16 a; FloatingMemrefBinding BFloat16 b;
      FloatingMemrefBinding Binary32 output; ScalarBinding (Bits Index active)] ->
    In row (seq 0 (Z.to_nat active)) -> In col (seq 0 (Z.to_nat columns)) ->
    bfloat_native_words target entries a row = Some lhs ->
    bfloat_native_words target entries b col = Some rhs ->
    let word := actual (view_allocation output)
      (4 * (view_offset output + Z.of_nat row * columns + Z.of_nat col)) in
    match schedule with
    | BFloatMma => native {| mma_left := lhs; mma_right := rhs; mma_accumulator := 0 |} word
    | _ => word = bfloat_parallel_word schedule lhs rhs
    end.

Definition bfloat_native_reference_at target session schedule values entries id offset lhs rhs :=
  exists rows columns a b output active row col,
    bfloat_dot_target target = Some rows /\
    bfloat_dot_columns schedule rows (source_api_native_origin target session) = Some columns /\
    values = [FloatingMemrefBinding BFloat16 a; FloatingMemrefBinding BFloat16 b;
      FloatingMemrefBinding Binary32 output; ScalarBinding (Bits Index active)] /\
    In row (seq 0 (Z.to_nat active)) /\ In col (seq 0 (Z.to_nat columns)) /\
    bfloat_native_words target entries a row = Some lhs /\
    bfloat_native_words target entries b col = Some rhs /\
    id = view_allocation output /\
    offset = 4 * (view_offset output + Z.of_nat row * columns + Z.of_nat col).

Theorem bfloat_native_receipt_refines : forall target session layout schedule values entries evidence
    native actual slots id offset budget,
  (schedule = BFloatMma ->
    mma_numerical_conformance (bfloat_dot_mma_spec target) bf16_mma_k16_parameters native) ->
  bfloat_native_output_budgets target session layout schedule values entries evidence = Some slots ->
  bfloat_native_caller_output target session schedule values entries native actual ->
  In (id, offset, budget) slots ->
  exists lhs rhs, bfloat_native_reference_at target session schedule values entries id offset lhs rhs /\
    floating_budget_equiv Binary32 budget (bf16_serial_dot lhs rhs) (actual id offset).
Proof.
  intros target session layout schedule values entries evidence native actual slots id offset budget
    Conforms Receipt Native Member.
  unfold bfloat_native_output_budgets in Receipt.
  destruct (source_api_input_check_evidence _ _ _ _ _ _); [|discriminate].
  destruct (bfloat_dot_target target) as [rows|] eqn:Target; [|discriminate].
  destruct values as [|a rest]; [discriminate|].
  destruct a as [| | |[| | | |] a]; try discriminate.
  destruct rest as [|b rest]; [discriminate|].
  destruct b as [| | |[| | | |] b]; try discriminate.
  destruct rest as [|o rest]; [discriminate|].
  destruct o as [| | |[| | | |] output]; try discriminate.
  destruct rest as [|n rest]; [discriminate|].
  destruct n as [[ty active|ty]| | |]; try discriminate.
  destruct ty; try discriminate.
  destruct rest; try discriminate.
  destruct (bfloat_dot_columns schedule rows _) as [columns|] eqn:Columns; [|discriminate].
  destruct ((0 <=? active) && (active <=? rows)); [|discriminate].
  destruct (active =? 0).
  { injection Receipt as <-; contradiction. }
  destruct (bfloat_collect (bfloat_native_words target entries a) _) as [lefts|] eqn:Lefts;
    [|discriminate].
  destruct (bfloat_collect (bfloat_native_words target entries b) _) as [rights|] eqn:Rights;
    [|discriminate].
  destruct (bfloat_collect_in _ _ _ _ _ _ Receipt Member) as [[row col] [Cell Checked]].
  apply in_flat_map in Cell as [row' [Row Cell]].
  apply in_map_iff in Cell as [col' [Pair Col]]; injection Pair as -> ->.
  destruct (bfloat_native_cell_budget_sound _ _ _ _ _ _ _ _ _ Checked)
    as [lhs [rhs [limit [Left [Right [Selected Position]]]]]].
  injection Position as -> -> ->.
  destruct (bfloat_collect_nth _ _ _ _ _ _ _ Lefts Left) as [i [I LoadL]].
  destruct (bfloat_collect_nth _ _ _ _ _ _ _ Rights Right) as [j [J LoadR]].
  apply in_seq in Row, Col.
  assert (R : Nat.ltb row (Z.to_nat active) = true) by (apply Nat.ltb_lt; lia).
  assert (C : Nat.ltb col (Z.to_nat columns) = true) by (apply Nat.ltb_lt; lia).
  rewrite nth_error_seq, R in I.
  rewrite nth_error_seq, C in J.
  injection I as <-; injection J as <-.
  pose proof (Native rows columns a b output active row col lhs rhs Target Columns eq_refl
    (proj2 (in_seq _ _ _) Row) (proj2 (in_seq _ _ _) Col) LoadL LoadR) as Word.
  exists lhs, rhs; split.
  { exists rows, columns, a, b, output, active, row, col.
    repeat split; try assumption; try reflexivity; apply in_seq; assumption. }
  destruct schedule.
  - eapply (bfloat_target_mma_tile_refines target); [apply Conforms; reflexivity|exact Selected|exact Word].
  - cbn in Word. rewrite Word.
    exact (bfloat_parallel_tile_refines _ BFloatLinear lhs rhs limit ltac:(discriminate) Selected).
  - cbn in Word. rewrite Word.
    exact (bfloat_parallel_tile_refines _ BFloatTree lhs rhs limit ltac:(discriminate) Selected).
Qed.
