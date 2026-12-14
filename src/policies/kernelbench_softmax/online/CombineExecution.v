(** Execution of the four combine stages on the original tree. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingResult
 FloatingConversions FloatingCompute FloatingSoftware FloatingOps ExecutionOutcome RuntimeTypes StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Spec.numerics Require Import PolicyOperations PolicySelection.
From Kcert.Analyses.phases Require Import ScalarSteps.
From Kcert.Policies.kernelbench_softmax.online Require Import NumericalPolicy SourceMemory SourceWords SourceRules SourceNormalize SourceCombine.
Import ListNotations.
Open Scope Z_scope.

Local Opaque flat_word policy_compare policy_exp policy_binary combine_fold.
Ltac combine_range :=
  cbn [column_count fold_count row_pitch] in *; index_range.
Ltac combine_arithmetic :=
  eapply scalar_cons; [reflexivity|first [apply flagged_add | apply flagged_mul]; combine_range|].
Ltac word_valid :=
  first [exact policy_negative_infinity_valid | change (0 <= 1065353216 < 4294967296);lia | apply combine_fold_valid | raw_valid |
    match goal with |- floating_raw_valid _ (if ?b then _ else _) => destruct b; word_valid end].
Ltac combine_float :=
  eapply floating_cons; [reflexivity|
    first [apply softmax_binary_source | apply softmax_compare_source | apply select_bool_source | apply softmax_exp_source];
    word_valid|].
Ltac constant_float :=
  eapply floating_cons; [reflexivity|reflexivity|].
Ltac body_shapes :=
  cbn [combine_body column_instructions max_instructions yielding List.app fold_right].
Ltac frame_inputs Prefix :=
  repeat rewrite (prefix_frame _ _ _ _ _ _ _ _ Prefix) by discriminate.

Ltac run_fold cfg initial k row col before Prefix :=
  eapply unit_for_cons with
    (inv := fun i vs m => vs = [softmax_word (combine_fold k cfg initial row col (Z.to_nat i))] /\ m = before);
  [reflexivity|reflexivity|reflexivity|reflexivity|combine_range|
   split; reflexivity|
   let i := fresh "i" in let m := fresh "m" in let vs := fresh "vs" in
   let Range := fresh "Range" in
   intros i vs m Range [-> ->]; cbn [assigned_list]; do 3 combine_arithmetic;
   repeat source_load; repeat combine_float; eapply region_end; [reflexivity|];
   split; [rewrite combine_fold_next by lia; unfold combine_step; rewrite Z2Nat.id by lia;
           frame_inputs Prefix; reflexivity | reflexivity]
   |].

Ltac combine_columns cfg initial k row :=
  eapply unit_for_cons with
    (inv := fun c vs m => vs = [] /\ output_prefix cfg initial (combine_destination k)
      (combine_point k cfg initial) (row * column_count k + c) m);
  [reflexivity|reflexivity|reflexivity|reflexivity|combine_range|
   rewrite Z.add_0_r; auto|
   let c := fresh "col" in let m := fresh "before" in let vs := fresh "vs" in
   let Range := fresh "Column" in let Prefix := fresh "Prefix" in
   intros c vs m Range [-> Prefix]; cbn [assigned_list]; try source_load;
   run_fold cfg initial k row c m Prefix;
   intros ? ? [-> ->]; cbn [assigned_list]; combine_arithmetic; try combine_float;
   eapply store_cons; [reflexivity|reflexivity|reflexivity|];
   let next := fresh "next" in let Store := fresh "Store" in intros next Store;
   eapply region_end; [reflexivity|]; split; [reflexivity|];
   replace (row * column_count k + (c+1)) with (row * column_count k + c + 1) by ring;
   eapply (prefix_next cfg initial _ _ _ m _); [combine_range|exact Prefix|];
   let other := fresh "other" in let j := fresh "j" in intros other j;
   apply flat_store with (other:=other) (j:=j) in Store; [rewrite Store|word_valid];
   rewrite combine_coordinate by exact Range; reflexivity
   | intros ? ? [-> ?]; eapply region_end; [reflexivity|]; split; [reflexivity|];
     replace ((row+1)*column_count k) with (row*column_count k+column_count k) by ring; assumption].

Ltac combine_run cfg initial k :=
  body_shapes; do 5 (eapply scalar_cons; [reflexivity|apply eval_index_constant; combine_range|]); do 2 constant_float;
  eapply unit_for_cons with
    (inv := fun r vs m => vs=[] /\ output_prefix cfg initial (combine_destination k)
      (combine_point k cfg initial) (r*column_count k) m);
  [reflexivity|reflexivity|reflexivity|reflexivity|lia|
   split; [reflexivity|change (0*column_count k) with 0;apply prefix_empty]|
   let row := fresh "row" in intros row ? ? ? [-> ?]; cbn [assigned_list]; do 2 combine_arithmetic;
   combine_columns cfg initial k row
   |intros ? ? [-> ?]; eapply region_end; [reflexivity|auto]].

Theorem combine_execution : forall cfg ctx initial rows, 0 <= rows <= 4096 -> forall k, region_post cfg ctx ReturnExit [] (combine_body k) (combine_input k rows) initial
  (fun vs m => vs=[] /\ output_prefix cfg initial (combine_destination k) (combine_point k cfg initial)
    (rows*column_count k) m).
Proof.
  intros cfg ctx initial rows Rows []; [combine_run cfg initial MaxColumns|combine_run cfg initial MaxRow|combine_run cfg initial SumColumns|combine_run cfg initial InvertRow].
Qed.
