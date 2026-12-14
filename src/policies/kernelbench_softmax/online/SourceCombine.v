(** The four middle stages use the same row, column and fold traversal. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingResult
 FloatingConversions FloatingCompute FloatingSoftware FloatingOps ExecutionOutcome RuntimeTypes StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Spec.numerics Require Import PolicyOperations PolicySelection.
From Kcert.Analyses.phases Require Import ScalarSteps.
From Kcert.Policies.kernelbench_softmax.online Require Import NumericalPolicy SourceMemory SourceWords SourceRules SourceNormalize.
Import ListNotations.
Open Scope Z_scope.

Inductive combine_kind := MaxColumns | MaxRow | SumColumns | InvertRow.
Definition fold_count k : Z := match k with MaxColumns | SumColumns => 24 | _ => 64 end.
Definition column_count k : Z := match k with MaxColumns | SumColumns => 64 | _ => 1 end.
Definition row_pitch k : Z := match k with MaxColumns | SumColumns => 1536 | _ => 64 end.
Definition combine_destination k : nat := match k with MaxColumns => 3 | MaxRow => 4 | SumColumns => 5 | InvertRow => 6 end.
Definition seed k := match k with MaxColumns | MaxRow => policy_negative_infinity | _ => 0 end.
Definition combine_values k (rows : Z) := match k with
 | MaxColumns => [buffer 1 6291456;buffer 3 262144;index_arg rows]
 | MaxRow => [buffer 3 262144;buffer 4 4096;index_arg rows]
 | SumColumns => [buffer 1 6291456;buffer 2 6291456;buffer 4 4096;buffer 5 262144;index_arg rows]
 | InvertRow => [buffer 5 262144;buffer 6 4096;index_arg rows] end.
Definition combine_input k rows := stage_env (combine_values k rows).

Definition flagged_index op := {|scalar_instruction:=Binary op; scalar_operands:=[Index;Index];
  scalar_result:=Index; scalar_properties:=[OverflowFlags false false]|}.
Definition arithmetic id op a b := ScalarInstruction id (flagged_index op) [a;b].
Definition binary32 id op a b := FloatingInstruction id (FloatBinary Binary32 NearestEven op) [a;b].
Definition fpconstant id w := FloatingInstruction id (FloatConstant Binary32 w) [].
Definition iconstant id w := ScalarInstruction id (index_constant w) [].
Definition max_instructions start v a :=
  [FloatingInstruction start (FloatCompare Binary32 FloatOrderedGreater) [v;a];
   FloatingInstruction (start+1) (FloatCompare Binary32 FloatUnordered) [v;v];
   FloatingInstruction (start+2) (FloatSelect Binary32) [start;v;a];
   FloatingInstruction (start+3) (FloatSelect Binary32) [start+1;v;start+2]]%nat.
Definition yielding ids ops := fold_right RegionDo (RegionEnd YieldExit ids) ops.

Definition column_instructions k :=
  match k with
  | SumColumns =>
    [LoadInstruction 16 2 [12];
     ForInstruction 5 7 6 17 [18] [10] [28] [FloatingType Binary32]
       (yielding [27] [arithmetic 19 Mul 17 8; arithmetic 20 Add 13 19; arithmetic 21 Add 20 15;
         LoadInstruction 22 0 [21]; LoadInstruction 23 1 [21]; binary32 24 ComputeSubtract 22 16;
         FloatingInstruction 25 (FloatSoftwareUnary SoftwareFP32ExpApproxV1) [24];
         binary32 26 ComputeMultiply 23 25; binary32 27 ComputeAdd 18 26]);
     arithmetic 29 Add 14 15; StoreInstruction 3 28 [29]]
  | InvertRow =>
    [ForInstruction 3 5 4 14 [15] [8] [21] [FloatingType Binary32]
       (yielding [20] [arithmetic 16 Mul 14 6; arithmetic 17 Add 11 16; arithmetic 18 Add 17 13;
         LoadInstruction 19 0 [18]; binary32 20 ComputeAdd 15 19]);
     arithmetic 22 Add 12 13; binary32 23 ComputeDivide 9 21; StoreInstruction 1 23 [22]]
  | _ =>
    [ForInstruction 3 5 4 14 [15] [8] [24] [FloatingType Binary32]
       (yielding [23] ([arithmetic 16 Mul 14 6; arithmetic 17 Add 11 16; arithmetic 18 Add 17 13;
         LoadInstruction 19 0 [18]] ++ max_instructions 20 19 15));
     arithmetic 25 Add 12 13; StoreInstruction 1 24 [25]]
  end%nat.

Definition combine_body k :=
  let b := match k with SumColumns => 5%nat | _ => 3%nat end in
  fold_right RegionDo (RegionEnd ReturnExit []) [
    iconstant b 0; iconstant (b+1) 1; iconstant (b+2) (fold_count k); iconstant (b+3) (column_count k);
    iconstant (b+4) (row_pitch k); fpconstant (b+5) (seed k); fpconstant (b+6) policy_one;
    ForInstruction b (b-1) (b+1) (b+7) [] [] [] [] (yielding [] [
      arithmetic (b+8) Mul (b+7) (b+4); arithmetic (b+9) Mul (b+7) (b+3);
      ForInstruction b (b+3) (b+1) (b+10) [] [] [] [] (yielding [] (column_instructions k))])]%nat.

Definition combine_step k cfg m r c (j:nat) acc :=
  let p := r * row_pitch k + Z.of_nat j * column_count k + c in
  match k with
  | MaxColumns => policy_max_step acc (flat_word cfg m 1 p)
  | MaxRow => policy_max_step acc (flat_word cfg m 3 p)
  | SumColumns => policy_add acc (policy_multiply (flat_word cfg m 2 p)
      (policy_exp (policy_subtract (flat_word cfg m 1 p) (flat_word cfg m 4 r))))
  | InvertRow => policy_add acc (flat_word cfg m 5 p)
  end.
Fixpoint combine_fold k cfg m r c n :=
  match n with O => seed k | S j => combine_step k cfg m r c j (combine_fold k cfg m r c j) end.
Definition combine_result k cfg m r c :=
  let acc := combine_fold k cfg m r c (Z.to_nat (fold_count k)) in
  match k with InvertRow => policy_divide policy_one acc | _ => acc end.
Definition combine_point k cfg m index := combine_result k cfg m (index / column_count k) (index mod column_count k).

Lemma combine_coordinate : forall k cfg m r c, 0 <= c < column_count k ->
  combine_point k cfg m (r * column_count k + c) = combine_result k cfg m r c.
Proof.
  intros * C. unfold combine_point. rewrite Z.add_comm,Z.div_add,Z.mod_add by lia.
  rewrite Z.div_small,Z.mod_small by lia. now rewrite Z.add_0_l.
Qed.
Lemma combine_fold_next : forall k cfg m r c i, 0<=i ->
  combine_fold k cfg m r c (Z.to_nat (i+1)) =
  combine_step k cfg m r c (Z.to_nat i) (combine_fold k cfg m r c (Z.to_nat i)).
Proof. intros; replace (i+1) with (Z.succ i) by lia; rewrite Z2Nat.inj_succ by lia; reflexivity. Qed.
Local Opaque flat_word policy_binary policy_compare policy_exp.
Lemma max_step_raw_valid : forall a v, floating_raw_valid Binary32 a -> floating_raw_valid Binary32 v ->
  floating_raw_valid Binary32 (policy_max_step a v).
Proof.
  intros a v A V; unfold policy_max_step; destruct (policy_compare FloatUnordered v v),
    (policy_compare FloatOrderedGreater v a); assumption.
Qed.
Lemma combine_fold_valid : forall k cfg m r c n, floating_raw_valid Binary32 (combine_fold k cfg m r c n).
Proof.
  intros *; induction n as [|n IH].
  - destruct k; first [apply policy_negative_infinity_valid|change (0 <= 0 < 4294967296);lia].
  - change (floating_raw_valid Binary32 (combine_step k cfg m r c n (combine_fold k cfg m r c n))).
    destruct k; [apply max_step_raw_valid|apply max_step_raw_valid|apply expr_binary_valid|apply expr_binary_valid];
      first [assumption|apply flat_word_valid].
Qed.

Lemma select_bool_source : forall (b:bool) x y, floating_raw_valid Binary32 x -> floating_raw_valid Binary32 y ->
  eval_floating Index64 (FloatSelect Binary32)
   [ScalarBinding (make_bits Index64 (Integer W1) (if b then 1 else 0));softmax_word x;softmax_word y] =
  Returned (softmax_word (if b then x else y)).
Proof.
  intros [] x y X Y; [exact (softmax_select_source Index64 1 x y X Y eq_refl)|
    exact (softmax_select_source Index64 0 x y X Y eq_refl)].
Qed.
Lemma flagged_add : forall a b, 0<=a -> 0<=b -> a+b<scalar_modulus Index64 Index ->
  eval_scalar Index64 (flagged_index Add) [Bits Index a;Bits Index b]=Returned (Bits Index (a+b)).
Proof. intros; apply eval_index_add; assumption. Qed.
Lemma flagged_mul : forall a b, 0<=a<scalar_modulus Index64 Index -> 0<=b<scalar_modulus Index64 Index ->
  a*b<scalar_modulus Index64 Index ->
  eval_scalar Index64 (flagged_index Mul) [Bits Index a;Bits Index b]=Returned (Bits Index (a*b)).
Proof. intros; apply eval_index_multiply; assumption. Qed.
