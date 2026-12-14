(** The exact output and memory frame of the decoded normalize stage. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue
 FloatingConversions FloatingCompute FloatingSoftware FloatingOps ExecutionOutcome StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.phases Require Import ScalarSteps.
From Kcert.Spec.numerics Require Import PolicyOperations.
From Kcert.Policies.kernelbench_softmax.online Require Import NumericalPolicy SourceMemory SourceWords SourceRules.
Import ListNotations.
Open Scope Z_scope.

Fixpoint indexed_env (first:nat) (args:list runtime_binding) : runtime_environment :=
  match args with
  | [] => fun _ => None
  | value::rest => fun id => if Nat.eqb id first then Some value else indexed_env (S first) rest id
  end.
Definition stage_env := indexed_env O.
Definition buffer id n := FloatingMemrefBinding Binary32 (flat_view id n).
Definition index_arg n := ScalarBinding (Bits Index n).
Definition normalize_values count := [buffer 0 1610612736; buffer 4 4096;
  buffer 6 4096; buffer 7 1610612736; index_arg count].
Definition normalize_args count := stage_env (normalize_values count).

Definition normalize_body :=
  fold_right RegionDo (RegionEnd ReturnExit []) [
    ScalarInstruction 5 (index_constant 0) [];
    ScalarInstruction 6 (index_constant 1) [];
    ScalarInstruction 7 (index_constant 393216) [];
    ForInstruction 5 4 6 8 [] [] [] [] (fold_right RegionDo (RegionEnd YieldExit []) [
      ScalarInstruction 9 (index_binary DivU) [8;7];
      LoadInstruction 10 1 [9]; LoadInstruction 11 2 [9]; LoadInstruction 12 0 [8];
      FloatingInstruction 13 (FloatBinary Binary32 NearestEven ComputeSubtract) [12;10];
      FloatingInstruction 14 (FloatSoftwareUnary SoftwareFP32ExpApproxV1) [13];
      FloatingInstruction 15 (FloatBinary Binary32 NearestEven ComputeMultiply) [14;11];
      StoreInstruction 3 15 [8]])]%nat.

Definition normalize_at cfg m i :=
  policy_multiply (policy_exp (policy_subtract (flat_word cfg m 0 i) (flat_word cfg m 4 (i/393216))))
    (flat_word cfg m 6 (i/393216)).

Ltac raw_valid :=
  first [assumption | apply flat_word_valid | apply expr_binary_valid | apply expr_exp_valid
        | change (0 <= _ < 4294967296); lia].

Ltac index_range :=
  change (scalar_modulus Index64 Index) with 18446744073709551616 in *; lia.

Ltac source_constant :=
  eapply scalar_cons; [reflexivity | apply eval_index_constant; index_range |].
Ltac source_load :=
  eapply load_cons; [reflexivity | reflexivity |];
  let v := fresh "loaded" in let H := fresh "Load" in
  intros v H; apply flat_load in H; subst v.
Ltac source_binary :=
  eapply floating_cons; [reflexivity | apply softmax_binary_source; raw_valid |].
Ltac source_exp :=
  eapply floating_cons; [reflexivity | apply softmax_exp_source; raw_valid |].

Theorem normalize_execution_bytes : forall cfg ctx initial count,
  0 <= count <= 1610612736 ->
  region_post cfg ctx ReturnExit [] normalize_body (normalize_args count) initial
    (fun vs => fun final => vs = [] /\ output_prefix cfg initial 7 (normalize_at cfg initial) count final /\ initialized_prefix final 7 count).
Proof.
  intros cfg ctx initial count Count. unfold normalize_body; cbn [fold_right].
  do 3 source_constant.
  eapply unit_for_cons with (inv := fun n vs m => vs = [] /\ output_prefix cfg initial 7 (normalize_at cfg initial) n m /\ initialized_prefix m 7 n).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - lia.
  - split; [reflexivity|split; [apply prefix_empty|intros j J;lia]].
  - intros i vs m Range [-> [Prefix Init]]. cbn [assigned_list].
    eapply scalar_cons; [reflexivity | apply eval_index_divu_positive; index_range |].
    do 3 source_load. source_binary. source_exp. source_binary.
    eapply store_cons; [reflexivity | reflexivity | reflexivity |].
    intros next Store. eapply region_end; [reflexivity|]. split; [reflexivity|].
    split; [|eapply store_initializes_next; [|exact Store|exact Init];raw_valid].
    apply prefix_next with (m:=m); [lia|exact Prefix|].
    intros other j. apply flat_store with (other:=other) (j:=j) in Store; [rewrite Store|raw_valid].
    destruct (Nat.eqb other 7 && (j =? i))%bool; [|reflexivity].
    unfold normalize_at. repeat rewrite (prefix_frame _ _ _ _ _ _ _ _ Prefix) by discriminate. reflexivity.
  - intros vs m [-> Prefix]. eapply region_end; [reflexivity|auto].
Qed.

Corollary normalize_execution : forall cfg ctx initial count,
  0 <= count <= 1610612736 ->
  region_post cfg ctx ReturnExit [] normalize_body (normalize_args count) initial
    (fun vs final => vs=[] /\ output_prefix cfg initial 7 (normalize_at cfg initial) count final).
Proof.
  intros * Count fuel vs final Run.
  destruct (normalize_execution_bytes cfg ctx initial count Count fuel vs final Run) as [Empty [P _]]; auto.
Qed.
