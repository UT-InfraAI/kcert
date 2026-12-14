(** * Exact structural equality for decoded source instructions. *)
From Kcert.Analyses.base Require Import Deciders.
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes StructuredIR FloatingOps.
From Kcert.Spec.machine Require Import LaunchContext.

Fixpoint structured_region_eq_dec (first second:structured_region) {struct first} : {first=second}+{first<>second}
with structured_instruction_eq_dec (first second:structured_instruction) {struct first} : {first=second}+{first<>second}.
Proof.
  - decide equality;try apply structured_instruction_eq_dec;try apply structured_region_eq_dec;kdec.
  - decide equality;try apply structured_region_eq_dec;kdec.
Defined.
Definition structured_region_equalb first second := if structured_region_eq_dec first second then true else false.
Theorem structured_region_equalb_spec : forall first second,structured_region_equalb first second=true <-> first=second.
Proof. intros;unfold structured_region_equalb;destruct (structured_region_eq_dec first second);intuition discriminate. Qed.
