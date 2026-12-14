(** * Direct MLIR emission of the checked normalized ReLU declarations. *)
From Stdlib Require Import Strings.String.
From Kcert.Spec.ir Require Import Scalar NormalizedDeclarations.
From Kcert.Policies.kernelbench_relu Require Import Program Normalized.
From Kcert.Emit Require Import NormalizedPrinter.

Definition relu_emit program := print_normalized_module_checked (relu_module program).
Theorem relu_emission_available : forall program,exists text,relu_emit program=Some text.
Proof. intros [block items];destruct block,items;vm_compute;eexists;reflexivity. Qed.
Theorem relu_emission_normalized : forall program text,relu_emit program=Some text ->
  exists decoded,decode_normalized_module Index64 (relu_module program)=Some decoded /\
    normalized_module_corresponds Index64 (relu_module program) decoded.
Proof. intros;eapply normalized_emission_admitted;exact H. Qed.
