(** * Compiler-owned argument metadata from the unchanged caller contract.
    Body, instruction attributes, ABI and launch come from the ordinary printer.
    LLVM's interpretation remains an external lowering correspondence premise. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import RuntimeBinding NormalizedDeclarations.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.NativeArgumentSeparation.
From Kcert.Emit Require Import NormalizedPrinter.

Definition print_contract_module_checked bits capabilities signature schema source :=
  print_normalized_module_checked_with_native_arguments bits capabilities
    (native_noalias_mask signature schema) source.

Theorem contract_emission_noalias_sound : forall bits capabilities signature schema source text iw cfg values entries position,
  print_contract_module_checked bits capabilities signature schema source=Some text ->
  input_contract_valid iw cfg signature schema values entries ->
  nth_error (native_noalias_mask signature schema) position=Some true ->
  native_noalias_argument values position.
Proof. intros;eapply native_noalias_mask_sound;eassumption. Qed.

Theorem contract_emission_mask_length : forall signature schema,
  List.length (native_noalias_mask signature schema)=List.length signature.
Proof. exact native_noalias_mask_length. Qed.
