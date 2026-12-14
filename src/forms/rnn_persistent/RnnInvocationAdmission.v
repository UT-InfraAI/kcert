(** Admission of one persistent RNN invocation. Both the serial source and all
    eight caller allocations must match before selecting a persistent body. *)
From Kcert.Spec.ir Require Import RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import FiniteMemory NormalizedInvocation.
From Kcert.Analyses.grid Require Import GridStructure.
From Kcert.Forms.rnn_persistent Require Import RnnCallerBytes RnnPassSerial.

Definition rnn_serial_invocation_pass p source input : option persistent_spec :=
 if rnn_exact_caller_allocationsb (listed_memory (input_caller input)) (input_values input)
 then rnn_serial_pass p source else None.

Theorem rnn_serial_invocation_admitted : forall p source input spec,
 rnn_serial_invocation_pass p source input=Some spec <->
 rnn_exact_caller_allocationsb (listed_memory (input_caller input)) (input_values input)=true /\
 rnn_serial_pass p source=Some spec.
Proof.
 intros;unfold rnn_serial_invocation_pass;destruct (rnn_exact_caller_allocationsb _ _);
 split;intros H;try tauto;try discriminate;destruct H as [H _];discriminate.
Qed.
