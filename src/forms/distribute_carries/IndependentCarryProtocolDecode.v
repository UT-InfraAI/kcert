(** Recheck inferred protocol roles against the syntax admitted for the actual
    candidate. The constructor uses finite structural equality, including the
    complete worker body, setup, publication identities, barrier, and post. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import StructuredIR.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.boolean Require Import CheckedBooleanBlockProtocol.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Definition independent_protocol_syntax_eq_dec(first second:boolean_block_protocol_syntax):
 {first=second}+{first<>second}.
Proof.
 decide equality;try apply structured_region_eq_dec;
 try apply(list_eq_dec structured_instruction_eq_dec);repeat decide equality.
Defined.
Definition independent_protocol_syntax_equalb first second:=if independent_protocol_syntax_eq_dec first second then true else false.

Theorem independent_protocol_syntax_equalb_spec:forall first second,
 independent_protocol_syntax_equalb first second=true<->first=second.
Proof.
 intros;unfold independent_protocol_syntax_equalb;destruct(independent_protocol_syntax_eq_dec first second);intuition discriminate.
Qed.

End OutputProfile.
