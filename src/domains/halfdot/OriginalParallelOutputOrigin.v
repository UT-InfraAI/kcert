(** The checked output loop is the immutable original source instruction. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar StructuredIR.
From Kcert.Domains.halfdot Require Import CanonicalOutputSyntax.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus.
Import ListNotations.
Theorem actual_original_parallel_output_loop_roles:forall original iw selector bound
 (site:checked_nested_original_half_dot_site original iw selector bound)
 (checked:checked_output_original_loop(nested_original_half_dot_instruction site)(nested_dot_result _ _ _ _ site)),
 output_original_upper _ _ checked=nested_dot_upper _ _ _ _ site/\
 output_original_induction _ _ checked=nested_dot_induction _ _ _ _ site/\
 output_original_carry _ _ checked=nested_dot_carry _ _ _ _ site/\
 output_original_form _ _ checked=nested_dot_form _ _ _ _ site.
Proof.
 intros original iw selector bound site checked.
 destruct checked as[lower upper stride induction carry seed body form Syntax Described Left Extended Right];cbn.
 unfold nested_original_half_dot_instruction in Syntax;injection Syntax as Lower Upper Stride Induction Carry Seed Body;subst.
 pose proof(nested_dot_described _ _ _ _ site)as OriginalDescription.
 rewrite OriginalDescription in Described;injection Described as Same;subst form.
 repeat split;reflexivity.
Qed.
