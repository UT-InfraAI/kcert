(** Stronger caller alignment implies the scalar storage alignment.
    The checked requirement must be positive and a multiple of the width. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.machine Require Import ByteEncoding.
Open Scope Z_scope.
Definition storage_alignment_compatibleb alignment width :=
 (0 <? alignment) && (alignment mod Z.of_nat (storage_bytes width) =? 0).
Theorem stronger_alignment_respects_storage : forall alignment width base,
 storage_alignment_compatibleb alignment width=true -> base mod alignment=0 ->
 base mod Z.of_nat (storage_bytes width)=0.
Proof.
 intros alignment width base Checked Base.
 unfold storage_alignment_compatibleb in Checked;apply Bool.andb_true_iff in Checked as [Positive Multiple].
 apply Z.ltb_lt in Positive;apply Z.eqb_eq in Multiple.
 assert (Bytes:Z.of_nat (storage_bytes width)<>0) by (destruct width;discriminate).
 apply (proj2 (Z.mod_divide base _ Bytes)).
 eapply Z.divide_trans.
 - apply (proj1 (Z.mod_divide alignment _ Bytes));exact Multiple.
 - apply (proj1 (Z.mod_divide base alignment ltac:(lia)));exact Base.
Qed.
