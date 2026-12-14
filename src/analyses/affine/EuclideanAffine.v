(** Static affine division and remainder for source address and bit-slice checks.
    Coordinate caps are inclusive. All identities hold for arbitrary integers;
    consumers separately check scalar-width bounds before dropping normalization. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar.
From Kcert.Analyses Require Import memory.IndexProvenance affine.AffineIndexEquality.
Import ListNotations.
Open Scope Z_scope.
Record affine_coordinate_box:={affine_row_cap:Z;affine_column_cap:Z}.
Definition affine_box_contains box row column:=
  0<=row<=affine_row_cap box /\ 0<=column<=affine_column_cap box.
Definition affine_term_lower coefficient cap:=if coefficient<?0 then coefficient*cap else 0.
Definition affine_term_upper coefficient cap:=if coefficient<?0 then 0 else coefficient*cap.
Definition affine_lower box expression:=affine_term_lower(affine_row expression)(affine_row_cap box)+
 affine_term_lower(affine_column expression)(affine_column_cap box)+affine_constant expression.
Definition affine_upper box expression:=affine_term_upper(affine_row expression)(affine_row_cap box)+
 affine_term_upper(affine_column expression)(affine_column_cap box)+affine_constant expression.
Lemma affine_term_bounds:forall coefficient cap value,
 0<=value<=cap->affine_term_lower coefficient cap<=coefficient*value<=affine_term_upper coefficient cap.
Proof.
 intros coefficient cap value Range;unfold affine_term_lower,affine_term_upper.
 destruct(coefficient<?0)eqn:Sign;[apply Z.ltb_lt in Sign|apply Z.ltb_ge in Sign];nia.
Qed.
Theorem affine_box_bounds:forall box expression row column,
 affine_box_contains box row column->
 affine_lower box expression<=affine_value expression row column<=affine_upper box expression.
Proof.
 intros box expression row column[Row Column].
 pose proof(affine_term_bounds (affine_row expression) _ _ Row)as First.
 pose proof(affine_term_bounds (affine_column expression) _ _ Column)as Second.
 unfold affine_value,affine_lower,affine_upper;lia.
Qed.
Definition affine_unsigned_rangeb iw ty box expression:=
 (0<=?affine_lower box expression)&&(affine_upper box expression<?scalar_modulus iw ty).
Theorem affine_unsigned_rangeb_sound:forall iw ty box expression row column,
 affine_unsigned_rangeb iw ty box expression=true->affine_box_contains box row column->
 value_well_formed iw(Bits ty(affine_value expression row column)).
Proof.
 intros iw ty box expression row column Range Box.
 unfold affine_unsigned_rangeb in Range;apply Bool.andb_true_iff in Range as[Lower Upper].
 apply Z.leb_le in Lower;apply Z.ltb_lt in Upper.
 pose proof(affine_box_bounds box expression row column Box);unfold value_well_formed;lia.
Qed.
Theorem affine_checked_normalization:forall iw ty box expression row column,
 affine_unsigned_rangeb iw ty box expression=true->affine_box_contains box row column->
 make_bits iw ty(affine_value expression row column)=Bits ty(affine_value expression row column).
Proof.
 intros;unfold make_bits;rewrite normalize_bits_small;[reflexivity|eapply affine_unsigned_rangeb_sound;eassumption].
Qed.
Definition affine_coefficient_divisibleb expression divisor:=
 (0<?divisor)&&(affine_row expression mod divisor=?0)&&(affine_column expression mod divisor=?0).
Definition affine_divide expression divisor:=
 {|affine_row:=affine_row expression/divisor;affine_column:=affine_column expression/divisor;
 affine_constant:=affine_constant expression/divisor|}.
Definition affine_remainder expression divisor:=affine_literal(affine_constant expression mod divisor).
Lemma divisible_affine_decomposition:forall expression divisor row column,
 affine_coefficient_divisibleb expression divisor=true->
 affine_value expression row column=
 divisor*((affine_row expression/divisor)*row+(affine_column expression/divisor)*column)+affine_constant expression /\ 0<divisor.
Proof.
 intros expression divisor row column Divisible.
 unfold affine_coefficient_divisibleb in Divisible.
 repeat rewrite Bool.andb_true_iff in Divisible;destruct Divisible as[[Positive Row]Column].
 apply Z.ltb_lt in Positive;apply Z.eqb_eq in Row,Column.
 pose proof(Z.div_mod(affine_row expression)divisor ltac:(lia)).
 pose proof(Z.div_mod(affine_column expression)divisor ltac:(lia)).
 unfold affine_value;split;[nia|exact Positive].
Qed.
Theorem affine_divide_exact:forall expression divisor row column,
 affine_coefficient_divisibleb expression divisor=true->
 affine_value(affine_divide expression divisor)row column=affine_value expression row column/divisor.
Proof.
 intros expression divisor row column Checked.
 destruct(divisible_affine_decomposition expression divisor row column Checked)as[Equal Positive].
 rewrite Equal,(Z.mul_comm divisor);rewrite Z.div_add_l by lia.
 unfold affine_value,affine_divide;cbn;ring.
Qed.
Theorem affine_remainder_exact:forall expression divisor row column,
 affine_coefficient_divisibleb expression divisor=true->
 affine_value(affine_remainder expression divisor)row column=affine_value expression row column mod divisor.
Proof.
 intros expression divisor row column Checked.
 destruct(divisible_affine_decomposition expression divisor row column Checked)as[Equal Positive].
 rewrite Equal,(Z.mul_comm divisor);rewrite Z.add_comm;rewrite Z.mod_add by lia.
 unfold affine_value,affine_remainder,affine_literal;cbn;ring.
Qed.
Definition affine_exact_divide expression divisor:=
 if affine_coefficient_divisibleb expression divisor then Some(affine_divide expression divisor)else None.
Definition affine_exact_remainder expression divisor:=
 if affine_coefficient_divisibleb expression divisor then Some(affine_remainder expression divisor)else None.
Theorem affine_exact_divide_sound:forall expression divisor result,
 affine_exact_divide expression divisor=Some result->forall row column,
 affine_value result row column=affine_value expression row column/divisor.
Proof.
 intros expression divisor result Checked;unfold affine_exact_divide in Checked.
 destruct(affine_coefficient_divisibleb expression divisor)eqn:Divisible;[|discriminate].
 injection Checked as <-;intros;apply affine_divide_exact;exact Divisible.
Qed.
Theorem affine_exact_remainder_sound:forall expression divisor result,
 affine_exact_remainder expression divisor=Some result->forall row column,
 affine_value result row column=affine_value expression row column mod divisor.
Proof.
 intros expression divisor result Checked;unfold affine_exact_remainder in Checked.
 destruct(affine_coefficient_divisibleb expression divisor)eqn:Divisible;[|discriminate].
 injection Checked as <-;intros;apply affine_remainder_exact;exact Divisible.
Qed.
Definition affine_exact_constant expression:=
 if affine_constantb expression then Some(affine_constant expression)else None.
Theorem affine_exact_constant_sound:forall expression number,
 affine_exact_constant expression=Some number->forall row column,affine_value expression row column=number.
Proof.
 intros expression number Checked row column;unfold affine_exact_constant,affine_constantb in Checked.
 destruct((affine_row expression=?0)&&(affine_column expression=?0))eqn:Guard;[|discriminate].
 apply Bool.andb_true_iff in Guard as[Row Column];apply Z.eqb_eq in Row,Column.
 injection Checked as <-;unfold affine_value;rewrite Row,Column;ring.
Qed.
Definition affine_bit_slice_pairb box low high:=
 affine_index_equalb high(affine_add low(affine_literal 16))&&
 (0<=?affine_lower box low)&&(affine_upper box low<?16).
Theorem affine_bit_slice_pairb_sound:forall box low high row column,
 affine_bit_slice_pairb box low high=true->affine_box_contains box row column->
 affine_value high row column=affine_value low row column+16/\0<=affine_value low row column<16.
Proof.
 intros box low high row column Checked Box;unfold affine_bit_slice_pairb in Checked.
 repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as[[Equal Lower]Upper].
 apply affine_index_equalb_spec in Equal;apply Z.leb_le in Lower;apply Z.ltb_lt in Upper.
 pose proof(affine_box_bounds box low row column Box);split;[rewrite Equal,affine_value_add;unfold affine_value,affine_literal;cbn;ring|lia].
Qed.
