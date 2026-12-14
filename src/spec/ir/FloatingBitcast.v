(** Exact representation transport needed by unsigned software arithmetic guards. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingValue RuntimeBinding RuntimeTypes.
Open Scope Z_scope.
Definition floating_bitcast_width format := match format with Float8E5M2 | Float8E4M3FN=>W8|Binary16 | BFloat16=>W16|Binary32=>W32 end.
Lemma floating_bitcast_capacity : forall iw format,
 scalar_modulus iw (Integer (floating_bitcast_width format))=floating_capacity format.
Proof. intros iw [];destruct iw;reflexivity. Qed.
Definition floating_bitcast_to_integer format raw :=
 ScalarBinding (Bits (Integer (floating_bitcast_width format)) raw).
Definition floating_bitcast_from_integer format raw := FloatingBinding (FloatBits format raw).
Theorem floating_bitcast_to_integer_checked : forall iw format raw,
 floating_raw_valid format raw ->
 runtime_binding_check iw (ScalarType (Integer (floating_bitcast_width format)))
   (floating_bitcast_to_integer format raw)=true.
Proof.
 intros iw format raw Valid.
 unfold floating_bitcast_to_integer;cbn [runtime_binding_check value_type].
 rewrite (proj2 (scalar_type_eqb_spec _ _) eq_refl).
 apply value_wfb_spec;change (0<=raw<scalar_modulus iw (Integer (floating_bitcast_width format))).
 rewrite floating_bitcast_capacity;assumption.
Qed.
Theorem floating_bitcast_from_integer_checked : forall iw format raw,
 value_well_formed iw (Bits (Integer (floating_bitcast_width format)) raw) ->
 runtime_binding_check iw (FloatingType format) (floating_bitcast_from_integer format raw)=true.
Proof.
 intros iw format raw Valid.
 change (0<=raw<scalar_modulus iw (Integer (floating_bitcast_width format))) in Valid.
 rewrite floating_bitcast_capacity in Valid.
 unfold floating_bitcast_from_integer;cbn [runtime_binding_check floating_value_format floating_value_validb].
 rewrite (proj2 (floating_format_eqb_spec _ _) eq_refl).
 apply floating_raw_validb_spec;assumption.
Qed.
