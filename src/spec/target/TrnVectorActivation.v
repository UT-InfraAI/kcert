(** * Trainium Vector / Scalar LUT Activation Domain Envelopes.

    Minimal rational/integer specification of valid input domains and relative
    error envelopes for hardware-approximated activations ([exp], [tanh],
    [silu], [rsqrt], scalar/vector [reciprocal]).
    Uses pure [ZArith] cross-multiplication so zero Reals axioms are needed.
    Pure definitions only; derived domain discharge proofs live in
    [Kcert.Analyses.trainium.TrnDomainDischargeTheory]. *)

From Stdlib Require Import ZArith.ZArith Bool.Bool.
Open Scope Z_scope.

Inductive trn_approx_op : Type :=
| TrnActExp
| TrnActTanh
| TrnActSilu
| TrnActRsqrt
| TrnActRecipScalar
| TrnActRecipVector.

Record trn_domain_envelope : Type := {
  tde_lo_num : Z;
  tde_lo_den : Z;
  tde_hi_num : Z;
  tde_hi_den : Z;
  tde_rel_err_num : Z;
  tde_rel_err_den : Z
}.

Definition tde_validb (env : trn_domain_envelope) : bool :=
  (0 <? tde_lo_den env) &&
  (0 <? tde_hi_den env) &&
  (0 <? tde_rel_err_den env) &&
  (tde_lo_num env * tde_hi_den env <=? tde_hi_num env * tde_lo_den env) &&
  (0 <=? tde_rel_err_num env).

Definition trn_lut_profile_params : Type :=
  trn_approx_op -> trn_domain_envelope.

(** Pure [ZArith] rational domain membership:
    [tde_lo_num / tde_lo_den <= x_num / x_den <= tde_hi_num / tde_hi_den]
    with strictly positive denominators. *)
Definition trn_in_domain_q (env : trn_domain_envelope) (x_num x_den : Z) : Prop :=
  0 < x_den /\
  0 < tde_lo_den env /\
  0 < tde_hi_den env /\
  tde_lo_num env * x_den <= x_num * tde_lo_den env /\
  x_num * tde_hi_den env <= tde_hi_num env * x_den.

(** Conditional hardware conformance premise for an approximated activation:
    on any input [x_num / x_den] in [trn_in_domain_q (params op)], the hardware
    output [hw x_num] stays within relative error
    [tde_rel_err_num / tde_rel_err_den] of the exact reference [ideal x_num]. *)
Definition trn_activation_conformance
    (params : trn_lut_profile_params) (op : trn_approx_op)
    (x_den : Z) (ideal hw : Z -> Z) : Prop :=
  let env := params op in
  forall x_num,
    trn_in_domain_q env x_num x_den ->
    0 < tde_rel_err_den env /\
    Z.abs (hw x_num - ideal x_num) * tde_rel_err_den env <=
      tde_rel_err_num env * Z.abs (ideal x_num).
