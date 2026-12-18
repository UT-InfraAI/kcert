(** * Google TPU VPU Extended Unary Approximation Domain Envelopes.

    Minimal rational/integer specification of valid input domains and relative
    error envelopes for hardware-approximated VPU operations ([exp], [tanh],
    [rsqrt], [reciprocal]).
    Uses pure [ZArith] cross-multiplication so zero Reals axioms are needed.
    Pure definitions only; derived domain discharge proofs live in
    [Kcert.Analyses.tpu.TpuDomainDischargeTheory]. *)

From Stdlib Require Import ZArith.ZArith Bool.Bool.
Open Scope Z_scope.

Inductive tpu_vpu_op : Type :=
| TpuVpuExp
| TpuVpuTanh
| TpuVpuRsqrt
| TpuVpuRecip.

Record tpu_domain_envelope : Type := {
  tpu_lo_num : Z;
  tpu_lo_den : Z;
  tpu_hi_num : Z;
  tpu_hi_den : Z;
  tpu_rel_err_num : Z;
  tpu_rel_err_den : Z
}.

Definition tpu_domain_validb (env : tpu_domain_envelope) : bool :=
  (0 <? tpu_lo_den env) &&
  (0 <? tpu_hi_den env) &&
  (0 <? tpu_rel_err_den env) &&
  (tpu_lo_num env * tpu_hi_den env <=? tpu_hi_num env * tpu_lo_den env) &&
  (0 <=? tpu_rel_err_num env).

Definition tpu_vpu_profile_params : Type :=
  tpu_vpu_op -> tpu_domain_envelope.

(** Pure [ZArith] rational domain membership:
    [tpu_lo_num / tpu_lo_den <= x_num / x_den <= tpu_hi_num / tpu_hi_den]
    with strictly positive denominators. *)
Definition tpu_in_domain_q (env : tpu_domain_envelope) (x_num x_den : Z) : Prop :=
  0 < x_den /\
  0 < tpu_lo_den env /\
  0 < tpu_hi_den env /\
  tpu_lo_num env * x_den <= x_num * tpu_lo_den env /\
  x_num * tpu_hi_den env <= tpu_hi_num env * x_den.

(** Conditional hardware conformance premise for an approximated VPU op:
    on any input [x_num / x_den] in [tpu_in_domain_q (params op)], the hardware
    output [hw x_num] stays within relative error
    [tpu_rel_err_num / tpu_rel_err_den] of the exact reference [ideal x_num]. *)
Definition tpu_vpu_conformance
    (params : tpu_vpu_profile_params) (op : tpu_vpu_op)
    (x_den : Z) (ideal hw : Z -> Z) : Prop :=
  let env := params op in
  forall x_num,
    tpu_in_domain_q env x_num x_den ->
    0 < tpu_rel_err_den env /\
    Z.abs (hw x_num - ideal x_num) * tpu_rel_err_den env <=
      tpu_rel_err_num env * Z.abs (ideal x_num).
