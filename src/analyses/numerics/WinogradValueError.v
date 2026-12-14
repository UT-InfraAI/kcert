(** The declared word of the Winograd machine (#466) against the exact transposed convolution.

    [wg_value] (spec/machine/WinogradConv.v) is the strict FP32 Winograd F(2x2, 3x3) word of an
    output: [wg_output] of its tile's input patches and its channel's flipped filters. Every such
    word is finite and within the proved bound ([winograd_output_error],
    spec/numerics/PolicyWinograd.v) of the exact correlation of the real input and weight words,
    for words of magnitude at most 2^20 and at most 2^20 input channels. *)
From Stdlib Require Import Arith.PeanoNat Lia Reals.Reals.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding PolicyOperations PolicyChains PolicyWinograd.
From Kcert.Spec.machine Require Import WinogradConv.

Theorem wg_value_error : forall s W X idx,
  let r:=(idx/wg_out_plane s)%nat in let p:=(idx mod wg_out_plane s)%nat in
  let oh:=(p/wg_out_w s)%nat in let ow:=(p mod wg_out_w s)%nat in
  let d:=fun ic=>wg_patch s X (r/wg_oc s) (oh/2) (ow/2) ic in let w:=fun ic=>wg_filter s W (r mod wg_oc s) ic in
  (INR (wg_ic s)<=wg_L)%R ->
  (forall ic,(ic<wg_ic s)%nat -> wg_word_bounded (d ic) 4 4 /\ wg_word_bounded (w ic) 3 3) ->
  policy_finite (wg_value s W X idx) /\
  (Rabs (fp32_word_real (wg_value s W X idx)-
    wr_correlation (fun ic=>wg_real (d ic)) (fun ic=>wg_real (w ic)) (wg_ic s) (oh mod 2) (ow mod 2))<=
  ((1+fp32_u)^4-1)*wg_footprint (fun a b=>Rabs (wr_M (fun ic=>wg_real (d ic)) (fun ic=>wg_real (w ic)) (wg_ic s) a b))
    (oh mod 2) (ow mod 2)+
  (1+fp32_u)^4*wg_footprint (wg_chain_error (fun ic=>wg_real (d ic)) (fun ic=>wg_real (w ic)) (wg_ic s)) (oh mod 2) (ow mod 2))%R.
Proof.
  intros s W X idx r p oh ow d w N Words.
  apply winograd_output_error;[apply Nat.mod_upper_bound;lia|apply Nat.mod_upper_bound;lia|exact N|exact Words].
Qed.
