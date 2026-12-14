(** Root constants and the row prefix of the ordered GEMM source. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceIteration Tf32SourcePrefix.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmSourceIteration GemmSourceFacts.
Import ListNotations.
Open Scope Z_scope.

(** The A row base: [r*P], or [(r/RB)*SA + (r mod RB)*P] for a batched A (#425),
    or [(r/RB)*SA + r mod RB] for a batched transposed A (#457). A transposed A
    without batches has no row term. *)
Definition gm_abase f r pitch rb sa :=
  if gf_ab f then r/rb*sa+(if gf_at f then r mod rb else r mod rb*pitch) else r*pitch.
Definition gm_a_row_term f r pitch rb sa := if gm_at_row f then 0 else gm_abase f r pitch rb sa.

(** One index instruction of a pure prefix, whose operands are known. *)
Ltac gm_pure_head Context E Run H Keep :=
  let o:=fresh "o" in let O:=fresh "O" in let Rs:=fresh "Rs" in
  destruct (tc_erase_scalar_inv _ _ _ _ E) as [o [-> [O Rs]]];cbn in O,Rs;
  cbn [eval_pure_prefix] in Run;
  lazymatch type of Run with bind_execution (eval_pure_instruction ?iw ?ctx ?i ?env) _=Returned _=>
    let next:=fresh "e" in let I:=fresh "I" in
    destruct (eval_pure_instruction iw ctx i env) as [next|x| |x|x] eqn:I;cbn [bind_execution] in Run;try discriminate;
    let vs:=fresh "vs" in let v:=fresh "v" in let L:=fresh "L" in let V:=fresh "V" in let B:=fresh "B" in
    destruct (tc_pure_scalar _ _ _ _ _ _ Context I) as [vs [v [L [V B]]]];clear I;
    cbn [lookup_scalars] in L;
    repeat match goal with Hb:env ?x=Some (ScalarBinding _) |- _=>
      match type of L with context[env x] =>rewrite Hb in L end end;
    cbn [bind_execution] in L;injection L as <-;
    apply (tc_eval_binary _ _ (match scalar_instruction o with Binary c=>c | _=>Add end)) in V;
      [|rewrite O;reflexivity|rewrite O;cbn;tauto];
    rewrite O,Rs in V;cbn [tc_binary_value] in V;
    rewrite tc_make_index_small in V by (change (scalar_half Index64 Index) with 9223372036854775808;nia);
    subst v;pose proof (tc_fresh _ _ _ _ B) as H;
    apply (fun K=>tc_keeps_trans _ _ _ K (tc_keeps_fresh _ _ _ _ B)) in Keep;
    repeat match goal with Hb:env ?x=Some ?b |- _=>apply (tc_fresh_keep _ _ _ _ _ _ B) in Hb end;
    clear B
  end.

(** The row-prefix values of output row [r] (#411): the batch offset
    [(r/RB)*SB] when batched, the A base of a row-major or batched A, and [r*N]. *)
Theorem gm_row_prefix : forall f syntax ids context entered rowenv r pitch n rb sb sa,
  check_execution_context Index64 context=Returned tt ->
  map tc_erase (wf_row_prefix syntax)=gm_row_template f syntax ids ->
  entered (wf_row syntax)=Some (ScalarBinding (Bits Index r)) ->
  entered (gid_pitch ids)=Some (ScalarBinding (Bits Index pitch)) -> entered (gid_columns ids)=Some (ScalarBinding (Bits Index n)) ->
  (gf_batched f=true -> entered (gid_brows ids)=Some (ScalarBinding (Bits Index rb))) ->
  (gf_batched f=true -> entered (gid_bstride ids)=Some (ScalarBinding (Bits Index sb))) ->
  (gf_batched f=true -> 0<rb) ->
  (gf_ab f=true -> entered (gid_astride ids)=Some (ScalarBinding (Bits Index sa))) ->
  (gf_ab f=true -> gf_batched f=true) ->
  0<=r<scalar_half Index64 Index -> 0<=pitch -> 0<=n -> 0<=rb -> 0<=sb -> 0<=sa ->
  gm_a_row_term f r pitch rb sa+r*n+r/rb*sb<scalar_half Index64 Index ->
  eval_pure_prefix Index64 context (wf_row_prefix syntax) entered=Returned rowenv ->
  tc_keeps entered rowenv /\
  (gm_at_row f=false -> rowenv (gid_abase ids)=Some (ScalarBinding (Bits Index (gm_abase f r pitch rb sa)))) /\
  (gf_batched f=true -> rowenv (gid_bbat ids)=Some (ScalarBinding (Bits Index (r/rb*sb)))) /\
  rowenv (gid_cbase ids)=Some (ScalarBinding (Bits Index (r*n))).
Proof.
  intros f syntax ids context entered rowenv r pitch n rb sb sa Context Row Hr Hp Hn Hrb Hsb Rb Hsa AbBatched
    R0 P0 N0 RB0 SB0 SA0 Bound Run.
  assert (Keep:tc_keeps entered entered) by (intros id binding Known;exact Known).
  assert (RN:0<=r*n) by nia;assert (Q0:0<=r/rb) by (apply Z_div_nonneg_nonneg;lia);assert (QS:0<=r/rb*sb) by nia.
  unfold gm_row_template,gm_batch_row_template,gm_a_row_template in Row;unfold gm_a_row_term,gm_abase,gm_at_row in Bound|-*.
  change (scalar_half Index64 Index) with 9223372036854775808 in Bound,R0.
  destruct (gf_ab f) eqn:Ab.
  { rewrite (AbBatched eq_refl) in Hrb,Hsb,Rb,Row|-*.
    specialize (Hrb eq_refl);specialize (Hsb eq_refl);specialize (Rb eq_refl);specialize (Hsa eq_refl).
    destruct (gf_at f) eqn:At;cbn [andb negb] in Bound|-*;cbn [app] in Row.
    { (* a batched transposed A (#457): [bq; bbat; ar; abat; abase; cbase] *)
      destruct (wf_row_prefix syntax) as [|i0 [|i1 [|i2 [|i3 [|i4 [|i5 [|]]]]]]];cbn [map] in Row;try discriminate;
        injection Row as E0 E1 E2 E3 E4 E5.
      assert (QR:r/rb<=r) by (apply Z.div_le_upper_bound;nia).
      assert (M0:0<=r mod rb<rb) by (apply Z.mod_pos_bound;lia).
      assert (MR:r mod rb<=r) by (apply Z.mod_le;lia).
      assert (QA:0<=r/rb*sa) by nia.
      gm_pure_head Context E0 Run Hq Keep.
      gm_pure_head Context E1 Run Hbbat Keep.
      gm_pure_head Context E2 Run Har Keep.
      gm_pure_head Context E3 Run Habat Keep.
      gm_pure_head Context E4 Run Habase Keep.
      gm_pure_head Context E5 Run Hcbase Keep.
      cbn [eval_pure_prefix] in Run;injection Run as <-.
      split;[exact Keep|split;[intros _;exact Habase|split;[intros _;exact Hbbat|exact Hcbase]]]. }
    (* a batched A (#425): [bq; bbat; ar; abat; arp; abase; cbase] *)
    destruct (wf_row_prefix syntax) as [|i0 [|i1 [|i2 [|i3 [|i4 [|i5 [|i6 [|]]]]]]]];cbn [map] in Row;try discriminate;
      injection Row as E0 E1 E2 E3 E4 E5 E6.
    assert (QR:r/rb<=r) by (apply Z.div_le_upper_bound;nia).
    assert (M0:0<=r mod rb<rb) by (apply Z.mod_pos_bound;lia).
    assert (MR:r mod rb<=r) by (apply Z.mod_le;lia).
    assert (QA:0<=r/rb*sa) by nia;assert (MP:0<=r mod rb*pitch) by nia.
    gm_pure_head Context E0 Run Hq Keep.
    gm_pure_head Context E1 Run Hbbat Keep.
    gm_pure_head Context E2 Run Har Keep.
    gm_pure_head Context E3 Run Habat Keep.
    gm_pure_head Context E4 Run Harp Keep.
    gm_pure_head Context E5 Run Habase Keep.
    gm_pure_head Context E6 Run Hcbase Keep.
    cbn [eval_pure_prefix] in Run;injection Run as <-.
    split;[exact Keep|split;[intros _;exact Habase|split;[intros _;exact Hbbat|exact Hcbase]]]. }
  destruct (gf_batched f) eqn:Batched;destruct (gf_at f) eqn:At;cbn [app] in Row;cbn [andb negb] in Bound|-*.
  - specialize (Hrb eq_refl);specialize (Hsb eq_refl);specialize (Rb eq_refl).
    destruct (wf_row_prefix syntax) as [|i0 [|i1 [|i2 [|]]]];cbn [map] in Row;try discriminate;injection Row as E0 E1 E2.
    assert (QR:r/rb<=r) by (apply Z.div_le_upper_bound;nia).
    gm_pure_head Context E0 Run Hq Keep.
    gm_pure_head Context E1 Run Hbbat Keep.
    gm_pure_head Context E2 Run Hcbase Keep.
    cbn [eval_pure_prefix] in Run;injection Run as <-.
    split;[exact Keep|split;[discriminate|split;[intros _;exact Hbbat|exact Hcbase]]].
  - specialize (Hrb eq_refl);specialize (Hsb eq_refl);specialize (Rb eq_refl).
    destruct (wf_row_prefix syntax) as [|i0 [|i1 [|i2 [|i3 [|]]]]];cbn [map] in Row;try discriminate;injection Row as E0 E1 E2 E3.
    assert (QR:r/rb<=r) by (apply Z.div_le_upper_bound;nia).
    assert (RP:0<=r*pitch) by nia.
    gm_pure_head Context E0 Run Hq Keep.
    gm_pure_head Context E1 Run Hbbat Keep.
    gm_pure_head Context E2 Run Habase Keep.
    gm_pure_head Context E3 Run Hcbase Keep.
    cbn [eval_pure_prefix] in Run;injection Run as <-.
    split;[exact Keep|split;[intros _;exact Habase|split;[intros _;exact Hbbat|exact Hcbase]]].
  - destruct (wf_row_prefix syntax) as [|i0 [|]];cbn [map] in Row;try discriminate;injection Row as E0.
    gm_pure_head Context E0 Run Hcbase Keep.
    cbn [eval_pure_prefix] in Run;injection Run as <-.
    split;[exact Keep|split;[discriminate|split;[discriminate|exact Hcbase]]].
  - destruct (wf_row_prefix syntax) as [|i0 [|i1 [|]]];cbn [map] in Row;try discriminate;injection Row as E0 E1.
    assert (RP:0<=r*pitch) by nia.
    gm_pure_head Context E0 Run Habase Keep.
    gm_pure_head Context E1 Run Hcbase Keep.
    cbn [eval_pure_prefix] in Run;injection Run as <-.
    split;[exact Keep|split;[intros _;exact Habase|split;[discriminate|exact Hcbase]]].
Qed.
