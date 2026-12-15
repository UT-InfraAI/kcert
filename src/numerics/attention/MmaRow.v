(** Lift the per-instruction Hopper conformance premise to a signed output
    coordinate. The source row, structural prefix, and post-dot scale are
    shared with the scalar source binder and the four-stage QK/softmax/PV. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput PolicyOperations PolicyChains.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.profiles.h100_v0 Require Import MmaTf32Numerics.
From Kcert.Analyses.attention Require Import SdpaSourceTemplate.
From Kcert.Analyses.split_tf32 Require Import H100Tf32Profile.
From Kcert.Numerics.attention Require Import SignedAccumulator RowOutput DirectSoftmax Tile64 Tf32Score WideScore MmaScore.
Open Scope R_scope.

Theorem sdpa_mma_prefix_row : forall native wide causal keys row d scale q k v dot,
 (row<keys<=16384)%nat -> (d<=128)%nat -> (d mod 8=0)%nat -> sdpa_sscale_ok scale=true ->
 let live:=sdpa_live_keys causal keys row in let power:=sdpa_input_power wide (Z.of_nat d) scale in
 (forall j i,(j<live)%nat -> (i<d)%nat ->
    value_premise_wordb power (q (row*d+i)%nat)=true /\ value_premise_wordb power (k (j*d+i)%nat)=true /\
    normal_premise_wordb (q (row*d+i)%nat)=true /\ normal_premise_wordb (k (j*d+i)%nat)=true) ->
 (forall j,(j<live)%nat -> value_premise_wordb 0 (v j)=true) ->
 h100_mma_tf32_numerical_conformance native ->
 (forall j,(j<live)%nat -> sdpa_mma_trace native (sdpa_mma_round q) (sdpa_mma_round k) d
    (16*(row/16)) (8*(j/8)) (row mod 16) (j mod 8) (dot j)) ->
 let strict j:=sdpa_postscale scale (policy_fma_chain (fun i=>q (row*d+i)%nat) (fun i=>k (j*d+i)%nat) d) in
 let rounded j:=sdpa_postscale scale (dot j) in
 let fused:=attention_output (sdpa_key_width live) rounded v (sdpa_tiles live) in
 let staged:=policy_fma_chain (sdpa_safe_probability live strict) v live in
 let ordered:=attention_output (sdpa_key_width live) strict v (sdpa_tiles live) in
 policy_finite fused /\ policy_finite staged /\ policy_finite ordered /\
 Rabs (fp32_word_real fused-fp32_word_real staged)<=27/1000 /\
 Rabs (fp32_word_real fused-fp32_word_real ordered)<=332/10000.
Proof.
 intros native wide causal keys row d s q k v dot Shape D Div Good live power Words V Hw Run strict rounded fused staged ordered.
 destruct (sdpa_bound_input_domain wide d s D Good) as [Scale [Bounds [Mass Inputs]]].
 set (B:=sdpa_qk_limit wide d s) in *;fold power in Inputs.
 assert (Scores:forall j,(j<live)%nat -> policy_finite (strict j) /\ policy_finite (rounded j) /\
    Rabs (fp32_word_real (strict j))<=33/2 /\ Rabs (fp32_word_real (rounded j))<=33/2 /\
    Rabs (fp32_word_real (rounded j)-fp32_word_real (strict j))<=2/100).
 { intros j J;assert (Qr:(16*(row/16)+row mod 16=row)%nat) by (symmetry;apply Nat.div_mod;lia).
   assert (Kr:(8*(j/8)+j mod 8=j)%nat) by (symmetry;apply Nat.div_mod;lia).
   specialize (sdpa_mma_scaled_scores native q k d (16*(row/16))%nat (8*(j/8))%nat (row mod 16)%nat (j mod 8)%nat (dot j) B s
     ltac:(apply Nat.mod_upper_bound;lia) ltac:(apply Nat.mod_upper_bound;lia) D Div Bounds) as H.
   rewrite Qr,Kr in H;apply H;try assumption;[| |apply Run;exact J].
   - intros i I;destruct (Words j i J I) as [Q [K [N M]]];destruct (Inputs _ Q),(Inputs _ K);repeat split;assumption.
   - intros i I;destruct (Words j i J I) as [Q [K _]];destruct (Inputs _ Q),(Inputs _ K);split;assumption. }
 assert (L:(0<live<=16384)%nat) by (unfold live,sdpa_live_keys;destruct causal;lia).
 assert (F:forall j,(j<live)%nat -> policy_finite (strict j) /\ -33/2<=fp32_word_real (strict j)<= -33/2+33).
 { intros j J;destruct (Scores j J) as [A [_ [E _]]];apply Rabs_le_inv in E;split;[assumption|lra]. }
 destruct (sdpa_perturbed_materialized_row live strict rounded v (-33/2) (2/100) (27/1000)
  ltac:(lra) ltac:(lra) L ltac:(intros;apply sdpa_unit_input,V;assumption) F
  ltac:(intros j J;destruct (Scores j J) as [_ [T [_ [E Delta]]]];apply Rabs_le_inv in E;split;[exact T|split;lra])) as [FF [SF Error]].
 destruct (sdpa_perturbed_materialized_row live strict strict v (-33/2) (1/100000) (62/10000)
  ltac:(lra) ltac:(lra) L ltac:(intros;apply sdpa_unit_input,V;assumption) F
  ltac:(intros j J;destruct (F j J);split;[assumption|split;[assumption|rewrite Rminus_diag,Rabs_R0;lra]])) as [OF [_ Other]].
 fold fused staged in FF,SF,Error;fold staged ordered in OF,Other;split;[exact FF|split;[exact SF|split;[exact OF|split;[exact Error|]]]].
 apply Rabs_le_inv in Error,Other;apply Rabs_le;lra.
Qed.

(** The identical prefix-row guarantee under the A100 TF32 MMA device premise
    [a100_mma_tf32_numerical_conformance] (sm_80). *)
Theorem a100_sdpa_mma_prefix_row : forall native wide causal keys row d scale q k v dot,
 (row<keys<=16384)%nat -> (d<=128)%nat -> (d mod 8=0)%nat -> sdpa_sscale_ok scale=true ->
 let live:=sdpa_live_keys causal keys row in let power:=sdpa_input_power wide (Z.of_nat d) scale in
 (forall j i,(j<live)%nat -> (i<d)%nat ->
    value_premise_wordb power (q (row*d+i)%nat)=true /\ value_premise_wordb power (k (j*d+i)%nat)=true /\
    normal_premise_wordb (q (row*d+i)%nat)=true /\ normal_premise_wordb (k (j*d+i)%nat)=true) ->
 (forall j,(j<live)%nat -> value_premise_wordb 0 (v j)=true) ->
 a100_mma_tf32_numerical_conformance native ->
 (forall j,(j<live)%nat -> sdpa_mma_trace native (sdpa_mma_round q) (sdpa_mma_round k) d
    (16*(row/16)) (8*(j/8)) (row mod 16) (j mod 8) (dot j)) ->
 let strict j:=sdpa_postscale scale (policy_fma_chain (fun i=>q (row*d+i)%nat) (fun i=>k (j*d+i)%nat) d) in
 let rounded j:=sdpa_postscale scale (dot j) in
 let fused:=attention_output (sdpa_key_width live) rounded v (sdpa_tiles live) in
 let staged:=policy_fma_chain (sdpa_safe_probability live strict) v live in
 let ordered:=attention_output (sdpa_key_width live) strict v (sdpa_tiles live) in
 policy_finite fused /\ policy_finite staged /\ policy_finite ordered /\
 Rabs (fp32_word_real fused-fp32_word_real staged)<=27/1000 /\
 Rabs (fp32_word_real fused-fp32_word_real ordered)<=332/10000.
Proof.
 intros native wide causal keys row d scale q k v dot H1 H2 H3 H4 live power H5 H6 Ha100 H7.
 eapply sdpa_mma_prefix_row; try eassumption.
 apply a100_implies_h100_mma_tf32_conformance; exact Ha100.
Qed.
