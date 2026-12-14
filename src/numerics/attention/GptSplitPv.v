(** The archived Hopper TF32 pipeline computes PV with three source
    scalar FP32 FMAs per key: low/high, high/low, high/high. Its error
    is charged to the absolute mass of the materialized probabilities. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Arith.PeanoNat Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding FloatingUnits
 PolicyOperations PolicySums PolicyChains PolicySoftmax.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm SplitTf32Gemm.
From Kcert.Analyses.numerics Require Import SplitTf32Words SplitTf32Policy.
From Kcert.Numerics.online Require Import RowTail.
From Kcert.Numerics.attention Require Import SignedAccumulator.
Open Scope R_scope.

Definition gpt_split_a (x:nat->Z) (t:nat) := sg_part_a (t mod 3) (x (t/3)%nat).
Definition gpt_split_b (y:nat->Z) (t:nat) := sg_part_b (t mod 3) (y (t/3)%nat).
Definition gpt_split_chain x y n := policy_fold (fun j acc=>gt_split_step (x j) (y j) acc) 0%Z n.

Lemma gpt_split_index : forall i r,(r<3)%nat ->
 ((3*i+r)/3=i /\ (3*i+r) mod 3=r)%nat.
Proof.
 intros i r R;split;symmetry;[apply Nat.div_unique with (r:=r)|apply Nat.mod_unique with (q:=i)];lia.
Qed.
Lemma gpt_split_project : forall x y i r,(r<3)%nat ->
 gpt_split_a x (3*i+r)=sg_part_a r (x i) /\ gpt_split_b y (3*i+r)=sg_part_b r (y i).
Proof. intros;destruct (gpt_split_index i r H);unfold gpt_split_a,gpt_split_b;rewrite H0,H1;auto. Qed.
Lemma gpt_split_chain_order : forall x y n,gpt_split_chain x y n=policy_fma_chain (gpt_split_a x) (gpt_split_b y) (3*n).
Proof.
 intros x y;induction n as [|n IH];[reflexivity|].
 unfold gpt_split_chain,policy_fma_chain in *;replace (3*S n)%nat with (S(S(S(3*n)))) by lia.
 cbn [policy_fold];rewrite <-IH.
 replace (S(S(3*n))) with (3*n+2)%nat by lia;replace (S(3*n)) with (3*n+1)%nat by lia.
 destruct (gpt_split_project x y n 0 ltac:(lia)) as [A B],(gpt_split_project x y n 1 ltac:(lia)) as [C D],
   (gpt_split_project x y n 2 ltac:(lia)) as [E F].
 rewrite Nat.add_0_r in A,B;rewrite A,B,C,D,E,F;reflexivity.
Qed.

Lemma gpt_split_small : forall w,policy_finite w -> Rabs (fp32_word_real w)<=4 -> tc_smallb w=true.
Proof.
 intros w [W F] B;destruct (finite_units_complete _ _ W F) as [u U].
 destruct (finite_units_reference _ _ _ U) as [_ R];apply (sw_small_of_units w u U);apply lt_IZR.
 change (fp32_word_real w=IZR u*bpow radix2 (-149)) in R;rewrite R,Rabs_mult,<-abs_IZR in B.
 change (Rabs (bpow radix2 (-149))) with (Rabs (/713623846352979940529142984724747568191373312)) in B.
 rewrite Rabs_pos_eq in B by lra;change (IZR (2^205)) with 51422017416287688817342786954917203280710495801049370729644032;lra.
Qed.
Lemma gpt_split_rna_finite : forall w,floating_raw_valid Binary32 w -> tc_smallb w=true -> policy_finite (gt_split_hi w).
Proof.
 intros w W S;destruct (sw_rna_units w W S) as [p [j [_ [U _]]]];destruct (finite_units_reference _ _ _ U) as [F _].
 split;[apply (finite_units_valid _ _ _ U)|assumption].
Qed.
Lemma gpt_split_parts : forall w,policy_finite w -> Rabs (fp32_word_real w)<=4 ->
 let x:=Rabs (fp32_word_real w) in
 policy_finite (gt_split_hi w) /\ policy_finite (gt_split_lo w) /\
 Rabs (fp32_word_real (gt_split_hi w))<=1001/1000*x+1/10^12 /\
 Rabs (fp32_word_real (gt_split_lo w))<=1/1000*x+1/10^12.
Proof.
 intros w W B x;pose proof (gpt_split_small w W B) as S;destruct (sg_split_real w (proj1 W) S) as [H L].
 destruct (sw_difference_exact w (proj1 W) S) as [V [_ D]].
 split;[apply gpt_split_rna_finite;[apply W|assumption]|split;[apply gpt_split_rna_finite;assumption|]].
 unfold sg_residual,sg_delta,sg_tau in H,L;change (bpow radix2 (-137)) with (/174224571863520493293247799005065324265472) in H,L.
 pose proof (Rabs_pos (fp32_word_real w)) as Pos;fold x in H,Pos.
 pose proof (attention_abs_from_error (fp32_word_real (gt_split_hi w)) (fp32_word_real w)) as A;fold x in A.
 rewrite (Rabs_minus_sym (fp32_word_real (gt_split_hi w))) in A.
 pose proof (attention_abs_from_error (fp32_word_real (gt_split_lo w)) (fp32_word_real w-fp32_word_real (gt_split_hi w))) as C.
 rewrite (Rabs_minus_sym (fp32_word_real (gt_split_lo w))) in C;split;lra.
Qed.
Lemma gpt_split_local_error : forall x y,policy_finite x -> policy_finite y ->
 Rabs (fp32_word_real x)<=4 -> Rabs (fp32_word_real y)<=4 ->
 let a:=fp32_word_real x in let b:=fp32_word_real y in
 let hx:=fp32_word_real (gt_split_hi x) in let lx:=fp32_word_real (gt_split_lo x) in
 let hy:=fp32_word_real (gt_split_hi y) in let ly:=fp32_word_real (gt_split_lo y) in
 Rabs (a*b-(lx*hy+hx*ly+hx*hy))<=1/100000*Rabs a+1/10^12 /\
 Rabs (lx*hy)+Rabs (hx*ly)+Rabs (hx*hy)<=41/10*Rabs a+1/10^9.
Proof.
 intros x y X Y AX BY a b hx lx hy ly.
 destruct (sg_split_real x (proj1 X) (gpt_split_small x X AX)) as [Rx Ex],
  (sg_split_real y (proj1 Y) (gpt_split_small y Y BY)) as [Ry Ey].
 pose proof (sg_product_split a b hx lx hy ly Rx Ex Ry Ey) as P.
 fold a in AX;fold b in BY;pose proof (Rabs_pos a) as A;pose proof (Rabs_pos b) as B.
 split.
 - eapply Rle_trans;[exact P|]. unfold sg_split_error,sg_residual,sg_delta,sg_tau.
   change (bpow radix2 (-137)) with (/174224571863520493293247799005065324265472).
   assert (Rabs a*Rabs b<=4*Rabs a) by nra;nra.
 - destruct (gpt_split_parts x X AX) as [_ [_ [HX LX]]],(gpt_split_parts y Y BY) as [_ [_ [HY LY]]].
   fold a hx lx in HX,LX;fold b hy ly in HY,LY;rewrite !Rabs_mult.
   assert (H:Rabs hy<=401/100) by lra;assert (L:Rabs ly<=1/200) by lra.
   assert (A1:Rabs lx*Rabs hy<=(1/1000*Rabs a+1/10^12)*(401/100)) by (apply Rmult_le_compat;try apply Rabs_pos;lra).
   assert (A2:Rabs hx*Rabs ly<=(1001/1000*Rabs a+1/10^12)*(1/200)) by (apply Rmult_le_compat;try apply Rabs_pos;lra).
   assert (A3:Rabs hx*Rabs hy<=(1001/1000*Rabs a+1/10^12)*(401/100)) by (apply Rmult_le_compat;try apply Rabs_pos;lra).
   lra.
Qed.

Lemma gpt_split_sums : forall x y n,(n<=512)%nat ->
 (forall i,(i<n)%nat -> policy_finite (x i) /\ Rabs (fp32_word_real (x i))<=4 /\
   policy_finite (y i) /\ Rabs (fp32_word_real (y i))<=4) ->
 policy_sum n (fun j=>Rabs (fp32_word_real (x j)))<=101/100 ->
 policy_product_abs (gpt_split_a x) (gpt_split_b y) (3*n)<=21/5 /\
 Rabs (policy_product_sum x y n-policy_product_sum (gpt_split_a x) (gpt_split_b y) (3*n))<=11/1000000.
Proof.
 intros x y n N Words Mass.
 set (term:=fun t=>fp32_word_real (gpt_split_a x t)*fp32_word_real (gpt_split_b y t)).
 set (full:=fun j=>fp32_word_real (x j)*fp32_word_real (y j)).
 set (mag:=fun j=>Rabs (fp32_word_real (x j))) in *.
 assert (T:forall j,(j<n)%nat ->
   Rabs (full j-(term (3*j)%nat+term (3*j+1)%nat+term (3*j+2)%nat))<=1/100000*mag j+1/10^12 /\
   Rabs (term (3*j)%nat)+Rabs (term (3*j+1)%nat)+Rabs (term (3*j+2)%nat)<=41/10*mag j+1/10^9).
 { intros j J;unfold full,term,mag;destruct (gpt_split_project x y j 0 ltac:(lia)) as [A B],
   (gpt_split_project x y j 1 ltac:(lia)) as [C D],(gpt_split_project x y j 2 ltac:(lia)) as [E F];
   rewrite Nat.add_0_r in A,B;rewrite A,B,C,D,E,F.
   destruct (Words j J) as [X [AX [Y BY]]];exact (gpt_split_local_error _ _ X Y AX BY). }
 assert (Cap:INR n<=512) by (apply le_INR in N;replace (INR 512) with 512 in N by (rewrite INR_IZR_INZ;reflexivity);assumption).
 change (policy_sum (3*n) (fun k=>Rabs (term k))<=21/5 /\ Rabs (policy_sum n full-policy_sum (3*n) term)<=11/1000000).
 rewrite (sg_policy_sum_triple n (fun k=>Rabs (term k))),(sg_policy_sum_triple n term).
 split.
 - eapply Rle_trans with (policy_sum n (fun j=>41/10*mag j+1/10^9)).
   + apply policy_sum_le;intros;apply T;assumption.
   + rewrite policy_sum_plus,policy_sum_scale,policy_sum_const;lra.
 - rewrite sg_policy_sum_minus;eapply Rle_trans with (policy_sum n (fun j=>1/100000*mag j+1/10^12)).
   + apply policy_sum_abs_le;intros;apply T;assumption.
   + rewrite policy_sum_plus,policy_sum_scale,policy_sum_const;lra.
Qed.

(** Up to 1536 source FMAs. The loose |V|<=4 radius also covers GPT44. *)
Theorem gpt_split_pv_dot : forall x y n,(n<=512)%nat ->
 (forall i,(i<n)%nat -> policy_finite (x i) /\ Rabs (fp32_word_real (x i))<=4 /\
   policy_finite (y i) /\ Rabs (fp32_word_real (y i))<=4) ->
 policy_sum n (fun j=>Rabs (fp32_word_real (x j)))<=101/100 ->
 policy_finite (gpt_split_chain x y n) /\
 Rabs (fp32_word_real (gpt_split_chain x y n)-policy_product_sum x y n)<=45/100000.
Proof.
 intros x y n N Words M;rewrite gpt_split_chain_order.
 destruct (gpt_split_sums x y n N Words M) as [Bound Split].
 pose (a:=gpt_split_a x);pose (b:=gpt_split_b y);fold a b in Bound,Split |- *.
 assert (Finite:forall j,(j<3*n)%nat -> policy_finite (a j) /\ policy_finite (b j)).
 { intros j J;assert (I:(j/3<n)%nat) by (apply Nat.div_lt_upper_bound;lia).
   destruct (Words _ I) as [X [AX [Y BY]]].
   destruct (gpt_split_parts _ X AX) as [HX [LX _]],(gpt_split_parts _ Y BY) as [HY [LY _]].
   unfold a,b,gpt_split_a,gpt_split_b,sg_part_a,sg_part_b;destruct (Nat.eqb (j mod 3) 0),(Nat.eqb (j mod 3) 1);auto. }
 assert (Nreal:INR (3*n)<=1536).
 { assert (H:(3*n<=1536)%nat) by lia;apply le_INR in H;replace (INR 1536) with 1536 in H by (rewrite INR_IZR_INZ;reflexivity);assumption. }
 pose (g:=(1+fp32_u)^(3*n)). assert (G:1<=g<=1+1/10000).
 { unfold g;split;[apply policy_pow_ge_one;rewrite fp32_u_value;lra|].
   pose proof (policy_gamma_bound fp32_u (3*n) ltac:(rewrite fp32_u_value;lra) ltac:(rewrite fp32_u_value;lra)).
   assert (INR (3*n)*fp32_u/(1-INR (3*n)*fp32_u)<=1/10000) by (apply row_div_le;rewrite fp32_u_value;lra);lra. }
 pose proof (pos_INR (3*n));assert (P:0<=policy_product_abs a b (3*n)) by (apply policy_sum_nonneg;intros;apply Rabs_pos).
 assert (Scale:g*policy_product_abs a b (3*n)<= (1+1/10000)*(21/5)) by (apply Rmult_le_compat;lra).
 assert (Err:(g-1)*policy_product_abs a b (3*n)<=1/10000*(21/5)) by (apply Rmult_le_compat;lra).
 assert (Tiny:(INR (3*n)+1)*g<=1537*(1+1/10000)) by (apply Rmult_le_compat;lra).
 assert (INR (3*n)*g<=(INR (3*n)+1)*g) by nra.
 destruct (policy_fma_chain_error a b (3*n) Finite ltac:(fold g;unfold policy_overflow;rewrite policy_tiny_value;lra)) as [F E].
 fold g in E;rewrite policy_tiny_value in E;split;[assumption|].
 replace (fp32_word_real (policy_fma_chain a b (3*n))-policy_product_sum x y n) with
  ((fp32_word_real (policy_fma_chain a b (3*n))-policy_product_sum a b (3*n))+(policy_product_sum a b (3*n)-policy_product_sum x y n)) by ring.
 eapply Rle_trans;[apply Rabs_triang|];rewrite (Rabs_minus_sym (policy_product_sum a b (3*n)));lra.
Qed.

From Kcert.Numerics.attention Require Import WarpSoftmax512 Decomposed RowOutput.

Lemma gpt_split_distance : forall x y z a b,Rabs (x-y)<=a -> Rabs (y-z)<=b -> Rabs (x-z)<=a+b.
Proof. intros x y z a b A B;apply Rabs_le_inv in A,B;apply Rabs_le;lra. Qed.

(** The captured warp row includes all 512 columns, even in causal rows. *)
Theorem gpt_split_softmax_pv : forall p n score v low radius,(p=1 \/ p=4)%nat -> (0<n<=512)%nat -> 0<=radius<=4 ->
 (forall j,(j<n)%nat -> policy_finite (score j) /\ low<=fp32_word_real (score j)<=low+33) ->
 (forall j,(j<512)%nat -> policy_finite (v j) /\ Rabs (fp32_word_real (v j))<=radius) ->
 let prob:=gpt512_probability p n score in let out:=gpt_split_chain prob v 512 in
 policy_finite out /\ Rabs (fp32_word_real out-attention_mean n score (fun j=>fp32_word_real (v j)))<=
 45/100000+102/100000*radius.
Proof.
 intros p n s v low radius P N R W V prob out.
 set (pr:=fun i=>if (i<?n)%nat then row_exact n s i else 0).
 assert (Pos:forall i,0<=pr i).
 { intros i;unfold pr;destruct (i<?n)%nat;[left;exact (policy_softmax_positive n (fun j=>fp32_word_real (s j)) i (proj1 N))|lra]. }
 assert (Total:policy_sum 512 pr=1) by (unfold pr;rewrite gpt512_zero_tail by lia;exact (policy_softmax_sum n (fun j=>fp32_word_real (s j)) (proj1 N))).
 assert (Approx:forall i,(i<512)%nat -> policy_finite (prob i) /\
  Rabs (fp32_word_real (prob i)-pr i)<=1/1000*pr i+1/45000000).
 { intros i I;unfold pr;destruct (i<?n)%nat eqn:In.
   - apply Nat.ltb_lt in In;apply (gpt512_probability_error p n s low);assumption.
   - apply Nat.ltb_ge in In;destruct (gpt512_masked_probability p n s low i P N In W) as [F Z];fold prob in F,Z.
     split;[exact F|rewrite Z,Rminus_diag,Rabs_R0;lra]. }
 assert (Bound:forall i,(i<512)%nat -> Rabs (fp32_word_real (prob i))<=(1+1/1000)*pr i+1/45000000).
 { intros i I;destruct (Approx i I) as [_ E];pose proof (attention_abs_from_error (fp32_word_real (prob i)) (pr i)).
   rewrite (Rabs_pos_eq (pr i)) in H by apply Pos;lra. }
 assert (Mass:policy_sum 512 (fun j=>Rabs (fp32_word_real (prob j)))<=101/100).
 { eapply Rle_trans;[apply policy_sum_le;exact Bound|]. rewrite policy_sum_plus,policy_sum_scale,policy_sum_const,Total.
   replace (INR 512) with 512 by (rewrite INR_IZR_INZ;reflexivity);lra. }
 destruct (gpt_split_pv_dot prob v 512 ltac:(lia) ltac:(intros j J;destruct (V j J) as [VF VA];
  assert (pr j<=1) by (rewrite <-Total;apply policy_sum_term;[exact J|intros;apply Pos]);
  destruct (Approx j J) as [PF PE];pose proof (Bound j J);split;[exact PF|split;[lra|split;[exact VF|lra]]]) Mass) as [F E].
 fold out in F,E;split;[exact F|].
 assert (Mean:attention_mean n s (fun j=>fp32_word_real (v j))=policy_sum 512 (fun j=>pr j*fp32_word_real (v j))).
 { rewrite attention_mean_probabilities;rewrite <-(gpt512_zero_tail n 512 (fun j=>row_exact n s j*fp32_word_real (v j))) by lia.
   apply policy_sum_ext;intros i I;unfold pr;destruct (i<?n)%nat;ring. }
 rewrite Mean;set (expected:=policy_sum 512 (fun j=>pr j*fp32_word_real (v j))).
 assert (Dist:Rabs (policy_product_sum prob v 512-expected)<=102/100000*radius).
 { unfold expected,policy_product_sum;rewrite sg_policy_sum_minus.
   eapply Rle_trans with (policy_sum 512 (fun j=>radius*(1/1000*pr j+1/45000000))).
   - apply policy_sum_abs_le;intros j J;replace (fp32_word_real (prob j)*fp32_word_real (v j)-pr j*fp32_word_real (v j)) with
      ((fp32_word_real (prob j)-pr j)*fp32_word_real (v j)) by ring.
     rewrite Rabs_mult,Rmult_comm;apply Rmult_le_compat;try apply Rabs_pos;[apply V|apply Approx];assumption.
   - rewrite policy_sum_scale,policy_sum_plus,policy_sum_scale,policy_sum_const,Total.
     replace (INR 512) with 512 by (rewrite INR_IZR_INZ;reflexivity);lra. }
 exact (gpt_split_distance _ _ _ _ _ E Dist).
Qed.

From Kcert.Numerics.attention Require Import Tile64.
Open Scope R_scope.
Theorem gpt512_split_vs_perturbed_fused : forall radius packet keys score rounded v low delta budget,
 1<=radius<=4 ->
 (packet=1 \/ packet=4)%nat -> (0<keys<=512)%nat ->
 0<delta<1 -> attention_relative*radius+attention_absolute+(2*radius)*(delta/(2-delta))+(45/100000+102/100000*radius)<=budget ->
 (forall j,(j<512)%nat -> policy_finite (v j) /\ Rabs (fp32_word_real (v j))<=radius) ->
 (forall j,(j<keys)%nat -> policy_finite (score j) /\ low<=fp32_word_real (score j)<=low+33) ->
 (forall j,(j<keys)%nat -> policy_finite (rounded j) /\ (low<=fp32_word_real (rounded j)<=low+33) /\
   Rabs (fp32_word_real (rounded j)-fp32_word_real (score j))<=delta) ->
 let fused:=attention_output (sdpa_key_width keys) rounded v (sdpa_tiles keys) in
 let staged:=gpt_split_chain (gpt512_probability packet keys score) v 512 in
 policy_finite fused /\ policy_finite staged /\ Rabs (fp32_word_real fused-fp32_word_real staged)<=budget.
Proof.
 intros radius packet keys score rounded v low delta budget Radius Packet K Delta Budget Values Strict Scores fused staged.
 assert (Big:(512<=16384)%nat) by (apply Nat.leb_le;vm_compute;reflexivity).
 destruct (sdpa_tile_geometry keys (conj (proj1 K) (Nat.le_trans _ _ _ (proj2 K) Big))) as [T [W Count]].
 destruct (attention_row_output_bounded radius (sdpa_key_width keys) (sdpa_tiles keys) rounded v low ltac:(lra)
   ltac:(intros;apply W;assumption) T ltac:(rewrite Count;lia)
   ltac:(rewrite Count;intros j J;destruct (Scores _ J) as [F [B _]];
         split;[exact F|split;[exact B|apply Values;lia]])) as [F B].
 rewrite Count in B;fold fused in F,B.
 destruct (gpt_split_softmax_pv packet keys score v low radius Packet K ltac:(lra) Strict Values) as [S E].
 fold staged in S,E.
 split;[exact F|split;[exact S|]].
 eapply Rle_trans;[|exact Budget].
 eapply attention_perturbed_output_error;try eassumption;
   [lia|intros;apply Values;lia|intros;apply Scores;assumption].
Qed.
Lemma gpt512_split_budget : forall radius,1<=radius<=4 ->
 attention_relative*radius+attention_absolute+(2*radius)*((6/10000)/(2-6/10000))+
 (45/100000+102/100000*radius)<=6/1000*radius.
Proof. intros;unfold attention_relative,attention_absolute;cbn [pow];lra. Qed.
