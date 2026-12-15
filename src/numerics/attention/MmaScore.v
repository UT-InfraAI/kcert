(** One 64 by 64 attention score tile computed with two warps of
    m16n8k8.row.col TF32 instructions. Q and K are row-major in shared
    memory after source staging; a score tile has a fixed stride of 64. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import MmaEnvelope Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.profiles.h100_v0 Require Import MmaTf32Numerics.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaChain Tf32MmaOutput Tf32MmaTerms.
From Kcert.Analyses.split_tf32 Require Import H100Tf32Profile.
From Kcert.Analyses.numerics Require Import Tf32SourceChain.
Import ListNotations.
Open Scope nat_scope.

Definition sdpa_mma_a (q:nat->Z) dim base step lane reg :=
 q ((base+lane/4+8*(reg mod 2))*dim+8*step+lane mod 4+4*(reg/2)).
Definition sdpa_mma_b (k:nat->Z) dim base step lane reg :=
 k ((base+lane/4)*dim+8*step+lane mod 4+4*reg).
Definition sdpa_mma_pair (q k:nat->Z) dim qr kr step :=
 (map (fun c=>q (qr*dim+8*step+c)) (seq 0 8),
  map (fun c=>k (kr*dim+8*step+c)) (seq 0 8)).

Theorem sdpa_mma_fragment_input : forall q k dim qb kb step row col seed,
 row<16 -> col<8 ->
 ptx_mma_input (sdpa_mma_a q dim qb step) (sdpa_mma_b k dim kb step) seed row col =
 let '(a,b):=sdpa_mma_pair q k dim (qb+row) (kb+col) step in
 {|mma_tf32_left:=a;mma_tf32_right:=b;mma_tf32_accumulator:=seed|}.
Proof.
 intros q k dim qb kb st r n seed Hr Hn.
 unfold ptx_mma_input,sdpa_mma_pair. f_equal;apply map_ext_in;intros c Hc;apply in_seq in Hc.
 - unfold sdpa_mma_a,ptx_a_lane,ptx_a_register.
   pose proof (Nat.div_mod r 8 ltac:(lia));pose proof (Nat.mod_upper_bound r 8 ltac:(lia)).
   pose proof (Nat.div_mod c 4 ltac:(lia));pose proof (Nat.mod_upper_bound c 4 ltac:(lia)).
   assert (r/8<2) by (apply Nat.Div0.div_lt_upper_bound;lia).
   rewrite (tc_div_eq ((r mod 8)*4+c mod 4) 4 (r mod 8) (c mod 4)) by lia.
   rewrite (tc_mod_eq ((r mod 8)*4+c mod 4) 4 (r mod 8) (c mod 4)) by lia.
   rewrite (tc_mod_eq (r/8+2*(c/4)) 2 (c/4) (r/8)) by lia.
   rewrite (tc_div_eq (r/8+2*(c/4)) 2 (c/4) (r/8)) by lia.
   replace (qb + r mod 8 + 8*(r/8)) with (qb+r) by lia;f_equal;lia.
 - unfold sdpa_mma_b,ptx_b_lane,ptx_b_register.
   pose proof (Nat.div_mod c 4 ltac:(lia));pose proof (Nat.mod_upper_bound c 4 ltac:(lia)).
   rewrite (tc_div_eq (n*4+c mod 4) 4 n (c mod 4)) by lia.
   rewrite (tc_mod_eq (n*4+c mod 4) 4 n (c mod 4)) by lia.
   f_equal;lia.
Qed.

Definition sdpa_mma_row warp tile lane reg := 32*warp+16*tile+lane/4+8*(reg/2).
Definition sdpa_mma_col tile lane reg := 8*tile+2*(lane mod 4)+reg mod 2.
Local Lemma sdpa_range_check : forall bound (f:nat->bool),
 forallb f (seq 0 bound)=true -> forall i,i<bound -> f i=true.
Proof. intros b f H i I;apply forallb_forall with (x:=i) in H;[assumption|apply in_seq;lia]. Qed.

Definition sdpa_mma_coversb row col :=
 let warp:=row/32 in let m:=(row mod 32)/16 in let n:=col/8 in
 let lane:=ptx_d_lane (row mod 16) (col mod 8) in let reg:=ptx_d_register (row mod 16) (col mod 8) in
 (warp<?2) && (m<?2) && (n<?8) && (lane<?32) && (reg<?4) &&
 (sdpa_mma_row warp m lane reg=?row) && (sdpa_mma_col n lane reg=?col).
Theorem sdpa_mma_score_covers : forall row col,row<64 -> col<64 ->
 let warp:=row/32 in let m:=(row mod 32)/16 in let n:=col/8 in
 let lane:=ptx_d_lane (row mod 16) (col mod 8) in let reg:=ptx_d_register (row mod 16) (col mod 8) in
 warp<2 /\ m<2 /\ n<8 /\ lane<32 /\ reg<4 /\
 sdpa_mma_row warp m lane reg=row /\ sdpa_mma_col n lane reg=col.
Proof.
 intros row col Hr Hc.
 assert (C:forallb (fun r=>forallb (sdpa_mma_coversb r) (seq 0 64)) (seq 0 64)=true) by (vm_compute;reflexivity).
 apply sdpa_range_check with (i:=row) in C;[|assumption].
 apply sdpa_range_check with (i:=col) in C;[|assumption].
 unfold sdpa_mma_coversb in C;cbv zeta in *.
 repeat rewrite Bool.andb_true_iff in C;repeat rewrite Nat.ltb_lt in C;repeat rewrite Nat.eqb_eq in C;tauto.
Qed.

Definition sdpa_mma_ownerb w m n l r :=
 let row:=sdpa_mma_row w m l r in let col:=sdpa_mma_col n l r in
 (row<?64) && (col<?64) && (row/32=?w) && (row mod 32/16=?m) && (col/8=?n) &&
 (ptx_d_lane (row mod 16) (col mod 8)=?l) && (ptx_d_register (row mod 16) (col mod 8)=?r).
Theorem sdpa_mma_store_owner : forall w m n l r,
 w<2 -> m<2 -> n<8 -> l<32 -> r<4 ->
 let row:=sdpa_mma_row w m l r in let col:=sdpa_mma_col n l r in
 row<64 /\ col<64 /\ row/32=w /\ row mod 32/16=m /\ col/8=n /\
 ptx_d_lane (row mod 16) (col mod 8)=l /\ ptx_d_register (row mod 16) (col mod 8)=r.
Proof.
 intros w m n l r Hw Hm Hn Hl Hr.
 assert (C:forallb (fun a=>forallb (fun b=>forallb (fun c=>forallb (fun d=>
   forallb (sdpa_mma_ownerb a b c d) (seq 0 4)) (seq 0 32)) (seq 0 8)) (seq 0 2)) (seq 0 2)=true)
   by (vm_compute;reflexivity).
 apply sdpa_range_check with (i:=w) in C;[|assumption].
 apply sdpa_range_check with (i:=m) in C;[|assumption].
 apply sdpa_range_check with (i:=n) in C;[|assumption].
 apply sdpa_range_check with (i:=l) in C;[|assumption].
 apply sdpa_range_check with (i:=r) in C;[|assumption].
 unfold sdpa_mma_ownerb in C;cbv zeta in *.
 repeat rewrite Bool.andb_true_iff in C;repeat rewrite Nat.ltb_lt in C;repeat rewrite Nat.eqb_eq in C;tauto.
Qed.

(** All scratch locations are in bounds. Addresses are f32 element offsets
    from the base of the dynamic workgroup allocation. The score matrix
    starts after the complete Q, K and V views. *)
Theorem sdpa_mma_shared_bounds : forall dim row col k,
 0<dim -> row<64 -> col<64 -> k<dim ->
 let i:=row*dim+k in let score:=3*64*dim+row*64+col in
 i<64*dim /\ 64*dim+i<2*64*dim /\ 2*64*dim+i<3*64*dim /\
 3*64*dim<=score /\ score<3*64*dim+4096.
Proof. intros dim row col k D R C K;cbv zeta;repeat split;nia. Qed.

Definition sdpa_mma_steps q k dim qr kr :=
 map (sdpa_mma_pair q k dim qr kr) (seq 0 (dim/8)).

(** Use the PTX lane/register interpretation of the emitter's loads as the
    instruction operands. The chain starts at +0 and threads the returned
    accumulator through all D/8 instructions. *)
Definition sdpa_mma_trace native q k dim qb kb row col final :=
 native_pairs_chain native (map (fun st=>
   let input:=ptx_mma_input (sdpa_mma_a q dim qb st) (sdpa_mma_b k dim kb st) 0 row col in
   (mma_tf32_left input,mma_tf32_right input)) (seq 0 (dim/8))) 0 final.
Lemma sdpa_mma_native_chain : forall native q k dim qb kb row col final,
 row<16 -> col<8 -> sdpa_mma_trace native q k dim qb kb row col final ->
 native_pairs_chain native (sdpa_mma_steps q k dim (qb+row) (kb+col)) 0 final.
Proof.
 intros native q k dim qb kb row col final Hr Hc H;unfold sdpa_mma_trace in H;unfold sdpa_mma_steps.
 erewrite map_ext in H;[exact H|];intros;rewrite sdpa_mma_fragment_input by assumption;reflexivity.
Qed.

Open Scope Z_scope.
Definition sdpa_mma_units_product q k dim qr kr i :=
 tc_units (q (qr*dim+i)%nat) * tc_units (k (kr*dim+i)%nat).
Definition sdpa_mma_operands q k dim qr kr :=
 forall i,(i<dim)%nat ->
 mma_tf32_operandb (q (qr*dim+i)%nat)=true /\ mma_tf32_operandb (k (kr*dim+i)%nat)=true /\
 Z.abs (tc_units (q (qr*dim+i)%nat))<=2^149+2^139 /\ Z.abs (tc_units (k (kr*dim+i)%nat))<=2^149+2^139.

Definition sdpa_mma_typed q k dim qr kr := forall i,(i<dim)%nat ->
 mma_tf32_operandb (q (qr*dim+i)%nat)=true /\ mma_tf32_operandb (k (kr*dim+i)%nat)=true.
Lemma sdpa_mma_operands_typed : forall q k dim qr kr,sdpa_mma_operands q k dim qr kr -> sdpa_mma_typed q k dim qr kr.
Proof. intros q k d qr kr H i I;destruct (H i I) as [Q [K _]];auto. Qed.

Lemma sdpa_mma_typed_products : forall q k dim qr kr,
 sdpa_mma_typed q k dim qr kr -> forall steps,(steps*8<=dim)%nat ->
 mma_tf32_chain_products (map (sdpa_mma_pair q k dim qr kr) (seq 0 steps))=
 Some (map (sdpa_mma_units_product q k dim qr kr) (seq 0 (steps*8))).
Proof.
 intros q k dim qr kr Args steps Range.
 assert (Chunk:forall st,(st<steps)%nat ->
   let '(a,b):=sdpa_mma_pair q k dim qr kr st in mma_tf32_products a b=
     Some (map (sdpa_mma_units_product q k dim qr kr) (seq (8*st) 8))).
 { intros st St;unfold sdpa_mma_pair.
   rewrite tc_products_map.
   - f_equal;rewrite (map_seq_shift (sdpa_mma_units_product q k dim qr kr) 8 (8*st));apply map_ext;intro c;unfold sdpa_mma_units_product;
     replace (qr*dim+8*st+c)%nat with (qr*dim+(8*st+c))%nat by lia;
     replace (kr*dim+8*st+c)%nat with (kr*dim+(8*st+c))%nat by lia;reflexivity.
   - intros c C;apply in_seq in C;unfold sdpa_mma_typed in Args.
     specialize (Args (8*st+c)%nat ltac:(lia));rewrite !Nat.add_assoc in Args;tauto. }
 assert (Split:forall start count,(start+count<=steps)%nat ->
   mma_tf32_chain_products (map (sdpa_mma_pair q k dim qr kr) (seq start count))=
     Some (map (sdpa_mma_units_product q k dim qr kr) (seq (8*start) (count*8)))).
 { intros start count;revert start;induction count as [|count IH];intros start SC;[reflexivity|].
   cbn [seq map];destruct (sdpa_mma_pair q k dim qr kr start) as [a b] eqn:P;rewrite mma_tf32_chain_products_cons.
   pose proof (Chunk start ltac:(lia)) as H;rewrite P in H;rewrite H,IH by lia.
   replace (S count*8)%nat with (8+count*8)%nat by lia.
   rewrite seq_app,map_app;replace (8*start+8)%nat with (8*S start)%nat by lia;reflexivity. }
 exact (Split 0%nat steps ltac:(lia)).
Qed.

Lemma sdpa_mma_products : forall q k dim qr kr,
 sdpa_mma_operands q k dim qr kr -> forall steps,(steps*8<=dim)%nat ->
 mma_tf32_chain_products (map (sdpa_mma_pair q k dim qr kr) (seq 0 steps))=
 Some (map (sdpa_mma_units_product q k dim qr kr) (seq 0 (steps*8))).
Proof. intros;apply sdpa_mma_typed_products;[apply sdpa_mma_operands_typed|];assumption. Qed.

Lemma sdpa_mma_abs_sum : forall q k dim qr kr,
 sdpa_mma_operands q k dim qr kr ->
 mma_tf32_abs_sum (map (sdpa_mma_units_product q k dim qr kr) (seq 0 dim))<=Z.of_nat dim*(2^298+2^291).
Proof.
 intros q k dim qr kr H;rewrite mma_tf32_abs_sum_map.
 assert (Bound:forall n,(n<=dim)%nat ->
 zsum n (fun i=>Z.abs (sdpa_mma_units_product q k dim qr kr i))<=Z.of_nat n*(2^298+2^291)).
 { induction n;intros L;[cbn;lia|]. rewrite zsum_succ,Nat2Z.inj_succ.
   specialize (IHn ltac:(lia));destruct (H n ltac:(lia)) as [_ [_ [Q K]]].
   unfold sdpa_mma_units_product in IHn |- *;rewrite Z.abs_mul.
   pose proof (Z.mul_le_mono_nonneg _ _ _ _ (Z.abs_nonneg _) Q (Z.abs_nonneg _) K) as P.
   assert (C:(2^149+2^139)*(2^149+2^139)<=2^298+2^291) by (vm_compute;discriminate);lia. }
 apply Bound;lia.
Qed.

Local Lemma mma_conformance_allowances_mono : forall spec p1 p2 native,
 mma_inner_dimension p1 = mma_inner_dimension p2 ->
 mma_denominator p1 = mma_denominator p2 ->
 mma_flush_noise p1 = mma_flush_noise p2 ->
 (mma_rounding_allowances p1 <= mma_rounding_allowances p2)%nat ->
 mma_numerical_conformance spec p1 native ->
 mma_numerical_conformance spec p2 native.
Proof.
 intros spec p1 p2 native Hdim Hden Hfl Hall H1 input actual Guard Run.
 assert (HdecEq : decode_mma_dot spec p1 input = decode_mma_dot spec p2 input).
 { unfold decode_mma_dot; rewrite Hdim; reflexivity. }
 assert (HerrLe : forall n, 0 <= n -> mma_error p1 n <= mma_error p2 n).
 { intros n Hn; unfold mma_error; rewrite Hden, Hfl.
   apply accumulation_steps_monotone;
     [exact Hall | apply mma_denominator_positive | apply mma_flush_noise_nonnegative | exact Hn]. }
 assert (Guard1 : mma_guardb spec p1 input = true).
 { unfold mma_guardb in *; rewrite HdecEq.
   destruct (decode_mma_dot spec p2 input) as [d|]; [|discriminate].
   apply Z.leb_le in Guard; apply Z.leb_le.
   pose proof (HerrLe (mma_norm d) (mma_norm_nonnegative d)). lia. }
 destruct (H1 input actual Guard1 Run) as [d [u [Hd [Hv [Hu He]]]]].
 exists d, u. rewrite <- HdecEq.
 pose proof (HerrLe (mma_norm d) (mma_norm_nonnegative d)).
 split; [exact Hd | split; [exact Hv | split; [exact Hu | lia]]].
Qed.

(** The A100 TF32 MMA envelope (10 rounding allowances per instruction) is
    strictly tighter than the H100 envelope (11 rounding allowances) with the
    same inner dimension, denominator, and flush noise. Thus any native device
    conforming to [a100_mma_tf32_numerical_conformance] automatically conforms
    to [h100_mma_tf32_numerical_conformance]. *)
Theorem a100_implies_h100_mma_tf32_conformance : forall native,
 a100_mma_tf32_numerical_conformance native ->
 h100_mma_tf32_numerical_conformance native.
Proof.
 intros native H.
 eapply mma_conformance_allowances_mono with (p1 := a100_mma_tf32_envelope_parameters);
   [reflexivity | reflexivity | reflexivity | cbn; lia | exact H].
Qed.

(** A 128-term dot consumes at most 16 native instructions. 176 H100
    rounding allowances give an absolute dot error below 11/4000 in real
    units with bounded rounded operands. No architecture assumption is
    introduced: conformance is an explicit premise of the theorem. *)
Theorem sdpa_mma_mass_score_units : forall native q k dim qb kb row col final,
 (row<16)%nat -> (col<8)%nat -> (dim<=128)%nat -> (dim mod 8=0)%nat ->
 sdpa_mma_typed q k dim (qb+row)%nat (kb+col)%nat ->
 mma_tf32_abs_sum (map (sdpa_mma_units_product q k dim (qb+row)%nat (kb+col)%nat) (seq 0 dim))<=129*2^298 ->
 h100_mma_tf32_numerical_conformance native ->
 sdpa_mma_trace native q k dim qb kb row col final ->
 exists u,floating_finite_units Binary32 final=Some u /\
 4000*Z.abs (2^149*u-zsum dim (sdpa_mma_units_product q k dim (qb+row)%nat (kb+col)%nat))<=11*2^298.
Proof.
 intros native q k dim qb kb row col final Hr Hc Dim Div Args Norm Conform Run.
 pose proof (sdpa_mma_native_chain _ _ _ _ _ _ _ _ _ Hr Hc Run) as Chain.
 set (qr:=(qb+row)%nat) in *;set (kr:=(kb+col)%nat) in *.
 assert (D:(dim/8*8=dim)%nat) by (pose proof (Nat.div_mod dim 8 ltac:(lia));lia).
 set (products:=map (sdpa_mma_units_product q k dim qr kr) (seq 0 dim)).
 assert (P:mma_tf32_chain_products (sdpa_mma_steps q k dim qr kr)=Some products).
 { unfold sdpa_mma_steps,products;rewrite sdpa_mma_typed_products by (assumption || lia);rewrite D;reflexivity. }
 assert (L:Forall (fun pair=>length (fst pair)=8%nat) (sdpa_mma_steps q k dim qr kr)).
 { apply Forall_forall;intros v V;apply in_map_iff in V as [i [<- _]];unfold sdpa_mma_pair;cbn [fst];rewrite length_map,length_seq;reflexivity. }
 assert (Count:(length (sdpa_mma_steps q k dim qr kr)<=16)%nat).
 { unfold sdpa_mma_steps;rewrite length_map,length_seq;lia. }
 fold products in Norm.
 destruct (h100_native_pairs_chain_error native _ final products Conform Chain L P
   ltac:(unfold tc_chain_limit;lia) ltac:(unfold tc_norm_limit;lia)) as [u [U E]].
 exists u;split;[exact U|]. unfold tc_budget in E.
 change (mma_tf32_denominator h100_mma_tf32_envelope_parameters) with 8388608 in E.
 change (mma_tf32_flush_noise h100_mma_tf32_envelope_parameters) with (2^172) in E.
 pose proof (accumulation_norm_monotone (length (sdpa_mma_steps q k dim qr kr)*11) 8388608 (2^172) _ _ ltac:(lia) Norm) as N.
 pose proof (accumulation_steps_monotone (length (sdpa_mma_steps q k dim qr kr)*11) 176 8388608 (2^172) (129*2^298) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as C.
 assert (Max:4000*accumulation_error_budget 176 8388608 (2^172) (129*2^298)<=11*2^298) by (vm_compute;discriminate).
 unfold products in E;rewrite mma_tf32_sum_map in E;fold products in E;unfold mma_tf32_seed_scale in E;lia.
Qed.

Theorem sdpa_mma_score_units : forall native q k dim qb kb row col final,
 (row<16)%nat -> (col<8)%nat -> (dim<=128)%nat -> (dim mod 8=0)%nat ->
 sdpa_mma_operands q k dim (qb+row)%nat (kb+col)%nat ->
 h100_mma_tf32_numerical_conformance native ->
 sdpa_mma_trace native q k dim qb kb row col final ->
 exists u,floating_finite_units Binary32 final=Some u /\
 4000*Z.abs (2^149*u-zsum dim (sdpa_mma_units_product q k dim (qb+row)%nat (kb+col)%nat))<=11*2^298.
Proof.
 intros * R C D Div Args Hw Run;eapply sdpa_mma_mass_score_units;try eassumption.
 - apply sdpa_mma_operands_typed;exact Args.
 - eapply Z.le_trans;[apply sdpa_mma_abs_sum;exact Args|];lia.
Qed.

From Stdlib Require Import Reals.Reals Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingUnits FloatingExpInput FloatingApproxRounding PolicyOperations PolicySums PolicyChains PolicySoftmax.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOperands.
From Kcert.Analyses.numerics Require Import SplitTf32Policy.
From Kcert.Numerics.attention Require Import Tf32Score WideScore.
Open Scope R_scope.

Lemma sdpa_mma_real_words : forall w,
 mma_tf32_operandb w=true -> Rabs (fp32_word_real w)<=2001/2000 ->
 (Z.abs (tc_units w)<=2^149+2^139)%Z.
Proof.
 intros w O B;destruct (fp32_units_real _ _ (tc_operand_units w O)) as [_ E].
 rewrite E,Rabs_mult,(Rabs_pos_eq (bpow _ _)) in B by apply bpow_ge_0.
 apply le_IZR;rewrite abs_IZR,plus_IZR,!IZR_pow2 by lia.
 change (bpow radix2 (-149)) with (/713623846352979940529142984724747568191373312) in B.
 change (bpow radix2 149) with 713623846352979940529142984724747568191373312.
 change (bpow radix2 139) with 696898287454081973172991196020261297061888;lra.
Qed.

Definition sdpa_mma_words (q k:nat->Z) d qr kr := forall i,(i<d)%nat ->
 mma_tf32_operandb (q (qr*d+i)%nat)=true /\ mma_tf32_operandb (k (kr*d+i)%nat)=true /\
 Rabs (fp32_word_real (q (qr*d+i)%nat))<=2001/2000 /\ Rabs (fp32_word_real (k (kr*d+i)%nat))<=2001/2000.

Theorem sdpa_mma_mass_dot_error : forall native q k dim qb kb row col final,
 (row<16)%nat -> (col<8)%nat -> (dim<=128)%nat -> (dim mod 8=0)%nat ->
 sdpa_mma_typed q k dim (qb+row)%nat (kb+col)%nat ->
 (mma_tf32_abs_sum (map (sdpa_mma_units_product q k dim (qb+row)%nat (kb+col)%nat) (seq 0 dim))<=129*2^298)%Z ->
 h100_mma_tf32_numerical_conformance native ->
 sdpa_mma_trace native q k dim qb kb row col final ->
 policy_finite final /\
 Rabs (fp32_word_real final-policy_product_sum
  (fun i=>q ((qb+row)*dim+i)%nat) (fun i=>k ((kb+col)*dim+i)%nat) dim)<=11/4000.
Proof.
 intros native q k dim qb kb row col final Hr Hc D Div W Norm H Run.
 set (qr:=(qb+row)%nat) in *;set (kr:=(kb+col)%nat) in *.
 destruct (sdpa_mma_mass_score_units _ _ _ _ _ _ _ _ _ Hr Hc D Div W Norm H Run) as [u [U Bound]].
 fold qr kr in Bound. destruct (fp32_units_real _ _ U) as [F V].
 split;[split;[apply (finite_units_valid _ _ _ U)|exact F]|].
 set (ideal:=zsum dim (sdpa_mma_units_product q k dim qr kr)) in *.
 assert (I:IZR ideal*bpow radix2 (-298)=
   policy_product_sum (fun i=>q (qr*dim+i)%nat) (fun i=>k (kr*dim+i)%nat) dim).
 { unfold ideal,policy_product_sum;rewrite sg_izr_zsum,Rmult_comm,<-policy_sum_scale.
   apply policy_sum_ext;intros i T;destruct (W i T) as [O P].
   destruct (fp32_units_real _ _ (tc_operand_units _ O)) as [_ Vq],(fp32_units_real _ _ (tc_operand_units _ P)) as [_ Vk].
   unfold sdpa_mma_units_product;rewrite mult_IZR,Vq,Vk.
   replace (bpow radix2 (-298)) with (bpow radix2 (-149)*bpow radix2 (-149)) by (rewrite <-bpow_plus;reflexivity);ring. }
 rewrite <-I,V.
 assert (P:bpow radix2 (-149)=IZR (2^149)*bpow radix2 (-298))
   by (rewrite IZR_pow2 by lia;rewrite <-bpow_plus;reflexivity).
 rewrite P;replace (IZR u*(IZR (2^149)*bpow radix2 (-298))-IZR ideal*bpow radix2 (-298)) with
   ((IZR (2^149)*IZR u-IZR ideal)*bpow radix2 (-298)) by ring.
 rewrite Rabs_mult,(Rabs_pos_eq (bpow _ _)) by apply bpow_ge_0.
 rewrite <-mult_IZR,<-minus_IZR,<-abs_IZR.
 apply IZR_le in Bound;rewrite !mult_IZR,(IZR_pow2 298) in Bound by lia.
 assert (B:IZR (Z.abs (2^149*u-ideal))*bpow radix2 (-298)<=11/4000*bpow radix2 298*bpow radix2 (-298)).
 { apply Rmult_le_compat_r;[apply bpow_ge_0|lra]. }
 rewrite Rmult_assoc,<-bpow_plus in B;change (bpow radix2 (298+-298)) with 1 in B;lra.
Qed.

Theorem sdpa_mma_dot_error : forall native q k dim qb kb row col final,
 (row<16)%nat -> (col<8)%nat -> (dim<=128)%nat -> (dim mod 8=0)%nat ->
 sdpa_mma_words q k dim (qb+row)%nat (kb+col)%nat ->
 h100_mma_tf32_numerical_conformance native ->
 sdpa_mma_trace native q k dim qb kb row col final ->
 policy_finite final /\
 Rabs (fp32_word_real final-policy_product_sum
  (fun i=>q ((qb+row)*dim+i)%nat) (fun i=>k ((kb+col)*dim+i)%nat) dim)<=11/4000.
Proof.
 intros native q k d qb kb r c f R C D Div W H Run.
 assert (A:sdpa_mma_operands q k d (qb+r)%nat (kb+c)%nat).
 { intros i I;destruct (W i I) as [O [P [B T]]];repeat split;try assumption;apply sdpa_mma_real_words;assumption. }
 eapply sdpa_mma_mass_dot_error;try eassumption.
 - apply sdpa_mma_operands_typed;exact A.
 - eapply Z.le_trans;[apply sdpa_mma_abs_sum;exact A|];lia.
Qed.

Definition sdpa_mma_source_words (q k:nat->Z) d qr kr := forall i,(i<d)%nat ->
 let x:=q (qr*d+i)%nat in let y:=k (kr*d+i)%nat in
 value_premise_wordb 0 x=true /\ value_premise_wordb 0 y=true /\
 normal_premise_wordb x=true /\ normal_premise_wordb y=true.

Definition sdpa_mma_round (q:nat->Z) (i:nat) := tf32_rna_word (q i).
Lemma sdpa_mma_source_operand : forall w,value_premise_wordb 0 w=true ->
 normal_premise_wordb w=true ->
 mma_tf32_operandb (tf32_rna_word w)=true /\ Rabs (fp32_word_real (tf32_rna_word w))<=2001/2000.
Proof.
 intros w V N;destruct (sdpa_unit_input w V) as [F R].
 split;[apply tc_small_operand_raw;[apply F|apply (value_premise_small 0 w);[lia|assumption]|exact N]|].
 destruct (sdpa_wide_rna_input 1 w ltac:(lra) V R) as [_ [E _]];lra.
Qed.


Lemma sdpa_mma_operand_error : forall d q k B,1/4<=B<=1 ->
 (forall i,(i<d)%nat -> value_premise_wordb 0 (q i)=true /\ value_premise_wordb 0 (k i)=true /\
   Rabs (fp32_word_real (q i))<=B /\ Rabs (fp32_word_real (k i))<=B) ->
 Rabs (policy_product_sum (sdpa_mma_round q) (sdpa_mma_round k) d-policy_product_sum q k d)
 <=(1/2000*(1+2001/2000))*(INR d*(B*B)).
Proof.
 intros d q k B Range Words;unfold policy_product_sum;rewrite <-policy_softmax_sum_minus.
 eapply Rle_trans;[apply policy_sum_abs_le;intros;right;reflexivity|].
 replace ((1/2000*(1+2001/2000))*(INR d*(B*B))) with
   (INR d*((B/2000)*(2001/2000*B)+B*(B/2000))) by field.
 apply policy_sum_bounded;intros i I;destruct (Words i I) as [X [Y [BX BY]]].
 destruct (sdpa_wide_rna_input B _ Range X BX) as [_ [Ax Ex]],(sdpa_wide_rna_input B _ Range Y BY) as [_ [Ay Ey]].
 set (x:=fp32_word_real (q i)) in *;set (y:=fp32_word_real (k i)) in *.
 unfold sdpa_mma_round;set (a:=fp32_word_real (tf32_rna_word (q i))) in *;set (b:=fp32_word_real (tf32_rna_word (k i))) in *.
 replace (a*b-x*y) with (-(x-a)*b+x*(-(y-b))) by ring.
 eapply Rle_trans;[apply Rabs_triang|];rewrite !Rabs_mult,!Rabs_Ropp.
 apply Rplus_le_compat;apply Rmult_le_compat;try apply Rabs_pos;assumption.
Qed.

(** The strict FP32 chain consumes at most 128 FMAs. Keep the coefficient of
    the absolute product mass explicit so that post-scaling can use the
    caller's bound on the scaled mass. *)
Lemma sdpa_mma_strict_error : forall d q k,(d<=128)%nat ->
 (forall i,(i<d)%nat -> policy_finite (q i) /\ policy_finite (k i)) ->
 policy_product_abs q k d<=129 ->
 policy_finite (policy_fma_chain q k d) /\
 Rabs (fp32_word_real (policy_fma_chain q k d)-policy_product_sum q k d)
 <=1/100000*policy_product_abs q k d+1/100000.
Proof.
 intros d q k D F P;apply le_INR in D;replace (INR 128) with 128 in D by (rewrite INR_IZR_INZ;reflexivity).
 pose proof (pos_INR d) as D0;set (g:=(1+fp32_u)^d).
 assert (G:1<=g<=1+1/100000).
 { unfold g;split;[apply policy_pow_ge_one;rewrite fp32_u_value;lra|].
   pose proof (policy_gamma_bound fp32_u d ltac:(rewrite fp32_u_value;lra) ltac:(rewrite fp32_u_value;lra)).
   assert (INR d*fp32_u/(1-INR d*fp32_u)<=1/100000).
   { apply Rmult_le_reg_r with (1-INR d*fp32_u);[rewrite fp32_u_value;lra|].
     unfold Rdiv at 1;rewrite Rmult_assoc,Rinv_l by (rewrite fp32_u_value;lra);rewrite fp32_u_value;lra. } lra. }
 assert (M:0<=policy_product_abs q k d) by (apply policy_sum_nonneg;intros;apply Rabs_pos).
 assert (B:g*policy_product_abs q k d<=(1+1/100000)*129) by (apply Rmult_le_compat;lra).
 assert (T:(INR d+1)*g<=129*(1+1/100000)) by (apply Rmult_le_compat;lra).
 assert (E:(g-1)*policy_product_abs q k d<=1/100000*policy_product_abs q k d) by (apply Rmult_le_compat_r;lra).
 assert (INR d*g<=(INR d+1)*g) by (apply Rmult_le_compat_r;lra).
 destruct (policy_fma_chain_error q k d F ltac:(fold g;unfold policy_overflow;rewrite policy_tiny_value;lra)) as [Fin Err].
 fold g in Err;rewrite policy_tiny_value in Err;split;[assumption|lra].
Qed.

(** Direct comparison with the ordered FP32 dot and its optional post-scale.
    Unit-scale heads and externally scaled heads share this theorem. *)
Theorem sdpa_mma_scaled_scores : forall native q k d qb kb row col final B s,
 (row<16)%nat -> (col<8)%nat -> (d<=128)%nat -> (d mod 8=0)%nat -> 1/4<=B<=1 ->
 sdpa_mma_source_words q k d (qb+row)%nat (kb+col)%nat ->
 (forall i,(i<d)%nat -> Rabs (fp32_word_real (q ((qb+row)*d+i)%nat))<=B /\
     Rabs (fp32_word_real (k ((kb+col)*d+i)%nat))<=B) ->
 (forall w,s=Some w -> policy_finite w /\ Rabs (fp32_word_real w)<=1) ->
 Rabs (sdpa_scale_real s)*(INR d*(B*B))<=16 ->
 h100_mma_tf32_numerical_conformance native ->
 sdpa_mma_trace native (sdpa_mma_round q) (sdpa_mma_round k) d qb kb row col final ->
 let qrow:=fun i=>q ((qb+row)*d+i)%nat in let krow:=fun i=>k ((kb+col)*d+i)%nat in
 let strict:=sdpa_postscale s (policy_fma_chain qrow krow d) in let score:=sdpa_postscale s final in
 policy_finite strict /\ policy_finite score /\ Rabs (fp32_word_real strict)<=33/2 /\
 Rabs (fp32_word_real score)<=33/2 /\ Rabs (fp32_word_real score-fp32_word_real strict)<=2/100.
Proof.
 intros native q k d qb kb row col final B s Hr Hc D Div BR Src Mag Scale Mass H Run qrow krow strict score.
 assert (Orig:forall i,(i<d)%nat -> value_premise_wordb 0 (qrow i)=true /\ value_premise_wordb 0 (krow i)=true /\
   Rabs (fp32_word_real (qrow i))<=B /\ Rabs (fp32_word_real (krow i))<=B).
 { intros i I;destruct (Src i I) as [X [Y _]];destruct (Mag i I);repeat split;assumption. }
 assert (Words:sdpa_mma_words (sdpa_mma_round q) (sdpa_mma_round k) d (qb+row)%nat (kb+col)%nat).
 { intros i I;destruct (Src i I) as [X [Y [NX NY]]].
   destruct (sdpa_mma_source_operand _ X NX),(sdpa_mma_source_operand _ Y NY);repeat split;assumption. }
 destruct (sdpa_mma_dot_error _ _ _ _ _ _ _ _ _ Hr Hc D Div Words H Run) as [F E].
 set (ideal:=policy_product_sum qrow krow d) in *.
 set (rounded:=policy_product_sum (sdpa_mma_round qrow) (sdpa_mma_round krow) d) in *.
 change (Rabs (fp32_word_real final-rounded)<=11/4000) in E.
 set (mass:=INR d*(B*B)) in *;set (rho:=Rabs (sdpa_scale_real s)) in *.
 assert (P:policy_product_abs qrow krow d<=mass).
 { apply sdpa_product_abs_bound;[lra|intros;apply Orig;assumption]. }
 assert (N:INR d<=128) by (apply le_INR in D;replace (INR 128) with 128 in D by (rewrite INR_IZR_INZ;reflexivity);assumption).
 assert (M:0<=mass<=128).
 { unfold mass;split;[apply Rmult_le_pos;[apply pos_INR|nra]|];eapply Rle_trans with (128*1);[apply Rmult_le_compat;try apply pos_INR;nra|lra]. }
 assert (R:0<=rho<=1).
 { unfold rho,sdpa_scale_real;destruct s as [w|];[split;[apply Rabs_pos|apply Scale;reflexivity]|rewrite Rabs_R1;lra]. }
 set (x:=policy_fma_chain qrow krow d) in *.
 destruct (sdpa_mma_strict_error d qrow krow D ltac:(intros i I;destruct (Orig i I) as [Q [K _]];split;apply sdpa_unit_input;assumption)
   ltac:(lra)) as [Fs Es];fold x ideal in Es;fold x in Fs.
 pose proof (sdpa_mma_operand_error d qrow krow B BR Orig) as Er;fold ideal rounded mass in Er.
 assert (I:Rabs ideal<=mass) by (eapply Rle_trans;[apply policy_sum_abs_le;intros;right;reflexivity|exact P]).
 assert (Dx:Rabs (fp32_word_real x)<=mass+1/100000*mass+1/100000).
 { pose proof (SignedAccumulator.attention_abs_from_error (fp32_word_real x) ideal);lra. }
 assert (Dr:Rabs rounded<=mass+(1/2000*(1+2001/2000))*mass).
 { pose proof (SignedAccumulator.attention_abs_from_error rounded ideal);lra. }
 assert (Dy:Rabs (fp32_word_real final)<=mass+(1/2000*(1+2001/2000))*mass+11/4000).
 { pose proof (SignedAccumulator.attention_abs_from_error (fp32_word_real final) rounded);lra. }
 assert (De:Rabs (fp32_word_real final-fp32_word_real x)<=(1/2000*(1+2001/2000))*mass+11/4000+1/100000*mass+1/100000).
 { apply Rabs_le_inv in E,Er,Es;apply Rabs_le;lra. }
 destruct (sdpa_small_postscale s x Scale Fs ltac:(lra)) as [XS XE].
 destruct (sdpa_small_postscale s final Scale F ltac:(lra)) as [YS YE].
 fold strict in XS,XE;fold score in YS,YE.
 assert (XX:Rabs (fp32_word_real x*sdpa_scale_real s)<=161/10).
 { rewrite Rabs_mult;fold rho;pose proof (Rmult_le_compat_r rho _ _ (proj1 R) Dx);nra. }
 assert (YY:Rabs (fp32_word_real final*sdpa_scale_real s)<=161/10).
 { rewrite Rabs_mult;fold rho;pose proof (Rmult_le_compat_r rho _ _ (proj1 R) Dy);nra. }
 assert (Delta:Rabs ((fp32_word_real final-fp32_word_real x)*sdpa_scale_real s)<=199/10000).
 { rewrite Rabs_mult;fold rho;pose proof (Rmult_le_compat_r rho _ _ (proj1 R) De);nra. }
 apply Rabs_le_inv in XE,YE,XX,YY,Delta;rewrite Rmult_minus_distr_r in Delta.
 split;[exact XS|split;[exact YS|repeat split;apply Rabs_le;lra]].
Qed.
