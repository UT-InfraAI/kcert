(** L2 #38: rounded average-pool inputs, TF32 convolution and a packetized
    spatial softmax.  The linear-input lemma relates the computed pool words
    to the original real pool; the generic softmax lemma carries that error. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Bool.Bool Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding
 FloatingExpApproxBound PolicySums PolicyOperations PolicyChains PolicyTransport PolicyActivations PolicySoftmax PolicySoftmaxWords.
From Kcert.Spec.machine Require Import Tf32PhaseConvContraction.
From Kcert.Analyses.numerics Require Import Tf32PhaseConvExact.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_8 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_65 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_tconv Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_softmax Require Import ChainPolicy.
Open Scope R_scope.

Definition l2ts_real_conv s (w:nat->Z) (X:nat->R) b oc p : R :=
 policy_sum (tq_terms s) (fun k=>if tq_insideb s p k then
  fp32_word_real (w (tq_weight_index s oc k))*X (tq_input_index s b p k) else 0).
Definition l2ts_input_error s (w:nat->Z) (E:nat->R) b oc p : R :=
 policy_sum (tq_terms s) (fun k=>if tq_insideb s p k then
  Rabs (fp32_word_real (w (tq_weight_index s oc k)))*E (tq_input_index s b p k) else 0).

Theorem l2ts_conv_input_close : forall s w x X E b oc p,
 (forall k,(k<tq_terms s)%nat -> tq_insideb s p k=true ->
  Rabs (fp32_word_real (x (tq_input_index s b p k))-X (tq_input_index s b p k))<=E (tq_input_index s b p k)) ->
 Rabs (tq_exact s w x b oc p-l2ts_real_conv s w X b oc p)<=l2ts_input_error s w E b oc p.
Proof.
 intros s w x X E b oc p Close;unfold tq_exact,l2ts_real_conv,l2ts_input_error.
 rewrite <-policy_softmax_sum_minus;apply policy_sum_abs_le;intros k K.
 destruct (tq_insideb s p k) eqn:Inside.
 - replace (fp32_word_real (w (tq_weight_index s oc k))*fp32_word_real (x (tq_input_index s b p k))-
   fp32_word_real (w (tq_weight_index s oc k))*X (tq_input_index s b p k)) with
   (fp32_word_real (w (tq_weight_index s oc k))*(fp32_word_real (x (tq_input_index s b p k))-X (tq_input_index s b p k))) by ring.
   rewrite Rabs_mult;apply Rmult_le_compat_l;[apply Rabs_pos|apply Close;assumption].
 - rewrite Rminus_diag,Rabs_R0;lra.
Qed.

Theorem l2ts_prepared_conv : forall s w x X E b oc p y,
 l2t_words s w x -> l2t_related s w x b oc p y ->
 (forall k,(k<tq_terms s)%nat -> tq_insideb s p k=true ->
  Rabs (fp32_word_real (x (tq_input_index s b p k))-X (tq_input_index s b p k))<=E (tq_input_index s b p k)) ->
 policy_finite y /\ Rabs (fp32_word_real y-l2ts_real_conv s w X b oc p)<=
  l2t_E0 s w x b oc p+l2ts_input_error s w E b oc p.
Proof.
 intros s w x X E b oc p y Words Related Close.
 destruct (l2t_conv s w x b oc p y Words Related) as [YF Y].
 pose proof (l2ts_conv_input_close s w x X E b oc p Close) as In.
 split;[exact YF|pose proof (policy_abs_sub_triangle (fp32_word_real y) (tq_exact s w x b oc p)
   (l2ts_real_conv s w X b oc p));lra].
Qed.

(** One rounded average of eight input words. *)
Definition l2ts_eight : Z := 1090519040.
Lemma l2ts_eight_value : policy_finite l2ts_eight /\ fp32_word_real l2ts_eight=8.
Proof.
 split;[split;[unfold floating_raw_valid,l2ts_eight;cbn;lia|apply expa_constant_finite;unfold l2ts_eight;lia]|].
 unfold l2ts_eight;fp32_constant_value 8388608 1048576.
Qed.
Definition l2ts_pool_word (x:nat->Z) : Z := policy_divide (policy_add_fold x 8) l2ts_eight.
Definition l2ts_pool_exact (x:nat->Z) : R := policy_sum 8 (fun k=>fp32_word_real (x k))/8.
Definition l2ts_pool_bound (x:nat->Z) : R :=
 ((1+fp32_u)^8-1)*policy_sum 8 (fun k=>Rabs (fp32_word_real (x k)))/8+
 fp32_u*Rabs (fp32_word_real (policy_add_fold x 8)/8)+policy_tiny.

Theorem l2ts_pool_error : forall x,(forall k,(k<8)%nat -> policy_finite (x k)) ->
 (1+fp32_u)^8*policy_sum 8 (fun k=>Rabs (fp32_word_real (x k)))<=policy_overflow ->
 Rabs (fp32_word_real (policy_add_fold x 8)/8)<=policy_overflow ->
 policy_finite (l2ts_pool_word x) /\
 Rabs (fp32_word_real (l2ts_pool_word x)-l2ts_pool_exact x)<=l2ts_pool_bound x.
Proof.
 intros x Words Room R2.
 destruct (policy_transport_sum x (fun k=>fp32_word_real (x k)) 0 8 ltac:(lra)) as [SF S].
 - exact Words.
 - intros;rewrite Rminus_diag,Rabs_R0;lra.
 - rewrite Rmult_0_r,Rplus_0_r;exact Room.
 - rewrite Rmult_0_r,Rplus_0_r in S.
   destruct l2ts_eight_value as [EF EV].
   destruct (policy_transport_divide _ l2ts_eight _ _ SF EF ltac:(rewrite EV;lra)
    ltac:(rewrite EV;exact R2) S) as [OF O].
   rewrite EV,(Rabs_pos_eq 8) in O by lra;split;[exact OF|exact O].
Qed.

Definition l2ts_packet_word (v:nat->Z) m (n:nat) J K i : Z :=
 policy_divide (policy_shifted_exp (v i) m) (policy_packet_sum (fun j=>policy_shifted_exp (v j) m) J K).
Definition l2ts_packet_carry n J K (v:nat->Z) D i : R :=
 (exp (2*D)-1)*policy_softmax n (fun j=>fp32_word_real (v j)) i+
 policy_softmax_alpha (policy_term_low 64) (policy_term_high 64) (l2s_gamma J K) policy_exp_floor n*
 policy_softmax n (fun j=>fp32_word_real (v j)) i+policy_softmax_beta policy_exp_floor.

Theorem l2ts_packet_error : forall n J K v m (X:nat->R) D i,
 l2s_side n J K 64 -> (i<n)%nat -> 0<=D -> policy_row_max n v m 64 ->
 (forall j,(j<n)%nat -> Rabs (fp32_word_real (v j)-X j)<=D) ->
 policy_finite (l2ts_packet_word v m n J K i) /\
 Rabs (fp32_word_real (l2ts_packet_word v m n J K i)-policy_softmax n X i)<=l2ts_packet_carry n J K v D i.
Proof.
 intros n J K v m X D i Side I D0 Row Close.
 assert (Ri:policy_row_max n (l2s_row v n (i/n)%nat) ((fun _=>m) (i/n)%nat) 64).
 { rewrite (Nat.div_small i n I);exact Row. }
 destruct (l2s_softmax_row v (fun _=>m) n J K 64 i Side Ri) as [SF S].
 unfold l2s_row_sum,l2s_row,l2s_reals,policy_softmax_rows,policy_row in SF,S.
 rewrite (Nat.div_small i n I),(Nat.mod_small i n I) in S.
 rewrite (Nat.div_small i n I) in SF;cbn beta iota zeta in SF,S.
 change (policy_finite (l2ts_packet_word v m n J K i)) in SF.
 change (Rabs (fp32_word_real (l2ts_packet_word v m n J K i)-policy_softmax n (fun j=>fp32_word_real (v j)) i)<=
  policy_softmax_alpha (policy_term_low 64) (policy_term_high 64) (l2s_gamma J K) policy_exp_floor n*
  policy_softmax n (fun j=>fp32_word_real (v j)) i+policy_softmax_beta policy_exp_floor) in S.
 assert (N:(0<n)%nat) by lia.
 pose proof (policy_softmax_relative_perturbation n (fun j=>fp32_word_real (v j)) X D i N I D0 Close) as P.
 split;[exact SF|unfold l2ts_packet_carry].
 pose proof (policy_abs_sub_triangle (fp32_word_real (l2ts_packet_word v m n J K i))
  (policy_softmax n (fun j=>fp32_word_real (v j)) i) (policy_softmax n X i));lra.
Qed.

Theorem l2ts_spatial_scaled : forall n J K v m X D i scale,
 l2s_side n J K 64 -> (i<n)%nat -> 0<=D -> policy_row_max n v m 64 ->
 (forall j,(j<n)%nat -> Rabs (fp32_word_real (v j)-X j)<=D) -> policy_finite scale ->
 Rabs (fp32_word_real (l2ts_packet_word v m n J K i)*fp32_word_real scale)<=policy_overflow ->
 policy_finite (policy_multiply (l2ts_packet_word v m n J K i) scale) /\
 Rabs (fp32_word_real (policy_multiply (l2ts_packet_word v m n J K i) scale)-
  policy_softmax n X i*fp32_word_real scale)<=
 Rabs (fp32_word_real scale)*l2ts_packet_carry n J K v D i+
 fp32_u*Rabs (fp32_word_real (l2ts_packet_word v m n J K i)*fp32_word_real scale)+policy_tiny.
Proof.
 intros n J K v m X D i scale Side I D0 Row Close Scale Room.
 destruct (l2ts_packet_error n J K v m X D i Side I D0 Row Close) as [SF S].
 exact (policy_transport_scale _ scale _ _ SF Scale Room S).
Qed.

Lemma l2ts_side_wide : forall n J K,(0<n)%nat -> n=(J*K)%nat -> (J+K<=1024)%nat -> INR n<=262144 ->
 l2s_side n J K 64.
Proof.
 intros n J K N Shape JK Nn.
 pose proof policy_constants_positive as [U [Tiny [Fl Rel]]].
 assert (UV:fp32_u=/16777216) by exact fp32_u_value.
 assert (RV:policy_exp_relative=/1048576) by reflexivity.
 assert (FV:policy_exp_floor=/42535295865117307932921825928971026432) by exact policy_exp_floor_value.
 pose proof (l2s_inr_le _ _ JK) as I1024;change (IZR (Z.of_nat 1024)) with 1024 in I1024.
 rename Nn into I262144.
 assert (I1:1<=INR n) by (apply (le_INR 1);lia).
 assert (G1024:(1+fp32_u)^(J+K)-1<=INR (J+K)*fp32_u/(1-INR (J+K)*fp32_u)).
 { apply policy_gamma_bound;[lra|rewrite UV;lra]. }
 assert (Upper:INR (J+K)*fp32_u/(1-INR (J+K)*fp32_u)<=1024/16776192).
 { apply l2s_div_le;rewrite UV;lra. }
 pose proof (policy_pow_ge_one fp32_u (J+K) ltac:(lra)) as P1.
 assert (Gam:0<=l2s_gamma J K<=1024/16776192) by (unfold l2s_gamma;lra).
 assert (TL:policy_term_low 64<=/100000) by (unfold policy_term_low;rewrite RV,UV;lra).
 assert (TL0:0<=policy_term_low 64) by (unfold policy_term_low;rewrite RV,UV;lra).
 assert (TH:policy_term_high 64<=/100000).
 { unfold policy_term_high;rewrite RV,UV.
   assert ((1+/1048576)/(1-/16777216*64)<=1+/100000) by (apply l2s_div_le;lra).
   lra. }
 assert (TH0:0<=policy_term_high 64) by (exact (proj2 (policy_term_bounds_nonneg 64 ltac:(lra) ltac:(rewrite UV;lra)))).
 assert (NF:INR n*policy_exp_floor<=262144*policy_exp_floor) by (apply Rmult_le_compat_r;lra).
 rewrite FV in NF.
 unfold l2s_side;split;[exact N|split;[exact Shape|split;[lra|split;[rewrite UV;lra|split;[lra|split]]]]].
 - rewrite FV;lra.
 - split;[lra|split].
   + unfold policy_softmax_high;apply l2s_div_le.
     * apply Rmult_lt_0_compat;rewrite ?FV;lra.
     * assert (D1:9/10<=1-l2s_gamma J K) by lra.
       assert (D2:9/10<=1-policy_term_low 64-INR n*policy_exp_floor) by (rewrite FV;lra).
       assert (9/10*(9/10)<=(1-l2s_gamma J K)*(1-policy_term_low 64-INR n*policy_exp_floor))
        by (apply Rmult_le_compat;lra).
       lra.
   + apply Rle_trans with ((1+1024/16776192)*(2*262144)).
     * apply Rmult_le_compat;[lra|lra|lra|lra].
     * unfold policy_overflow;lra.
Qed.

Definition l2ts38_v (y:nat->Z) (cb:Z) : nat->Z :=
 fun p=>l2t_high policy_one (l2t_low 0%Z (policy_add (y p) cb)).
Definition l2ts38_x s w X b oc (cb:Z) : nat->R :=
 fun p=>Rmin (Rmax (l2ts_real_conv s w X b oc p+fp32_word_real cb) 0) 1.
Definition l2ts38_envelope s w x E b oc (y:nat->Z) (cb:Z) p : R :=
 l2t_E0 s w x b oc p+l2ts_input_error s w E b oc p+
 fp32_u*Rabs (fp32_word_real (y p)+fp32_word_real cb).

Theorem l2ts38_logits_close : forall n s w x X E b oc (y:nat->Z) cb D,
 l2t_words s w x -> policy_finite cb ->
 (forall p,(p<n)%nat -> l2t_related s w x b oc p (y p) /\
  Rabs (fp32_word_real (y p)+fp32_word_real cb)<=policy_overflow /\
  l2ts38_envelope s w x E b oc y cb p<=D) ->
 (forall p k,(p<n)%nat -> (k<tq_terms s)%nat -> tq_insideb s p k=true ->
  Rabs (fp32_word_real (x (tq_input_index s b p k))-X (tq_input_index s b p k))<=E (tq_input_index s b p k)) ->
 forall p,(p<n)%nat -> policy_finite (l2ts38_v y cb p) /\
 Rabs (fp32_word_real (l2ts38_v y cb p)-l2ts38_x s w X b oc cb p)<=D.
Proof.
 intros n s w x X E b oc y cb D Words CB Each Close p P.
 destruct (Each p P) as [Related [Room Upper]].
 destruct (l2ts_prepared_conv s w x X E b oc p (y p) Words Related (fun k K Inside=>Close p k P K Inside)) as [YF Y].
 destruct (policy_transport_add_word _ cb _ _ YF CB Room Y) as [VF V].
 destruct policy_zero_finite as [ZF ZV];destruct policy_one_finite as [OF OV].
 destruct (l2t_low_transport 0%Z _ _ _ ZF VF V) as [LF L].
 destruct (l2t_high_transport policy_one _ _ _ OF LF L) as [HF H].
 rewrite ZV,OV in H;split;[exact HF|unfold l2ts38_v,l2ts38_x,l2ts38_envelope in *;lra].
Qed.

Theorem l2ts38_original : forall n J K s w x X E b oc (y:nat->Z) cb D m i scale,
 (0<n)%nat -> n=(J*K)%nat -> (J+K<=1024)%nat -> INR n<=262144 ->
 (i<n)%nat -> 0<=D -> l2t_words s w x -> policy_finite cb ->
 (forall p,(p<n)%nat -> l2t_related s w x b oc p (y p) /\
  Rabs (fp32_word_real (y p)+fp32_word_real cb)<=policy_overflow /\
  l2ts38_envelope s w x E b oc y cb p<=D) ->
 (forall p k,(p<n)%nat -> (k<tq_terms s)%nat -> tq_insideb s p k=true ->
  Rabs (fp32_word_real (x (tq_input_index s b p k))-X (tq_input_index s b p k))<=E (tq_input_index s b p k)) ->
 policy_row_max n (l2ts38_v y cb) m 64 -> policy_finite scale ->
 Rabs (fp32_word_real (l2ts_packet_word (l2ts38_v y cb) m n J K i)*fp32_word_real scale)<=policy_overflow ->
 Rabs (fp32_word_real (policy_multiply (l2ts_packet_word (l2ts38_v y cb) m n J K i) scale)-
  policy_softmax n (l2ts38_x s w X b oc cb) i*fp32_word_real scale)<=
 Rabs (fp32_word_real scale)*l2ts_packet_carry n J K (l2ts38_v y cb) D i+
 fp32_u*Rabs (fp32_word_real (l2ts_packet_word (l2ts38_v y cb) m n J K i)*fp32_word_real scale)+policy_tiny.
Proof.
 intros n J K s w x X E b oc y cb D m i scale N Shape JK Nn I D0 Words CB Each Close Row Scale Room.
 exact (proj2 (l2ts_spatial_scaled n J K (l2ts38_v y cb) m (l2ts38_x s w X b oc cb) D i scale
  (l2ts_side_wide n J K N Shape JK Nn) I D0 Row (fun p P=>proj2 (l2ts38_logits_close n s w x X E b oc y cb D Words CB Each Close p P)) Scale Room)).
Qed.

(** ** A constant shift above every logit (#542)

    #38 clamps its softmax input to [0,1], so the terms can be [exp_approx (fl (x - 1))] with the constant
    word [1] in place of the row maximum. [policy_row_max] asks for an attained maximum only to obtain
    [1 <= sum_j exp (x j - m)]. An upper bound [m] with [m - x j <= R] and [1 <= n exp (-R)] gives the same
    lower bound, so the computed softmax keeps the bound of [policy_softmax_computed] at range [R]. *)
Definition l2ts_row_bound (n:nat) (x:nat->Z) (m:Z) (R:R) :=
 policy_finite m /\ 1<=INR n*exp (-R) /\
 forall j,(j<n)%nat -> policy_finite (x j) /\ fp32_word_real (x j)<=fp32_word_real m /\
  fp32_word_real m-fp32_word_real (x j)<=R.

Lemma l2ts_bound_facts : forall n x m R,l2ts_row_bound n x m R -> fp32_u*R<1 ->
 1<=policy_exp_sum n (fun j=>policy_row_values x j-fp32_word_real m) /\
 (forall j,(j<n)%nat -> 0<exp (policy_row_values x j-fp32_word_real m)) /\
 forall j,(j<n)%nat -> policy_finite (policy_shifted_exp (x j) m) /\ 0<=policy_row_terms x m j /\
  (1-policy_term_low R)*exp (policy_row_values x j-fp32_word_real m)-policy_exp_floor<=policy_row_terms x m j<=
  (1+policy_term_high R)*exp (policy_row_values x j-fp32_word_real m).
Proof.
 intros n x m R [M [Enough Row]] Small.
 split;[|split;[intros;apply exp_pos|]].
 - apply Rle_trans with (INR n*exp (-R));[exact Enough|].
   unfold policy_exp_sum;rewrite <-policy_sum_const;apply policy_sum_le;intros j J.
   apply policy_exp_monotone;destruct (Row j J) as [_ [_ Range]];unfold policy_row_values;lra.
 - intros j J;destruct (Row j J) as [X [Order Range]].
   exact (policy_shifted_exp_bound (x j) m R X M Order Range Small).
Qed.

Theorem l2ts_softmax_bounded : forall n x m R S g i,
 (i<n)%nat -> l2ts_row_bound n x m R -> 0<=R -> fp32_u*R<1 -> 0<=g<1 ->
 policy_term_low R+INR n*policy_exp_floor<1 ->
 policy_softmax_high (policy_term_low R) (policy_term_high R) g policy_exp_floor n<=2 ->
 policy_finite S -> policy_row_sum_close n x m S g ->
 policy_finite (policy_divide (policy_shifted_exp (x i) m) S) /\
 Rabs (fp32_word_real (policy_divide (policy_shifted_exp (x i) m) S)-policy_softmax n (policy_row_values x) i)<=
  policy_softmax_alpha (policy_term_low R) (policy_term_high R) g policy_exp_floor n*policy_softmax n (policy_row_values x) i+
  policy_softmax_beta policy_exp_floor.
Proof.
 intros n x m R S g i I Row R0 Small G D High SF Close.
 destruct (l2ts_bound_facts n x m R Row Small) as [A1 [Apos Terms]].
 destruct (policy_term_bounds_nonneg R R0 Small) as [Cl Ch].
 pose proof policy_constants_positive as [U [Tiny [Fl Rel]]].
 set (a:=fun j=>exp (policy_row_values x j-fp32_word_real m)).
 assert (Sa:policy_exp_sum n (fun j=>policy_row_values x j-fp32_word_real m)=policy_sum n a) by reflexivity.
 rewrite Sa in A1.
 destruct (policy_softmax_terms n a (policy_row_terms x m) (fp32_word_real S) (policy_term_low R) (policy_term_high R)
   g policy_exp_floor i I Cl Ch ltac:(lra) G D ltac:(intros;apply Apos;assumption) A1
   ltac:(intros j J;destruct (Terms j J) as [_ T];exact T) Close) as [S0 [Up Lo]].
 set (p:=a i/policy_sum n a) in *.
 assert (P0:0<=p) by (unfold p,Rdiv;apply Rmult_le_pos;[left;apply Apos,I|left;apply Rinv_0_lt_compat;lra]).
 assert (P1:p<=1).
 { unfold p,a;pose proof (policy_softmax_le_one n (fun j=>policy_row_values x j-fp32_word_real m) i I) as One.
   unfold policy_softmax,policy_exp_sum in One;exact One. }
 destruct (Terms i I) as [TF [T0 _]].
 set (r:=policy_row_terms x m i/fp32_word_real S) in *.
 assert (R0':0<=r) by (unfold r,Rdiv;apply Rmult_le_pos;[exact T0|left;apply Rinv_0_lt_compat;exact S0]).
 assert (Room:Rabs r<=policy_overflow).
 { rewrite Rabs_pos_eq by exact R0'.
   assert (0<=policy_softmax_high (policy_term_low R) (policy_term_high R) g policy_exp_floor n)
    by (unfold policy_softmax_high,Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat,Rmult_lt_0_compat;lra]).
   assert (policy_softmax_high (policy_term_low R) (policy_term_high R) g policy_exp_floor n*p<=2*1)
    by (apply Rmult_le_compat;lra).
   unfold policy_overflow;lra. }
 destruct (policy_divide_error (policy_shifted_exp (x i) m) S TF SF ltac:(lra) Room) as [OF [_ OE]].
 split;[exact OF|].
 assert (Same:policy_softmax n (policy_row_values x) i=p).
 { rewrite <-(policy_softmax_shift n (policy_row_values x) (fp32_word_real m) i);reflexivity. }
 rewrite Same.
 exact (policy_softmax_combine r p _ _ _ policy_exp_floor P0 R0' ltac:(lra) Up Lo OE).
Qed.

Lemma l2ts_row_close_bounded : forall y m n J K R r,l2s_side n J K R -> l2ts_row_bound n (l2s_row y n r) (m r) R ->
 policy_row_sum_close n (l2s_row y n r) (m r) (l2s_row_sum y m n J K r) (l2s_gamma J K) /\
 policy_finite (l2s_row_sum y m n J K r).
Proof.
 intros y m n J K R r [N [Shape [R0 [Small [G [D [Ch [High Room]]]]]]]] Row.
 destruct (l2ts_bound_facts n (l2s_row y n r) (m r) R Row Small) as [_ [_ Terms]].
 destruct Row as [_ [_ Rows]].
 destruct (policy_add_fold2_error (fun j=>policy_shifted_exp (y (r*n+j)%nat) (m r)) J K) as [F E].
 - intros j Jj;rewrite <-Shape in Jj.
   destruct (Terms j Jj) as [TF [T0 [_ Ti]]].
   destruct (Rows j Jj) as [_ [Order _]].
   assert (A1:exp (policy_row_values (l2s_row y n r) j-fp32_word_real (m r))<=1).
   { rewrite <-exp_0;apply policy_exp_monotone;unfold policy_row_values;lra. }
   assert (0<=exp (policy_row_values (l2s_row y n r) j-fp32_word_real (m r))) by (left;apply exp_pos).
   pose proof (policy_term_bounds_nonneg R R0 Small) as [_ H0].
   assert ((1+policy_term_high R)*exp (policy_row_values (l2s_row y n r) j-fp32_word_real (m r))<=2*1)
    by (apply Rmult_le_compat;lra).
   unfold policy_row_terms,l2s_row in *;split;[exact TF|split;lra].
 - rewrite <-Shape;exact Room.
 - split;[|exact F].
   rewrite <-Shape in E;unfold policy_row_sum_close,policy_row_terms,l2s_row_sum,l2s_gamma,l2s_row;exact E.
Qed.

Theorem l2ts_softmax_row_bounded : forall y m n J K R i,l2s_side n J K R ->
 l2ts_row_bound n (l2s_row y n (i/n)%nat) (m (i/n)%nat) R ->
 policy_finite (policy_divide (policy_shifted_exp (y i) (m (i/n)%nat)) (l2s_row_sum y m n J K (i/n)%nat)) /\
 Rabs (fp32_word_real (policy_divide (policy_shifted_exp (y i) (m (i/n)%nat)) (l2s_row_sum y m n J K (i/n)%nat))-
   policy_softmax_rows n (l2s_reals y) i)<=
  policy_softmax_alpha (policy_term_low R) (policy_term_high R) (l2s_gamma J K) policy_exp_floor n*
   policy_softmax_rows n (l2s_reals y) i+policy_softmax_beta policy_exp_floor.
Proof.
 intros y m n J K R i Side Row.
 destruct (l2ts_row_close_bounded y m n J K R (i/n)%nat Side Row) as [Close SF].
 destruct Side as [N [_ [R0 [Small [G [D [_ [High _]]]]]]]].
 pose proof (l2ts_softmax_bounded n (l2s_row y n (i/n)%nat) (m (i/n)%nat) R _ _ (i mod n)%nat (policy_mod_lt n i N)
   Row R0 Small G D High SF Close) as [OF OE].
 assert (Index:l2s_row y n (i/n)%nat (i mod n)%nat=y i).
 { unfold l2s_row;f_equal;pose proof (Nat.div_mod_eq i n);nia. }
 rewrite Index in OF,OE;split;[exact OF|exact OE].
Qed.

(** The packet softmax at range [R] (the bound of [l2ts_packet_carry] with [R] in place of [64]). *)
Definition l2ts_bounded_carry (G:R) n J K (v:nat->Z) D i : R :=
 (exp (2*D)-1)*policy_softmax n (fun j=>fp32_word_real (v j)) i+
 policy_softmax_alpha (policy_term_low G) (policy_term_high G) (l2s_gamma J K) policy_exp_floor n*
 policy_softmax n (fun j=>fp32_word_real (v j)) i+policy_softmax_beta policy_exp_floor.

Theorem l2ts_packet_bounded : forall n J K v m G (X:nat->R) D i,
 l2s_side n J K G -> (i<n)%nat -> 0<=D -> l2ts_row_bound n v m G ->
 (forall j,(j<n)%nat -> Rabs (fp32_word_real (v j)-X j)<=D) ->
 policy_finite (l2ts_packet_word v m n J K i) /\
 Rabs (fp32_word_real (l2ts_packet_word v m n J K i)-policy_softmax n X i)<=l2ts_bounded_carry G n J K v D i.
Proof.
 intros n J K v m G X D i Side I D0 Row Close.
 assert (Ri:l2ts_row_bound n (l2s_row v n (i/n)%nat) ((fun _=>m) (i/n)%nat) G).
 { rewrite (Nat.div_small i n I);exact Row. }
 destruct (l2ts_softmax_row_bounded v (fun _=>m) n J K G i Side Ri) as [SF S].
 unfold l2s_row_sum,l2s_row,l2s_reals,policy_softmax_rows,policy_row in SF,S.
 rewrite (Nat.div_small i n I),(Nat.mod_small i n I) in S.
 rewrite (Nat.div_small i n I) in SF;cbn beta iota zeta in SF,S.
 change (policy_finite (l2ts_packet_word v m n J K i)) in SF.
 change (Rabs (fp32_word_real (l2ts_packet_word v m n J K i)-policy_softmax n (fun j=>fp32_word_real (v j)) i)<=
  policy_softmax_alpha (policy_term_low G) (policy_term_high G) (l2s_gamma J K) policy_exp_floor n*
  policy_softmax n (fun j=>fp32_word_real (v j)) i+policy_softmax_beta policy_exp_floor) in S.
 assert (N:(0<n)%nat) by lia.
 pose proof (policy_softmax_relative_perturbation n (fun j=>fp32_word_real (v j)) X D i N I D0 Close) as P.
 split;[exact SF|unfold l2ts_bounded_carry].
 pose proof (policy_abs_sub_triangle (fp32_word_real (l2ts_packet_word v m n J K i))
  (policy_softmax n (fun j=>fp32_word_real (v j)) i) (policy_softmax n X i));lra.
Qed.

Lemma l2ts_side_unit : forall n J K,(0<n)%nat -> n=(J*K)%nat -> (J+K<=1024)%nat -> INR n<=262144 ->
 l2s_side n J K 1.
Proof.
 intros n J K N Shape JK Nn.
 pose proof policy_constants_positive as [U [Tiny [Fl Rel]]].
 assert (UV:fp32_u=/16777216) by exact fp32_u_value.
 assert (RV:policy_exp_relative=/1048576) by reflexivity.
 assert (FV:policy_exp_floor=/42535295865117307932921825928971026432) by exact policy_exp_floor_value.
 pose proof (l2s_inr_le _ _ JK) as I1024;change (IZR (Z.of_nat 1024)) with 1024 in I1024.
 rename Nn into I262144.
 assert (I1:1<=INR n) by (apply (le_INR 1);lia).
 assert (G1024:(1+fp32_u)^(J+K)-1<=INR (J+K)*fp32_u/(1-INR (J+K)*fp32_u)).
 { apply policy_gamma_bound;[lra|rewrite UV;lra]. }
 assert (Upper:INR (J+K)*fp32_u/(1-INR (J+K)*fp32_u)<=1024/16776192).
 { apply l2s_div_le;rewrite UV;lra. }
 pose proof (policy_pow_ge_one fp32_u (J+K) ltac:(lra)) as P1.
 assert (Gam:0<=l2s_gamma J K<=1024/16776192) by (unfold l2s_gamma;lra).
 assert (TL:policy_term_low 1<=/100000) by (unfold policy_term_low;rewrite RV,UV;lra).
 assert (TL0:0<=policy_term_low 1) by (unfold policy_term_low;rewrite RV,UV;lra).
 assert (TH:policy_term_high 1<=/100000).
 { unfold policy_term_high;rewrite RV,UV.
   assert ((1+/1048576)/(1-/16777216*1)<=1+/100000) by (apply l2s_div_le;lra).
   lra. }
 assert (TH0:0<=policy_term_high 1) by (exact (proj2 (policy_term_bounds_nonneg 1 ltac:(lra) ltac:(rewrite UV;lra)))).
 assert (NF:INR n*policy_exp_floor<=262144*policy_exp_floor) by (apply Rmult_le_compat_r;lra).
 rewrite FV in NF.
 unfold l2s_side;split;[exact N|split;[exact Shape|split;[lra|split;[rewrite UV;lra|split;[lra|split]]]]].
 - rewrite FV;lra.
 - split;[lra|split].
   + unfold policy_softmax_high;apply l2s_div_le.
     * apply Rmult_lt_0_compat;rewrite ?FV;lra.
     * assert (D1:9/10<=1-l2s_gamma J K) by lra.
       assert (D2:9/10<=1-policy_term_low 1-INR n*policy_exp_floor) by (rewrite FV;lra).
       assert (9/10*(9/10)<=(1-l2s_gamma J K)*(1-policy_term_low 1-INR n*policy_exp_floor))
        by (apply Rmult_le_compat;lra).
       lra.
   + apply Rle_trans with ((1+1024/16776192)*(2*262144)).
     * apply Rmult_le_compat;[lra|lra|lra|lra].
     * unfold policy_overflow;lra.
Qed.

(** The clamped words lie in [0,1], so the constant word [1] bounds a row of at least three of them. *)
Lemma l2ts38_v_unit : forall y cb p,0<=fp32_word_real (l2ts38_v y cb p)<=1.
Proof.
 intros y cb p;destruct policy_zero_finite as [_ ZV];destruct policy_one_finite as [_ OV].
 unfold l2ts38_v,l2t_high,l2t_low.
 repeat match goal with |- context[Rlt_dec ?a ?b] => destruct (Rlt_dec a b) end;rewrite ?ZV,?OV in *;lra.
Qed.

Lemma l2ts_unit_row : forall n v,(3<=n)%nat ->
 (forall p,(p<n)%nat -> policy_finite (v p) /\ 0<=fp32_word_real (v p)<=1) -> l2ts_row_bound n v policy_one 1.
Proof.
 intros n v N Row;destruct policy_one_finite as [OF OV].
 split;[exact OF|split].
 - rewrite exp_Ropp;pose proof exp_le_3 as E3;pose proof (exp_pos 1) as E0.
   assert (I3:INR 3<=INR n) by (apply le_INR;exact N).
   assert (V3:INR 3=3) by (simpl;ring).
   apply Rmult_le_reg_r with (exp 1);[exact E0|].
   rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra;lra.
 - intros j J;destruct (Row j J) as [F [Lo Hi]];rewrite OV;split;[exact F|lra].
Qed.

(** #38 with the constant shift: the same chain, rows of at least three words, and no row-maximum premise. *)
Theorem l2ts38_bounded : forall n J K s w x X E b oc (y:nat->Z) cb D i scale,
 (3<=n)%nat -> n=(J*K)%nat -> (J+K<=1024)%nat -> INR n<=262144 ->
 (i<n)%nat -> 0<=D -> l2t_words s w x -> policy_finite cb ->
 (forall p,(p<n)%nat -> l2t_related s w x b oc p (y p) /\
  Rabs (fp32_word_real (y p)+fp32_word_real cb)<=policy_overflow /\
  l2ts38_envelope s w x E b oc y cb p<=D) ->
 (forall p k,(p<n)%nat -> (k<tq_terms s)%nat -> tq_insideb s p k=true ->
  Rabs (fp32_word_real (x (tq_input_index s b p k))-X (tq_input_index s b p k))<=E (tq_input_index s b p k)) ->
 policy_finite scale ->
 Rabs (fp32_word_real (l2ts_packet_word (l2ts38_v y cb) policy_one n J K i)*fp32_word_real scale)<=policy_overflow ->
 policy_finite (policy_multiply (l2ts_packet_word (l2ts38_v y cb) policy_one n J K i) scale) /\
 Rabs (fp32_word_real (policy_multiply (l2ts_packet_word (l2ts38_v y cb) policy_one n J K i) scale)-
  policy_softmax n (l2ts38_x s w X b oc cb) i*fp32_word_real scale)<=
 Rabs (fp32_word_real scale)*l2ts_bounded_carry 1 n J K (l2ts38_v y cb) D i+
 fp32_u*Rabs (fp32_word_real (l2ts_packet_word (l2ts38_v y cb) policy_one n J K i)*fp32_word_real scale)+policy_tiny.
Proof.
 intros n J K s w x X E b oc y cb D i scale N Shape JK Nn I D0 Words CB Each Close Scale Room.
 pose proof (l2ts38_logits_close n s w x X E b oc y cb D Words CB Each Close) as Logits.
 assert (Row:l2ts_row_bound n (l2ts38_v y cb) policy_one 1).
 { apply l2ts_unit_row;[exact N|intros p P;split;[exact (proj1 (Logits p P))|apply l2ts38_v_unit]]. }
 destruct (l2ts_packet_bounded n J K (l2ts38_v y cb) policy_one 1 (l2ts38_x s w X b oc cb) D i
   (l2ts_side_unit n J K ltac:(lia) Shape JK Nn) I D0 Row (fun p P=>proj2 (Logits p P))) as [SF S].
 exact (policy_transport_scale _ scale _ _ SF Scale Room S).
Qed.

From Kcert.Analyses.numerics Require Import WgmmaVolumeWord WgmmaPhaseConv3d WgmmaPhaseConv.
Open Scope R_scope.

(** Carry the pool's per-input error through the transposed convolution. *)
Lemma wp3_pool_transport : forall ic oc d h w b o wt xp X E,
 (forall j,Rabs (fp32_word_real (xp j)-X j)<=E j) ->
 Rabs (wp3_exact ic oc d h w b o wt xp -
       wp3_model_sum ic oc d h w b o (fun i j=>fp32_word_real (wt i)*X j))<=
 wp3_model_sum ic oc d h w b o (fun i j=>Rabs (fp32_word_real (wt i))*E j).
Proof.
 intros ic oc d h w b o wt xp X E Close;unfold wp3_exact,wp3_model_sum,wp3_transposed_sum.
 do 3 (rewrite <-policy_softmax_sum_minus;apply policy_sum_abs_le;intros;
       destruct (wpc_hit _ _ _);[|rewrite Rminus_diag,Rabs_R0;lra]).
 rewrite <-policy_softmax_sum_minus;apply policy_sum_abs_le;intros.
 rewrite <-Rmult_minus_distr_l,Rabs_mult;apply Rmult_le_compat_l;[apply Rabs_pos|apply Close].
Qed.

Theorem l2ts38_wgmma_original : forall ic oc d h w b o wt xp X E ext n J K (y:nat->Z) cb D i scale,
 let ideal:=fun p=>wp3_model_sum ic oc (d p) (h p) (w p) b o (fun i j=>fp32_word_real (wt i)*X j) in
 let carry:=fun p=>wp3_model_sum ic oc (d p) (h p) (w p) b o (fun i j=>Rabs (fp32_word_real (wt i))*E j) in
 let logits:=fun p=>Rmin (Rmax (ideal p+fp32_word_real cb) 0) 1 in
 let v:=l2ts38_v y cb in let prob:=l2ts_packet_word v policy_one n J K i in
 (3<=n)%nat -> n=(J*K)%nat -> (J+K<=1024)%nat -> INR n<=262144 -> (i<n)%nat -> 0<=D ->
 (forall j,Rabs (fp32_word_real (xp j)-X j)<=E j) -> policy_finite cb ->
 (forall p,(p<n)%nat -> wp3_phase_word ic oc (d p) (h p) (w p) b o (ext p) wt xp (y p) /\
  Rabs (fp32_word_real (y p)+fp32_word_real cb)<=policy_overflow /\
  wp3_error ic oc (d p) (h p) (w p) b o (ext p) wt xp + carry p +
    fp32_u*Rabs (fp32_word_real (y p)+fp32_word_real cb)<=D) ->
 policy_finite scale -> Rabs (fp32_word_real prob*fp32_word_real scale)<=policy_overflow ->
 policy_finite (policy_multiply prob scale) /\
 Rabs (fp32_word_real (policy_multiply prob scale)-policy_softmax n logits i*fp32_word_real scale)<=
 Rabs (fp32_word_real scale)*l2ts_bounded_carry 1 n J K v D i+
 fp32_u*Rabs (fp32_word_real prob*fp32_word_real scale)+policy_tiny.
Proof.
 intros ic oc d h w b o wt xp X E ext n J K y cb D i scale ideal carry logits v prob
        N Shape JK Nn I D0 Pool CB Each Scale Room.
 assert (Logits:forall p,(p<n)%nat -> policy_finite (v p) /\ Rabs (fp32_word_real (v p)-logits p)<=D).
 { intros p P;destruct (Each p P) as (Stage & Head & Upper).
   destruct (wp3_phase_word_bound _ _ _ _ _ _ _ _ _ _ _ Stage) as [F Bound].
   pose proof (wp3_pool_transport ic oc (d p) (h p) (w p) b o wt xp X E Pool) as PoolBound.
   fold (ideal p) (carry p) in PoolBound.
   pose proof (policy_abs_sub_triangle (fp32_word_real (y p)) (wp3_exact ic oc (d p) (h p) (w p) b o wt xp) (ideal p)) as Tri.
   assert (Y:Rabs (fp32_word_real (y p)-ideal p)<=wp3_error ic oc (d p) (h p) (w p) b o (ext p) wt xp+carry p) by lra.
   destruct (policy_transport_add_word _ cb _ _ F CB Head Y) as [VF V].
   destruct policy_zero_finite as [ZF ZV];destruct policy_one_finite as [OF OV].
   destruct (l2t_low_transport 0%Z _ _ _ ZF VF V) as [LF L].
   destruct (l2t_high_transport policy_one _ _ _ OF LF L) as [HF H].
   rewrite ZV,OV in H;split;[exact HF|unfold logits,v,l2ts38_v in *;lra]. }
 assert (Row:l2ts_row_bound n v policy_one 1).
 { apply l2ts_unit_row;[exact N|intros p P;split;[exact (proj1 (Logits p P))|apply l2ts38_v_unit]]. }
 destruct (l2ts_packet_bounded n J K v policy_one 1 logits D i (l2ts_side_unit n J K ltac:(lia) Shape JK Nn)
   I D0 Row (fun p P=>proj2 (Logits p P))) as [SF S].
 exact (policy_transport_scale _ scale _ _ SF Scale Room S).
Qed.
