(** The 512-key single-order warp softmax in the original GH200 GPT source.
    Each lane folds 16 words. The warp then combines lanes at offsets 16,
    8, 4, 2 and 1, in this order. Both packet widths use the same tree for
    the maximum and the positive sum. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Lists.List Sorting.Mergesort
 Sorting.Permutation Arith.PeanoNat Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingConversions.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding FloatingExpApproximation
 PolicyOperations PolicySums PolicySelection PolicyBracket PolicyChains PolicySoftmax PolicySoftmaxWords.
From Kcert.Numerics.online Require Import RowTail ThreePass SpecialRows ExpContract.
From Kcert.Numerics.attention Require Import SignedAccumulator Decomposed.
Import ListNotations.
Open Scope nat_scope.

Inductive gpt512_tree := GptIdentity | GptKey (j:nat) | GptCombine (a b:gpt512_tree).
Definition gpt512_index packet lane i :=
 (i/packet)*(32*packet)+lane*packet+(i mod packet).
Fixpoint gpt512_lane packet lane n :=
 match n with O=>GptIdentity | S r=>GptCombine (gpt512_lane packet lane r) (GptKey (gpt512_index packet lane r)) end.
Fixpoint gpt512_half_tree packet depth row stride :=
 match depth with O=>gpt512_lane packet row 16
 | S k=>GptCombine (gpt512_half_tree packet k row (2*stride))
                    (gpt512_half_tree packet k (row+stride) (2*stride)) end.
Definition gpt512_schedule packet := gpt512_half_tree packet 5 0 1.
Fixpoint gpt512_keys t :=
 match t with GptIdentity=>[] | GptKey j=>[j] | GptCombine a b=>gpt512_keys a++gpt512_keys b end.
Fixpoint gpt512_height t :=
 match t with GptIdentity|GptKey _=>0 | GptCombine a b=>S (Nat.max (gpt512_height a) (gpt512_height b)) end.
Fixpoint gpt512_fold (op:Z->Z->Z) (identity:Z) (word:nat->Z) t :=
 match t with GptIdentity=>identity | GptKey j=>word j | GptCombine a b=>op (gpt512_fold op identity word a) (gpt512_fold op identity word b) end.

Theorem gpt512_source_coverage : forall packet,packet=1 \/ packet=4 ->
 Permutation (gpt512_keys (gpt512_schedule packet)) (seq 0 512) /\
 gpt512_height (gpt512_schedule packet)=21.
Proof.
 assert (H:forall keys,NatSort.sort keys=seq 0 512 -> Permutation keys (seq 0 512))
   by (intros keys E;rewrite <-E;apply NatSort.Permuted_sort).
 intros p [P|P];subst p;split;try reflexivity;apply H;vm_compute;reflexivity.
Qed.

Definition gpt512_masked n (score:nat->Z) j :=
 if j<?n then score j else policy_negative_infinity.
Definition gpt512_max packet n score :=
 gpt512_fold policy_max_step policy_negative_infinity (gpt512_masked n score) (gpt512_schedule packet).
Definition gpt512_exp packet n score j :=
 policy_shifted_exp (gpt512_masked n score j) (gpt512_max packet n score).
Definition gpt512_sum packet n score :=
 gpt512_fold policy_add 0 (gpt512_exp packet n score) (gpt512_schedule packet).
Definition gpt512_probability packet n score j :=
 policy_multiply (gpt512_exp packet n score j) (policy_divide policy_one (gpt512_sum packet n score)).

Lemma gpt512_max_right_infinity : forall x,policy_finite x -> policy_max_step x policy_negative_infinity=x.
Proof.
 intros x F;unfold policy_max_step;rewrite (policy_compare_below_negative_infinity FloatOrderedGreater x F).
 change (policy_compare FloatUnordered policy_negative_infinity policy_negative_infinity) with false;reflexivity.
Qed.

Open Scope R_scope.
(** Characterize the maximum even for lane folds consisting entirely of mask
    sentinels, including finite signed zero ties. The word is an actual
    member of the live prefix. *)
Definition gpt512_max_invariant n (s:nat->Z) keys m :=
 (m=policy_negative_infinity /\ forall j,In j keys -> (n<=j)%nat) \/
 (policy_finite m /\ (forall j,In j keys -> (j<n)%nat -> fp32_word_real (s j)<=fp32_word_real m) /\
  exists j,In j keys /\ (j<n)%nat /\ fp32_word_real (s j)=fp32_word_real m).
Lemma gpt512_fold_max : forall n score,(forall i,(i<n)%nat -> policy_finite (score i)) -> forall t,
 gpt512_max_invariant n score (gpt512_keys t)
  (gpt512_fold policy_max_step policy_negative_infinity (gpt512_masked n score) t).
Proof.
 intros n s Fs t;induction t as [|j|a IH b JH];cbn [gpt512_keys gpt512_fold].
 - left;split;[reflexivity|intros;contradiction].
 - unfold gpt512_masked;destruct (j<?n)%nat eqn:E.
   + apply Nat.ltb_lt in E;right;split;[auto|split].
     * intros l [<-|[]] _;lra.
     * exists j;split;[left;reflexivity|split;[assumption|reflexivity]].
   + apply Nat.ltb_ge in E;left;split;[reflexivity|intros l [<-|[]];assumption].
 - set (x:=gpt512_fold _ _ _ a) in *;set (y:=gpt512_fold _ _ _ b) in *.
   destruct IH as [[X A]|[FX [A [i [Ai [I Xi]]]]]],JH as [[Y B]|[FY [B [j [Bj [J Yj]]]]]].
   + rewrite X,Y,(proj1 special_words);left;split;[reflexivity|intros u U;apply in_app_or in U;destruct U;auto].
   + rewrite X,policy_max_step_negative_infinity by assumption;right;split;[assumption|split].
     * intros u U R;apply in_app_or in U as [Ua|Ub];[specialize (A u Ua);lia|auto].
     * exists j;split;[apply in_or_app;auto|auto].
   + rewrite Y,gpt512_max_right_infinity by assumption;right;split;[assumption|split].
     * intros u U R;apply in_app_or in U as [Ua|Ub];[auto|specialize (B u Ub);lia].
     * exists i;split;[apply in_or_app;auto|auto].
   + destruct (policy_max_step_finite x y FX FY) as [F V];right;split;[assumption|rewrite V;split].
     * intros u U R;apply in_app_or in U as [Ua|Ub];[eapply Rle_trans;[apply A;assumption|apply Rmax_l]|eapply Rle_trans;[apply B;assumption|apply Rmax_r]].
     * destruct (Rle_dec (fp32_word_real x) (fp32_word_real y)).
       { rewrite Rmax_right by lra;exists j;split;[apply in_or_app;auto|auto]. }
       { rewrite Rmax_left by lra;exists i;split;[apply in_or_app;auto|auto]. }
Qed.

Theorem gpt512_source_maximum : forall p n score,(p=1 \/ p=4)%nat -> (0<n<=512)%nat ->
 row_finite n score -> row_maximum n score (gpt512_max p n score).
Proof.
 intros p n s P N F;destruct (gpt512_source_coverage p P) as [Cover _].
 assert (InKey:forall j,(j<n)%nat -> In j (gpt512_keys (gpt512_schedule p))).
 { intros j J;eapply Permutation_in;[apply Permutation_sym;exact Cover|apply in_seq;lia]. }
 destruct (gpt512_fold_max n s F (gpt512_schedule p)) as [[_ Bad]|[M [Up [j [_ [J W]]]]]].
 - specialize (Bad 0%nat (InKey 0%nat ltac:(lia)));lia.
 - split;[exact M|split;[intros;apply Up;auto|exists j;auto]].
Qed.

Lemma gpt512_masked_zero : forall p n score j,(p=1 \/ p=4)%nat -> (0<n<=512)%nat ->
 row_finite n score -> (n<=j)%nat -> gpt512_exp p n score j=0%Z.
Proof.
 intros;unfold gpt512_exp,gpt512_masked,policy_shifted_exp.
 destruct (j<?n)%nat eqn:E;[apply Nat.ltb_lt in E;lia|].
 rewrite policy_subtract_from_negative_infinity;[apply policy_exp_negative_infinity|apply (gpt512_source_maximum p n score);assumption].
Qed.

Fixpoint gpt512_mass (e:nat->R) t :=
 match t with GptIdentity=>0 | GptKey i=>e i | GptCombine a b=>gpt512_mass e a+gpt512_mass e b end.
Definition gpt512_tolerance (h:nat) := 3/1000000 + INR h/10000000.

Lemma gpt512_mass_nonnegative : forall e t,(forall j,In j (gpt512_keys t) -> 0<=e j) ->
 0<=gpt512_mass e t.
Proof.
 induction t as [|j|a IH b JH];intros H;cbn [gpt512_mass].
 - lra.
 - apply H;left;reflexivity.
 - apply Rplus_le_le_0_compat;[apply IH|apply JH];intros;apply H;apply in_or_app;auto.
Qed.

(** Each nonnegative rounded add incurs at most one FP32 relative rounding.
    The depth bound includes the sixteen lane-fold adds, starting at +0,
    and the five oriented additions in the warp. *)
Theorem gpt512_sum_bracket : forall t h (word:nat->Z) (e:nat->R),
 (gpt512_height t<=h<=21)%nat -> gpt512_mass e t<=512 ->
 (forall j,In j (gpt512_keys t) -> 0<=e j /\
    policy_word (word j) ((1-3/1000000)*e j) ((1+3/1000000)*e j) 0) ->
 policy_word (gpt512_fold policy_add 0 word t)
   ((1-gpt512_tolerance h)*gpt512_mass e t) ((1+gpt512_tolerance h)*gpt512_mass e t) 0.
Proof.
 induction t as [|j|a IA b IB];intros h word e H Bound Terms;cbn [gpt512_fold gpt512_mass].
 - rewrite !Rmult_0_r;destruct policy_zero_finite as [F E];split;[assumption|unfold policy_bracket;rewrite E;repeat split;lra].
 - destruct (Terms j (or_introl eq_refl)) as [P Q];pose proof (pos_INR h).
   assert (HH:INR h<=21) by (assert (K:(h<=21)%nat) by lia;apply le_INR in K;replace (INR 21) with 21 in K by (rewrite INR_IZR_INZ;reflexivity);exact K).
   eapply policy_word_weaken;[exact Q|unfold gpt512_tolerance;split;nra|unfold gpt512_tolerance;nra|lra].
 - destruct h as [|h];[cbn [gpt512_height] in H;lia|].
   assert (A:forall j,In j (gpt512_keys a) -> 0<=e j /\ policy_word (word j) ((1-3/1000000)*e j) ((1+3/1000000)*e j) 0).
   { intros;apply Terms;apply in_or_app;auto. }
   assert (B:forall j,In j (gpt512_keys b) -> 0<=e j /\ policy_word (word j) ((1-3/1000000)*e j) ((1+3/1000000)*e j) 0).
   { intros;apply Terms;apply in_or_app;auto. }
   pose proof (gpt512_mass_nonnegative e a ltac:(intros;apply A;assumption)) as MA.
   pose proof (gpt512_mass_nonnegative e b ltac:(intros;apply B;assumption)) as MB.
   cbn [gpt512_mass] in Bound;cbn [gpt512_height] in H.
   specialize (IA h word e ltac:(lia) ltac:(lra) A);specialize (IB h word e ltac:(lia) ltac:(lra) B).
   assert (HH:INR h<=21) by (assert (K:(h<=21)%nat) by lia;apply le_INR in K;replace (INR 21) with 21 in K by (rewrite INR_IZR_INZ;reflexivity);exact K).
   pose proof (pos_INR h) as HH0.
   set (d:=gpt512_tolerance h) in *.
   assert (Small:0<=d<=1/10000) by (unfold d,gpt512_tolerance;lra).
   assert (Room:(1+d)*gpt512_mass e a+0+((1+d)*gpt512_mass e b+0)<=policy_overflow)
     by (unfold policy_overflow;nra).
   pose proof (policy_word_add _ _ _ _ _ _ _ _ IA IB Room) as Sum.
   assert (Next:gpt512_tolerance (S h)=d+1/10000000) by (unfold d,gpt512_tolerance;rewrite S_INR;lra).
   pose proof (Rplus_le_le_0_compat _ _ MA MB) as Mass.
   eapply policy_word_weaken;[exact Sum| | |rewrite !Rplus_0_r,Rmult_0_r;lra].
   + split;[rewrite Next;apply Rmult_le_pos;lra|]. rewrite Next;replace ((1-fp32_u)*((1-d)*gpt512_mass e a+(1-d)*gpt512_mass e b)) with
        (((1-fp32_u)*(1-d))*(gpt512_mass e a+gpt512_mass e b)) by ring.
     apply Rmult_le_compat_r;[assumption|rewrite fp32_u_value;lra].
   + rewrite Next;replace ((1+fp32_u)*((1+d)*gpt512_mass e a+(1+d)*gpt512_mass e b)) with
        (((1+fp32_u)*(1+d))*(gpt512_mass e a+gpt512_mass e b)) by ring.
     apply Rmult_le_compat_r;[assumption|rewrite fp32_u_value;lra].
Qed.

Definition gpt512_list_mass (xs:list nat) (e:nat->R) := fold_right (fun j a=>e j+a) 0 xs.
Lemma gpt512_list_app : forall xs ys e,gpt512_list_mass (xs++ys) e=gpt512_list_mass xs e+gpt512_list_mass ys e.
Proof. unfold gpt512_list_mass;induction xs;intros;cbn;[ring|rewrite IHxs;ring]. Qed.
Lemma gpt512_as_list : forall t e,gpt512_mass e t=gpt512_list_mass (gpt512_keys t) e.
Proof. induction t;intros;cbn [gpt512_keys gpt512_mass];[reflexivity|unfold gpt512_list_mass;cbn;ring|rewrite gpt512_list_app,IHt1,IHt2;reflexivity]. Qed.
Lemma gpt512_permute : forall xs ys,Permutation xs ys -> forall e,gpt512_list_mass xs e=gpt512_list_mass ys e.
Proof. unfold gpt512_list_mass;intros xs ys P;induction P;intros e;[reflexivity|cbn;rewrite IHP;reflexivity|cbn;ring|etransitivity;eauto]. Qed.
Lemma gpt512_as_sum : forall n e,gpt512_list_mass (seq 0 n) e=policy_sum n e.
Proof. induction n;intros;[reflexivity|rewrite seq_S,gpt512_list_app,IHn;cbn [policy_sum];unfold gpt512_list_mass;cbn;ring]. Qed.
Lemma gpt512_zero_tail : forall n m e,(n<=m)%nat ->
 policy_sum m (fun j=>if (j<?n)%nat then e j else 0)=policy_sum n e.
Proof.
 intros n m e L;induction L.
 - apply policy_sum_ext;intros j J;rewrite (proj2 (Nat.ltb_lt j n) J);reflexivity.
 - cbn [policy_sum];rewrite (proj2 (Nat.ltb_ge m n) L),IHL;ring.
Qed.

Definition gpt512_ideal_term n score M j :=
 if (j<?n)%nat then exp (fp32_word_real (score j)-fp32_word_real M) else 0.

Theorem gpt512_source_sum : forall p n score low,(p=1 \/ p=4)%nat -> (0<n<=512)%nat ->
 (forall j,(j<n)%nat -> policy_finite (score j) /\ low<=fp32_word_real (score j)<=low+33) ->
 let M:=gpt512_max p n score in let d:=gpt512_tolerance 21 in
 policy_word (gpt512_sum p n score)
  ((1-d)*policy_sum n (row_lower score (fp32_word_real M)))
  ((1+d)*policy_sum n (row_upper score (fp32_word_real M))) 0.
Proof.
 intros p n s low P N Words M d.
 assert (F:row_finite n s) by (intros j J;apply Words;assumption).
 destruct (gpt512_source_maximum p n s P N F) as [MF [Below [k [K Max]]]];fold M in MF,Below,Max.
 set (T:=gpt512_schedule p);set (e:=gpt512_ideal_term n s M).
 destruct (gpt512_source_coverage p P) as [Keys Height];fold T in Keys,Height.
 assert (Full:gpt512_mass e T=policy_sum n (fun j=>exp (fp32_word_real (s j)-fp32_word_real M))).
 { rewrite gpt512_as_list,(gpt512_permute _ _ Keys),gpt512_as_sum;apply gpt512_zero_tail;lia. }
 assert (Norm:gpt512_mass e T<=512).
 { rewrite Full;eapply Rle_trans;[apply (policy_sum_bounded _ _ 1)|].
   - intros j J;rewrite <-exp_0;apply policy_exp_monotone;specialize (Below j J);lra.
   - destruct N as [_ MaxN];apply le_INR in MaxN;replace (INR 512) with 512 in MaxN by (rewrite INR_IZR_INZ;reflexivity);lra. }
 assert (Terms:forall j,In j (gpt512_keys T) -> 0<=e j /\
  policy_word (gpt512_exp p n s j) ((1-3/1000000)*e j) ((1+3/1000000)*e j) 0).
 { intros j _;unfold e,gpt512_ideal_term.
   destruct (j<?n)%nat eqn:J.
   - apply Nat.ltb_lt in J;destruct (Words j J) as [Fj [Lo Hi]],(Words k K) as [_ [Wk1 Wk2]].
     pose proof (Below j J) as L. destruct (attention_shifted_weight _ _ Fj MF ltac:(lra)) as [Fin [Pos E]].
     unfold gpt512_exp,gpt512_masked;rewrite (proj2 (Nat.ltb_lt j n) J);fold M.
     pose proof (exp_pos (fp32_word_real (s j)-fp32_word_real M));unfold attention_weight_error in E.
     apply Rabs_le_inv in E;split;[lra|split;[assumption|unfold policy_bracket;repeat split;lra]].
   - apply Nat.ltb_ge in J;rewrite gpt512_masked_zero by assumption;rewrite !Rmult_0_r.
     destruct policy_zero_finite as [Z V];split;[lra|split;[assumption|unfold policy_bracket;rewrite V;repeat split;lra]]. }
 pose proof (gpt512_sum_bracket T 21 (gpt512_exp p n s) e ltac:(lia) Norm Terms) as Tot.
 unfold gpt512_sum;fold T;fold d in Tot;rewrite Full in Tot.
 assert (d0:0<=1-d /\ 0<=1+d) by (unfold d,gpt512_tolerance;replace (INR 21) with 21 by (rewrite INR_IZR_INZ;reflexivity);lra).
 eapply policy_word_weaken;[exact Tot|split| |lra].
 - apply Rmult_le_pos;[lra|apply policy_sum_nonneg;intros;left;apply exp_pos].
 - apply Rmult_le_compat_l;[lra|apply policy_sum_le;intros j J;unfold row_lower,RescaledSum.rescaled_lower;
   apply policy_exp_monotone;pose proof (Below j J);rewrite fp32_u_value;lra].
 - apply Rmult_le_compat_l;[lra|apply policy_sum_le;intros j J;unfold row_upper,RescaledSum.rescaled_upper;
   apply policy_exp_monotone;pose proof (Below j J);rewrite fp32_u_value;lra].
Qed.

Theorem gpt512_probability_error : forall p n s low i,(p=1 \/ p=4)%nat -> (0<n<=512)%nat -> (i<n)%nat ->
 (forall j,(j<n)%nat -> policy_finite (s j) /\ low<=fp32_word_real (s j)<=low+33) ->
 policy_finite (gpt512_probability p n s i) /\
 Rabs (fp32_word_real (gpt512_probability p n s i)-row_exact n s i)<=
 (1/1000)*row_exact n s i+1/45000000.
Proof.
 intros p n s low i P [N Size] I Words.
 set (d:=gpt512_tolerance 21);set (M:=gpt512_max p n s);set (S:=gpt512_sum p n s).
 assert (F:row_finite n s) by (intros j J;apply Words;assumption).
 pose proof (gpt512_source_sum p n s low P (conj N Size) Words) as Total;fold d M S in Total.
 assert (D:d=51/10000000) by (unfold d,gpt512_tolerance;replace (INR 21) with 21 by (rewrite INR_IZR_INZ;reflexivity);field).
 assert (Count:INR n<=exp (INR 14)).
 { apply le_INR in Size;replace (INR 512) with 512 in Size by (rewrite INR_IZR_INZ;reflexivity).
   pose proof (exp_ineq1_le 1) as One;replace (INR 14) with (INR 14*1) by ring;rewrite exp_natural_multiple.
   eapply Rle_trans with (2^14);[cbn [pow];lra|apply pow_incr;lra]. }
 destruct (row_tail_budget policy_exp policy_exp_relative n s M S (1-d) (1+d) 0 (INR 14) (1/10000) i
   approx_exp_contract F I (gpt512_source_maximum p n s P (conj N Size) F) Total Count
   ltac:(apply pos_INR) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(rewrite D;lra)
   ltac:(unfold row_sum_tiny;lra)
   ltac:(rewrite fp32_u_value;unfold row_sum_tiny;replace (INR 14) with 14 by (rewrite INR_IZR_INZ;reflexivity);lra)) as [Fin E].
 assert (Same:gpt512_probability p n s i=row_output policy_exp s M S i).
 { unfold gpt512_probability,gpt512_exp,gpt512_masked,row_output,row_inverse,policy_shifted_exp;rewrite (proj2 (Nat.ltb_lt i n) I);reflexivity. }
 rewrite Same;split;[assumption|].
 set (c:=1/10000+fp32_u*INR 14+row_sum_tiny) in *.
 assert (C:0<=c<=98/100000) by (unfold c,row_sum_tiny;rewrite fp32_u_value;replace (INR 14) with 14 by (rewrite INR_IZR_INZ;reflexivity);lra).
 set (k:=(1+fp32_u)^2*(1+policy_exp_relative)/(1-c)).
 assert (K:k<=1+1/1000) by (unfold k;apply row_div_le;[lra|];unfold policy_exp_relative;rewrite fp32_u_value;cbn [pow];lra).
 assert (A:row_absolute policy_exp_relative c<=1/45000000) by (unfold row_absolute;fold k;rewrite fp32_u_value;lra).
 assert (G:0<=row_exact n s i) by (left;exact (policy_softmax_positive n (fun j=>fp32_word_real (s j)) i N)).
 eapply Rle_trans;[exact E|];apply Rplus_le_compat;[|exact A].
 apply Rmult_le_compat_r;[exact G|unfold row_relative;fold k;lra].
Qed.

Theorem gpt512_masked_probability : forall p n s low i,(p=1 \/ p=4)%nat -> (0<n<=512)%nat -> (n<=i)%nat ->
 (forall j,(j<n)%nat -> policy_finite (s j) /\ low<=fp32_word_real (s j)<=low+33) ->
 policy_finite (gpt512_probability p n s i) /\ fp32_word_real (gpt512_probability p n s i)=0.
Proof.
 intros p n s low i P N I Words;assert (F:row_finite n s) by (intros j J;apply Words;assumption).
 set (M:=gpt512_max p n s);set (S:=gpt512_sum p n s);set (d:=gpt512_tolerance 21).
 destruct (gpt512_source_maximum p n s P N F) as [MF [Below [j [J Same]]]];fold M in MF,Below,Same.
 pose proof (gpt512_source_sum p n s low P N Words) as Total;fold M S d in Total.
 assert (One:row_lower s (fp32_word_real M) j=1).
 { unfold row_lower,RescaledSum.rescaled_lower;rewrite Same,Rminus_diag,Rmult_0_r,exp_0;reflexivity. }
 pose proof (policy_sum_term n (row_lower s (fp32_word_real M)) j J
   ltac:(intros;unfold row_lower,RescaledSum.rescaled_lower;left;apply exp_pos)) as L;rewrite One in L.
 destruct Total as [SF [_ [_ [[SL SH] _]]]].
 assert (D:d=51/10000000) by (unfold d,gpt512_tolerance;replace (INR 21) with 21 by (rewrite INR_IZR_INZ;reflexivity);field).
 rewrite D in SL;assert (Sum:1/2<=fp32_word_real S) by lra.
 destruct policy_one_finite as [OF OV].
 assert (R:0<=fp32_word_real policy_one/fp32_word_real S<=2).
 { rewrite OV;split;[unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;lra]|apply row_div_le;lra]. }
 destruct (policy_divide_error _ _ OF SF ltac:(lra) ltac:(rewrite Rabs_pos_eq by lra;unfold policy_overflow;lra)) as [Inv _].
 unfold gpt512_probability;rewrite (gpt512_masked_zero p n s i P N F I);fold S.
 destruct policy_zero_finite as [ZF ZV].
 destruct (policy_multiply_error _ _ ZF Inv ltac:(rewrite ZV,Rmult_0_l,Rabs_R0;unfold policy_overflow;lra)) as [PF [PV _]].
 split;[assumption|rewrite PV,ZV,Rmult_0_l;rewrite <-ZV at 2;rewrite <-ZV;apply policy_round_format,policy_word_format].
Qed.

(** The archived PV GEMM has all 512 terms. For the suffix, a rounded FMA
    of an exactly zero probability and any finite V returns the same real
    FP32 accumulator. This also covers a sign-of-zero change. *)
Theorem gpt512_materialized_pv_bounded : forall radius p n s v low,1<=radius<=4 ->(p=1 \/ p=4)%nat -> (0<n<=512)%nat ->
 (forall j,(j<n)%nat -> policy_finite (s j) /\ low<=fp32_word_real (s j)<=low+33) ->
 (forall j,(j<512)%nat -> policy_finite (v j) /\ Rabs (fp32_word_real (v j))<=radius) ->
 let prob:=gpt512_probability p n s in let staged:=policy_fma_chain prob v 512 in
 policy_finite staged /\ Rabs (fp32_word_real staged-RowOutput.attention_mean n s (fun j=>fp32_word_real (v j)))<=(24/10000)*radius.
Proof.
 intros radius p n s v low Radius P N Words V prob staged.
 assert (Big:(512<=16384)%nat) by (apply Nat.leb_le;vm_compute;reflexivity).
 destruct (attention_pv_error_bounded radius n s prob v Radius (conj (proj1 N) (Nat.le_trans _ _ _ (proj2 N) Big))
   ltac:(intros;apply (gpt512_probability_error p n s low);assumption)
   ltac:(intros;apply V;lia)) as [F E].
 set (mu:=RowOutput.attention_mean n s (fun j=>fp32_word_real (v j))) in *.
 assert (Mean:Rabs mu<=radius).
 { unfold mu; rewrite attention_mean_probabilities.
   eapply Rle_trans with (policy_sum n (fun j=>row_exact n s j * Rabs (fp32_word_real (v j)))).
   - apply policy_sum_abs_le;intros j J;rewrite Rabs_mult,Rabs_pos_eq by
      (left;exact (policy_softmax_positive n (fun i=>fp32_word_real (s i)) j (proj1 N)));lra.
   - rewrite <-attention_mean_probabilities;apply attention_mean_magnitude;[lia|intros;apply V;lia]. }
 assert (Small:Rabs (fp32_word_real (policy_fma_chain prob v n))<=5)
   by (pose proof (attention_abs_from_error (fp32_word_real (policy_fma_chain prob v n)) mu);lra).
 assert (Pad:forall m,(n<=m<=512)%nat -> policy_finite (policy_fma_chain prob v m) /\
   fp32_word_real (policy_fma_chain prob v m)=fp32_word_real (policy_fma_chain prob v n)).
 { intros m [Above Max];induction Above as [|m Le IH];[auto|].
   destruct (IH ltac:(lia)) as [Fin Prev];destruct (V m ltac:(lia)) as [Vf _].
   destruct (gpt512_masked_probability p n s low m P N Le Words) as [Pf Pv];fold prob in Pf,Pv.
   change (policy_finite (policy_fma (prob m) (v m) (policy_fma_chain prob v m)) /\ fp32_word_real (policy_fma (prob m) (v m) (policy_fma_chain prob v m))=fp32_word_real (policy_fma_chain prob v n)).
   destruct (policy_fma_error _ _ _ Pf Vf Fin ltac:(rewrite Pv,Rmult_0_l,Rplus_0_l,Prev;unfold policy_overflow;lra)) as [FF [FV _]].
   split;[exact FF|].
   rewrite FV,Pv,Rmult_0_l,Rplus_0_l,policy_round_format by apply policy_word_format;exact Prev. }
 destruct (Pad 512%nat ltac:(lia)) as [Final Same];split;[exact Final|unfold staged;rewrite Same;assumption].
Qed.

Theorem gpt512_materialized_pv : forall p n s v low,(p=1 \/ p=4)%nat -> (0<n<=512)%nat ->
 (forall j,(j<n)%nat -> policy_finite (s j) /\ low<=fp32_word_real (s j)<=low+33) ->
 (forall j,(j<512)%nat -> policy_finite (v j) /\ Rabs (fp32_word_real (v j))<=1) ->
 let prob:=gpt512_probability p n s in let staged:=policy_fma_chain prob v 512 in
 policy_finite staged /\ Rabs (fp32_word_real staged-RowOutput.attention_mean n s (fun j=>fp32_word_real (v j)))<=24/10000.
Proof.
 intros p n s v low P N S V.
 destruct (gpt512_materialized_pv_bounded 1 p n s v low ltac:(lra) P N S V) as [F E].
 split; [exact F|lra].
Qed.

From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingSoftware FloatingOps RuntimeBinding RuntimeTypes ExecutionOutcome.
From Kcert.Spec.machine Require Import OrderedWarpRow.
From Kcert.Analyses.warpfold Require Import WarpFoldValues.
From Kcert.Analyses.warprow Require Import WarpRowTree WarpRowTail WarpRowSingleFold WarpRowPacketOwnership.
From Kcert.Analyses.software Require Import FloatingSoftwareExecution.
Open Scope nat_scope.

Lemma gpt512_machine_column : forall packet lane i,
 gpt512_index packet lane i=wrp_column 32 packet lane i.
Proof. unfold gpt512_index,wrp_column;intros;ring. Qed.
Lemma gpt512_machine_lane : forall op z word p lane n,
 gpt512_fold op z word (gpt512_lane p lane n)=
 fold_left (fun acc i=>op acc (word (wrp_column 32 p lane i))) (seq 0 n) z.
Proof.
 intros op z w p l n;induction n;[reflexivity|].
 cbn [gpt512_lane gpt512_fold];rewrite seq_S,fold_left_app,IHn,gpt512_machine_column;reflexivity.
Qed.
(** The canonical oriented root and the checked warp packet ownership
    function from the pass specification, not an unordered sum. *)
Theorem gpt512_machine_tree : forall op z word p,
 gpt512_fold op z word (gpt512_schedule p)=
 warp_row_root 5 op (fun l=>fold_left (fun acc i=>op acc (word (wrp_column 32 p l i))) (seq 0 16) z).
Proof.
 intros op z w p;unfold gpt512_schedule,warp_row_root.
 cbn [warp_row_node_value warp_row_offset Nat.sub Nat.pow Nat.add Nat.mul gpt512_half_tree gpt512_fold].
 repeat rewrite gpt512_machine_lane;reflexivity.
Qed.

Lemma gpt512_decode_word : forall w,floating_raw_valid Binary32 w ->
 warp_fold_decode w=three_word w.
Proof. intros w W;unfold warp_fold_decode;rewrite (proj2 (Z.leb_le 0 w)) by apply W;reflexivity. Qed.
Lemma gpt512_binary_op : forall op x y,floating_raw_valid Binary32 x -> floating_raw_valid Binary32 y ->
 wr_eval (FloatBinary Binary32 NearestEven op) [three_word x;three_word y]=three_word (policy_binary op x y).
Proof.
 intros op x y X Y;destruct (floating_compute_binary_total Binary32 NearestEven op x y X Y) as [r Val].
 unfold policy_binary;rewrite Val;apply wr_eval_returned;apply eval_floating_binary_bits;assumption.
Qed.
Lemma gpt512_machine_add : forall x y,floating_raw_valid Binary32 x -> floating_raw_valid Binary32 y ->
 wr_add_word x y=policy_add x y.
Proof.
 intros x y X Y;unfold wr_add_word,wr_add_operation;rewrite !gpt512_decode_word by assumption.
 rewrite gpt512_binary_op by assumption;reflexivity.
Qed.
Lemma gpt512_machine_exp : forall w m,floating_raw_valid Binary32 w -> floating_raw_valid Binary32 m ->
 wrs_exp_word (FloatSoftwareUnary SoftwareFP32ExpApproxV1) m w=policy_shifted_exp w m.
Proof.
 intros w m W M;unfold wrs_exp_word,wr_subtract_operation;rewrite !gpt512_decode_word by assumption.
 rewrite gpt512_binary_op by assumption;unfold policy_shifted_exp,policy_subtract.
 assert (V:floating_raw_valid Binary32 (policy_binary ComputeSubtract w m)).
 { destruct (floating_compute_binary_total Binary32 NearestEven ComputeSubtract w m W M) as [r E].
   unfold policy_binary;rewrite E;eapply floating_compute_binary_valid;exact E. }
 rewrite (wr_eval_returned _ _ _ (three_exp_source Index64 _ V));reflexivity.
Qed.

Definition gpt512_flag (b:bool) := ScalarBinding (make_bits Index64 (Integer W1) (if b then 1 else 0)).
Lemma gpt512_machine_compare : forall pred x y,floating_raw_valid Binary32 x -> floating_raw_valid Binary32 y ->
 wr_eval (FloatCompare Binary32 pred) [three_word x;three_word y]=gpt512_flag (policy_compare pred x y).
Proof.
 intros p x y X Y;destruct (floating_compute_compare_total _ p x y X Y) as [b B].
 unfold policy_compare;rewrite B;apply wr_eval_returned;apply eval_floating_checked_payload;[reflexivity| | |].
 - cbn [floating_operation_operands runtime_arguments_check];rewrite !three_word_check by assumption;reflexivity.
 - cbn [three_word eval_floating_payload];rewrite B;reflexivity.
 - destruct b;reflexivity.
Qed.
Lemma gpt512_machine_select : forall b x y,floating_raw_valid Binary32 x -> floating_raw_valid Binary32 y ->
 wr_eval wr_select_operation [gpt512_flag b;three_word x;three_word y]=three_word (if b then x else y).
Proof.
 intros b x y X Y;destruct b;apply wr_eval_returned;apply eval_floating_checked_payload;try reflexivity;
 try (apply three_word_check;assumption);
 cbn [wr_select_operation floating_operation_operands runtime_arguments_check];rewrite !three_word_check by assumption;reflexivity.
Qed.
Lemma gpt512_machine_max : forall x y,floating_raw_valid Binary32 x -> floating_raw_valid Binary32 y ->
 wr_max_word x y=policy_max_step x y.
Proof.
 intros x y X Y;unfold wr_max_word,wr_unordered_operation,wr_greater_operation,policy_max_step.
 rewrite !gpt512_decode_word by assumption;rewrite !gpt512_machine_compare by assumption.
 rewrite (gpt512_machine_select _ _ _ Y X).
 destruct (policy_compare FloatOrderedGreater y x);rewrite gpt512_machine_select by assumption;
 destruct (policy_compare FloatUnordered y y);reflexivity.
Qed.

From Kcert.Numerics.attention Require Import TiledRow Tile64 RowOutput Tf32Score.
Open Scope R_scope.

Theorem gpt512_vs_perturbed_fused_bounded : forall radius packet keys score rounded v low delta budget,
 1<=radius<=4 ->
 (packet=1 \/ packet=4)%nat -> (0<keys<=512)%nat ->
 0<delta<1 -> attention_relative*radius+attention_absolute+(2*radius)*(delta/(2-delta))+(24/10000)*radius<=budget ->
 (forall j,(j<512)%nat -> policy_finite (v j) /\ Rabs (fp32_word_real (v j))<=radius) ->
 (forall j,(j<keys)%nat -> policy_finite (score j) /\ low<=fp32_word_real (score j)<=low+33) ->
 (forall j,(j<keys)%nat -> policy_finite (rounded j) /\ (low<=fp32_word_real (rounded j)<=low+33) /\
   Rabs (fp32_word_real (rounded j)-fp32_word_real (score j))<=delta) ->
 let fused:=attention_output (sdpa_key_width keys) rounded v (sdpa_tiles keys) in
 let staged:=policy_fma_chain (gpt512_probability packet keys score) v 512 in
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
 destruct (gpt512_materialized_pv_bounded radius packet keys score v low Radius Packet K Strict Values) as [S E].
 fold staged in S,E.
 split;[exact F|split;[exact S|]].
 eapply Rle_trans;[|exact Budget].
 eapply attention_perturbed_output_error;try eassumption;
   [lia|intros;apply Values;lia|intros;apply Scores;assumption].
Qed.

Theorem gpt512_vs_perturbed_fused : forall packet keys score rounded v low delta budget,
 (packet=1 \/ packet=4)%nat -> (0<keys<=512)%nat ->
 0<delta<1 -> 611/100000+2*(delta/(2-delta))<=budget ->
 (forall j,(j<512)%nat -> policy_finite (v j) /\ Rabs (fp32_word_real (v j))<=1) ->
 (forall j,(j<keys)%nat -> policy_finite (score j) /\ low<=fp32_word_real (score j)<=low+33) ->
 (forall j,(j<keys)%nat -> policy_finite (rounded j) /\ (low<=fp32_word_real (rounded j)<=low+33) /\
   Rabs (fp32_word_real (rounded j)-fp32_word_real (score j))<=delta) ->
 let fused:=attention_output (sdpa_key_width keys) rounded v (sdpa_tiles keys) in
 let staged:=policy_fma_chain (gpt512_probability packet keys score) v 512 in
 policy_finite fused /\ policy_finite staged /\ Rabs (fp32_word_real fused-fp32_word_real staged)<=budget.
Proof.
 intros; eapply (gpt512_vs_perturbed_fused_bounded 1); try eassumption; unfold attention_relative,attention_absolute; cbn [pow]; lra.
Qed.

Lemma gpt512_native_budget : 611/100000+2*((2/100)/(2-2/100))<=27/1000.
Proof. lra. Qed.
Lemma gpt512_strict_budget : 611/100000+2*((1/100000)/(2-1/100000))<=62/10000.
Proof. lra. Qed.

(** The complete original arithmetic graph at the warp machine's root. The
    checked row matcher identifies these operations, their order and the
    source row's input view. All intermediate words are valid binary32, so
    the source machine's poison sentinel never changes a value. *)
Definition gpt512_pass_reduce p op identity (words:nat->Z) :=
 warp_row_root 5 op (fun lane=>fold_left (fun acc i=>op acc (words (wrp_column 32 p lane i))) (seq 0 16) identity).
Definition gpt512_pass_probability p n s i :=
 let inputs:=gpt512_masked n s in
 let maximum:=gpt512_pass_reduce p wr_max_word policy_negative_infinity inputs in
 let terms:=fun j=>wrs_exp_word (FloatSoftwareUnary SoftwareFP32ExpApproxV1) maximum (inputs j) in
 let total:=gpt512_pass_reduce p wr_add_word 0 terms in
 let inverse:=wr_eval (FloatBinary Binary32 NearestEven ComputeDivide) [three_word policy_one;warp_fold_decode total] in
 warp_fold_encode (wr_eval wr_multiply_operation [warp_fold_decode (terms i);inverse]).

Lemma gpt512_valid_binary : forall op x y,floating_raw_valid Binary32 x -> floating_raw_valid Binary32 y ->
 floating_raw_valid Binary32 (policy_binary op x y).
Proof.
 intros op x y X Y;destruct (floating_compute_binary_total Binary32 NearestEven op x y X Y) as [r E].
 unfold policy_binary;rewrite E;eapply floating_compute_binary_valid;exact E.
Qed.
Lemma gpt512_replace_op : forall t op actual z f,
 floating_raw_valid Binary32 z -> (forall i,floating_raw_valid Binary32 (f i)) ->
 (forall a b,floating_raw_valid Binary32 a -> floating_raw_valid Binary32 b ->
    actual a b=op a b /\ floating_raw_valid Binary32 (op a b)) ->
 gpt512_fold actual z f t=gpt512_fold op z f t /\ floating_raw_valid Binary32 (gpt512_fold op z f t).
Proof.
 induction t;intros op act z f Z F Ops;cbn [gpt512_fold];try (split;[reflexivity|auto]).
 destruct (IHt1 op act z f Z F Ops) as [X VX],(IHt2 op act z f Z F Ops) as [Y VY].
 rewrite X,Y;apply Ops;assumption.
Qed.
Lemma gpt512_fold_ext : forall t op z f g,(forall j,f j=g j) -> gpt512_fold op z f t=gpt512_fold op z g t.
Proof. induction t;intros;cbn;[reflexivity|auto|f_equal;auto]. Qed.
Local Opaque gpt512_fold gpt512_schedule.
Theorem gpt512_source_probability_word : forall p n s i,
 (forall j,(j<n)%nat -> floating_raw_valid Binary32 (s j)) ->
 gpt512_pass_probability p n s i=gpt512_probability p n s i.
Proof.
 intros p n s i S;pose (f:=gpt512_masked n s);pose (plan:=gpt512_schedule p).
 assert (FV:forall j,floating_raw_valid Binary32 (f j)).
 { intros j;unfold f,gpt512_masked;destruct (j<?n)%nat eqn:J;[apply S;apply Nat.ltb_lt;assumption|change (0<=4286578688<4294967296)%Z;lia]. }
 assert (MJ:forall a b,floating_raw_valid Binary32 a -> floating_raw_valid Binary32 b ->
    wr_max_word a b=policy_max_step a b /\ floating_raw_valid Binary32 (policy_max_step a b)).
 { intros a b A B;split;[apply gpt512_machine_max;assumption|].
   unfold policy_max_step;destruct (policy_compare FloatUnordered b b), (policy_compare FloatOrderedGreater b a);assumption. }
 destruct (gpt512_replace_op plan _ _ policy_negative_infinity f ltac:(change (0<=4286578688<4294967296)%Z;lia) FV MJ) as [SameMax MV].
 pose (m:=gpt512_max p n s). change (floating_raw_valid Binary32 m) in MV.
 change (gpt512_fold wr_max_word policy_negative_infinity f plan=m) in SameMax.
 pose (e:=gpt512_exp p n s).
 assert (EV:forall j,floating_raw_valid Binary32 (e j)).
 { intros j;unfold e,gpt512_exp,policy_shifted_exp;fold m f.
   apply (floating_software_valid SoftwareFP32ExpApproxV1 (policy_subtract (f j) m)).
   apply policy_exp_some;apply gpt512_valid_binary;auto. }
 assert (EW:forall j,wrs_exp_word (FloatSoftwareUnary SoftwareFP32ExpApproxV1) m (f j)=e j)
  by (intros;apply gpt512_machine_exp;auto).
 assert (AJ:forall a b,floating_raw_valid Binary32 a -> floating_raw_valid Binary32 b ->
   wr_add_word a b=policy_add a b /\ floating_raw_valid Binary32 (policy_add a b)).
 { intros;split;[apply gpt512_machine_add|apply gpt512_valid_binary];assumption. }
 destruct (gpt512_replace_op plan _ _ 0%Z e (proj1 (proj1 policy_zero_finite)) EV AJ) as [SameSum SV].
 pose (total:=gpt512_sum p n s);change (floating_raw_valid Binary32 total) in SV.
 change (gpt512_fold wr_add_word 0 e plan=total) in SameSum.
 assert (WordMap:gpt512_fold wr_add_word 0 (fun j=>wrs_exp_word (FloatSoftwareUnary SoftwareFP32ExpApproxV1) m (f j)) plan=
   gpt512_fold wr_add_word 0 e plan) by (apply gpt512_fold_ext;exact EW).
 unfold gpt512_pass_probability,gpt512_pass_reduce;fold f;rewrite <-!gpt512_machine_tree;fold plan;rewrite SameMax.
 rewrite <-(gpt512_machine_tree wr_add_word 0%Z (fun j=>wrs_exp_word (FloatSoftwareUnary SoftwareFP32ExpApproxV1) m (f j)) p);fold plan.
 rewrite WordMap,SameSum,EW;rewrite !gpt512_decode_word by auto.
 unfold wr_multiply_operation;rewrite gpt512_binary_op by (auto || apply (proj1 (proj1 policy_one_finite))).
 rewrite gpt512_binary_op;[reflexivity|apply EV|apply gpt512_valid_binary;[apply (proj1 (proj1 policy_one_finite))|assumption]].
Qed.
