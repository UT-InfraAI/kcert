(** * Tiled strict FP32 row attention with a variable number of active keys per tile. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Lra Lia Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
 PolicyOperations PolicySums PolicyBracket PolicyChains PolicySelection PolicySoftmaxWords.
From Kcert.Numerics.online Require Import RescaledSum.
From Kcert.Numerics.attention Require Import SignedAccumulator RoundBudget.
Open Scope R_scope.

Lemma attention_close_floor : forall w x mass k b b',
 attention_close w x mass k b -> b<=b' -> attention_close w x mass k b'.
Proof. intros w x mass k b b' [F [M E]] B;split;[exact F|split;lra]. Qed.

Definition attention_mass n (s:nat->Z) (v:nat->R) mu :=
 policy_sum n (fun j=>exp (fp32_word_real (s j)-mu)*v j).

Lemma attention_mass_shift : forall n s v mu nu,
 attention_mass n s v mu * exp (mu-nu)=attention_mass n s v nu.
Proof.
 intros;unfold attention_mass;rewrite Rmult_comm,<-policy_sum_scale.
 apply policy_sum_ext;intros j _. rewrite <-Rmult_assoc,<-exp_plus.
 replace (mu-nu+(fp32_word_real (s j)-mu)) with (fp32_word_real (s j)-nu) by ring.
 reflexivity.
Qed.

Lemma attention_abs_mass_bound_bounded : forall n s v mu radius,
 (forall j,(j<n)%nat -> fp32_word_real (s j)<=mu /\ Rabs (v j)<=radius) ->
 attention_mass n s (fun j=>Rabs (v j)) mu<=INR n*radius.
Proof.
 intros n s v mu radius H;unfold attention_mass;apply policy_sum_bounded.
 intros j J;destruct (H j J) as [S V].
 assert (E:exp (fp32_word_real (s j)-mu)<=1) by
   (rewrite <-exp_0;apply policy_exp_monotone;lra).
 pose proof (exp_pos (fp32_word_real (s j)-mu));pose proof (Rabs_pos (v j));nra.
Qed.

(** Each tile includes only its live keys. In a causal row or a final partial
    tile, masked columns contribute to neither the maximum nor either sum. *)
Fixpoint attention_count (width:nat->nat) (tiles:nat) : nat :=
 match tiles with O => O | S t => (attention_count width t + width t)%nat end.

Lemma attention_count_mono : forall width s t, (s <= t)%nat ->
 (attention_count width s <= attention_count width t)%nat.
Proof. intros width s t H; induction H; cbn; lia. Qed.

Lemma attention_count_pos : forall width tiles, (0 < tiles)%nat ->
 (forall t, (t < tiles)%nat -> (0 < width t)%nat) -> (0 < attention_count width tiles)%nat.
Proof.
 intros width tiles T W; destruct tiles as [|t]; [lia|].
 specialize (W t ltac:(lia)); cbn [attention_count]; lia.
Qed.

Definition attention_key width tile j := (attention_count width tile+j)%nat.
Fixpoint attention_max width (score:nat->Z) tiles : Z :=
 match tiles with
 | O => score 0%nat
 | S tile => policy_max_fold (attention_max width score tile) (width tile) (fun j=>score (attention_key width tile j))
 end.
Definition attention_factor width score tile :=
 policy_shifted_exp (attention_max width score tile) (attention_max width score (S tile)).
Definition attention_weight width score tile j :=
 policy_shifted_exp (score (attention_key width tile j)) (attention_max width score (S tile)).
Definition attention_tile width score (value:nat->Z) tile acc n :=
 policy_fold (fun j a=>policy_fma (attention_weight width score tile j) (value (attention_key width tile j)) a)
             (policy_multiply acc (attention_factor width score tile)) n.
Fixpoint attention_run width score value tiles : Z :=
 match tiles with O => 0%Z | S tile => attention_tile width score value tile (attention_run width score value tile) (width tile) end.

Definition attention_value_inputs radius width tiles (score value:nat->Z) low := forall j,(j<attention_count width tiles)%nat ->
 policy_finite (score j) /\ low<=fp32_word_real (score j)<=low+33 /\
 policy_finite (value j) /\ Rabs (fp32_word_real (value j))<=radius.

Definition attention_inputs width tiles (score value:nat->Z) low := forall j,(j<attention_count width tiles)%nat ->
 policy_finite (score j) /\ low<=fp32_word_real (score j)<=low+33 /\
 policy_finite (value j) /\ Rabs (fp32_word_real (value j))<=1.

Lemma attention_maximum_bounded : forall radius width score value tiles, (tiles<=256)%nat -> (attention_count width tiles<=16384)%nat ->
 (forall t, (t<tiles)%nat -> (0<width t)%nat) -> (0<tiles)%nat -> forall low, attention_value_inputs radius width tiles score value low ->
 forall t,(t<=tiles)%nat ->
 policy_finite (attention_max width score t) /\ low<=fp32_word_real (attention_max width score t)<=low+33 /\
 (forall j,(j<attention_count width t)%nat -> fp32_word_real (score j)<=fp32_word_real (attention_max width score t)) /\
 (exists j,(j<attention_count width t \/ (t=0 /\ j=0))%nat /\
           fp32_word_real (attention_max width score t)=fp32_word_real (score j)).
Proof.
 intros radius width score value tiles tiles_bound keys_bound width_pos tiles_pos low inputs.
 pose proof (attention_count_pos width tiles tiles_pos width_pos) as CountPos.
 induction t as [|t IH];intros T.
 - cbn [attention_count];cbn [attention_max];destruct (inputs 0%nat ltac:(nia)) as [F [R _]].
   split;[exact F|split;[exact R|split;[intros;lia|exists 0%nat;auto]]].
 - destruct (IH ltac:(lia)) as [F [R [Prev [old [Iold Eold]]]]].
   pose proof (attention_count_mono width (S t) tiles T) as CountBound.
   pose proof (width_pos t ltac:(lia)) as WidthPos.
   cbn [attention_count] in CountBound |- *; cbn [attention_max].
   destruct (policy_max_fold_finite (width t) (attention_max width score t) (fun j=>score (attention_key width t j)) F
     ltac:(intros j J;apply inputs;unfold attention_key;nia)) as [N [Old [New Hit]]].
   assert (Att:exists j,(j<attention_count width t+width t)%nat /\
     fp32_word_real (policy_max_fold (attention_max width score t) (width t) (fun i=>score (attention_key width t i)))=
     fp32_word_real (score j)).
   { destruct Hit as [Same|[j [J Same]]].
     - exists old;split;[nia|congruence].
     - exists (attention_key width t j);split;[unfold attention_key;nia|exact Same]. }
   destruct Att as [j [J Eq]];destruct (inputs j ltac:(nia)) as [_ [Range _]].
   split;[exact N|split;[rewrite Eq;exact Range|split]].
   + intros i I;destruct (lt_dec i (attention_count width t)) as [Earlier|This].
     * specialize (Prev i Earlier);lra.
     * replace i with (attention_key width t (i-attention_count width t)) by (unfold attention_key;lia).
       apply New;nia.
   + exists j;auto.
Qed.

Definition attention_real_value (value:nat->Z) j := fp32_word_real (value j).
Definition attention_abs_value (value:nat->Z) j := Rabs (attention_real_value value j).
Definition attention_invariant score value acc keys m shifts ops :=
 attention_close acc (attention_mass keys score (attention_real_value value) (fp32_word_real m))
   (attention_mass keys score (attention_abs_value value) (fp32_word_real m))
   (attention_growth shifts ops) (attention_floor shifts ops).

Lemma attention_floor_next : forall shifts shifts' ops g,
 attention_growth shifts' (S ops)=g*attention_growth shifts ops ->
 1<=attention_growth shifts' (S ops) ->
 g*attention_floor shifts ops+policy_tiny<=attention_floor shifts' (S ops).
Proof.
 intros shifts shifts' ops g G H;unfold attention_floor;rewrite S_INR,G in *.
 pose proof (proj1 (proj2 policy_constants_positive)) as Tiny.
 assert (policy_tiny<=g*attention_growth shifts ops*policy_tiny)
   by (replace policy_tiny with (1*policy_tiny) at 1 by ring;apply Rmult_le_compat_r;lra).
 lra.
Qed.

Lemma attention_tile_bound_bounded : forall radius width score value tiles, 0<=radius<=4 -> (tiles<=256)%nat -> (attention_count width tiles<=16384)%nat ->
 (forall t, (t<tiles)%nat -> (0<width t)%nat) -> (0<tiles)%nat -> forall low, attention_value_inputs radius width tiles score value low ->
 forall t acc,(t<tiles)%nat ->
 attention_invariant score value acc (attention_count width t)%nat (attention_max width score t) t (t+attention_count width t)%nat ->
 forall n,(n<=width t)%nat ->
 attention_invariant score value (attention_tile width score value t acc n) (attention_count width t+n)%nat (attention_max width score (S t))
           (S t) (S (t+attention_count width t+n))%nat.
Proof.
 intros radius width score value tiles Radius tiles_bound keys_bound width_pos tiles_pos low inputs.
 intros t acc T Prev.
 assert (Limits: (256+16384=16640)%nat) by (vm_compute;reflexivity).
 pose proof (attention_count_mono width (S t) tiles T) as CountBound.
 cbn [attention_count] in CountBound.
 destruct (attention_maximum_bounded radius width score value tiles tiles_bound keys_bound width_pos tiles_pos low inputs t ltac:(lia)) as [Old [OldRange [OldKeys _]]].
 destruct (attention_maximum_bounded radius width score value tiles tiles_bound keys_bound width_pos tiles_pos low inputs (S t) ltac:(lia)) as [New [NewRange [NewKeys _]]].
 cbn [attention_count] in NewKeys.
 assert (Ord:fp32_word_real (attention_max width score t)<=fp32_word_real (attention_max width score (S t))).
 { apply (proj1 (proj2 (policy_max_fold_finite (width t) (attention_max width score t)
     (fun j=>score (attention_key width t j)) Old ltac:(intros j J;apply inputs;unfold attention_key;nia)))). }
 assert (Small:forall m,(m<=width t)%nat -> (attention_count width t+m<=16384 /\ S (t+attention_count width t+m)<=16640)%nat) by (intros;nia).
 assert (Mass:forall m,(m<=width t)%nat ->
   attention_mass (attention_count width t+m) score (attention_abs_value value) (fp32_word_real (attention_max width score (S t)))<=65536).
 { intros m M;pose proof (attention_abs_mass_bound_bounded (attention_count width t+m) score (attention_real_value value) _ radius
     ltac:(intros j J;split;[apply NewKeys;nia|apply inputs;nia])) as Bound.
   pose proof (le_INR _ _ (proj1 (Small m M))) as H.
   replace (INR 16384) with 16384 in H by (rewrite INR_IZR_INZ;vm_compute;reflexivity).
   unfold attention_abs_value; eapply Rle_trans; [exact Bound|].
   eapply Rle_trans with (16384*radius); [apply Rmult_le_compat_r;lra|lra]. }
 induction n as [|j IH];intros N.
 - rewrite !Nat.add_0_r.
   set (ops:=(t+attention_count width t)%nat).
   destruct (attention_growth_bounds t ops ltac:(lia) ltac:(unfold ops;nia)) as [K K'].
   destruct (attention_floor_bounds t ops ltac:(lia) ltac:(unfold ops;nia)) as [B B'].
   destruct (attention_shifted_weight _ _ Old New ltac:(lra)) as [F [P E]].
   set (f:=exp (fp32_word_real (attention_max width score t)-fp32_word_real (attention_max width score (S t)))) in *.
   assert (Fval:0<=f<=1) by (unfold f;split;[left;apply exp_pos|rewrite <-exp_0;apply policy_exp_monotone;lra]).
   assert (OldMass:attention_mass (attention_count width t) score (attention_abs_value value) (fp32_word_real (attention_max width score t))<=65536).
   { pose proof (attention_abs_mass_bound_bounded (attention_count width t) score (attention_real_value value) _ radius
       ltac:(intros j J;split;[apply OldKeys;lia|apply inputs;nia])) as Bound.
     assert (H:(attention_count width t<=16384)%nat) by nia;apply le_INR in H.
     replace (INR 16384) with 16384 in H by (rewrite INR_IZR_INZ;vm_compute;reflexivity).
     unfold attention_abs_value; eapply Rle_trans; [exact Bound|].
   eapply Rle_trans with (16384*radius); [apply Rmult_le_compat_r;lra|lra]. }
   unfold attention_invariant in *.
   pose proof (attention_rescale _ _ _ _ _ _ _ Prev K B F P Fval E) as Step.
   fold ops in Step.
   specialize (Step ltac:(unfold attention_weight_error,policy_overflow;
      assert (attention_growth t ops * attention_mass (attention_count width t) score (attention_abs_value value)
       (fp32_word_real (attention_max width score t)) <= attention_growth t ops*65536)
       by (apply Rmult_le_compat_l;lra);lra)).
   unfold f in Step;rewrite !attention_mass_shift,<-attention_growth_shift in Step.
   eapply attention_close_floor;[exact Step|].
   apply attention_floor_next;[apply attention_growth_shift|apply attention_growth_bounds;unfold ops;nia].
 - pose proof (IH ltac:(lia)) as PrevKey.
   set (key:=attention_key width t j).
   destruct (inputs key ltac:(unfold key,attention_key;nia)) as [Sfin [Sr [Vfin V]]].
   assert (OrdKey:fp32_word_real (score key)<=fp32_word_real (attention_max width score (S t)))
     by (apply NewKeys;unfold key,attention_key;nia).
   destruct (attention_shifted_weight _ _ Sfin New ltac:(lra)) as [F [P E]].
   set (w:=exp (fp32_word_real (score key)-fp32_word_real (attention_max width score (S t)))) in *.
   set (ops:=S (t+attention_count width t+j)).
   destruct (attention_growth_bounds (S t) ops ltac:(lia) ltac:(unfold ops;nia)) as [K K'].
   assert (G:1+attention_weight_error<=attention_growth (S t) ops).
   { unfold attention_growth;cbn [pow].
     pose proof (policy_pow_ge_one attention_weight_error t ltac:(unfold attention_weight_error;lra)).
     pose proof (policy_pow_ge_one fp32_u ops ltac:(pose proof policy_u_range;lra)).
     unfold attention_weight_error in *;nra. }
   destruct (attention_floor_bounds (S t) ops ltac:(lia) ltac:(unfold ops;nia)) as [_ B'].
   unfold attention_invariant in *;fold ops in PrevKey.
   pose proof (attention_accumulate _ _ _ _ _ _ _ _ PrevKey G F Vfin P
      ltac:(unfold w;left;apply exp_pos) E) as Step.
   assert (NextMass:attention_mass (attention_count width t+j) score (attention_abs_value value) (fp32_word_real (attention_max width score (S t)))+
       w*Rabs (fp32_word_real (value key))<=65536).
   { pose proof (Mass _ N) as M;rewrite Nat.add_succ_r in M;exact M. }
   specialize (Step ltac:(unfold policy_overflow;
     apply Rle_trans with (attention_growth (S t) ops*65536 + attention_floor (S t) ops);
     [apply Rplus_le_compat_r;apply Rmult_le_compat_l;[lra|exact NextMass]|cbn [pow] in B';lra])).
   rewrite !Nat.add_succ_r. change (S (S (t+attention_count width t+j))) with (S ops).
   rewrite <-attention_growth_sample in Step.
   eapply attention_close_floor;[exact Step|].
   apply attention_floor_next;[apply attention_growth_sample|apply attention_growth_bounds;unfold ops;nia].
Qed.

Theorem attention_run_bound_bounded : forall radius width score value tiles, 0<=radius<=4 -> (tiles<=256)%nat -> (attention_count width tiles<=16384)%nat ->
 (forall t, (t<tiles)%nat -> (0<width t)%nat) -> (0<tiles)%nat -> forall low, attention_value_inputs radius width tiles score value low ->
 forall t,(t<=tiles)%nat ->
 attention_invariant score value (attention_run width score value t) (attention_count width t)%nat (attention_max width score t) t (t+attention_count width t)%nat.
Proof.
 intros radius width score value tiles Radius tiles_bound keys_bound width_pos tiles_pos low inputs.
 induction t as [|t IH];intros T.
 - unfold attention_invariant,attention_mass,attention_growth,attention_floor.
   cbn [attention_run attention_count Nat.mul Nat.add policy_sum pow INR];ring_simplify;exact attention_close_zero.
 - change (attention_run width score value (S t)) with (attention_tile width score value t (attention_run width score value t) (width t)).
   cbn [attention_count].
   replace (S t+(attention_count width t+width t))%nat with (S (t+attention_count width t+width t)) by lia.
   apply (attention_tile_bound_bounded radius width score value tiles Radius tiles_bound keys_bound width_pos tiles_pos low inputs);[lia|apply IH;lia|lia].
Qed.

Lemma attention_abs_mass_bound : forall n s v mu,
 (forall j,(j<n)%nat -> fp32_word_real (s j)<=mu /\ Rabs (v j)<=1) ->
 attention_mass n s (fun j=>Rabs (v j)) mu<=INR n.
Proof. intros n s v mu H; pose proof (attention_abs_mass_bound_bounded n s v mu 1 H); lra. Qed.

Lemma attention_maximum : forall width score value tiles, (tiles<=256)%nat -> (attention_count width tiles<=16384)%nat ->
 (forall t, (t<tiles)%nat -> (0<width t)%nat) -> (0<tiles)%nat -> forall low, attention_inputs width tiles score value low ->
 forall t,(t<=tiles)%nat ->
 policy_finite (attention_max width score t) /\ low<=fp32_word_real (attention_max width score t)<=low+33 /\
 (forall j,(j<attention_count width t)%nat -> fp32_word_real (score j)<=fp32_word_real (attention_max width score t)) /\
 (exists j,(j<attention_count width t \/ (t=0 /\ j=0))%nat /\
           fp32_word_real (attention_max width score t)=fp32_word_real (score j)).
Proof. intros; eapply (attention_maximum_bounded 1); eassumption. Qed.

Lemma attention_tile_bound : forall width score value tiles, (tiles<=256)%nat -> (attention_count width tiles<=16384)%nat ->
 (forall t, (t<tiles)%nat -> (0<width t)%nat) -> (0<tiles)%nat -> forall low, attention_inputs width tiles score value low ->
 forall t acc,(t<tiles)%nat ->
 attention_invariant score value acc (attention_count width t)%nat (attention_max width score t) t (t+attention_count width t)%nat ->
 forall n,(n<=width t)%nat ->
 attention_invariant score value (attention_tile width score value t acc n) (attention_count width t+n)%nat (attention_max width score (S t))
           (S t) (S (t+attention_count width t+n))%nat.
Proof. intros; eapply (attention_tile_bound_bounded 1); try eassumption; lra. Qed.

Theorem attention_run_bound : forall width score value tiles, (tiles<=256)%nat -> (attention_count width tiles<=16384)%nat ->
 (forall t, (t<tiles)%nat -> (0<width t)%nat) -> (0<tiles)%nat -> forall low, attention_inputs width tiles score value low ->
 forall t,(t<=tiles)%nat ->
 attention_invariant score value (attention_run width score value t) (attention_count width t)%nat (attention_max width score t) t (t+attention_count width t)%nat.
Proof. intros; eapply (attention_run_bound_bounded 1); try eassumption; lra. Qed.
