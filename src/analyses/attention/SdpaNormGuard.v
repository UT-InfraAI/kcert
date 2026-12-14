(** Conservative fixed-point binning for rows of raw FP32 Q and packed K.
    A bin specifies a strict upper bound in 1/256 units. The small-operand
    branch also covers both signed zeros and all subnormal values. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget.
From Kcert.Spec.problem Require Import ValuePremise.
Import ListNotations.
Open Scope Z_scope.

Definition sdpa_norm_exponent w := (w / 2^23) mod 2^8.
Definition sdpa_norm_wordb w := (0<=?w) && (w<?2^32) && (sdpa_norm_exponent w<?129).
Definition sdpa_norm_bin w :=
 let e:=sdpa_norm_exponent w in
 if e<?119 then 1 else 1+(2^23+w mod 2^23)/2^(142-e).
Lemma sdpa_norm_bin_upper : forall w u,sdpa_norm_wordb w=true ->
 floating_finite_units Binary32 w=Some u ->
 0<=sdpa_norm_bin w /\ Z.abs u<=sdpa_norm_bin w*2^141.
Proof.
 intros w u Guard Units;unfold sdpa_norm_wordb in Guard;repeat rewrite Bool.andb_true_iff in Guard.
 destruct Guard as [[Pos Valid] Ex];apply Z.ltb_lt in Ex.
 destruct(binary32_finite_units_fields _ _ Units)as [_ [_ U]].
 fold (sdpa_norm_exponent w) in U;set(e:=sdpa_norm_exponent w) in *.
 assert (E:0<=e) by (unfold e,sdpa_norm_exponent;apply Z.mod_pos_bound;lia).
 pose proof (Z.mod_pos_bound w (2^23) ltac:(lia)) as F.
 unfold sdpa_norm_bin;fold e;rewrite U.
 destruct(e<?119)eqn:Small;[apply Z.ltb_lt in Small|apply Z.ltb_ge in Small].
 - split;[lia|]. destruct(e=?0)eqn:Zero;[lia|]. apply Z.eqb_neq in Zero.
   assert (P:2^(e-1)<=2^117) by (apply Z.pow_le_mono_r;lia).
   pose proof (Z.pow_nonneg 2 (e-1) ltac:(lia));nia.
 - destruct(e=?0)eqn:Zero;[apply Z.eqb_eq in Zero;lia|].
   set(t:=2^(142-e));set(m:=2^23+w mod 2^23).
   assert (T:0<t) by (unfold t;apply Z.pow_pos_nonneg;lia).
   assert (M:0<=m) by (unfold m;lia).
   pose proof (Z.div_pos m t M T) as D.
   pose proof (Z.div_mod m t ltac:(lia)) as Div;pose proof (Z.mod_pos_bound m t T) as R.
   assert (H:m<=(1+m/t)*t) by nia.
   assert (Id:t*2^(e-1)=2^141) by (unfold t;rewrite <-Z.pow_add_r by lia;f_equal;lia).
   split;[lia|]. rewrite <-Id,Z.mul_assoc;apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|exact H].
Qed.

Fixpoint sdpa_norm_words (depth:nat)(read:nat->option Z) : option Z :=
 match depth with
 | O=>Some 0
 | S i=>match sdpa_norm_words i read, read i with
        | Some total,Some raw=>if sdpa_norm_wordb raw then let b:=sdpa_norm_bin raw in Some(total+b*b) else None
        | _,_=>None end
 end.
Definition sdpa_norm_rowb depth read cap := match sdpa_norm_words depth read with
 | Some total=>total<=?cap*65536 |None=>false end.
Definition sdpa_norm_index (packed:bool) len depth row col :=
 if packed then (row/len)*len*depth+col*len+row mod len else row*depth+col.
Definition sdpa_norm_matrixb packed (pairs len depth cap:Z) read :=
 forallb (fun r=>sdpa_norm_rowb (Z.to_nat depth)
   (fun i=>read (sdpa_norm_index packed len depth (Z.of_nat r) (Z.of_nat i))) cap)
   (seq 0 (Z.to_nat (pairs*len))).
Lemma sdpa_norm_matrix_row : forall packed pairs len depth cap read r,
 sdpa_norm_matrixb packed pairs len depth cap read=true -> (r<Z.to_nat(pairs*len))%nat ->
 sdpa_norm_rowb (Z.to_nat depth) (fun i=>read(sdpa_norm_index packed len depth (Z.of_nat r)(Z.of_nat i))) cap=true.
Proof. intros p b l d c f r H R;apply forallb_forall with (x:=r) in H;[exact H|apply in_seq;lia]. Qed.

Lemma sdpa_norm_words_ext : forall depth first second,
 (forall i,(i<depth)%nat -> first i=second i) ->
 sdpa_norm_words depth first=sdpa_norm_words depth second.
Proof.
 induction depth as[|d IH];intros a b E;[reflexivity|].
 cbn [sdpa_norm_words];rewrite (IH a b ltac:(intros;apply E;lia)),(E d ltac:(lia));reflexivity.
Qed.

Lemma sdpa_norm_row_read : forall depth read words cap,
 (forall i,(i<depth)%nat -> read i=Some(words i)) ->
 sdpa_norm_rowb depth read cap=true -> sdpa_norm_rowb depth (fun i=>Some(words i)) cap=true.
Proof.
 intros d r w c H;unfold sdpa_norm_rowb;rewrite(sdpa_norm_words_ext d r _ H);trivial.
Qed.
