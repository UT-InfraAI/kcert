(** * Exact rational polynomials, derivatives and a certified interval check.
    Polynomials are coefficient lists (lowest degree first) evaluated in [R].
    Rational lists build and differentiate polynomials. The interval check
    scales a rational polynomial to integers and bisects a dyadic interval;
    on each piece it bounds the Taylor expansion about the midpoint with
    exact integer arithmetic. Its soundness theorem turns one closed
    computation into a real inequality on the whole interval. *)
From Stdlib Require Import QArith.QArith QArith.Qabs Reals.Reals Reals.Qreals Lists.List Lra Lia.
From Flocq.Core Require Import Raux.
Import ListNotations.
Open Scope R_scope.

Definition qpoly := list Q.
Fixpoint qpoly_eval (p:qpoly) (x:R) : R :=
 match p with [] => 0 | c::rest => Q2R c + x*qpoly_eval rest x end.
Fixpoint qpoly_add (p q:qpoly) : qpoly :=
 match p,q with [],_ => q | _,[] => p | a::p',b::q' => Qred (a+b)%Q :: qpoly_add p' q' end.
Definition qpoly_scale (c:Q) (p:qpoly) : qpoly := map (fun a => Qred (c*a)%Q) p.
Fixpoint qpoly_mul (p q:qpoly) : qpoly :=
 match p with [] => [] | a::rest => qpoly_add (qpoly_scale a q) (0%Q::qpoly_mul rest q) end.
Fixpoint qpoly_deriv (p:qpoly) : qpoly :=
 match p with [] => [] | _::rest => qpoly_add rest (0%Q::qpoly_deriv rest) end.

Lemma Q2R_Qred : forall q,Q2R (Qred q)=Q2R q.
Proof. intros q;apply Qeq_eqR;apply Qred_correct. Qed.
Lemma Q2R_zero : Q2R 0=0.
Proof. unfold Q2R;cbn;field. Qed.
Theorem qpoly_eval_add : forall p q x,qpoly_eval (qpoly_add p q) x=qpoly_eval p x+qpoly_eval q x.
Proof.
 induction p as [|a p IH];intros [|b q] x;cbn [qpoly_add qpoly_eval];try ring.
 rewrite Q2R_Qred,Q2R_plus,IH;ring.
Qed.
Theorem qpoly_eval_scale : forall c p x,qpoly_eval (qpoly_scale c p) x=Q2R c*qpoly_eval p x.
Proof.
 intros c p x;induction p as [|a p IH];cbn [qpoly_scale map qpoly_eval];[ring|].
 change (qpoly_eval (map (fun a=>Qred (c*a)%Q) p) x) with (qpoly_eval (qpoly_scale c p) x).
 rewrite IH,Q2R_Qred,Q2R_mult;ring.
Qed.
Lemma qpoly_eval_cons_zero : forall p x,qpoly_eval (0%Q::p) x=x*qpoly_eval p x.
Proof. intros;cbn [qpoly_eval];rewrite Q2R_zero;ring. Qed.
Theorem qpoly_eval_mul : forall p q x,qpoly_eval (qpoly_mul p q) x=qpoly_eval p x*qpoly_eval q x.
Proof.
 induction p as [|a p IH];intros q x;cbn [qpoly_mul qpoly_eval];[ring|].
 rewrite qpoly_eval_add,qpoly_eval_scale,qpoly_eval_cons_zero,IH;ring.
Qed.
Theorem qpoly_eval_derivative : forall p x,
 derivable_pt_lim (qpoly_eval p) x (qpoly_eval (qpoly_deriv p) x).
Proof.
 induction p as [|a p IH];intros x;cbn [qpoly_deriv].
 - cbn [qpoly_eval];apply (derivable_pt_lim_const 0 x).
 - rewrite qpoly_eval_add,qpoly_eval_cons_zero.
   change (qpoly_eval (a::p)) with (fct_cte (Q2R a)+(id*qpoly_eval p))%F.
   replace (qpoly_eval p x+x*qpoly_eval (qpoly_deriv p) x) with
    (0+(1*qpoly_eval p x+id x*qpoly_eval (qpoly_deriv p) x)) by (unfold id;ring).
   apply derivable_pt_lim_plus;[apply derivable_pt_lim_const|].
   apply derivable_pt_lim_mult;[apply derivable_pt_lim_id|apply IH].
Qed.

(** Integer polynomials and their scaled Taylor shift. For a center [m/2^d],
    [zpoly_shift d m p] has, as a polynomial in [t], the value
    [2^(d*deg p) * p((m+t)/2^d)]. *)
Definition zpoly := list Z.
Fixpoint zpoly_eval (p:zpoly) (x:R) : R :=
 match p with [] => 0 | c::rest => IZR c + x*zpoly_eval rest x end.
Fixpoint zpoly_add (p q:zpoly) : zpoly :=
 match p,q with [],_ => q | _,[] => p | a::p',b::q' => (a+b)%Z :: zpoly_add p' q' end.
Definition zpoly_linear (m:Z) (s:zpoly) : zpoly := zpoly_add (map (Z.mul m) s) (0%Z::s).
Fixpoint zpoly_shift (d:nat) (m:Z) (p:zpoly) : zpoly :=
 match p with [] => []
 | a::rest => zpoly_add [Z.shiftl a (Z.of_nat (d*length rest))] (zpoly_linear m (zpoly_shift d m rest)) end.
Fixpoint zpoly_magnitude (p:zpoly) (h:Z) : Z :=
 match p with [] => 0%Z | c::rest => (Z.abs c+h*zpoly_magnitude rest h)%Z end.
Theorem zpoly_eval_add : forall p q x,zpoly_eval (zpoly_add p q) x=zpoly_eval p x+zpoly_eval q x.
Proof.
 induction p as [|a p IH];intros [|b q] x;cbn [zpoly_add zpoly_eval];try ring.
 rewrite plus_IZR,IH;ring.
Qed.
Theorem zpoly_eval_linear : forall m s x,zpoly_eval (zpoly_linear m s) x=(IZR m+x)*zpoly_eval s x.
Proof.
 intros m s x;unfold zpoly_linear;rewrite zpoly_eval_add;cbn [zpoly_eval].
 assert (Scale:zpoly_eval (map (Z.mul m) s) x=IZR m*zpoly_eval s x).
 { induction s as [|a s IH];cbn [map zpoly_eval];[ring|rewrite IH,mult_IZR;ring]. }
 rewrite Scale;ring.
Qed.
Lemma zpoly_shiftl_value : forall a k,IZR (Z.shiftl a (Z.of_nat k))=IZR a*2^k.
Proof.
 intros a k;rewrite Z.shiftl_mul_pow2 by lia;rewrite mult_IZR,pow_IZR;reflexivity.
Qed.
Theorem zpoly_eval_shift : forall d m p t,
 zpoly_eval (zpoly_shift d m p) t=(2^d)^(pred (length p))*zpoly_eval p ((IZR m+t)/2^d).
Proof.
 intros d m p t;assert (Scale:0<2^d) by (apply pow_lt;lra).
 induction p as [|a p IH];cbn [zpoly_shift zpoly_eval length pred];[ring|].
 rewrite zpoly_eval_add,zpoly_eval_linear,IH;cbn [zpoly_eval].
 rewrite zpoly_shiftl_value,pow_mult.
 destruct p as [|b p];cbn [length pred zpoly_eval pow];[field;lra|].
 field;lra.
Qed.
Theorem zpoly_magnitude_bound : forall p h t,(0<=h)%Z -> Rabs t<=IZR h ->
 Rabs (zpoly_eval p t)<=IZR (zpoly_magnitude p h).
Proof.
 intros p h t H Ht;induction p as [|c p IH];cbn [zpoly_magnitude zpoly_eval].
 - rewrite Rabs_R0;lra.
 - rewrite plus_IZR,mult_IZR,abs_IZR.
   eapply Rle_trans;[apply Rabs_triang|];rewrite Rabs_mult.
   apply Rplus_le_compat_l;apply Rmult_le_compat;try apply Rabs_pos;assumption.
Qed.

(** A piece with center [m/2^d] and half-width [h/2^d]. *)
Definition zpoly_piece_nonnegb (p:zpoly) (d:nat) (m h:Z) : bool :=
 (0 <=? h)%Z && match zpoly_shift d m p with [] => true
 | g0::rest => (h*zpoly_magnitude rest h <=? g0)%Z end.
Fixpoint zpoly_nonneg_check (fuel:nat) (p:zpoly) (d:nat) (m h:Z) : bool :=
 if zpoly_piece_nonnegb p d m h then true else
 match fuel with O => false
 | S k => (0 <=? h)%Z && zpoly_nonneg_check k p (S d) (2*m-h)%Z h && zpoly_nonneg_check k p (S d) (2*m+h)%Z h end.
Theorem zpoly_piece_nonneg_sound : forall p d m h x,
 zpoly_piece_nonnegb p d m h=true -> IZR (m-h)/2^d<=x<=IZR (m+h)/2^d -> 0<=zpoly_eval p x.
Proof.
 intros p d m h x Check Range;unfold zpoly_piece_nonnegb in Check.
 apply andb_prop in Check as [HNonneg Check];apply Z.leb_le in HNonneg.
 assert (Scale:0<2^d) by (apply pow_lt;lra).
 set (t:=x*2^d-IZR m).
 assert (Point:x=(IZR m+t)/2^d) by (unfold t;field;lra).
 assert (T:Rabs t<=IZR h).
 { rewrite minus_IZR,plus_IZR in Range;destruct Range as [Low High].
   apply Rabs_le;unfold t;split.
   - apply (Rmult_le_compat_r (2^d)) in Low;[|lra];unfold Rdiv in Low;
     rewrite Rmult_assoc,Rinv_l,Rmult_1_r in Low by lra;lra.
   - apply (Rmult_le_compat_r (2^d)) in High;[|lra];unfold Rdiv in High;
     rewrite Rmult_assoc,Rinv_l,Rmult_1_r in High by lra;lra. }
 pose proof (zpoly_eval_shift d m p t) as Shift;rewrite <-Point in Shift.
 assert (Positive:0<(2^d)^(pred (length p))) by (apply pow_lt;lra).
 assert (Shifted:0<=zpoly_eval (zpoly_shift d m p) t).
 { destruct (zpoly_shift d m p) as [|g0 rest];cbn [zpoly_eval];[lra|].
   apply Z.leb_le,IZR_le in Check;rewrite mult_IZR in Check.
   pose proof (zpoly_magnitude_bound rest h t HNonneg T) as Rest.
   assert (Product:Rabs (t*zpoly_eval rest t)<=IZR h*IZR (zpoly_magnitude rest h)).
   { rewrite Rabs_mult;apply Rmult_le_compat;try apply Rabs_pos;assumption. }
   apply Rabs_le_inv in Product;lra. }
 rewrite Shift in Shifted.
 apply (Rmult_le_reg_l ((2^d)^(pred (length p))));[exact Positive|lra].
Qed.
Theorem zpoly_nonneg_check_sound : forall fuel p d m h x,
 zpoly_nonneg_check fuel p d m h=true -> IZR (m-h)/2^d<=x<=IZR (m+h)/2^d -> 0<=zpoly_eval p x.
Proof.
 induction fuel as [|fuel IH];intros p d m h x Check Range;cbn [zpoly_nonneg_check] in Check.
 - destruct (zpoly_piece_nonnegb p d m h) eqn:Piece;[|discriminate].
   eapply zpoly_piece_nonneg_sound;eassumption.
 - destruct (zpoly_piece_nonnegb p d m h) eqn:Piece;[eapply zpoly_piece_nonneg_sound;eassumption|].
   apply andb_prop in Check as [Check Right];apply andb_prop in Check as [HNonneg Left].
   apply Z.leb_le in HNonneg.
   assert (Scale:0<2^d) by (apply pow_lt;lra).
   assert (Half:2^S d=2*2^d) by reflexivity.
   rewrite minus_IZR,plus_IZR in Range.
   destruct (Rle_dec x (IZR m/2^d)) as [Below|Above].
   + eapply IH;[exact Left|].
     rewrite Half,?plus_IZR,?minus_IZR,?plus_IZR,?minus_IZR,?mult_IZR.
     destruct Range as [Low _];unfold Rdiv in *;split.
     * eapply Rle_trans;[|exact Low];right;field;lra.
     * eapply Rle_trans;[exact Below|right;field;lra].
   + eapply IH;[exact Right|].
     rewrite Half,?plus_IZR,?minus_IZR,?plus_IZR,?minus_IZR,?mult_IZR.
     destruct Range as [_ High];unfold Rdiv in *;split.
     * eapply Rle_trans;[|left;apply Rnot_le_lt;exact Above];right;field;lra.
     * eapply Rle_trans;[exact High|right;field;lra].
Qed.

(** Scaling a rational polynomial by a common multiple of its denominators. *)
Definition zpoly_of_qpoly (scale:positive) (p:qpoly) : zpoly :=
 map (fun q=>(Qnum q*(Z.pos scale/Z.pos (Qden q)))%Z) p.
Definition zpoly_of_qpoly_exact (scale:positive) (p:qpoly) : bool :=
 forallb (fun q=>(Z.pos scale mod Z.pos (Qden q) =? 0)%Z) p.
Theorem zpoly_of_qpoly_eval : forall scale p x,zpoly_of_qpoly_exact scale p=true ->
 zpoly_eval (zpoly_of_qpoly scale p) x=IZR (Z.pos scale)*qpoly_eval p x.
Proof.
 intros scale p x Exact;induction p as [|[n d] p IH];cbn [zpoly_of_qpoly map zpoly_eval qpoly_eval];[ring|].
 cbn [zpoly_of_qpoly_exact forallb] in Exact;apply andb_prop in Exact as [Divides Rest].
 change (map (fun q=>(Qnum q*(Z.pos scale/Z.pos (Qden q)))%Z) p) with (zpoly_of_qpoly scale p).
 rewrite IH by exact Rest;cbn [Qnum Qden] in Divides|-*.
 apply Z.eqb_eq in Divides.
 assert (Split:Z.pos scale=(Z.pos d*(Z.pos scale/Z.pos d))%Z) by (apply Z.div_exact;[lia|exact Divides]).
 unfold Q2R;cbn [Qnum Qden].
 set (k:=(Z.pos scale/Z.pos d)%Z) in *.
 replace (IZR (Z.pos scale)) with (IZR (Z.pos d)*IZR k) by (rewrite <-mult_IZR,<-Split;reflexivity).
 rewrite mult_IZR;field;apply not_0_IZR;lia.
Qed.
Theorem qpoly_nonneg_on_dyadic : forall scale p fuel d m h x,
 zpoly_of_qpoly_exact scale p=true ->
 zpoly_nonneg_check fuel (zpoly_of_qpoly scale p) d m h=true ->
 IZR (m-h)/2^d<=x<=IZR (m+h)/2^d -> 0<=qpoly_eval p x.
Proof.
 intros scale p fuel d m h x Exact Check Range.
 pose proof (zpoly_nonneg_check_sound fuel _ d m h x Check Range) as Scaled.
 rewrite zpoly_of_qpoly_eval in Scaled by exact Exact.
 assert (Positive:0<IZR (Z.pos scale)) by (apply IZR_lt;lia).
 apply (Rmult_le_reg_l (IZR (Z.pos scale)));lra.
Qed.
