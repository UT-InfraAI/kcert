(** * Error budget of a reassociated FP32 FMA accumulation (raw words).
    The serial source accumulates FP32 FMAs from [+0] over [(a,b)] terms.
    The candidate splits the terms into lanes by an assignment of term
    indices, accumulates every lane serially from [+0] and joins the lane
    results with FP32 additions along a binary tree whose leaves are a
    permutation of the lanes [0..P-1].

    Under operand bounds that exclude overflow (FP16-product [a] and
    [sitofp i32] [b], at most 2304 terms), both outputs are valid words and:
    - if every operand is finite, both are finite and their units of [2^-149]
      differ by at most [reassociated_fma_limit];
    - otherwise both have the same class (+Inf, -Inf or NaN): the same raw word
      for an infinity, NaN for both otherwise.
    No IR semantics are involved; this is pure word-level arithmetic. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Sorting.Permutation Bool.Bool Arith.PeanoNat
 Lia Lra Floats.SpecFloat.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Binary.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingResult FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.numerics Require Import FloatingUnits FloatingArithmetic FlocqBridge FloatingComputeBridge FloatingExpInput
 FloatingApproxRounding.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Analyses.base Require Import RoundedReductionTree.
From Kcert.Analyses.numerics Require Import Tf32SourceChain.
Import ListNotations.
Open Scope Z_scope.

(** ** Definitions *)
Definition fp32_add_word a b :=
  match floating_compute_binary Binary32 NearestEven ComputeAdd a b with Some r=>r | None=>0%Z end.
(** Serial chain from [start] over terms [(a,b)]. *)
Definition fma_chain (start:Z) (terms:list (Z*Z)) : Z :=
  fold_left (fun acc t=>fp32_fma_word (fst t) (snd t) acc) terms start.
Inductive join_tree := JoinLeaf (lane:nat) | JoinNode (left right:join_tree).
(** Lanes of a join tree, left to right. *)
Fixpoint join_leaves t : list nat :=
  match t with JoinLeaf l=>[l] | JoinNode l r=>join_leaves l++join_leaves r end.
Fixpoint join_eval (value:nat->Z) t : Z :=
  match t with JoinLeaf l=>value l | JoinNode l r=>fp32_add_word (join_eval value l) (join_eval value r) end.
(** Terms of lane [lane], in original order, for a lane assignment of term indices. *)
Definition lane_terms (assign:nat->nat) (lane:nat) (terms:list (Z*Z)) : list (Z*Z) :=
  map snd (filter (fun p=>Nat.eqb (assign (fst p)) lane) (combine (seq 0 (length terms)) terms)).
Definition reassociated_candidate assign tree terms :=
  join_eval (fun l=>fma_chain 0 (lane_terms assign l terms)) tree.
(** Exact product of a term in units of [2^-298]; [0] unless both operands are finite. *)
Definition term_product (t:Z*Z) : Z :=
  match floating_finite_units Binary32 (fst t),floating_finite_units Binary32 (snd t) with
  | Some ua,Some ub=>ua*ub | _,_=>0 end.
(** Operand norm in units of [2^-298]: sum of [|ua*ub|] over terms with both operands finite. *)
Definition term_units_norm (terms:list (Z*Z)) : Z := reduction_terms_norm (map term_product terms).
Definition term_finiteb (t:Z*Z) : bool :=
  match floating_finite_units Binary32 (fst t),floating_finite_units Binary32 (snd t) with
  | Some _,Some _=>true | _,_=>false end.
(** Every [a] and [b] decodes to finite units. *)
Definition terms_finiteb (terms:list (Z*Z)) : bool := forallb term_finiteb terms.
(** The policy limit, in output units of [2^-149]. *)
Definition reassociated_fma_limit (count:nat) (norm:Z) : Z := match count with O=>0 | S _=>
  budget_ceil (accumulation_error_budget count 16777216 (2^148) norm +
               accumulation_error_budget (2*count-1)%nat 16777216 (2^148) norm) (2^149) end.

(** Operand hypotheses of one term: [b] is finite with [|ub| <= 2^180] (an
    [sitofp] of an i32); [a] is a valid word with [|ua| <= 2^181] when finite
    (an FP32 product of two FP16 values). *)
Definition fma_term_ok (a b:Z) : Prop :=
  floating_raw_valid Binary32 a /\
  (forall ua,floating_finite_units Binary32 a=Some ua -> Z.abs ua<=2^181) /\
  exists ub,floating_finite_units Binary32 b=Some ub /\ Z.abs ub<=2^180.
Definition term_ok (t:Z*Z) : Prop := fma_term_ok (fst t) (snd t).

(** ** Word classes *)
Inductive word_class := ClassFinite | ClassInfinity (sign:bool) | ClassNaN.
Definition class_plus (x y:word_class) : word_class :=
  match x,y with
  | ClassNaN,_ => ClassNaN | _,ClassNaN => ClassNaN
  | ClassInfinity sx,ClassInfinity sy => if Bool.eqb sx sy then ClassInfinity sx else ClassNaN
  | ClassInfinity s,ClassFinite => ClassInfinity s
  | ClassFinite,ClassInfinity s => ClassInfinity s
  | ClassFinite,ClassFinite => ClassFinite
  end.
Lemma class_plus_comm : forall x y,class_plus x y=class_plus y x.
Proof. intros [|[]|] [|[]|];reflexivity. Qed.
Lemma class_plus_assoc : forall x y z,class_plus x (class_plus y z)=class_plus (class_plus x y) z.
Proof. intros [|[]|] [|[]|] [|[]|];reflexivity. Qed.
Lemma class_plus_finite_r : forall x,class_plus x ClassFinite=x.
Proof. intros [|[]|];reflexivity. Qed.
Lemma class_plus_finite_inv : forall x y,class_plus x y=ClassFinite -> x=ClassFinite /\ y=ClassFinite.
Proof. intros [|[]|] [|[]|];cbn;intros H;try discriminate;auto. Qed.
Lemma class_finite_dec : forall x:word_class,{x=ClassFinite}+{x<>ClassFinite}.
Proof. intros [|s|];[left;reflexivity|right;discriminate|right;discriminate]. Qed.

Definition spec_class (v:spec_float) : word_class :=
  match v with S754_nan=>ClassNaN | S754_infinity s=>ClassInfinity s | _=>ClassFinite end.
(** Class of the exact product [x*y], following the special-value rules of the fused operation. *)
Definition spec_product_class (x y:spec_float) : word_class :=
  match x,y with
  | S754_nan,_ | _,S754_nan => ClassNaN
  | S754_infinity _,S754_zero _ | S754_zero _,S754_infinity _ => ClassNaN
  | S754_infinity sx,S754_infinity sy | S754_infinity sx,S754_finite sy _ _
  | S754_finite sx _ _,S754_infinity sy => ClassInfinity (xorb sx sy)
  | _,_ => ClassFinite
  end.

Lemma fused_class : forall f mode x y z,
  ~(spec_product_class x y=ClassFinite /\ spec_class z=ClassFinite) ->
  spec_class (floating_compute_fused f mode x y z)=class_plus (spec_product_class x y) (spec_class z).
Proof.
  intros f mode x y z H.
  destruct x as [sx|sx| |sx mx ex],y as [sy|sy| |sy my ey],z as [sz|sz| |sz mz ez];
    try (exfalso;apply H;split;reflexivity);
    cbn [floating_compute_fused spec_class spec_product_class];
    try destruct sx;try destruct sy;try destruct sz;reflexivity.
Qed.
Lemma add_class : forall f mode x y,
  ~(spec_class x=ClassFinite /\ spec_class y=ClassFinite) ->
  spec_class (floating_compute_add f mode x y)=class_plus (spec_class x) (spec_class y).
Proof.
  intros f mode x y H.
  destruct x as [sx|sx| |sx mx ex],y as [sy|sy| |sy my ey];
    try (exfalso;apply H;split;reflexivity);
    cbn [floating_compute_add spec_class];
    try destruct sx;try destruct sy;reflexivity.
Qed.
Lemma encode_decode_class : forall v,spec_class v<>ClassFinite ->
  spec_class (floating_compute_decode Binary32 (floating_compute_encode Binary32 v))=spec_class v.
Proof. intros [s|[]| |s m e] H;try (exfalso;apply H;reflexivity);vm_compute;reflexivity. Qed.
Lemma product_class_finite : forall x y,spec_class y=ClassFinite ->
  spec_product_class x y=ClassFinite -> spec_class x=ClassFinite.
Proof. intros [sx|sx| |sx mx ex] [sy|sy| |sy my ey];cbn;intros;try discriminate;reflexivity. Qed.

Definition raw_class (w:Z) : word_class := spec_class (floating_compute_decode Binary32 w).
Definition term_class (t:Z*Z) : word_class :=
  spec_product_class (floating_compute_decode Binary32 (fst t)) (floating_compute_decode Binary32 (snd t)).

Lemma word_class_fields : forall w,floating_raw_valid Binary32 w ->
  raw_class w=(if floating_exponent (floating_unpack Binary32 w)=?255 then
    (if floating_fraction (floating_unpack Binary32 w)=?0 then ClassInfinity (floating_sign (floating_unpack Binary32 w))
     else ClassNaN) else ClassFinite).
Proof.
  intros w _;unfold raw_class;rewrite compute_decode_fields;cbv zeta.
  pose proof (floating_unpack_valid Binary32 w) as Hv.
  destruct (floating_unpack Binary32 w) as [s e m];unfold floating_fields_valid in Hv.
  cbn [floating_sign floating_exponent floating_fraction] in Hv|-*.
  change (floating_exponent_capacity Binary32) with 256 in *.
  change (floating_fraction_capacity Binary32) with 8388608 in *.
  change (256-1) with 255.
  destruct (e=?0) eqn:E0.
  - apply Z.eqb_eq in E0;subst e.
    destruct m;[reflexivity|reflexivity|lia].
  - destruct (e=?255) eqn:E1.
    + destruct m;reflexivity.
    + destruct (8388608+m) eqn:Q;[lia|reflexivity|lia].
Qed.
Lemma word_finite_units : forall w,floating_raw_valid Binary32 w ->
  (raw_class w=ClassFinite <-> exists u,floating_finite_units Binary32 w=Some u).
Proof.
  intros w V;rewrite (word_class_fields w V).
  rewrite (floating_finite_units_ieee Binary32 eq_refl),(proj2 (floating_raw_validb_spec _ _) V).
  change (floating_exponent_capacity Binary32-1) with 255.
  destruct (floating_exponent (floating_unpack Binary32 w)=?255);
    [destruct (floating_fraction (floating_unpack Binary32 w)=?0)|];
    split;intros H;try discriminate;try (destruct H;discriminate);eauto.
Qed.
Lemma word_infinity_unique : forall w s,floating_raw_valid Binary32 w ->
  raw_class w=ClassInfinity s -> w=(if s then 4286578688 else 2139095040).
Proof.
  intros w s V H;rewrite (word_class_fields w V) in H.
  rewrite <-(floating_pack_unpack Binary32 w V);unfold floating_pack.
  destruct (floating_exponent (floating_unpack Binary32 w)=?255) eqn:E1;[|discriminate].
  destruct (floating_fraction (floating_unpack Binary32 w)=?0) eqn:E2;[|discriminate].
  assert (Hs:floating_sign (floating_unpack Binary32 w)=s) by (injection H as Hs;exact Hs).
  apply Z.eqb_eq in E1;apply Z.eqb_eq in E2;rewrite E1,E2,Hs.
  destruct s;reflexivity.
Qed.
Lemma word_nan : forall w,floating_raw_valid Binary32 w -> raw_class w=ClassNaN -> floating_is_nan Binary32 w.
Proof.
  intros w V H;rewrite (word_class_fields w V) in H.
  unfold floating_is_nan;apply (floating_class_nan Binary32).
  change (floating_exponent_capacity Binary32-1) with 255.
  destruct (floating_exponent (floating_unpack Binary32 w)=?255) eqn:E1;[|discriminate].
  destruct (floating_fraction (floating_unpack Binary32 w)=?0) eqn:E2;[discriminate|].
  apply Z.eqb_eq in E1;apply Z.eqb_neq in E2;auto.
Qed.

Lemma raw_zero_valid : floating_raw_valid Binary32 0.
Proof. unfold floating_raw_valid;cbn;lia. Qed.
Lemma fp32_fma_word_valid : forall a b c,floating_raw_valid Binary32 (fp32_fma_word a b c).
Proof.
  intros a b c;unfold fp32_fma_word;destruct (floating_compute_fma Binary32 NearestEven a b c) eqn:E;
    [eapply floating_compute_fma_valid;exact E|exact raw_zero_valid].
Qed.
Lemma fp32_add_word_valid : forall a b,floating_raw_valid Binary32 (fp32_add_word a b).
Proof.
  intros a b;unfold fp32_add_word;destruct (floating_compute_binary Binary32 NearestEven ComputeAdd a b) eqn:E;
    [eapply floating_compute_binary_valid;exact E|exact raw_zero_valid].
Qed.

Lemma fma_word_class : forall a b c,
  floating_raw_valid Binary32 a -> floating_raw_valid Binary32 b -> floating_raw_valid Binary32 c ->
  ~(term_class (a,b)=ClassFinite /\ raw_class c=ClassFinite) ->
  raw_class (fp32_fma_word a b c)=class_plus (term_class (a,b)) (raw_class c).
Proof.
  intros a b c Va Vb Vc H.
  apply floating_raw_validb_spec in Va,Vb,Vc.
  unfold fp32_fma_word,floating_compute_fma;rewrite Va,Vb,Vc;cbn [andb].
  unfold raw_class,term_class in *;cbn [fst snd] in *.
  pose proof (fused_class Binary32 (floating_compute_mode NearestEven) _ _ _ H) as E.
  rewrite encode_decode_class;[exact E|].
  rewrite E;intros F;apply class_plus_finite_inv in F;tauto.
Qed.
Lemma add_word_class : forall x y,
  floating_raw_valid Binary32 x -> floating_raw_valid Binary32 y ->
  ~(raw_class x=ClassFinite /\ raw_class y=ClassFinite) ->
  raw_class (fp32_add_word x y)=class_plus (raw_class x) (raw_class y).
Proof.
  intros x y Vx Vy H.
  apply floating_raw_validb_spec in Vx,Vy.
  unfold fp32_add_word,floating_compute_binary;rewrite Vx,Vy;cbn [andb].
  unfold raw_class in *.
  pose proof (add_class Binary32 (floating_compute_mode NearestEven) _ _ H) as E.
  rewrite encode_decode_class;[exact E|].
  rewrite E;intros F;apply class_plus_finite_inv in F;tauto.
Qed.

(** ** One FP32 addition in integer units *)
Lemma fp32_word_format : forall w,
  generic_format radix2 (FLT_exp (-149) 24) (fp32_word_real w).
Proof.
  intros w;unfold fp32_word_real,reference_real.
  exact (Binary.generic_format_B2R _ _ (reference_from_bits Binary32 w)).
Qed.
Lemma fp32_round_format : forall v,
  generic_format radix2 (FLT_exp (-149) 24) v -> fp32_round v=v.
Proof.
  intros v Format;unfold fp32_round,reference_round;apply round_generic;
    [apply BinarySingleNaN.valid_rnd_round_mode|exact Format].
Qed.

Lemma fp32_add_word_real : forall x y ux uy,
  floating_finite_units Binary32 x=Some ux -> floating_finite_units Binary32 y=Some uy ->
  Z.abs (2^149*ux+2^149*uy)<=2^425 ->
  exists un,floating_finite_units Binary32 (fp32_add_word x y)=Some un /\
  fp32_word_real (fp32_add_word x y)=fp32_round (fp32_word_real x+fp32_word_real y) /\
  (fp32_word_real x+fp32_word_real y=IZR (2^149*ux+2^149*uy)*bpow radix2 (-298))%R.
Proof.
  intros x y ux uy Hx Hy Bound.
  destruct (fp32_units_real x ux Hx) as [Fx Rx];destruct (fp32_units_real y uy Hy) as [Fy Ry].
  set (N:=(2^149*ux+2^149*uy)%Z) in *.
  assert (Value:(fp32_word_real x+fp32_word_real y=IZR N*bpow radix2 (-298))%R).
  { rewrite Rx,Ry;unfold N;rewrite plus_IZR,!mult_IZR,(IZR_pow2 149) by lia.
    replace (bpow radix2 (-149)) with (bpow radix2 149*bpow radix2 (-298))%R by (rewrite <-bpow_plus;reflexivity).
    ring. }
  assert (Small:(Rabs (fp32_word_real x+fp32_word_real y)<=170141183460469231731687303715884105728)%R).
  { rewrite Value,Rabs_mult,(Rabs_pos_eq (bpow _ _)) by apply bpow_ge_0.
    rewrite <-abs_IZR.
    apply IZR_le in Bound;rewrite (IZR_pow2 425) in Bound by lia.
    replace 170141183460469231731687303715884105728%R with (bpow radix2 425*bpow radix2 (-298))%R
      by (rewrite <-bpow_plus;reflexivity).
    apply Rmult_le_compat_r;[apply bpow_ge_0|exact Bound]. }
  assert (Vx:floating_raw_valid Binary32 x) by exact (finite_units_valid _ _ _ Hx).
  assert (Vy:floating_raw_valid Binary32 y) by exact (finite_units_valid _ _ _ Hy).
  destruct (floating_compute_binary_total Binary32 NearestEven ComputeAdd x y Vx Vy) as [result Computed].
  destruct (fp32_add_round x y result Fx Fy Small Computed) as [Finite Rounded].
  assert (Word:fp32_add_word x y=result) by (unfold fp32_add_word;rewrite Computed;reflexivity).
  rewrite Word.
  destruct (finite_units_complete Binary32 result (floating_compute_binary_valid _ _ _ _ _ _ Computed) Finite)
    as [un Un].
  exists un;split;[exact Un|split;[exact Rounded|exact Value]].
Qed.

(** Rounded addition: [2^24*|2^149*un-(2^149*ux+2^149*uy)| <= |2^149*ux+2^149*uy| + 2^24*2^148]. *)
Theorem fp32_add_word_units : forall x y ux uy,
  floating_finite_units Binary32 x=Some ux -> floating_finite_units Binary32 y=Some uy ->
  Z.abs (2^149*ux+2^149*uy)<=2^425 ->
  exists un,floating_finite_units Binary32 (fp32_add_word x y)=Some un /\
  16777216*Z.abs (2^149*un-(2^149*ux+2^149*uy))<=Z.abs (2^149*ux+2^149*uy)+16777216*2^148.
Proof.
  intros x y ux uy Hx Hy Bound.
  destruct (fp32_add_word_real x y ux uy Hx Hy Bound) as [un [Un [Rounded Value]]].
  exists un;split;[exact Un|].
  set (N:=(2^149*ux+2^149*uy)%Z) in *.
  destruct (fp32_units_real _ un Un) as [_ Rn].
  pose proof (fp32_round_error (fp32_word_real x+fp32_word_real y)) as Error.
  rewrite <-Rounded,Rn,Value in Error.
  rewrite fp32_u_value in Error.
  replace (bpow radix2 (-150)) with (bpow radix2 148*bpow radix2 (-298))%R in Error by (rewrite <-bpow_plus;reflexivity).
  replace (IZR un*bpow radix2 (-149))%R with (IZR (2^149*un)*bpow radix2 (-298))%R in Error.
  2:{ rewrite mult_IZR,(IZR_pow2 149) by lia.
      replace (bpow radix2 (-149)) with (bpow radix2 149*bpow radix2 (-298))%R by (rewrite <-bpow_plus;reflexivity);ring. }
  rewrite <-Rmult_minus_distr_r,!Rabs_mult,(Rabs_pos_eq (bpow radix2 (-298))) in Error by apply bpow_ge_0.
  assert (Pos:(0<bpow radix2 (-298))%R) by apply bpow_gt_0.
  assert (Scaled:(Rabs (IZR (2^149*un)-IZR N)<=/16777216*Rabs (IZR N)+bpow radix2 148)%R).
  { apply Rmult_le_reg_r with (bpow radix2 (-298));[exact Pos|].
    replace ((/16777216*Rabs (IZR N)+bpow radix2 148)*bpow radix2 (-298))%R with
      (/16777216*(Rabs (IZR N)*bpow radix2 (-298))+bpow radix2 148*bpow radix2 (-298))%R by ring.
    exact Error. }
  rewrite <-minus_IZR,<-!abs_IZR in Scaled.
  apply le_IZR;rewrite plus_IZR,!mult_IZR,(IZR_pow2 148) by lia.
  replace (IZR 16777216) with 16777216%R by reflexivity.
  lra.
Qed.

Lemma fp32_units_injective : forall u v,
  (IZR u*bpow radix2 (-149)=IZR v*bpow radix2 (-149))%R -> u=v.
Proof.
  intros u v E;apply eq_IZR;apply Rmult_eq_reg_r with (bpow radix2 (-149));
    [exact E|apply Rgt_not_eq,bpow_gt_0].
Qed.
(** Adding a zero (of either sign) to a finite word is exact in units. *)
Lemma fp32_add_word_zero_right : forall x y ux,
  floating_finite_units Binary32 x=Some ux -> floating_finite_units Binary32 y=Some 0 ->
  Z.abs (2^149*ux)<=2^425 -> floating_finite_units Binary32 (fp32_add_word x y)=Some ux.
Proof.
  intros x y ux Hx Hy Bound.
  destruct (fp32_add_word_real x y ux 0 Hx Hy ltac:(rewrite Z.mul_0_r,Z.add_0_r;exact Bound)) as [un [Un [Rounded _]]].
  destruct (fp32_units_real _ _ Hx) as [_ Rx];destruct (fp32_units_real _ _ Hy) as [_ Ry];
    destruct (fp32_units_real _ _ Un) as [_ Rn].
  rewrite Ry,Rmult_0_l,Rplus_0_r,fp32_round_format in Rounded by apply fp32_word_format.
  rewrite Rn,Rx in Rounded;rewrite (fp32_units_injective _ _ Rounded) in Un;exact Un.
Qed.
Lemma fp32_add_word_zero_left : forall x y uy,
  floating_finite_units Binary32 x=Some 0 -> floating_finite_units Binary32 y=Some uy ->
  Z.abs (2^149*uy)<=2^425 -> floating_finite_units Binary32 (fp32_add_word x y)=Some uy.
Proof.
  intros x y uy Hx Hy Bound.
  destruct (fp32_add_word_real x y 0 uy Hx Hy ltac:(rewrite Z.mul_0_r,Z.add_0_l;exact Bound)) as [un [Un [Rounded _]]].
  destruct (fp32_units_real _ _ Hx) as [_ Rx];destruct (fp32_units_real _ _ Hy) as [_ Ry];
    destruct (fp32_units_real _ _ Un) as [_ Rn].
  rewrite Rx,Rmult_0_l,Rplus_0_l,fp32_round_format in Rounded by apply fp32_word_format.
  rewrite Rn,Ry in Rounded;rewrite (fp32_units_injective _ _ Rounded) in Un;exact Un.
Qed.

(** ** Finite traces *)
Lemma fma_chain_snoc : forall L t,fma_chain 0 (L++[t])=fp32_fma_word (fst t) (snd t) (fma_chain 0 L).
Proof. intros L t;unfold fma_chain;rewrite fold_left_app;reflexivity. Qed.
Lemma fma_chain_valid : forall L s,floating_raw_valid Binary32 s -> floating_raw_valid Binary32 (fma_chain s L).
Proof. induction L as [|t L IH];intros s V;cbn;[exact V|apply IH,fp32_fma_word_valid]. Qed.

(** The concrete limit pair is only ever used through its names: the kernel
    must never compare [tf32_source_budget] with its unfolding at concrete
    arguments (that comparison evaluates the budget recursion). *)
Lemma noise_nonneg : 0<=2^148.
Proof. apply Z.pow_nonneg;lia. Qed.
Lemma chain_room_within : forall steps limit,0<=limit -> limit+tf32_source_budget steps limit<=2^425 ->
  forall count norm,(count<=steps)%nat -> 0<=norm<=limit ->
  norm+accumulation_error_budget count 16777216 (2^148) norm<=2^425.
Proof.
  intros steps limit Hl K count norm C N;unfold tf32_source_budget in K.
  pose proof (accumulation_steps_monotone count steps 16777216 (2^148) norm C
    ltac:(lia) ltac:(apply Z.pow_nonneg;lia) ltac:(lia)) as H1.
  pose proof (accumulation_norm_monotone steps 16777216 (2^148) norm limit ltac:(lia) ltac:(lia)) as H2.
  lia.
Qed.
Lemma chain_room : forall count norm,(count<=4608)%nat -> 0<=norm<=2^423 ->
  norm+accumulation_error_budget count 16777216 (2^148) norm<=2^425.
Proof.
  intros count norm C N.
  apply (chain_room_within tf32_source_step_limit tf32_source_norm_limit
    ltac:(unfold tf32_source_norm_limit;pose proof (Z.pow_nonneg 2 423 ltac:(lia));lia) tf32_source_overflow_concrete);
    [unfold tf32_source_step_limit;lia|unfold tf32_source_norm_limit;pose proof (Z.pow_nonneg 2 423 ltac:(lia));lia].
Qed.

(** Two finite traces whose joined norm and count stay inside the concrete limit do not overflow. *)
Lemma pair_room : forall Ll Lr cl cr vl vr,
  rounded_reduction_tree 16777216 (2^148) Ll cl vl -> rounded_reduction_tree 16777216 (2^148) Lr cr vr ->
  (cl+cr<=4608)%nat -> reduction_terms_norm Ll+reduction_terms_norm Lr<=2^423 ->
  Z.abs (vl+vr)<=2^425.
Proof.
  intros Ll Lr cl cr vl vr Tl Tr C N.
  pose proof (rounded_tree_error 16777216 (2^148) _ _ _ ltac:(lia) noise_nonneg Tl) as El.
  pose proof (rounded_tree_error 16777216 (2^148) _ _ _ ltac:(lia) noise_nonneg Tr) as Er.
  pose proof (reduction_terms_sum_bounded Ll);pose proof (reduction_terms_sum_bounded Lr).
  pose proof (reduction_terms_norm_nonnegative Ll);pose proof (reduction_terms_norm_nonnegative Lr).
  pose proof (tree_budget_children cl cr 16777216 (2^148) (reduction_terms_norm Ll) (reduction_terms_norm Lr)
    ltac:(lia) noise_nonneg ltac:(lia) ltac:(lia)).
  pose proof (chain_room (cl+cr) (reduction_terms_norm Ll+reduction_terms_norm Lr) C ltac:(lia)).
  set (bl:=accumulation_error_budget cl 16777216 (2^148) (reduction_terms_norm Ll)) in *.
  set (br:=accumulation_error_budget cr 16777216 (2^148) (reduction_terms_norm Lr)) in *.
  set (b:=accumulation_error_budget (cl+cr) 16777216 (2^148) (reduction_terms_norm Ll+reduction_terms_norm Lr)) in *.
  set (sl:=reduction_terms_sum Ll) in *;set (sr:=reduction_terms_sum Lr) in *.
  set (nl:=reduction_terms_norm Ll) in *;set (nr:=reduction_terms_norm Lr) in *.
  set (M:=2^425) in *;set (Q:=2^423) in *.
  lia.
Qed.

(** The serial chain over finite terms is a left-leaning rounded tree over [0 :: products]. *)
Lemma chain_finite_trace : forall L,
  Forall (fun t=>term_finiteb t=true) L -> (length L<=4608)%nat ->
  reduction_terms_norm (map term_product L)<=2^423 ->
  exists u,floating_finite_units Binary32 (fma_chain 0 L)=Some u /\
    rounded_reduction_tree 16777216 (2^148) (0::map term_product L) (length L) (2^149*u).
Proof.
  induction L as [|t L IH] using rev_ind;intros Fin Len Norm.
  - exists 0;split;[reflexivity|].
    replace (2^149*0) with 0 by ring;apply RoundedTreeLeaf.
  - apply Forall_app in Fin as [FinL FinT];inversion FinT as [|? ? Ft _];subst.
    rewrite length_app in Len;cbn in Len.
    rewrite map_app,reduction_terms_norm_append in Norm;cbn [map reduction_terms_norm] in Norm.
    pose proof (reduction_terms_norm_nonnegative (map term_product L)) as N0.
    pose proof (Z.abs_nonneg (term_product t)).
    destruct (IH FinL ltac:(lia) ltac:(lia)) as [uc [Uc Trace]].
    unfold term_finiteb in Ft.
    destruct (floating_finite_units Binary32 (fst t)) as [ua|] eqn:Ua;[|discriminate].
    destruct (floating_finite_units Binary32 (snd t)) as [ub|] eqn:Ub;[|discriminate].
    assert (P:term_product t=ua*ub) by (unfold term_product;rewrite Ua,Ub;reflexivity).
    assert (Room:Z.abs (ua*ub+2^149*uc)<=2^425).
    { replace (ua*ub+2^149*uc) with (2^149*uc+ua*ub) by ring;rewrite <-P.
      apply (pair_room _ [term_product t] _ 0 _ _ Trace (RoundedTreeLeaf _ _ _));cbn [reduction_terms_norm];lia. }
    destruct (fp32_fma_word_units (fst t) (snd t) (fma_chain 0 L) ua ub uc Ua Ub Uc Room) as [un [Un Local]].
    exists un;split;[rewrite fma_chain_snoc;exact Un|].
    replace (0::map term_product (L++[t])) with ((0::map term_product L)++[term_product t])
      by (rewrite map_app;reflexivity).
    replace (length (L++[t])) with (S (length L+0)) by (rewrite length_app;cbn;lia).
    apply RoundedTreeJoin with (left_value:=2^149*uc) (right_value:=term_product t);
      [exact Trace|apply RoundedTreeLeaf|rewrite P;exact Local].
Qed.

Definition tree_terms (lanes:nat->list (Z*Z)) t := flat_map lanes (join_leaves t).
Definition tree_value (lanes:nat->list (Z*Z)) t := join_eval (fun l=>fma_chain 0 (lanes l)) t.
Lemma tree_terms_node : forall lanes l r,tree_terms lanes (JoinNode l r)=tree_terms lanes l++tree_terms lanes r.
Proof. intros;unfold tree_terms;cbn [join_leaves];apply flat_map_app. Qed.
Lemma tree_terms_leaf : forall lanes l,tree_terms lanes (JoinLeaf l)=lanes l.
Proof. intros;unfold tree_terms;cbn;apply app_nil_r. Qed.
Lemma tree_value_valid : forall lanes t,floating_raw_valid Binary32 (tree_value lanes t).
Proof.
  intros lanes t;destruct t;cbn;[apply fma_chain_valid,raw_zero_valid|apply fp32_add_word_valid].
Qed.

(** The lane chains joined by the tree: empty lanes are exact zeros; the
    others form a rounded tree with at most [2k-1] roundings over [k] terms. *)
Lemma tree_finite_trace : forall lanes t,
  Forall (fun x=>term_finiteb x=true) (tree_terms lanes t) -> (length (tree_terms lanes t)<=2304)%nat ->
  reduction_terms_norm (map term_product (tree_terms lanes t))<=2^423 ->
  exists u,floating_finite_units Binary32 (tree_value lanes t)=Some u /\
  ((tree_terms lanes t=[] /\ u=0) \/
   (tree_terms lanes t<>[] /\ exists Lv c,rounded_reduction_tree 16777216 (2^148) Lv c (2^149*u) /\
      reduction_terms_sum Lv=reduction_terms_sum (map term_product (tree_terms lanes t)) /\
      reduction_terms_norm Lv=reduction_terms_norm (map term_product (tree_terms lanes t)) /\
      (c+1<=2*length (tree_terms lanes t))%nat)).
Proof.
  intros lanes t;induction t as [l|tl IHl tr IHr];intros Fin Len Norm.
  - rewrite tree_terms_leaf in *;unfold tree_value;cbn [join_eval].
    destruct (lanes l) as [|x xs] eqn:E.
    + exists 0;split;[reflexivity|left;auto].
    + destruct (chain_finite_trace (x::xs) Fin ltac:(lia) Norm) as [u [U Trace]].
      exists u;split;[exact U|right;split;[discriminate|]].
      exists (0::map term_product (x::xs)),(length (x::xs));split;[exact Trace|].
      cbn [reduction_terms_sum reduction_terms_norm length];repeat split;lia.
  - rewrite tree_terms_node in Fin,Len,Norm;apply Forall_app in Fin as [Fl Fr].
    rewrite length_app in Len;rewrite map_app,reduction_terms_norm_append in Norm.
    pose proof (reduction_terms_norm_nonnegative (map term_product (tree_terms lanes tl))).
    pose proof (reduction_terms_norm_nonnegative (map term_product (tree_terms lanes tr))).
    destruct (IHl Fl ltac:(lia) ltac:(lia)) as [ul [Ul Cl]].
    destruct (IHr Fr ltac:(lia) ltac:(lia)) as [ur [Ur Cr]].
    unfold tree_value;cbn [join_eval];fold (tree_value lanes tl) (tree_value lanes tr).
    rewrite tree_terms_node.
    destruct Cl as [[El ->]|[El [Ll [cl [Tl [Sl [Nl Kl]]]]]]];
      destruct Cr as [[Er ->]|[Er [Lr [cr [Tr [Sr [Nr Kr]]]]]]].
    + exists 0;split;[apply fp32_add_word_zero_right;[exact Ul|exact Ur|cbn;lia]|left;rewrite El,Er;auto].
    + exists ur;split.
      * apply fp32_add_word_zero_left;[exact Ul|exact Ur|].
        replace (2^149*ur) with (0+2^149*ur) by ring.
        apply (pair_room [0] Lr 0 cr _ _ (RoundedTreeLeaf _ _ _) Tr);cbn [reduction_terms_norm];lia.
      * right;rewrite El;cbn [app];split;[exact Er|exists Lr,cr;auto].
    + exists ul;split.
      * apply fp32_add_word_zero_right;[exact Ul|exact Ur|].
        replace (2^149*ul) with (2^149*ul+0) by ring.
        apply (pair_room Ll [0] cl 0 _ _ Tl (RoundedTreeLeaf _ _ _));cbn [reduction_terms_norm];lia.
      * right;rewrite Er,app_nil_r;split;[exact El|exists Ll,cl;auto].
    + assert (Room:Z.abs (2^149*ul+2^149*ur)<=2^425) by (apply (pair_room Ll Lr cl cr _ _ Tl Tr);lia).
      destruct (fp32_add_word_units _ _ ul ur Ul Ur Room) as [un [Un Local]].
      exists un;split;[exact Un|right;split].
      * destruct (tree_terms lanes tl);[contradiction|discriminate].
      * exists (Ll++Lr),(S (cl+cr));split;[exact (RoundedTreeJoin _ _ _ _ _ _ _ _ _ Tl Tr Local)|].
        rewrite map_app,reduction_terms_sum_append,reduction_terms_sum_append,reduction_terms_norm_append,
          reduction_terms_norm_append,length_app,Sl,Sr,Nl,Nr.
        repeat split;lia.
Qed.

(** ** Lanes partition the terms *)
Lemma forall_perm {A:Type} (Q:A->Prop) (l l':list A) : Permutation l' l -> Forall Q l -> Forall Q l'.
Proof.
  intros H F;rewrite Forall_forall in *;intros x I;apply F;apply Permutation_in with l';[exact H|exact I].
Qed.
Lemma filter_split_lane : forall (assign:nat->nat) (P:nat) (xs:list (nat*(Z*Z))),
  Permutation (map snd (filter (fun p=>Nat.ltb (assign (fst p)) P) xs)++map snd (filter (fun p=>Nat.eqb (assign (fst p)) P) xs))
    (map snd (filter (fun p=>Nat.ltb (assign (fst p)) (S P)) xs)).
Proof.
  intros assign P xs;induction xs as [|p xs IH];[constructor|].
  cbn [filter].
  destruct (Nat.ltb_spec (assign (fst p)) P);destruct (Nat.eqb_spec (assign (fst p)) P);
    destruct (Nat.ltb_spec (assign (fst p)) (S P));try lia;cbn [map app].
  - constructor;exact IH.
  - eapply Permutation_trans;[symmetry;apply Permutation_middle|constructor;exact IH].
  - exact IH.
Qed.
Lemma lanes_prefix_permutation : forall (assign:nat->nat) (xs:list (nat*(Z*Z))) P,
  Permutation (flat_map (fun l=>map snd (filter (fun p=>Nat.eqb (assign (fst p)) l) xs)) (seq 0 P))
    (map snd (filter (fun p=>Nat.ltb (assign (fst p)) P) xs)).
Proof.
  intros assign xs P;induction P as [|P IH].
  - cbn [seq flat_map];induction xs as [|p xs IHx];[constructor|exact IHx].
  - rewrite seq_S,flat_map_app;cbn [flat_map];rewrite app_nil_r,Nat.add_0_l.
    rewrite <-filter_split_lane;apply Permutation_app_tail;exact IH.
Qed.
Lemma filter_all : forall (assign:nat->nat) P (xs:list (nat*(Z*Z))),
  (forall p,In p xs -> (assign (fst p)<P)%nat) -> filter (fun p=>Nat.ltb (assign (fst p)) P) xs=xs.
Proof.
  intros assign P xs H;induction xs as [|p xs IH];[reflexivity|];cbn [filter].
  rewrite (proj2 (Nat.ltb_lt _ _) (H p (or_introl eq_refl))),IH;[reflexivity|].
  intros q Q;apply H;right;exact Q.
Qed.
Lemma map_snd_combine_seq : forall (terms:list (Z*Z)) s,map snd (combine (seq s (length terms)) terms)=terms.
Proof. induction terms as [|t terms IH];intros s;cbn;[reflexivity|rewrite IH;reflexivity]. Qed.
Theorem lane_terms_permutation : forall assign P terms tree,
  Permutation (join_leaves tree) (seq 0 P) -> (forall i,(i<length terms)%nat -> (assign i<P)%nat) ->
  Permutation (tree_terms (fun l=>lane_terms assign l terms) tree) terms.
Proof.
  intros assign P terms tree Leaves Assign;unfold tree_terms.
  eapply Permutation_trans;[exact (Permutation_flat_map _ Leaves)|];unfold lane_terms.
  eapply Permutation_trans;[apply lanes_prefix_permutation|].
  rewrite filter_all,map_snd_combine_seq;[reflexivity|].
  intros [i x] I;cbn;apply Assign;apply in_combine_l in I;apply in_seq in I;lia.
Qed.

(** ** Classes of chains and trees *)
Definition list_class (L:list (Z*Z)) : word_class := fold_right (fun t c=>class_plus (term_class t) c) ClassFinite L.
Lemma list_class_app : forall L M,list_class (L++M)=class_plus (list_class L) (list_class M).
Proof.
  induction L as [|t L IH];intros M.
  - change ([]++M) with M;change (list_class []) with ClassFinite.
    rewrite class_plus_comm,class_plus_finite_r;reflexivity.
  - change ((t::L)++M) with (t::(L++M)).
    change (list_class (t::(L++M))) with (class_plus (term_class t) (list_class (L++M))).
    change (list_class (t::L)) with (class_plus (term_class t) (list_class L)).
    rewrite IH;apply class_plus_assoc.
Qed.
Lemma list_class_permutation : forall L M,Permutation L M -> list_class L=list_class M.
Proof.
  intros L M H;induction H as [|x l l' H IH|x y l|l l' l'' H1 IH1 H2 IH2].
  - reflexivity.
  - unfold list_class in *;cbn [fold_right];rewrite IH;reflexivity.
  - unfold list_class;cbn [fold_right];rewrite !class_plus_assoc,(class_plus_comm (term_class y));reflexivity.
  - rewrite IH1;exact IH2.
Qed.
Lemma list_class_finite : forall L,list_class L=ClassFinite -> Forall (fun t=>term_class t=ClassFinite) L.
Proof.
  induction L as [|t L IH];cbn;intros H;[constructor|].
  apply class_plus_finite_inv in H as [H1 H2];constructor;[exact H1|apply IH,H2].
Qed.
Lemma term_ok_finite : forall t,term_ok t -> term_class t=ClassFinite -> term_finiteb t=true.
Proof.
  intros [a b] [Va [_ [ub [Ub _]]]] C;unfold term_class in C;cbn [fst snd] in *.
  pose proof (finite_units_valid _ _ _ Ub) as Vb.
  assert (Cb:raw_class b=ClassFinite) by (apply word_finite_units;[exact Vb|eauto]).
  pose proof (product_class_finite _ _ Cb C) as Ca.
  destruct (proj1 (word_finite_units a Va) Ca) as [ua Ua].
  unfold term_finiteb;cbn [fst snd];rewrite Ua,Ub;reflexivity.
Qed.
Lemma terms_finite_forall : forall L,Forall term_ok L -> list_class L=ClassFinite ->
  Forall (fun t=>term_finiteb t=true) L.
Proof.
  intros L Ok C;apply list_class_finite in C.
  rewrite Forall_forall in *;intros t I;apply term_ok_finite;[apply Ok|apply C];exact I.
Qed.
Lemma term_ok_norm : forall L,Forall term_ok L ->
  reduction_terms_norm (map term_product L)<=Z.of_nat (length L)*2^361.
Proof.
  induction L as [|t L IH];intros Ok;cbn;[lia|].
  inversion Ok as [|? ? [_ [Ha [ub [Ub Hb]]]] OkL];subst.
  assert (Pt:Z.abs (term_product t)<=2^361).
  { unfold term_product;rewrite Ub.
    destruct (floating_finite_units Binary32 (fst t)) as [ua|] eqn:Ua;[|cbn;lia].
    specialize (Ha ua eq_refl);rewrite Z.abs_mul.
    replace (2^361) with (2^181*2^180) by reflexivity.
    apply Z.mul_le_mono_nonneg;[apply Z.abs_nonneg|exact Ha|apply Z.abs_nonneg|exact Hb]. }
  specialize (IH OkL);lia.
Qed.
Lemma term_ok_norm_limit : forall L,Forall term_ok L -> (length L<=2304)%nat ->
  reduction_terms_norm (map term_product L)<=2^423.
Proof.
  intros L Ok Len;pose proof (term_ok_norm L Ok).
  assert (K:2304*2^361<=2^423) by (vm_compute;discriminate).
  assert (Z.of_nat (length L)*2^361<=2304*2^361) by (apply Z.mul_le_mono_nonneg_r;[lia|lia]).
  lia.
Qed.

Lemma chain_class : forall L,Forall term_ok L -> (length L<=2304)%nat ->
  raw_class (fma_chain 0 L)=list_class L.
Proof.
  induction L as [|t L IH] using rev_ind;intros Ok Len;[reflexivity|].
  pose proof Ok as Ok';apply Forall_app in Ok' as [OkL OkT];inversion OkT as [|? ? Okt _];subst.
  rewrite length_app in Len;cbn in Len.
  rewrite fma_chain_snoc,list_class_app.
  change (list_class [t]) with (class_plus (term_class t) ClassFinite);rewrite class_plus_finite_r.
  rewrite <-(IH OkL ltac:(lia)).
  destruct (class_finite_dec (term_class t)) as [Ct|Ct];
    [destruct (class_finite_dec (raw_class (fma_chain 0 L))) as [Cc|Cc]|].
  - rewrite Ct,Cc;cbn.
    assert (Fin:Forall (fun x=>term_finiteb x=true) (L++[t])).
    { apply terms_finite_forall;[exact Ok|].
      rewrite list_class_app,<-(IH OkL ltac:(lia)),Cc.
      change (list_class [t]) with (class_plus (term_class t) ClassFinite);rewrite Ct;reflexivity. }
    destruct (chain_finite_trace (L++[t]) Fin ltac:(rewrite length_app;cbn;lia)
      (term_ok_norm_limit _ Ok ltac:(rewrite length_app;cbn;lia))) as [u [U _]].
    rewrite fma_chain_snoc in U;apply word_finite_units;[apply fp32_fma_word_valid|eauto].
  - destruct Okt as [Va [_ [ub [Ub _]]]].
    destruct t as [a b];cbn [fst snd] in *.
    rewrite fma_word_class,class_plus_comm;
      [reflexivity|exact Va|exact (finite_units_valid _ _ _ Ub)|apply fma_chain_valid,raw_zero_valid|tauto].
  - destruct Okt as [Va [_ [ub [Ub _]]]].
    destruct t as [a b];cbn [fst snd] in *.
    rewrite fma_word_class,class_plus_comm;
      [reflexivity|exact Va|exact (finite_units_valid _ _ _ Ub)|apply fma_chain_valid,raw_zero_valid|tauto].
Qed.

Lemma tree_class : forall lanes t,Forall term_ok (tree_terms lanes t) -> (length (tree_terms lanes t)<=2304)%nat ->
  raw_class (tree_value lanes t)=list_class (tree_terms lanes t).
Proof.
  intros lanes t;induction t as [l|tl IHl tr IHr];intros Ok Len.
  - rewrite tree_terms_leaf in *;apply chain_class;assumption.
  - pose proof Ok as Ok';rewrite tree_terms_node in Ok',Len|-*;apply Forall_app in Ok' as [Ol Or].
    rewrite length_app in Len;rewrite list_class_app.
    rewrite <-(IHl Ol ltac:(lia)),<-(IHr Or ltac:(lia)).
    unfold tree_value at 1;cbn [join_eval];fold (tree_value lanes tl) (tree_value lanes tr).
    destruct (class_finite_dec (raw_class (tree_value lanes tl))) as [Cl|Cl];
      [destruct (class_finite_dec (raw_class (tree_value lanes tr))) as [Cr|Cr]|].
    + rewrite Cl,Cr;cbn.
      assert (Fin:Forall (fun x=>term_finiteb x=true) (tree_terms lanes (JoinNode tl tr))).
      { apply terms_finite_forall;[exact Ok|].
        rewrite tree_terms_node,list_class_app,<-(IHl Ol ltac:(lia)),<-(IHr Or ltac:(lia)),Cl,Cr;reflexivity. }
      assert (L2:(length (tree_terms lanes (JoinNode tl tr))<=2304)%nat) by (rewrite tree_terms_node,length_app;lia).
      destruct (tree_finite_trace lanes (JoinNode tl tr) Fin L2 (term_ok_norm_limit _ Ok L2)) as [u [U _]].
      apply word_finite_units;[apply fp32_add_word_valid|exists u;exact U].
    + apply add_word_class;[apply tree_value_valid|apply tree_value_valid|tauto].
    + apply add_word_class;[apply tree_value_valid|apply tree_value_valid|tauto].
Qed.

(** ** Non-finite operands
    If some operand is not finite, both outputs have the same class. The
    comparison is [floating_result_equiv]: [+Inf] and [-Inf] (and every other
    non-NaN word) are compared bit-exactly; a NaN is compared only by its class
    ([floating_is_nan]), not by its payload or sign bit. *)
Theorem reassociated_fma_nonfinite_equiv : forall (terms:list (Z*Z)) (assign:nat->nat) (P:nat) (tree:join_tree),
  (forall a b,In (a,b) terms -> fma_term_ok a b) ->
  (length terms<=2304)%nat ->
  Permutation (join_leaves tree) (seq 0 P) ->
  (forall i,(i<length terms)%nat -> (assign i<P)%nat) ->
  terms_finiteb terms=false ->
  floating_result_equiv Binary32 (fma_chain 0 terms) (reassociated_candidate assign tree terms).
Proof.
  intros terms assign P tree OkIn Len Leaves Assign Fin.
  assert (Ok:Forall term_ok terms) by (apply Forall_forall;intros [a b] I;exact (OkIn a b I)).
  set (lanes:=fun l=>lane_terms assign l terms).
  assert (Perm:Permutation (tree_terms lanes tree) terms) by exact (lane_terms_permutation assign P terms tree Leaves Assign).
  assert (Candidate:reassociated_candidate assign tree terms=tree_value lanes tree) by reflexivity.
  rewrite Candidate.
  assert (OkT:Forall term_ok (tree_terms lanes tree)) by (exact (forall_perm _ _ _ Perm Ok)).
  assert (LenT:length (tree_terms lanes tree)=length terms) by exact (Permutation_length Perm).
  pose proof (fma_chain_valid terms 0 raw_zero_valid) as Vs.
  pose proof (tree_value_valid lanes tree) as Vc.
  assert (Class:list_class terms<>ClassFinite).
  { intros C;pose proof (terms_finite_forall terms Ok C) as F.
    assert (forallb term_finiteb terms=true) by (apply forallb_forall,Forall_forall;exact F);unfold terms_finiteb in Fin;congruence. }
  pose proof (chain_class terms Ok Len) as Cs.
  pose proof (tree_class lanes tree OkT ltac:(lia)) as Cc.
  rewrite (list_class_permutation _ _ Perm) in Cc.
  destruct (list_class terms) as [|s|] eqn:K;[contradiction| |].
  + rewrite (word_infinity_unique _ s Vs Cs),(word_infinity_unique _ s Vc Cc).
    apply floating_result_equiv_refl;destruct s;unfold floating_raw_valid;cbn;lia.
  + apply floating_result_equiv_nan_admitted;[exact Vs|exact Vc|apply word_nan;assumption|apply word_nan;assumption].
Qed.

(** ** Main theorem
    Finite operands: both outputs finite, units within [reassociated_fma_limit].
    Otherwise (budget [0]): [floating_result_equiv], that is, infinities are
    bit-exact and NaN is compared by class only (see [reassociated_fma_nonfinite_equiv]). *)
Theorem reassociated_fma_chains_budget : forall (terms:list (Z*Z)) (assign:nat->nat) (P:nat) (tree:join_tree),
  (forall a b,In (a,b) terms -> fma_term_ok a b) ->
  (length terms<=2304)%nat ->
  Permutation (join_leaves tree) (seq 0 P) ->
  (forall i,(i<length terms)%nat -> (assign i<P)%nat) ->
  floating_budget_equiv Binary32
    (if terms_finiteb terms then reassociated_fma_limit (length terms) (term_units_norm terms) else 0)
    (fma_chain 0 terms) (reassociated_candidate assign tree terms).
Proof.
  intros terms assign P tree OkIn Len Leaves Assign.
  assert (Ok:Forall term_ok terms) by (apply Forall_forall;intros [a b] I;exact (OkIn a b I)).
  set (lanes:=fun l=>lane_terms assign l terms).
  assert (Perm:Permutation (tree_terms lanes tree) terms) by exact (lane_terms_permutation assign P terms tree Leaves Assign).
  assert (Candidate:reassociated_candidate assign tree terms=tree_value lanes tree) by reflexivity.
  rewrite Candidate.
  assert (OkT:Forall term_ok (tree_terms lanes tree)) by (exact (forall_perm _ _ _ Perm Ok)).
  assert (LenT:length (tree_terms lanes tree)=length terms) by exact (Permutation_length Perm).
  pose proof (Permutation_map term_product Perm) as PermP.
  destruct (reduction_terms_permutation _ _ PermP) as [SumT NormT].
  pose proof (fma_chain_valid terms 0 raw_zero_valid) as Vs.
  pose proof (tree_value_valid lanes tree) as Vc.
  destruct (terms_finiteb terms) eqn:Fin.
  - (* finite operands: both outputs finite, within the limit *)
    assert (FinF:Forall (fun t=>term_finiteb t=true) terms) by (apply Forall_forall,forallb_forall;exact Fin).
    assert (FinT:Forall (fun t=>term_finiteb t=true) (tree_terms lanes tree))
      by (exact (forall_perm _ _ _ Perm FinF)).
    pose proof (term_ok_norm_limit terms Ok Len) as Norm.
    destruct (chain_finite_trace terms FinF ltac:(lia) Norm) as [us [Us Ts]].
    destruct (tree_finite_trace lanes tree FinT ltac:(lia) ltac:(rewrite NormT;exact Norm)) as [uc [Uc Cc]].
    pose proof (reduction_terms_norm_nonnegative (map term_product terms)) as N0.
    unfold term_units_norm.
    assert (Lim:0<=reassociated_fma_limit (length terms) (reduction_terms_norm (map term_product terms))).
    { unfold reassociated_fma_limit;destruct (length terms);[lia|].
      apply budget_ceil_nonnegative;[|lia].
      pose proof (accumulation_error_nonnegative (S n) 16777216 (2^148) _ ltac:(lia) noise_nonneg N0).
      pose proof (accumulation_error_nonnegative (2*S n-1) 16777216 (2^148) _ ltac:(lia) noise_nonneg N0);lia. }
    split;[exact Lim|split;[exact Vs|split;[exact Vc|right;exists us,uc;split;[exact Us|split;[exact Uc|]]]]].
    destruct Cc as [[E ->]|[E [Lv [c [Tc [Sc [Nc Kc]]]]]]].
    + rewrite E in LenT;cbn in LenT;destruct terms;[|discriminate].
      cbn in Us;injection Us as <-;cbn;lia.
    + destruct (length terms) as [|n] eqn:Ln;[destruct (tree_terms lanes tree);[contradiction|discriminate]|].
      pose proof (rounded_tree_error 16777216 (2^148) _ _ _ ltac:(lia) noise_nonneg Ts) as Es.
      pose proof (rounded_tree_error 16777216 (2^148) _ _ _ ltac:(lia) noise_nonneg Tc) as Ec.
      cbn [reduction_terms_sum reduction_terms_norm] in Es.
      rewrite Sc,Nc,SumT,NormT in Ec.
      replace (Z.abs 0+reduction_terms_norm (map term_product terms)) with (reduction_terms_norm (map term_product terms))
        in Es by (cbn;lia).
      pose proof (tree_budget_count_monotone c (2*S n-1) 16777216 (2^148) (reduction_terms_norm (map term_product terms))
        ltac:(lia) ltac:(lia) noise_nonneg N0).
      unfold reassociated_fma_limit.
      apply (finite_outputs_budget (2^149) _ _ (reduction_terms_sum (map term_product terms)));[lia|lia|lia].
  - (* some operand is not finite: both outputs have the same non-finite class *)
    apply floating_budget_exact;[lia|].
    rewrite <-Candidate;exact (reassociated_fma_nonfinite_equiv terms assign P tree OkIn Len Leaves Assign Fin).
Qed.

(** ** NaN class only
    [floating_result_equiv] compares a NaN output only by its class
    ([floating_is_nan]): the NaN payload and sign bit are not compared. Every
    non-NaN output, in particular [+Inf] and [-Inf], is compared bit-exactly.
    The two outputs are NaN together or not at all. *)
Corollary reassociated_fma_nan_class_only : forall (terms:list (Z*Z)) (assign:nat->nat) (P:nat) (tree:join_tree),
  (forall a b,In (a,b) terms -> fma_term_ok a b) ->
  (length terms<=2304)%nat ->
  Permutation (join_leaves tree) (seq 0 P) ->
  (forall i,(i<length terms)%nat -> (assign i<P)%nat) ->
  (floating_is_nan Binary32 (fma_chain 0 terms) <-> floating_is_nan Binary32 (reassociated_candidate assign tree terms)).
Proof.
  intros terms assign P tree Ok Len Leaves Assign.
  destruct (reassociated_fma_chains_budget terms assign P tree Ok Len Leaves Assign) as [_ [_ [_ [E|[x [y [Ex [Ey _]]]]]]]].
  - exact (floating_result_equiv_nan_class _ _ _ E).
  - pose proof (floating_finite_units_not_nan _ _ _ Ex);pose proof (floating_finite_units_not_nan _ _ _ Ey);tauto.
Qed.
