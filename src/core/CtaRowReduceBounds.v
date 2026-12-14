(** Numerical meaning of the emitted fold order (#1687).

    [fp32-reassociated-stats/v1] lets the kernel add the same leaf terms in
    another order. For finite terms and no overflow, the ordered fold and the
    emitted tree both stay within a proved distance of the exact real sum, and
    a comparison fold over words that are not NaN keeps the same maximum or
    minimum in both orders, from any seed the matcher accepts. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith.ZArith Reals.Reals Sorting.Permutation Lia Lra Psatz.
From Flocq Require Import Core.Zaux Core.Raux IEEE754.Binary.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes ExecutionOutcome FloatingBits FloatingCompute FloatingValue FloatingOps
  FloatingConversions StructuredIR.
From Kcert.Spec.machine Require Import OrderedWarpRow.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingUnits FloatingRounding FloatingComputeBridge
  FloatingApproxRounding FloatingExpInput PolicyOperations PolicySelection PolicySums.
From Kcert.Analyses.warpfold Require Import WarpFoldValues.
From Kcert.Analyses.warprow Require Import WarpRowTree.
From Kcert.Core Require Import CtaRowReduceSyntax CtaRowReducePlan CtaRowReduceValues.
Import ListNotations.
Local Open Scope R_scope.

(** ** Sums over column lists *)
Definition rr_rsum (f:nat->R) columns := fold_right (fun column total=>f column+total) 0 columns.
Lemma rr_rsum_cons : forall f x a,rr_rsum f (x::a)=f x+rr_rsum f a.
Proof. reflexivity. Qed.
Lemma rr_rsum_app : forall f a b,rr_rsum f (a++b)=rr_rsum f a+rr_rsum f b.
Proof.
  intros f a b;induction a as [|x a IH];[symmetry;apply Rplus_0_l|].
  cbn [app];rewrite !rr_rsum_cons,IH;ring.
Qed.
Lemma rr_rsum_permutation : forall f a b,Permutation a b->rr_rsum f a=rr_rsum f b.
Proof.
  intros f a b Same;induction Same;[reflexivity|rewrite !rr_rsum_cons,IHSame;reflexivity|rewrite !rr_rsum_cons;ring|].
  rewrite IHSame1;exact IHSame2.
Qed.
Lemma rr_rsum_nonneg : forall f a,(forall x,0<=f x)->0<=rr_rsum f a.
Proof. intros f a Positive;induction a as [|x a IH];[apply Rle_refl|rewrite rr_rsum_cons;pose proof (Positive x);lra]. Qed.
Lemma rr_rsum_abs : forall f a,Rabs (rr_rsum f a)<=rr_rsum (fun x=>Rabs (f x)) a.
Proof.
  intros f a;induction a as [|x a IH];[unfold rr_rsum;cbn;rewrite Rabs_R0;apply Rle_refl|].
  rewrite !rr_rsum_cons;eapply Rle_trans;[apply Rabs_triang|lra].
Qed.

(** ** Words *)
Lemma rr_decode_valid : forall w,floating_raw_valid Binary32 w->warp_fold_decode w=FloatingBinding (FloatBits Binary32 w).
Proof. intros w [Low _];unfold warp_fold_decode;rewrite (proj2 (Z.leb_le _ _) Low);reflexivity. Qed.
Lemma rr_bits_check : forall w,floating_raw_valid Binary32 w->
  runtime_binding_check Index64 (FloatingType Binary32) (FloatingBinding (FloatBits Binary32 w))=true.
Proof. intros w Valid;cbn;apply floating_raw_validb_spec;exact Valid. Qed.
Lemma rr_add_word : forall x y,policy_finite x->policy_finite y->
  warp_fold_encode (rr_compute warp_fold_add_operation [rr_word x;rr_word y])=policy_add x y.
Proof.
  intros x y X Y;unfold rr_compute,rr_word,eval_floating,warp_fold_add_operation.
  rewrite !rr_decode_valid by apply X||apply Y.
  cbn [floating_operation_check floating_operation_operands runtime_arguments_check andb].
  rewrite (rr_bits_check x (proj1 X)),(rr_bits_check y (proj1 Y));cbn [andb eval_floating_payload].
  rewrite (policy_binary_some ComputeAdd x y X Y);cbn [floating_raw_outcome bind_execution floating_operation_result].
  rewrite rr_bits_check by (apply policy_binary_valid;assumption);reflexivity.
Qed.
Definition rr_policy_fma x y z := match floating_compute_fma Binary32 NearestEven x y z with Some r=>r | None=>0%Z end.
Lemma rr_fma_word : forall x y z,policy_finite x->policy_finite y->policy_finite z->
  Rabs (fp32_word_real x*fp32_word_real y+fp32_word_real z)<=policy_overflow->
  let r:=warp_fold_encode (rr_compute (FloatFMA Binary32 NearestEven) [rr_word x;rr_word y;rr_word z]) in
  policy_finite r /\ fp32_word_real r=fp32_round (fp32_word_real x*fp32_word_real y+fp32_word_real z).
Proof.
  intros x y z X Y Z Bound r;subst r.
  destruct (floating_compute_fma_total Binary32 NearestEven x y z (proj1 X) (proj1 Y) (proj1 Z)) as [w Computed].
  pose proof (floating_compute_fma_valid _ _ _ _ _ _ Computed) as Valid.
  destruct (fp32_fma_round x y z w (proj2 X) (proj2 Y) (proj2 Z) Bound Computed) as [Finite Value].
  unfold rr_compute,rr_word,eval_floating;rewrite !rr_decode_valid by apply X||apply Y||apply Z.
  cbn [floating_operation_check floating_operation_operands repeat runtime_arguments_check andb].
  rewrite (rr_bits_check x (proj1 X)),(rr_bits_check y (proj1 Y)),(rr_bits_check z (proj1 Z));cbn [andb eval_floating_payload].
  rewrite Computed;cbn [floating_raw_outcome bind_execution floating_operation_result].
  rewrite rr_bits_check by exact Valid;cbn [warp_fold_encode];split;[split;assumption|exact Value].
Qed.

(** ** Closeness to the exact sum *)
Definition rr_growth depth := (1+fp32_u)^depth.
Lemma rr_growth_one : forall d,1<=rr_growth d.
Proof. intros;apply policy_pow_ge_one;pose proof (proj1 policy_constants_positive);lra. Qed.
Lemma rr_growth_le : forall a b,(a<=b)%nat->rr_growth a<=rr_growth b.
Proof. intros;apply policy_pow_monotone;[pose proof (proj1 policy_constants_positive);lra|assumption]. Qed.

Section Sum.
Variable value:nat->R.   (* the exact term of a column *)
Definition rr_magnitude columns := rr_rsum (fun c=>Rabs (value c)) columns.
Definition rr_error depth columns := (rr_growth depth-1)*rr_magnitude columns+rr_growth depth*(INR (List.length columns)*policy_tiny).
Definition rr_sum_close depth word columns :=
  policy_finite word /\ Rabs (fp32_word_real word-rr_rsum value columns)<=rr_error depth columns.
Definition rr_no_overflow depth columns :=
  rr_growth depth*(rr_magnitude columns+INR (List.length columns)*policy_tiny)<=policy_overflow.

Lemma rr_magnitude_nonneg : forall columns,0<=rr_magnitude columns.
Proof. intros;apply rr_rsum_nonneg;intros;apply Rabs_pos. Qed.
Lemma rr_tiny_nonneg : forall n,0<=INR n*policy_tiny.
Proof. intros;apply Rmult_le_pos;[apply pos_INR|pose proof policy_constants_positive;lra]. Qed.
Lemma rr_no_overflow_part : forall depth depth' a b,rr_no_overflow depth' (a++b)->(depth<=depth')%nat->
  rr_no_overflow depth a /\ rr_no_overflow depth b.
Proof.
  intros depth depth' a b Cap Depth;unfold rr_no_overflow,rr_magnitude in *.
  rewrite rr_rsum_app,length_app,plus_INR in Cap;fold (rr_magnitude a) (rr_magnitude b) in *.
  pose proof (rr_magnitude_nonneg a);pose proof (rr_magnitude_nonneg b).
  pose proof (rr_tiny_nonneg (List.length a));pose proof (rr_tiny_nonneg (List.length b)).
  pose proof (rr_growth_le _ _ Depth);pose proof (rr_growth_one depth).
  split;eapply Rle_trans;try exact Cap;apply Rmult_le_compat;nra.
Qed.
Lemma rr_close_weaken : forall depth depth' word columns,rr_sum_close depth word columns->(depth<=depth')%nat->
  rr_sum_close depth' word columns.
Proof.
  intros depth depth' word columns [Finite Close] Depth;split;[exact Finite|eapply Rle_trans;[exact Close|]].
  unfold rr_error;pose proof (rr_growth_le _ _ Depth);pose proof (rr_magnitude_nonneg columns).
  pose proof (rr_tiny_nonneg (List.length columns));nra.
Qed.
Lemma rr_close_size : forall depth word columns,rr_sum_close depth word columns->
  Rabs (fp32_word_real word)<=rr_growth depth*(rr_magnitude columns+INR (List.length columns)*policy_tiny).
Proof.
  intros depth word columns [_ Close];pose proof (rr_rsum_abs value columns) as Sum;fold (rr_magnitude columns) in Sum.
  replace (fp32_word_real word) with ((fp32_word_real word-rr_rsum value columns)+rr_rsum value columns) by ring.
  eapply Rle_trans;[apply Rabs_triang|unfold rr_error in Close;lra].
Qed.

Lemma rr_close_add : forall depth x y a b,rr_sum_close depth x a->rr_sum_close depth y b->rr_no_overflow depth (a++b)->
  rr_sum_close (S depth) (policy_add x y) (a++b).
Proof.
  intros depth x y a b X Y Cap.
  pose proof (rr_close_size _ _ _ X) as SX;pose proof (rr_close_size _ _ _ Y) as SY.
  destruct X as [FX CX],Y as [FY CY].
  unfold rr_no_overflow,rr_magnitude in Cap;rewrite rr_rsum_app,length_app,plus_INR in Cap;fold (rr_magnitude a) (rr_magnitude b) in Cap.
  assert (Size:Rabs (fp32_word_real x+fp32_word_real y)<=policy_overflow) by (eapply Rle_trans;[apply Rabs_triang|nra]).
  destruct (policy_add_relative x y FX FY Size) as [Finite [_ Error]];split;[exact Finite|].
  unfold rr_error,rr_magnitude;rewrite !rr_rsum_app,length_app,plus_INR;fold (rr_magnitude a) (rr_magnitude b).
  pose proof (proj1 policy_constants_positive) as U.
  pose proof (rr_rsum_abs value a) as SA;pose proof (rr_rsum_abs value b) as SB;fold (rr_magnitude a) in SA;fold (rr_magnitude b) in SB.
  set (ex:=fp32_word_real x-rr_rsum value a) in *;set (ey:=fp32_word_real y-rr_rsum value b) in *.
  assert (Sum:Rabs (fp32_word_real x+fp32_word_real y)<=Rabs ex+Rabs ey+rr_magnitude a+rr_magnitude b).
  { replace (fp32_word_real x+fp32_word_real y) with (ex+ey+(rr_rsum value a+rr_rsum value b)) by (unfold ex,ey;ring).
    eapply Rle_trans;[apply Rabs_triang|].
    pose proof (Rabs_triang ex ey);pose proof (Rabs_triang (rr_rsum value a) (rr_rsum value b));lra. }
  replace (fp32_word_real (policy_add x y)-(rr_rsum value a+rr_rsum value b)) with
    ((fp32_word_real (policy_add x y)-(fp32_word_real x+fp32_word_real y))+(ex+ey)) by (unfold ex,ey;ring).
  eapply Rle_trans;[apply Rabs_triang|].
  pose proof (Rabs_triang ex ey) as Both.
  unfold rr_error in CX,CY;change (rr_growth (S depth)) with ((1+fp32_u)*rr_growth depth).
  assert (Scaled:fp32_u*Rabs (fp32_word_real x+fp32_word_real y)<=fp32_u*(Rabs ex+Rabs ey+rr_magnitude a+rr_magnitude b))
    by (apply Rmult_le_compat_l;lra).
  assert (Grown:(1+fp32_u)*(Rabs ex+Rabs ey)<=(1+fp32_u)*(((rr_growth depth-1)*rr_magnitude a+
    rr_growth depth*(INR (List.length a)*policy_tiny))+((rr_growth depth-1)*rr_magnitude b+rr_growth depth*(INR (List.length b)*policy_tiny))))
    by (apply Rmult_le_compat_l;lra).
  lra.
Qed.

Lemma rr_close_fma : forall depth acc x y columns column,rr_sum_close depth acc columns->policy_finite x->policy_finite y->
  value column=fp32_word_real x*fp32_word_real y->rr_no_overflow depth (columns++[column])->
  rr_sum_close (S depth) (warp_fold_encode (rr_compute (FloatFMA Binary32 NearestEven) [rr_word x;rr_word y;rr_word acc]))
    (columns++[column]).
Proof.
  intros depth acc x y columns column Acc X Y Term Cap.
  pose proof (rr_close_size _ _ _ Acc) as Size;destruct Acc as [FA CA].
  unfold rr_no_overflow,rr_magnitude in Cap;rewrite rr_rsum_app,length_app,plus_INR in Cap;cbn [rr_rsum fold_right List.length INR] in Cap.
  fold (rr_magnitude columns) in Cap;rewrite Rplus_0_r in Cap.
  pose proof (proj1 policy_constants_positive) as U;pose proof (proj1 (proj2 policy_constants_positive)) as T.
  pose proof (rr_growth_one depth) as G;pose proof (Rabs_pos (value column)) as V.
  assert (Fits:Rabs (fp32_word_real x*fp32_word_real y+fp32_word_real acc)<=policy_overflow).
  { rewrite <-Term;eapply Rle_trans;[apply Rabs_triang|nra]. }
  destruct (rr_fma_word x y acc X Y FA Fits) as [Finite Rounded];split;[exact Finite|rewrite Rounded,<-Term].
  pose proof (fp32_round_error (value column+fp32_word_real acc)) as Error.
  unfold rr_error,rr_magnitude;rewrite !rr_rsum_app,length_app,plus_INR;cbn [rr_rsum fold_right List.length INR];fold (rr_magnitude columns).
  rewrite !Rplus_0_r.
  pose proof (rr_rsum_abs value columns) as SA;fold (rr_magnitude columns) in SA.
  set (e:=fp32_word_real acc-rr_rsum value columns) in *.
  assert (Sum:Rabs (value column+fp32_word_real acc)<=Rabs (value column)+Rabs e+rr_magnitude columns).
  { replace (value column+fp32_word_real acc) with (value column+(e+rr_rsum value columns)) by (unfold e;ring).
    eapply Rle_trans;[apply Rabs_triang|pose proof (Rabs_triang e (rr_rsum value columns));lra]. }
  replace (fp32_round (value column+fp32_word_real acc)-(rr_rsum value columns+value column)) with
    ((fp32_round (value column+fp32_word_real acc)-(value column+fp32_word_real acc))+e) by (unfold e;ring).
  eapply Rle_trans;[apply Rabs_triang|].
  unfold rr_error in CA;change (rr_growth (S depth)) with ((1+fp32_u)*rr_growth depth).
  assert (Scaled:fp32_u*Rabs (value column+fp32_word_real acc)<=fp32_u*(Rabs (value column)+Rabs e+rr_magnitude columns))
    by (apply Rmult_le_compat_l;lra).
  assert (Grown:(1+fp32_u)*Rabs e<=(1+fp32_u)*((rr_growth depth-1)*rr_magnitude columns+
    rr_growth depth*(INR (List.length columns)*policy_tiny))) by (apply Rmult_le_compat_l;lra).
  assert (Term1:fp32_u*Rabs (value column)<=((1+fp32_u)*rr_growth depth-1)*Rabs (value column)) by (apply Rmult_le_compat_r;nra).
  assert (Term2:policy_tiny<=(1+fp32_u)*rr_growth depth*policy_tiny).
  { assert (1<=(1+fp32_u)*rr_growth depth) by nra;nra. }
  change (Raux.bpow Zaux.radix2 (-150)) with policy_tiny in Error. lra.
Qed.
End Sum.

(** ** Sum folds *)
Definition rr_sum_opb op := match op with RrAdd _ | RrFma=>true | RrPick _ _ _=>false end.
(** The exact real term and the finiteness of one column's words. *)
Definition rr_term_real op (terms:list Z) : R := match op,terms with
  | RrAdd _,[v]=>fp32_word_real v
  | RrFma,[a;b]=>fp32_word_real a*fp32_word_real b
  | _,_=>0 end.
Definition rr_term_finite op (terms:list Z) : Prop := match op,terms with
  | RrAdd _,[v] | RrPick _ _ _,[v]=>policy_finite v
  | RrFma,[a;b]=>policy_finite a /\ policy_finite b
  | _,_=>False end.

Definition rr_value op (terms:Z->list Z) column := rr_term_real op (terms (Z.of_nat column)).

Section Merge.
Variable op:rr_fold_op.
Variable value:nat->R.

Lemma rr_add_commute : forall x y,policy_finite x->policy_finite y->Rabs (fp32_word_real x+fp32_word_real y)<=policy_overflow->
  policy_finite (policy_add y x) /\ fp32_word_real (policy_add y x)=fp32_word_real (policy_add x y).
Proof.
  intros x y X Y Bound;destruct (policy_add_relative x y X Y Bound) as [_ [Value _]].
  rewrite Rplus_comm in Bound;destruct (policy_add_relative y x Y X Bound) as [Finite [Other _]].
  split;[exact Finite|rewrite Other,Value,Rplus_comm;reflexivity].
Qed.

Lemma rr_merge_close : forall depth x y a b,rr_sum_opb op=true->
  rr_sum_close value depth x a->rr_sum_close value depth y b->rr_no_overflow value depth (a++b)->
  rr_sum_close value (S depth) (rr_merge op x y) (a++b).
Proof.
  intros depth x y a b Sum X Y Cap;pose proof (rr_close_add value depth x y a b X Y Cap) as Close.
  unfold rr_merge,rr_step;destruct op as [[|]| |];try discriminate;cbn [rr_merge_op];
    rewrite rr_add_word by (apply X||apply Y);try exact Close.
  pose proof (rr_close_size _ _ _ _ X) as SX;pose proof (rr_close_size _ _ _ _ Y) as SY.
  assert (Size:Rabs (fp32_word_real x+fp32_word_real y)<=policy_overflow).
  { unfold rr_no_overflow,rr_magnitude in Cap;rewrite rr_rsum_app,length_app,plus_INR in Cap.
    unfold rr_magnitude in SX,SY;eapply Rle_trans;[apply Rabs_triang|nra]. }
  destruct (rr_add_commute x y (proj1 X) (proj1 Y) Size) as [Finite Same];split;[exact Finite|rewrite Same;apply Close].
Qed.

Lemma rr_leaf_close : forall word column,policy_finite word->value column=fp32_word_real word->rr_sum_close value 0 word [column].
Proof.
  intros word column Finite Term;split;[exact Finite|].
  unfold rr_error,rr_growth;cbn [rr_rsum fold_right pow List.length INR];rewrite Term.
  replace (fp32_word_real word-(fp32_word_real word+0)) with 0 by ring;rewrite Rabs_R0.
  pose proof (proj1 (proj2 policy_constants_positive));lra.
Qed.

End Merge.

Section Folds.
Variable op:rr_fold_op.
Variable terms:Z->list Z.
Notation value := (rr_value op terms).

Lemma rr_step_close : forall depth acc columns column,rr_sum_opb op=true->rr_sum_close value depth acc columns->
  rr_term_finite op (terms (Z.of_nat column))->rr_no_overflow value depth (columns++[column])->
  rr_sum_close value (S depth) (rr_step op acc (terms (Z.of_nat column))) (columns++[column]).
Proof.
  intros depth acc columns column Sum Acc Finite Cap.
  revert Sum Acc Finite Cap;generalize (eq_refl (rr_value op terms column));unfold rr_value at 2.
  generalize (rr_value op terms);intros value Term Sum Acc Finite Cap.
  destruct op as [flag| |];try discriminate.
  - destruct (terms (Z.of_nat column)) as [|v [|]] eqn:Terms;try contradiction.
    assert (Leaf:rr_sum_close value depth v [column]).
    { eapply rr_close_weaken;[apply rr_leaf_close;[exact Finite|exact Term]|lia]. }
    assert (Same:rr_step (RrAdd flag) acc [v]=rr_merge (RrAdd flag) acc v) by reflexivity.
    rewrite Same;apply rr_merge_close;try reflexivity;assumption.
  - destruct (terms (Z.of_nat column)) as [|a [|b [|]]] eqn:Terms;try contradiction;destruct Finite as [A B].
    apply rr_close_fma;assumption.
Qed.

Lemma rr_fold_close : forall more depth acc columns,rr_sum_opb op=true->rr_sum_close value depth acc columns->
  (forall column,In column more->rr_term_finite op (terms (Z.of_nat column)))->
  rr_no_overflow value (depth+List.length more) (columns++more)->
  rr_sum_close value (depth+List.length more)
    (fold_left (fun acc column=>rr_step op acc (terms (Z.of_nat column))) more acc) (columns++more).
Proof.
  intros more;induction more as [|column more IH];intros depth acc columns Sum Acc Finite Cap;cbn [fold_left List.length] in *.
  - rewrite app_nil_r,Nat.add_0_r;exact Acc.
  - replace (columns++column::more)%list with ((columns++[column])++more)%list in * by (rewrite <-app_assoc;reflexivity).
    replace (depth+S (List.length more))%nat with (S depth+List.length more)%nat in * by lia.
    apply IH;[exact Sum| |intros;apply Finite;right;assumption|exact Cap].
    apply rr_step_close;[exact Sum|exact Acc|apply Finite;left;reflexivity|].
    exact (proj1 (rr_no_overflow_part value depth _ _ _ Cap ltac:(lia))).
Qed.

Lemma rr_zero_close : rr_sum_close value 0 0%Z [].
Proof.
  destruct policy_zero_finite as [Finite Zero];split;[exact Finite|rewrite Zero].
  unfold rr_error;cbn;rewrite Rminus_diag,Rabs_R0;lra.
Qed.

(** The columns below a tree node. *)
Fixpoint rr_cover level j := match level with
  | O=>[j] | S earlier=>(rr_cover earlier j++rr_cover earlier (j+warp_row_offset 5 earlier)%nat)%list end.
Lemma rr_cover_root : Permutation (rr_cover 5 0) (seq 0 32).
Proof.
  apply NoDup_Permutation;[|apply seq_NoDup|].
  - vm_compute;repeat (constructor;[cbn [In];intros Member;repeat (destruct Member as [Member|Member];[discriminate Member|]);exact Member|]);constructor.
  - intros x;split;intros Member.
    + apply in_seq;assert (All:forallb (fun y=>Nat.ltb y 32) (rr_cover 5 0)=true) by (vm_compute;reflexivity).
      rewrite forallb_forall in All;pose proof (All _ Member) as Bound;apply Nat.ltb_lt in Bound;lia.
    + assert (All:forallb (fun y=>existsb (Nat.eqb y) (rr_cover 5 0)) (seq 0 32)=true) by (vm_compute;reflexivity).
      rewrite forallb_forall in All;pose proof (All _ Member) as Found;apply existsb_exists in Found as [y [In Same]].
      apply Nat.eqb_eq in Same;subst;exact In.
Qed.

Lemma rr_node_close : forall depth (leaves:nat->Z) (parts:nat->list nat),rr_sum_opb op=true->
  forall level j,(forall lane,In lane (rr_cover level j)->rr_no_overflow value depth (parts lane)->rr_sum_close value depth (leaves lane) (parts lane))->
  rr_no_overflow value (depth+level) (flat_map parts (rr_cover level j))->
  rr_sum_close value (depth+level) (warp_row_node_value 5 (rr_merge op) leaves level j) (flat_map parts (rr_cover level j)).
Proof.
  intros depth leaves parts Sum level;induction level as [|level IH];intros j Leaves Cap;cbn [rr_cover warp_row_node_value] in *.
  - cbn [flat_map] in *;rewrite app_nil_r,Nat.add_0_r in *;apply Leaves;[left;reflexivity|exact Cap].
  - rewrite flat_map_app in *;replace (depth+S level)%nat with (S (depth+level)) in * by lia.
    destruct (rr_no_overflow_part value (depth+level) _ _ _ Cap ltac:(lia)) as [Left Right].
    apply rr_merge_close;[exact Sum|apply IH;[intros;apply Leaves;[apply in_or_app;left|];assumption|exact Left]
      |apply IH;[intros;apply Leaves;[apply in_or_app;right|];assumption|exact Right]|].
    pose proof (rr_no_overflow_part value (depth+level) (S (depth+level)) _ [] ltac:(rewrite app_nil_r;exact Cap) ltac:(lia)) as [Whole _].
    exact Whole.
Qed.

Lemma rr_merges_close : forall (roots:nat->Z) (parts:nat->list nat) more depth acc columns,rr_sum_opb op=true->
  rr_sum_close value depth acc columns->
  (forall warp,In warp more->rr_no_overflow value depth (parts warp)->rr_sum_close value depth (roots warp) (parts warp))->
  rr_no_overflow value (depth+List.length more) (columns++flat_map parts more)->
  rr_sum_close value (depth+List.length more) (fold_left (fun acc warp=>rr_merge op acc (roots warp)) more acc)
    (columns++flat_map parts more).
Proof.
  intros roots parts more;induction more as [|warp more IH];intros depth acc columns Sum Acc Roots Cap;cbn [fold_left flat_map List.length] in *.
  - rewrite app_nil_r,Nat.add_0_r;exact Acc.
  - rewrite app_assoc in *;replace (depth+S (List.length more))%nat with (S depth+List.length more)%nat in * by lia.
    destruct (rr_no_overflow_part value depth _ _ _ Cap ltac:(lia)) as [Head _].
    apply IH;[exact Sum| | |exact Cap].
    + apply rr_merge_close;try assumption;apply Roots;[left;reflexivity|].
      exact (proj2 (rr_no_overflow_part value depth depth _ _ Head (le_n _))).
    + intros other Member Fits;eapply rr_close_weaken;[apply Roots;[right;exact Member|]|lia].
      exact (proj1 (rr_no_overflow_part value depth (S depth) _ [] ltac:(rewrite app_nil_r;exact Fits) ltac:(lia))).
Qed.
End Folds.

(** The additions between a column and the row result. *)
Definition rr_tree_depth columns warps vector := (vector*rr_chunk_count columns (32*warps) vector 0+5+(warps-1))%nat.

Lemma rr_thread_columns_length : forall columns threads vector thread,
  (List.length (rr_thread_columns columns threads vector thread)<=vector*rr_chunk_count columns threads vector 0)%nat.
Proof.
  intros columns threads vector thread;unfold rr_thread_columns.
  assert (Length:forall chunks,List.length (flat_map (fun chunk=>map (fun lane=>(chunk*(vector*threads)+thread*vector+lane)%nat) (seq 0 vector)) chunks)=
    (List.length chunks*vector)%nat) by (induction chunks as [|c rest IH];cbn;[reflexivity|rewrite length_app,length_map,length_seq,IH;reflexivity]).
  rewrite Length,length_seq,Nat.mul_comm;apply Nat.mul_le_mono_l;unfold rr_chunk_count;apply Nat.Div0.div_le_mono;lia.
Qed.

(** Both orders approximate the same exact sum. *)
Theorem rr_ordered_fold_error : forall columns op terms,rr_sum_opb op=true->
  (forall column,(column<columns)%nat->rr_term_finite op (terms (Z.of_nat column)))->
  let value:=rr_value op terms in
  rr_no_overflow value columns (seq 0 columns)->
  rr_sum_close value columns (rr_ordered_fold columns op 0 terms) (seq 0 columns).
Proof.
  intros columns op terms Sum Finite value Cap.
  pose proof (rr_fold_close op terms (seq 0 columns) 0 0%Z [] Sum (rr_zero_close op terms)) as Close.
  cbn [app] in Close;rewrite length_seq in Close;cbn [Nat.add] in Close;apply Close;[|exact Cap].
  intros column Member;apply in_seq in Member;apply Finite;lia.
Qed.

Lemma rr_close_permutation : forall value depth word a b,Permutation a b->rr_sum_close value depth word a->rr_sum_close value depth word b.
Proof.
  intros value depth word a b Same [Finite Close];split;[exact Finite|].
  unfold rr_error,rr_magnitude in *;rewrite <-(rr_rsum_permutation _ _ _ Same),<-(rr_rsum_permutation _ _ _ Same),<-(Permutation_length Same);exact Close.
Qed.
Lemma rr_no_overflow_permutation : forall value depth a b,Permutation a b->rr_no_overflow value depth b->rr_no_overflow value depth a.
Proof.
  intros value depth a b Same Cap;unfold rr_no_overflow,rr_magnitude in *.
  rewrite (rr_rsum_permutation _ _ _ Same),(Permutation_length Same);exact Cap.
Qed.
Lemma rr_warp_lanes : forall warps,Permutation (flat_map (fun warp=>map (fun lane=>(32*warp+lane)%nat) (rr_cover 5 0)) (seq 0 warps)) (seq 0 (32*warps)).
Proof.
  intros warps;rewrite (Nat.mul_comm 32),(rr_seq_chunks warps 32) by lia.
  apply Permutation_flat_map_ext||idtac.
  induction (seq 0 warps) as [|warp rest IH];cbn [flat_map];[constructor|].
  apply Permutation_app;[|exact IH].
  replace (map (fun lane=>(warp*32+lane)%nat) (seq 0 32)) with (map (fun lane=>(32*warp+lane)%nat) (seq 0 32))
    by (apply map_ext;intros;lia).
  apply Permutation_map,rr_cover_root.
Qed.

Theorem rr_tree_fold_error : forall columns warps vector op terms,rr_sum_opb op=true->
  (0<vector)%nat->(0<warps)%nat->(columns mod vector=0)%nat->
  (forall column,(column<columns)%nat->rr_term_finite op (terms (Z.of_nat column)))->
  let value:=rr_value op terms in
  let depth:=rr_tree_depth columns warps vector in
  rr_no_overflow value depth (seq 0 columns)->
  rr_sum_close value depth (rr_tree_fold columns warps vector op 0 terms) (seq 0 columns).
Proof.
  intros columns warps vector op terms Sum V W Whole Finite value depth Cap.
  set (threads:=(32*warps)%nat).
  set (cells:=(vector*rr_chunk_count columns threads vector 0)%nat).
  set (lanes:=fun warp=>map (fun lane=>(32*warp+lane)%nat) (rr_cover 5 0)).
  set (parts:=fun warp=>flat_map (fun lane=>rr_thread_columns columns threads vector (32*warp+lane)) (rr_cover 5 0)).
  assert (All:Permutation (parts 0%nat++flat_map parts (seq 1 (warps-1))) (seq 0 columns)).
  { change (parts 0%nat++flat_map parts (seq 1 (warps-1)))%list with (flat_map parts (0%nat::seq 1 (warps-1))).
    replace (0%nat::seq 1 (warps-1)) with (seq 0 warps) by (destruct warps as [|w];[lia|cbn;rewrite Nat.sub_0_r;reflexivity]).
    eapply Permutation_trans;[|apply (rr_thread_columns_partition columns threads vector);[exact V|unfold threads;lia|exact Whole]].
    replace (flat_map parts (seq 0 warps)) with (flat_map (rr_thread_columns columns threads vector) (flat_map lanes (seq 0 warps))).
    - apply Permutation_flat_map,rr_warp_lanes.
    - unfold parts,lanes;generalize (seq 0 warps);intros values;induction values as [|warp rest IH];cbn [flat_map];[reflexivity|].
      rewrite flat_map_app,IH;f_equal;rewrite !flat_map_concat_map,map_map;reflexivity. }
  assert (Roots:forall warp,rr_no_overflow value (cells+5) (parts warp)->
    rr_sum_close value (cells+5) (rr_warp_root columns threads vector op 0 terms warp) (parts warp)).
  { intros warp Fits;unfold rr_warp_root,warp_row_root;apply rr_node_close;[exact Sum| |exact Fits].
    intros lane _ Part;pose proof (rr_thread_columns_length columns threads vector (32*warp+lane)) as Length;fold cells in Length.
    eapply rr_close_weaken;[|exact Length].
    pose proof (rr_fold_close op terms (rr_thread_columns columns threads vector (32*warp+lane)) 0 0%Z [] Sum (rr_zero_close op terms)) as Close.
    cbn [app Nat.add] in Close;apply Close.
    - intros column Member;apply rr_thread_columns_member in Member as [Bound _];[apply Finite;exact Bound|exact V|unfold threads;lia|exact Whole].
    - exact (proj1 (rr_no_overflow_part value _ cells _ [] ltac:(rewrite app_nil_r;exact Part) Length)). }
  apply (rr_close_permutation _ _ _ _ _ All);apply (rr_no_overflow_permutation _ _ _ _ All) in Cap.
  unfold rr_tree_fold;fold threads.
  assert (Depth:depth=(cells+5+List.length (seq 1 (warps-1)))%nat) by (rewrite length_seq;reflexivity).
  rewrite Depth in *;apply rr_merges_close;[exact Sum| |intros;apply Roots;assumption|exact Cap].
  apply Roots;exact (proj1 (rr_no_overflow_part value (cells+5) _ _ _ Cap ltac:(lia))).
Qed.

(** The distance between the kernel's fold and the source fold. *)
Theorem rr_reassociation_error : forall columns warps vector op terms,rr_sum_opb op=true->
  (0<vector)%nat->(0<warps)%nat->(columns mod vector=0)%nat->
  (forall column,(column<columns)%nat->rr_term_finite op (terms (Z.of_nat column)))->
  let value:=rr_value op terms in
  let depth:=rr_tree_depth columns warps vector in
  rr_no_overflow value (Nat.max depth columns) (seq 0 columns)->
  let source:=rr_ordered_fold columns op 0 terms in let kernel:=rr_tree_fold columns warps vector op 0 terms in
  policy_finite source /\ policy_finite kernel /\
  Rabs (fp32_word_real kernel-fp32_word_real source)<=
    rr_error value depth (seq 0 columns)+rr_error value columns (seq 0 columns).
Proof.
  intros columns warps vector op terms Sum V W Whole Finite value depth Cap source kernel.
  assert (Less:forall d,(d<=Nat.max depth columns)%nat->rr_no_overflow value d (seq 0 columns)).
  { intros d Bound;exact (proj1 (rr_no_overflow_part value d _ _ [] ltac:(rewrite app_nil_r;exact Cap) Bound)). }
  destruct (rr_ordered_fold_error columns op terms Sum Finite (Less columns ltac:(lia))) as [FS CS].
  destruct (rr_tree_fold_error columns warps vector op terms Sum V W Whole Finite (Less depth ltac:(lia))) as [FK CK].
  split;[exact FS|split;[exact FK|]].
  fold source in CS;fold kernel in CK;fold value in CS,CK;fold depth in CK.
  replace (fp32_word_real kernel-fp32_word_real source) with
    ((fp32_word_real kernel-rr_rsum value (seq 0 columns))-(fp32_word_real source-rr_rsum value (seq 0 columns))) by ring.
  eapply Rle_trans;[apply Rabs_triang|rewrite Rabs_Ropp;lra].
Qed.

(** ** Comparison folds *)
Definition rr_extreme (larger:bool) (r:R) (values:list R) :=
  In r values /\ forall x,In x values->if larger then x<=r else r<=x.
Lemma rr_extreme_unique : forall larger a b values values',(forall x,In x values<->In x values')->
  rr_extreme larger a values->rr_extreme larger b values'->a=b.
Proof.
  intros larger a b values values' Same [InA TopA] [InB TopB].
  pose proof (TopA b (proj2 (Same b) InB));pose proof (TopB a (proj1 (Same a) InA));destruct larger;lra.
Qed.

(** Words that are not NaN, ordered by a real rank beyond every finite word at
    the infinities. *)
Definition rr_infinity (negative:bool) : Z := if negative then 4286578688 else 2139095040.
Definition rr_infinite word := exists negative,word=rr_infinity negative.
Definition rr_ordered word := policy_finite word \/ rr_infinite word.
Definition rr_rank word : R :=
  if Z.eqb word (rr_infinity false) then bpow radix2 128 else if Z.eqb word (rr_infinity true) then -bpow radix2 128 else fp32_word_real word.
(** The same value: equal reals, or the same infinity. *)
Definition rr_same_value a b := (policy_finite a /\ policy_finite b /\ fp32_word_real a=fp32_word_real b) \/ (a=b /\ rr_infinite a).

Lemma rr_infinity_decode : forall negative,floating_compute_decode Binary32 (rr_infinity negative)=SpecFloat.S754_infinity negative.
Proof. intros [];vm_compute;reflexivity. Qed.
Lemma rr_infinity_not_finite : forall negative,~policy_finite (rr_infinity negative).
Proof.
  intros negative [_ Finite];pose proof (compute_decode_finite Binary32 (rr_infinity negative)) as Decoded.
  rewrite rr_infinity_decode,Finite in Decoded;discriminate.
Qed.
Lemma rr_ordered_valid : forall word,rr_ordered word->floating_raw_valid Binary32 word.
Proof. intros word [Finite|[[] ->]];[apply Finite| |];apply floating_raw_validb_spec;vm_compute;reflexivity. Qed.
Lemma rr_rank_finite : forall word,policy_finite word->rr_rank word=fp32_word_real word /\ -bpow radix2 128<rr_rank word<bpow radix2 128.
Proof.
  intros word Finite;assert (Rank:rr_rank word=fp32_word_real word).
  { unfold rr_rank;destruct (Z.eqb_spec word (rr_infinity false)) as [->|_];[destruct (rr_infinity_not_finite _ Finite)|].
    destruct (Z.eqb_spec word (rr_infinity true)) as [->|_];[destruct (rr_infinity_not_finite _ Finite)|reflexivity]. }
  split;[exact Rank|rewrite Rank;apply Rabs_lt_inv].
  exact (Binary.abs_B2R_lt_emax _ _ (reference_from_bits Binary32 word)).
Qed.
Lemma rr_rank_infinity : forall negative,rr_rank (rr_infinity negative)=if negative then -bpow radix2 128 else bpow radix2 128.
Proof. intros [];reflexivity. Qed.
Lemma rr_rank_bounds : forall word,rr_ordered word->-bpow radix2 128<=rr_rank word<=bpow radix2 128.
Proof.
  intros word [Finite|[negative ->]];[pose proof (proj2 (rr_rank_finite word Finite));lra|].
  rewrite rr_rank_infinity;pose proof (bpow_gt_0 radix2 128);destruct negative;lra.
Qed.
Lemma rr_rank_same : forall a b,rr_ordered a->rr_ordered b->rr_rank a=rr_rank b->rr_same_value a b.
Proof.
  intros a b A B Same;pose proof (bpow_gt_0 radix2 128).
  destruct A as [A|[na ->]],B as [B|[nb ->]];rewrite ?rr_rank_infinity in Same.
  - left;rewrite (proj1 (rr_rank_finite a A)),(proj1 (rr_rank_finite b B)) in Same;auto.
  - pose proof (proj2 (rr_rank_finite a A));destruct nb;lra.
  - pose proof (proj2 (rr_rank_finite b B));destruct na;lra.
  - right;destruct na,nb;try lra;(split;[reflexivity|eexists;reflexivity]).
Qed.
Lemma rr_rank_of_infinity : forall word negative,rr_ordered word->rr_rank word=rr_rank (rr_infinity negative)->word=rr_infinity negative.
Proof.
  intros word negative Ordered Same;destruct (rr_rank_same _ _ Ordered (or_intror (ex_intro _ negative eq_refl)) Same) as [[_ [Bad _]]|[Equal _]];
    [destruct (rr_infinity_not_finite _ Bad)|exact Equal].
Qed.

(** Comparisons of these words compare their ranks. *)
Lemma rr_compare_rank : forall predicate x y,rr_ordered x->rr_ordered y->
  policy_compare predicate x y=floating_compare_result predicate (Some (Raux.Rcompare (rr_rank x) (rr_rank y))).
Proof.
  intros predicate x y X Y;pose proof (bpow_gt_0 radix2 128) as Big.
  destruct X as [X|[nx ->]],Y as [Y|[ny ->]].
  1:{ rewrite (proj1 (rr_rank_finite x X)),(proj1 (rr_rank_finite y Y));apply policy_compare_finite;assumption. }
  all:unfold policy_compare,floating_compute_compare.
  all:rewrite ?(proj2 (floating_raw_validb_spec _ _) (proj1 X)),?(proj2 (floating_raw_validb_spec _ _) (proj1 Y)).
  all:rewrite ?(proj2 (floating_raw_validb_spec _ _) (rr_ordered_valid _ (or_intror (ex_intro _ nx eq_refl)))).
  all:rewrite ?(proj2 (floating_raw_validb_spec _ _) (rr_ordered_valid _ (or_intror (ex_intro _ ny eq_refl)))).
  all:cbn [andb];rewrite ?rr_infinity_decode,?rr_rank_infinity.
  - pose proof (proj2 (rr_rank_finite x X)).
    destruct ny;[rewrite Raux.Rcompare_Gt by lra|rewrite Raux.Rcompare_Lt by lra];
      destruct (policy_decode_finite x X) as [[s ->]|[s [m [e ->]]]];reflexivity.
  - pose proof (proj2 (rr_rank_finite y Y)).
    destruct nx;[rewrite Raux.Rcompare_Lt by lra|rewrite Raux.Rcompare_Gt by lra];
      destruct (policy_decode_finite y Y) as [[s ->]|[s [m [e ->]]]];reflexivity.
  - destruct nx,ny;first [rewrite Raux.Rcompare_Eq by reflexivity|rewrite Raux.Rcompare_Lt by lra|rewrite Raux.Rcompare_Gt by lra];reflexivity.
Qed.

(** Every word that is not a NaN is ordered, so every accepted pick seed is. *)
Lemma rr_not_nan_ordered : forall word,(0<=word<2^32)%Z->(Z.land word 2147483647<=2139095040)%Z->rr_ordered word.
Proof.
  intros word Range Magnitude;change 2147483647%Z with (Z.ones 31) in Magnitude;rewrite Z.land_ones in Magnitude by lia.
  pose proof (Z.div_mod word (2^31) ltac:(lia)) as Split;pose proof (Z.mod_pos_bound word (2^31) ltac:(lia)) as Low.
  assert (Sign:(word/2^31=0 \/ word/2^31=1)%Z)
    by (assert (0<=word/2^31<2)%Z by (split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]);lia).
  destruct (Z.eq_dec (word mod 2^31) 2139095040) as [Infinite|Below].
  { right;destruct Sign as [Sign|Sign];rewrite Sign,Infinite in Split;[exists false|exists true];cbn;lia. }
  left;split;[unfold floating_raw_valid;change (0<=word<2^32)%Z;exact Range|].
  rewrite <-compute_decode_finite,compute_decode_fields;cbv zeta.
  pose proof (floating_unpack_valid Binary32 word) as [_ Fraction].
  assert (Exponent:(floating_exponent (floating_unpack Binary32 word)<255)%Z).
  { change ((word/2^23) mod 2^8<255)%Z.
    assert (Fields:((word/2^23) mod 2^8=(word mod 2^31)/2^23)%Z).
    { change (2^31)%Z with (2^23*2^8)%Z;rewrite Z.rem_mul_r by lia.
      rewrite (Z.mul_comm (2^23) ((word/2^23) mod 2^8)),Z.div_add by lia.
      rewrite (Z.div_small (word mod 2^23)) by (apply Z.mod_pos_bound;lia);reflexivity. }
    rewrite Fields;apply Z.div_lt_upper_bound;lia. }
  change (floating_exponent_capacity Binary32-1)%Z with 255%Z.
  rewrite (proj2 (Z.eqb_neq (floating_exponent (floating_unpack Binary32 word)) 255) ltac:(lia)).
  destruct (Z.eqb _ 0);[destruct (floating_fraction (floating_unpack Binary32 word));try reflexivity;lia|].
  change (floating_fraction_capacity Binary32) with 8388608%Z.
  destruct (8388608+floating_fraction (floating_unpack Binary32 word))%Z eqn:Mantissa;[lia|reflexivity|lia].
Qed.
Lemma rr_pick_seed_ordered : forall predicate value_first value_on_true seed,
  rr_seedb (RrPick predicate value_first value_on_true) seed=true->rr_ordered seed.
Proof.
  intros predicate value_first value_on_true seed Seed;cbn [rr_seedb] in Seed.
  repeat rewrite andb_true_iff in Seed;destruct Seed as [[Low High] Magnitude].
  apply Z.leb_le in Low,Magnitude;apply Z.ltb_lt in High;apply rr_not_nan_ordered;[split;assumption|exact Magnitude].
Qed.

Definition rr_word_extreme larger word values := rr_ordered word /\ rr_extreme larger (rr_rank word) values.

Lemma rr_compare_word : forall predicate x y,rr_ordered x->rr_ordered y->
  rr_compute (FloatCompare Binary32 predicate) [rr_word x;rr_word y]=
  ScalarBinding (Bits (Integer W1) (if policy_compare predicate x y then 1 else 0)).
Proof.
  intros predicate x y X Y;unfold rr_compute,rr_word,eval_floating.
  apply rr_ordered_valid in X,Y;rewrite !rr_decode_valid by assumption.
  cbn [floating_operation_check floating_operation_operands runtime_arguments_check andb].
  rewrite (rr_bits_check x X),(rr_bits_check y Y);cbn [andb eval_floating_payload].
  unfold policy_compare,floating_compute_compare.
  rewrite (proj2 (floating_raw_validb_spec _ _) X),(proj2 (floating_raw_validb_spec _ _) Y);cbn [andb].
  destruct (floating_compare_result _ _);reflexivity.
Qed.
Lemma rr_select_word : forall (flag:bool) x y,rr_ordered x->rr_ordered y->
  warp_fold_encode (rr_compute (FloatSelect Binary32) [ScalarBinding (Bits (Integer W1) (if flag then 1 else 0));rr_word x;rr_word y])=
  if flag then x else y.
Proof.
  intros flag x y X Y;unfold rr_compute,rr_word,eval_floating;apply rr_ordered_valid in X,Y;rewrite !rr_decode_valid by assumption.
  cbn [floating_operation_check floating_operation_operands runtime_arguments_check andb].
  rewrite (rr_bits_check x X),(rr_bits_check y Y).
  destruct flag;cbn -[runtime_binding_check];rewrite ?(rr_bits_check x X),?(rr_bits_check y Y);reflexivity.
Qed.

Lemma rr_pick_word : forall predicate value_first value_on_true larger a b A B,
  rr_pick_keeps_larger predicate value_first value_on_true=Some larger->
  rr_word_extreme larger a A->rr_word_extreme larger b B->
  rr_word_extreme larger (rr_step (RrPick predicate value_first value_on_true) a [b]) (A++B).
Proof.
  intros predicate value_first value_on_true larger a b A B Pick [FA [InA TopA]] [FB [InB TopB]].
  assert (Value:exists flag:bool,rr_step (RrPick predicate value_first value_on_true) a [b]=(if flag then a else b) /\
    if flag then (if larger then rr_rank b<=rr_rank a else rr_rank a<=rr_rank b)
    else (if larger then rr_rank a<=rr_rank b else rr_rank b<=rr_rank a)).
  { unfold rr_step;destruct value_first;rewrite rr_compare_word by assumption;
      destruct value_on_true;rewrite rr_select_word by assumption;
      rewrite rr_compare_rank by assumption;
      (destruct predicate;cbn -[rr_rank] in Pick;try discriminate;injection Pick as <-;
       match goal with |- context [Raux.Rcompare ?x ?y] => destruct (Raux.Rcompare_spec x y) end;cbn;
       (exists true;split;[reflexivity|lra]) || (exists false;split;[reflexivity|lra])). }
  destruct Value as [flag [-> Order]];destruct flag;(split;[assumption|]);split;try (apply in_or_app;tauto);
    intros x Member;apply in_app_or in Member as [Member|Member];
    [pose proof (TopA x Member)|pose proof (TopB x Member)|pose proof (TopA x Member)|pose proof (TopB x Member)];destruct larger;lra.
Qed.

Definition rr_term_ordered (terms:list Z) : Prop := match terms with [v]=>rr_ordered v | _=>False end.

Section Picks.
Variables (predicate:floating_predicate) (value_first value_on_true larger:bool).
Let op := RrPick predicate value_first value_on_true.
Hypothesis Pick:rr_pick_keeps_larger predicate value_first value_on_true=Some larger.
Variable terms:Z->list Z.
Let value column := rr_rank (hd 0%Z (terms (Z.of_nat column))).

Lemma rr_pick_fold : forall more acc values,rr_word_extreme larger acc values->
  (forall column,In column more->rr_term_ordered (terms (Z.of_nat column)))->
  rr_word_extreme larger (fold_left (fun acc column=>rr_step op acc (terms (Z.of_nat column))) more acc) (values++map value more).
Proof.
  intros more;induction more as [|column more IH];intros acc values Acc Finite;cbn [fold_left map];[rewrite app_nil_r;exact Acc|].
  replace (values++value column::map value more)%list with ((values++[value column])++map value more)%list by (rewrite <-app_assoc;reflexivity).
  apply IH;[|intros;apply Finite;right;assumption].
  pose proof (Finite column (or_introl eq_refl)) as Term;unfold value.
  destruct (terms (Z.of_nat column)) as [|v [|]];try contradiction;cbn [hd].
  apply rr_pick_word with (larger:=larger);[exact Pick|exact Acc|].
  split;[exact Term|split;[left;reflexivity|intros x [<-|[]];destruct larger;lra]].
Qed.

Lemma rr_pick_node : forall (leaves:nat->Z) (parts:nat->list R),(forall lane,rr_word_extreme larger (leaves lane) (parts lane))->
  forall level j,rr_word_extreme larger (warp_row_node_value 5 (rr_merge op) leaves level j) (flat_map parts (rr_cover level j)).
Proof.
  intros leaves parts Leaves level;induction level as [|level IH];intros j;cbn [warp_row_node_value rr_cover].
  - cbn [flat_map];rewrite app_nil_r;apply Leaves.
  - rewrite flat_map_app;apply rr_pick_word;[exact Pick|apply IH|apply IH].
Qed.
Lemma rr_pick_merges : forall (roots:nat->Z) (parts:nat->list R),(forall warp,rr_word_extreme larger (roots warp) (parts warp))->
  forall more acc values,rr_word_extreme larger acc values->
  rr_word_extreme larger (fold_left (fun acc warp=>rr_merge op acc (roots warp)) more acc) (values++flat_map parts more).
Proof.
  intros roots parts Roots more;induction more as [|warp more IH];intros acc values Acc;cbn [fold_left flat_map];[rewrite app_nil_r;exact Acc|].
  rewrite app_assoc;apply IH,rr_pick_word;[exact Pick|exact Acc|apply Roots].
Qed.

(** A maximum or minimum over words that are not NaN has the same value in both
    orders, from every accepted seed. It is the extreme of the seed and the terms. *)
Theorem rr_pick_order_free : forall columns warps vector seed,
  (0<vector)%nat->(0<warps)%nat->(columns mod vector=0)%nat->rr_seedb op seed=true->
  (forall column,(column<columns)%nat->rr_term_ordered (terms (Z.of_nat column)))->
  let source:=rr_ordered_fold columns op seed terms in let kernel:=rr_tree_fold columns warps vector op seed terms in
  rr_ordered source /\ rr_ordered kernel /\ rr_rank kernel=rr_rank source /\
  rr_extreme larger (rr_rank source) (rr_rank seed::map value (seq 0 columns)).
Proof.
  intros columns warps vector seed V W Whole Accepted Finite source kernel.
  pose proof (rr_pick_seed_ordered _ _ _ _ Accepted) as Seed.
  assert (Start:rr_word_extreme larger seed [rr_rank seed])
    by (split;[exact Seed|split;[left;reflexivity|intros x [<-|[]];destruct larger;lra]]).
  set (threads:=(32*warps)%nat) in *.
  pose proof (rr_pick_fold (seq 0 columns) seed _ Start ltac:(intros c Member;apply in_seq in Member;apply Finite;lia)) as Source.
  set (leaf:=fun thread=>([rr_rank seed]++map value (rr_thread_columns columns threads vector thread))%list).
  assert (Leaves:forall thread,rr_word_extreme larger (rr_thread_partial columns threads vector op seed terms thread) (leaf thread)).
  { intros thread;apply rr_pick_fold;[exact Start|intros c Member].
    apply rr_thread_columns_member in Member as [Bound _];[apply Finite;exact Bound|exact V|unfold threads;lia|exact Whole]. }
  set (parts:=fun warp=>flat_map (fun lane=>leaf (32*warp+lane)%nat) (rr_cover 5 0)).
  assert (Roots:forall warp,rr_word_extreme larger (rr_warp_root columns threads vector op seed terms warp) (parts warp))
    by (intros warp;apply rr_pick_node;intros lane;apply Leaves).
  pose proof (rr_pick_merges _ parts Roots (seq 1 (warps-1)) _ _ (Roots 0%nat)) as Kernel.
  change (rr_word_extreme larger kernel (parts 0%nat++flat_map parts (seq 1 (warps-1)))) in Kernel.
  change (rr_word_extreme larger source (rr_rank seed::map value (seq 0 columns))) in Source.
  split;[apply Source|split;[apply Kernel|split;[|apply Source]]].
  apply (rr_extreme_unique larger _ _ (parts 0%nat++flat_map parts (seq 1 (warps-1))) (rr_rank seed::map value (seq 0 columns)));
    [|apply Kernel|apply Source].
  change (parts 0%nat++flat_map parts (seq 1 (warps-1)))%list with (flat_map parts (0%nat::seq 1 (warps-1))).
  replace (0%nat::seq 1 (warps-1)) with (seq 0 warps) by (destruct warps as [|w];[lia|cbn;rewrite Nat.sub_0_r;reflexivity]).
  intros x;split.
  - intros Member;apply in_flat_map in Member as [warp [_ Member]];apply in_flat_map in Member as [lane [_ Member]].
    destruct Member as [<-|Member];[left;reflexivity|right].
    apply in_map_iff in Member as [c [<- Member]];apply in_map.
    apply rr_thread_columns_member in Member as [Bound _];[apply in_seq;lia|exact V|unfold threads;lia|exact Whole].
  - intros Member.
    assert (Thread:exists thread,(thread<threads)%nat /\ In x (leaf thread)).
    { destruct Member as [<-|Member];[exists 0%nat;split;[unfold threads;lia|left;reflexivity]|].
      apply in_map_iff in Member as [c [<- Member]].
      apply (Permutation_in c (Permutation_sym (rr_thread_columns_partition columns threads vector V ltac:(unfold threads;lia) Whole))) in Member.
      apply in_flat_map in Member as [thread [Bound Member]];apply in_seq in Bound.
      exists thread;split;[lia|right;apply in_map;exact Member]. }
    destruct Thread as [thread [Bound Inside]].
    apply in_flat_map;exists (thread/32)%nat;split;[apply in_seq;split;[lia|apply Nat.Div0.div_lt_upper_bound;exact Bound]|].
    apply in_flat_map;exists (thread mod 32)%nat;split.
    + apply (Permutation_in _ (Permutation_sym rr_cover_root)),in_seq;pose proof (Nat.mod_upper_bound thread 32);lia.
    + rewrite <-(Nat.div_mod_eq thread 32);exact Inside.
Qed.

(** Finite terms: the seed that never wins ([-inf] for a maximum, [+inf] for a
    minimum) and every finite seed give a finite result once there is a column.
    The other infinity is the result itself. *)
Theorem rr_pick_result : forall columns warps vector seed,
  (0<vector)%nat->(0<warps)%nat->(columns mod vector=0)%nat->rr_seedb op seed=true->
  (forall column,(column<columns)%nat->rr_term_ordered (terms (Z.of_nat column)))->
  let source:=rr_ordered_fold columns op seed terms in let kernel:=rr_tree_fold columns warps vector op seed terms in
  rr_same_value kernel source /\
  (seed=rr_infinity (negb larger)->source=seed /\ kernel=seed) /\
  ((forall column,(column<columns)%nat->rr_term_finite op (terms (Z.of_nat column)))->
    policy_finite seed \/ (seed=rr_infinity larger /\ (0<columns)%nat)->policy_finite source /\ policy_finite kernel).
Proof.
  intros columns warps vector seed V W Whole Accepted Ordered source kernel.
  destruct (rr_pick_order_free columns warps vector seed V W Whole Accepted Ordered) as [S [K [Same [Member Top]]]].
  fold source in S,Same,Member,Top;fold kernel in K,Same.
  pose proof (rr_rank_same _ _ K S Same) as Value;pose proof (bpow_gt_0 radix2 128) as Big.
  split;[exact Value|split].
  - intros ->;pose proof (Top _ (or_introl eq_refl)) as Above;pose proof (rr_rank_bounds _ S) as Bound.
    assert (Reached:rr_rank source=rr_rank (rr_infinity (negb larger)))
      by (rewrite rr_rank_infinity in *;destruct larger;cbn [negb] in *;lra).
    split;apply rr_rank_of_infinity;try assumption;rewrite ?Same;exact Reached.
  - intros Finite Start.
    assert (Terms:forall x,In x (map value (seq 0 columns))->-bpow radix2 128<x<bpow radix2 128).
    { intros x Inside;apply in_map_iff in Inside as [c [<- Inside]];apply in_seq in Inside.
      pose proof (Finite c ltac:(lia)) as Term;unfold value;destruct (terms (Z.of_nat c)) as [|v [|]];try contradiction.
      exact (proj2 (rr_rank_finite v Term)). }
    assert (Inner:-bpow radix2 128<rr_rank source<bpow radix2 128).
    { destruct Start as [Seed|[Seed Some]].
      - destruct Member as [<-|Inside];[exact (proj2 (rr_rank_finite _ Seed))|exact (Terms _ Inside)].
      - destruct Member as [First|Inside];[|exact (Terms _ Inside)].
        assert (Column:In (value 0%nat) (map value (seq 0 columns))) by (apply in_map,in_seq;lia).
        pose proof (Top _ (or_intror Column)) as Above;pose proof (Terms _ Column) as Below.
        rewrite <-First in Above |- *;rewrite Seed,rr_rank_infinity in *;destruct larger;lra. }
    destruct Value as [[A [B _]]|[Equal [negative Infinite]]];[split;assumption|].
    rewrite <-Equal,Infinite,rr_rank_infinity in Inner;destruct negative;lra.
Qed.
End Picks.
