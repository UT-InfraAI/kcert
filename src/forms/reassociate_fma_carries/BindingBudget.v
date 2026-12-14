(** * The reassociation budget on runtime bindings.
    Block [b] of the serial fold contributes the operand bindings [L b]; lane
    [j] of the candidate runs blocks [j], [j+P], [j+2P], ... in order. A word
    result of the join forces every operand binding to be a word, and the lane
    chains are then [ReassociatedFmaChains.lane_terms] of the term words under
    the assignment [b mod P], so [reassociated_fma_chains_budget] applies. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia Sorting.Permutation Sorting.Sorted.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget RuntimeBinding ExecutionOutcome.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Analyses.base Require Import RoundedReductionTree.
From Kcert.Analyses.numerics Require Import ReassociatedFmaChains ReassociatedFmaWide.
From Kcert.Forms.reassociate_fma_carries Require Import FoldSteps Chains TreeSemantics Observer LaneRun.
Import ListNotations.
Open Scope Z_scope.

(** ** Collected index ranges *)
Lemma fma_collect_from : forall {A} fuel (body:Z->execution_outcome (list A)) index upper terms,
  0<=index -> fma_collect fuel body index upper 1=Returned terms ->
  terms=concat (map (fun i=>match body i with Returned l=>l | _=>[] end)
    (map Z.of_nat (seq (Z.to_nat index) (Z.to_nat upper-Z.to_nat index)))) /\
  forall i,index<=i<upper -> exists l,body i=Returned l.
Proof.
  intros A;induction fuel as [|rest IH];intros body index upper terms Lower Run;cbn [fma_collect] in Run;
    destruct (index<?upper) eqn:Less;try discriminate;
    try (inversion Run;subst;replace (Z.to_nat upper-Z.to_nat index)%nat with 0%nat by lia;
      split;[reflexivity|intros i Range;lia]).
  destruct (body index) as [head| | | |] eqn:Head;cbn [bind_execution] in Run;try discriminate.
  destruct (fma_collect rest body (index+1) upper 1) as [tail| | | |] eqn:Tail;cbn [bind_execution] in Run;try discriminate.
  inversion Run;subst terms.
  destruct (IH body (index+1) upper tail ltac:(lia) Tail) as [Terms Each].
  split.
  - replace (Z.to_nat upper-Z.to_nat index)%nat with (S (Z.to_nat upper-Z.to_nat (index+1))) by lia.
    cbn [seq map concat];rewrite Z2Nat.id,Head by lia.
    replace (S (Z.to_nat index)) with (Z.to_nat (index+1)) by lia;rewrite Terms;reflexivity.
  - intros i Range;destruct (Z.eq_dec i index) as [->|];[eauto|apply Each;lia].
Qed.
Theorem fma_collect_concat : forall {A} fuel (body:Z->execution_outcome (list A)) upper terms,
  fma_collect fuel body 0 upper 1=Returned terms ->
  terms=concat (map (fun i=>match body i with Returned l=>l | _=>[] end) (tile_indices upper)) /\
  forall i,0<=i<upper -> exists l,body i=Returned l.
Proof.
  intros A fuel body upper terms Run;destruct (fma_collect_from fuel body 0 upper terms ltac:(lia) Run) as [Terms Each].
  split;[|exact Each].
  rewrite Terms;unfold tile_indices;cbn [Z.to_nat];rewrite Nat.sub_0_r;reflexivity.
Qed.

(** ** Increasing index lists *)
Lemma sorted_unique : forall l1 l2:list Z,StronglySorted Z.lt l1 -> StronglySorted Z.lt l2 ->
  (forall x,In x l1 <-> In x l2) -> l1=l2.
Proof.
  induction l1 as [|a l1 IH];intros [|b l2] S1 S2 Same.
  - reflexivity.
  - destruct (proj2 (Same b) (or_introl eq_refl)).
  - destruct (proj1 (Same a) (or_introl eq_refl)).
  - apply StronglySorted_inv in S1 as [S1 F1];apply StronglySorted_inv in S2 as [S2 F2].
    rewrite Forall_forall in F1,F2.
    assert (a=b) as <-.
    { destruct (proj1 (Same a) (or_introl eq_refl)) as [E|I];[auto|].
      destruct (proj2 (Same b) (or_introl eq_refl)) as [E|I'];[auto|].
      pose proof (F1 _ I');pose proof (F2 _ I);lia. }
    f_equal;apply IH;auto;intros x;split;intros I.
    + destruct (proj1 (Same x) (or_intror I)) as [E|I2];[subst;pose proof (F1 _ I);lia|exact I2].
    + destruct (proj2 (Same x) (or_intror I)) as [E|I2];[subst;pose proof (F2 _ I);lia|exact I2].
Qed.
Lemma sorted_filter : forall f (l:list Z),StronglySorted Z.lt l -> StronglySorted Z.lt (filter f l).
Proof.
  intros f;induction l as [|a l IH];intros S;cbn [filter];[constructor|].
  apply StronglySorted_inv in S as [S F];destruct (f a);[constructor|];auto.
  rewrite Forall_forall in F|-*;intros x I;apply filter_In in I as [I _];auto.
Qed.
Lemma sorted_map : forall (g:Z->Z) l,(forall x y,x<y -> g x<g y) -> StronglySorted Z.lt l -> StronglySorted Z.lt (map g l).
Proof.
  intros g;induction l as [|a l IH];intros Mono S;cbn [map];[constructor|].
  apply StronglySorted_inv in S as [S F];constructor;auto.
  rewrite Forall_forall in F|-*;intros x I;apply in_map_iff in I as [y [<- I]];auto.
Qed.
Lemma sorted_seq : forall n s,StronglySorted Z.lt (map Z.of_nat (seq s n)).
Proof.
  induction n as [|n IH];intros s;cbn [seq map];constructor;auto.
  rewrite Forall_forall;intros x I;apply in_map_iff in I as [k [<- I]];apply in_seq in I;lia.
Qed.
Lemma tile_indices_in : forall n x,In x (tile_indices n) <-> 0<=x<n.
Proof.
  intros n x;unfold tile_indices;rewrite in_map_iff;split.
  - intros [k [<- I]];apply in_seq in I;lia.
  - intros Range;exists (Z.to_nat x);rewrite in_seq;split;[apply Z2Nat.id|];lia.
Qed.

(** ** Lane blocks *)
Section Lanes.
Variable L:Z->list (runtime_binding*runtime_binding).
Variable P:nat.
Definition block_lane (b:Z) : nat := Z.to_nat (b mod Z.of_nat P).
(** Lane [j]'s terms under the candidate's tiling: blocks [t*P+j] below [B]. *)
Definition lane_block_bindings (B tiles:Z) (j:nat) :=
  concat (map (fun t=>if t*Z.of_nat P+Z.of_nat j<?B then L (t*Z.of_nat P+Z.of_nat j) else []) (tile_indices tiles)).

Lemma concat_filter_blocks : forall (f:Z->bool) xs,
  concat (map (fun b=>if f b then L b else []) xs)=concat (map L (filter f xs)).
Proof. intros f;induction xs as [|a xs IH];cbn;[reflexivity|];destruct (f a);cbn;rewrite IH;reflexivity. Qed.
Lemma concat_filter_tiles : forall (g:Z->Z) B ts,
  concat (map (fun t=>if g t<?B then L (g t) else []) ts)=concat (map L (filter (fun b=>b<?B) (map g ts))).
Proof. intros g B;induction ts as [|a ts IH];cbn;[reflexivity|];destruct (g a<?B);cbn;rewrite IH;reflexivity. Qed.

Theorem lane_block_bindings_blocks : forall B tiles j,0<=tiles -> B<=tiles*Z.of_nat P -> (j<P)%nat ->
  lane_block_bindings B tiles j=concat (map (fun b=>if Nat.eqb (block_lane b) j then L b else []) (tile_indices B)).
Proof.
  intros B tiles j Tiles Cover Lane;unfold lane_block_bindings.
  rewrite concat_filter_blocks,(concat_filter_tiles (fun t=>t*Z.of_nat P+Z.of_nat j));do 2 f_equal.
  apply sorted_unique.
  - apply sorted_filter,sorted_map;[intros;nia|apply sorted_seq].
  - apply sorted_filter,sorted_seq.
  - intros x;rewrite !filter_In,in_map_iff,tile_indices_in,Z.ltb_lt,Nat.eqb_eq;unfold block_lane;split.
    + intros [[t [<- T]] Below];apply tile_indices_in in T.
      rewrite Z.add_comm,Z_mod_plus_full,Z.mod_small,Nat2Z.id by lia;split;[nia|reflexivity].
    + intros [Range Mod].
      pose proof (Z.mod_pos_bound x (Z.of_nat P) ltac:(lia)) as Bound.
      pose proof (Z.div_mod x (Z.of_nat P) ltac:(lia)) as Split.
      assert (M:x mod Z.of_nat P=Z.of_nat j) by lia.
      pose proof (Z.div_pos x (Z.of_nat P) ltac:(lia) ltac:(lia)).
      split;[|lia];exists (x/Z.of_nat P);rewrite tile_indices_in;split;[lia|nia].
Qed.

Definition block_lanes (bs:list Z) : list nat := concat (map (fun b=>repeat (block_lane b) (length (L b))) bs).
Definition lane_assign (B:Z) (i:nat) : nat := nth i (block_lanes (tile_indices B)) 0%nat.

Lemma block_lanes_length : forall bs,length (block_lanes bs)=length (concat (map L bs)).
Proof.
  induction bs as [|b bs IH];[reflexivity|];unfold block_lanes in *;cbn [map concat].
  rewrite !length_app,repeat_length,IH;reflexivity.
Qed.
Lemma lane_terms_offset : forall (assign:nat->nat) j (xs:list (Z*Z)) ids s,length ids=length xs ->
  (forall k,(k<length ids)%nat -> assign (s+k)%nat=nth k ids 0%nat) ->
  map snd (filter (fun p=>Nat.eqb (assign (fst p)) j) (combine (seq s (length xs)) xs))=
  map snd (filter (fun p=>Nat.eqb (fst p) j) (combine ids xs)).
Proof.
  intros assign j;induction xs as [|x xs IH];intros [|i ids] s Length Assign;cbn in Length;try discriminate;[reflexivity|].
  cbn [length seq combine filter fst].
  pose proof (Assign 0%nat ltac:(cbn;lia)) as Head;rewrite Nat.add_0_r in Head;cbn [nth] in Head;rewrite Head.
  destruct (Nat.eqb i j);cbn [map snd];[f_equal|];
    (apply IH;[lia|intros k K;replace (S s+k)%nat with (s+S k)%nat by lia;apply (Assign (S k));cbn;lia]).
Qed.
Lemma combine_app_equal : forall {A C} (a1 a2:list A) (b1 b2:list C),length a1=length b1 ->
  combine (a1++a2) (b1++b2)=combine a1 b1++combine a2 b2.
Proof. intros A C;induction a1 as [|a a1 IH];intros a2 [|b b1] b2 Length;cbn in *;try discriminate;[reflexivity|];rewrite IH;auto. Qed.
Lemma filter_combine_repeat : forall c j (ys:list (Z*Z)),
  map snd (filter (fun p=>Nat.eqb (fst p) j) (combine (repeat c (length ys)) ys))=if Nat.eqb c j then ys else [].
Proof.
  intros c j ys;destruct (Nat.eqb c j) eqn:E;induction ys as [|y ys IH];cbn [length repeat combine filter fst];
    try reflexivity;rewrite E;cbn [map snd];rewrite IH;reflexivity.
Qed.
Lemma block_lanes_filter : forall bs j,
  map snd (filter (fun p=>Nat.eqb (fst p) j) (combine (block_lanes bs) (map fma_term_word (concat (map L bs)))))=
  map fma_term_word (concat (map (fun b=>if Nat.eqb (block_lane b) j then L b else []) bs)).
Proof.
  induction bs as [|b bs IH];intros j;[reflexivity|];unfold block_lanes in *;cbn [map concat].
  rewrite map_app,combine_app_equal by (rewrite repeat_length,length_map;reflexivity).
  rewrite filter_app,map_app,IH,<-(length_map fma_term_word (L b)),filter_combine_repeat,map_app.
  destruct (Nat.eqb (block_lane b) j);reflexivity.
Qed.

Theorem lane_assignment : forall B tiles,0<=tiles -> B<=tiles*Z.of_nat P -> (1<=P)%nat ->
  let terms_w:=map fma_term_word (concat (map L (tile_indices B))) in
  exists assign:nat->nat,(forall i,(i<length terms_w)%nat -> (assign i<P)%nat) /\
    forall j,(j<P)%nat -> ReassociatedFmaChains.lane_terms assign j terms_w=map fma_term_word (lane_block_bindings B tiles j).
Proof.
  intros B tiles Tiles Cover Lanes terms_w;exists (lane_assign B);split.
  - intros i Inside;unfold lane_assign.
    assert (I:In (nth i (block_lanes (tile_indices B)) 0%nat) (block_lanes (tile_indices B)))
      by (apply nth_In;unfold terms_w in Inside;rewrite length_map in Inside;rewrite block_lanes_length;exact Inside).
    unfold block_lanes in *;apply in_concat in I as [l [Il I]];apply in_map_iff in Il as [b [<- _]].
    apply repeat_spec in I;rewrite I;unfold block_lane.
    pose proof (Z.mod_pos_bound b (Z.of_nat P) ltac:(lia));lia.
  - intros j Lane;unfold ReassociatedFmaChains.lane_terms,terms_w.
    rewrite (lane_terms_offset _ _ _ (block_lanes (tile_indices B)) 0%nat).
    + rewrite block_lanes_filter,lane_block_bindings_blocks by assumption;reflexivity.
    + rewrite length_map,block_lanes_length;reflexivity.
    + intros k _;reflexivity.
Qed.
End Lanes.

(** ** Chains of word bindings *)
Lemma fma_bind_chain_poison : forall terms,
  fma_bind_chain (FloatingBinding (FloatPoison Binary32)) terms=FloatingBinding (FloatPoison Binary32).
Proof.
  induction terms as [|[x y] terms IH];[reflexivity|];unfold fma_bind_chain in *;cbn [fold_left fst snd].
  replace (fma_bind x y (FloatingBinding (FloatPoison Binary32))) with (FloatingBinding (FloatPoison Binary32))
    by (unfold fma_bind;cbn;destruct (fp32_word_of x),(fp32_word_of y);reflexivity).
  exact IH.
Qed.
Lemma fma_bind_chain_words : forall terms s r,fma_bind_chain (fp32_binding s) terms=fp32_binding r ->
  (forall x y,In (x,y) terms -> exists a c,x=fp32_binding a /\ y=fp32_binding c) /\ r=fma_chain s (map fma_term_word terms).
Proof.
  induction terms as [|[x y] terms IH];intros s r Chain.
  - unfold fma_bind_chain,fp32_binding in Chain;cbn in Chain;inversion Chain;split;[intros ? ? []|reflexivity].
  - unfold fma_bind_chain in Chain;cbn [fold_left fst snd] in Chain;fold (fma_bind_chain (fma_bind x y (fp32_binding s)) terms) in Chain.
    unfold fma_bind at 1 in Chain.
    destruct (fp32_word_of x) as [a|] eqn:X;
      [|rewrite fma_bind_chain_poison in Chain;unfold fp32_binding in Chain;discriminate].
    destruct (fp32_word_of y) as [c|] eqn:Y;
      [|rewrite fma_bind_chain_poison in Chain;unfold fp32_binding in Chain;discriminate].
    cbn [fp32_word_of fp32_binding] in Chain;fold (fp32_binding (fp32_fma_word a c s)) in Chain.
    apply fp32_word_of_sound in X,Y;subst x y.
    destruct (IH _ _ Chain) as [Words R];split.
    + intros x y [E|I];[inversion E;eauto|eauto].
    + rewrite R;reflexivity.
Qed.
Lemma fma_bind_chain_of_words : forall terms s,(forall x y,In (x,y) terms -> exists a c,x=fp32_binding a /\ y=fp32_binding c) ->
  fma_bind_chain (fp32_binding s) terms=fp32_binding (fma_chain s (map fma_term_word terms)).
Proof.
  induction terms as [|[x y] terms IH];intros s Words;[reflexivity|].
  destruct (Words x y (or_introl eq_refl)) as [a [c [-> ->]]].
  unfold fma_bind_chain in *;cbn [fold_left fst snd map].
  apply (IH (fp32_fma_word a c s));intros;apply Words;right;assumption.
Qed.
Lemma join_eval_ext : forall f g tree,(forall l,In l (join_leaves tree) -> f l=g l) -> join_eval f tree=join_eval g tree.
Proof.
  intros f g;induction tree as [l|tl IHl tr IHr];intros Same;cbn [join_eval join_leaves] in *;[apply Same;left;reflexivity|].
  rewrite IHl,IHr;[reflexivity| |];intros l I;apply Same,in_or_app;auto.
Qed.

Definition fma_terms_budget_ok (all:list (runtime_binding*runtime_binding)) : Prop :=
  ((forall x y,In (x,y) all -> forall a c,x=fp32_binding a -> y=fp32_binding c -> fma_term_ok a c) /\
   (length all<=2304)%nat) \/
  (exists M,0<=M /\
   (forall x y,In (x,y) all -> forall a c,x=fp32_binding a -> y=fp32_binding c ->
      term_finiteb (a,c)=true /\ Z.abs (term_product (a,c))<=M) /\
   Z.of_nat (length all)<=65536 /\
   Z.of_nat (length all)*M<=2^420).

Lemma norm_uniform_bound : forall (M:Z) (terms:list (Z*Z)),
  0<=M -> (forall t,In t terms -> Z.abs (term_product t)<=M) ->
  term_units_norm terms<=Z.of_nat (length terms)*M.
Proof.
  intros M;induction terms as [|t rest IH];intros M0 Bound;unfold term_units_norm in *;cbn [map length reduction_terms_norm];[lia|].
  pose proof (Bound t (or_introl eq_refl)).
  pose proof (IH M0 (fun u Hu=>Bound u (or_intror Hu))).
  replace (Z.of_nat (S (length rest))*M) with (M+Z.of_nat (length rest)*M) by (rewrite Nat2Z.inj_succ;ring);lia.
Qed.

Lemma terms_finiteb_forall : forall terms,
  Forall (fun t=>term_finiteb t=true) terms -> terms_finiteb terms=true.
Proof.
  induction terms as [|t rest IH];intros H;[reflexivity|].
  inversion H as [|? ? Ht Hr];subst;unfold terms_finiteb in *;cbn [forallb];rewrite Ht,IH by exact Hr;reflexivity.
Qed.

(** ** The budget on bindings *)
Theorem reassociated_bindings_budget : forall (L:Z->list (runtime_binding*runtime_binding)) (B tiles:Z) (P:nat) tree w,
  0<B -> 0<=tiles -> B<=tiles*Z.of_nat P -> (1<=P)%nat ->
  Permutation (join_leaves tree) (seq 0 P) ->
  fma_terms_budget_ok (concat (map L (tile_indices B))) ->
  join_bind (fun l=>fma_bind_chain (fp32_binding 0)
      (concat (map (fun t=>if t*Z.of_nat P+Z.of_nat l<?B then L (t*Z.of_nat P+Z.of_nat l) else []) (tile_indices tiles)))) tree
    = fp32_binding w ->
  exists r,fma_bind_chain (fp32_binding 0) (concat (map L (tile_indices B)))=fp32_binding r /\
    let terms:=map fma_term_word (concat (map L (tile_indices B))) in
    floating_budget_equiv Binary32 (if terms_finiteb terms then reassociated_fma_limit (length terms) (term_units_norm terms) else 0) r w.
Proof.
  intros L B tiles P tree w Blocks Tiles Cover Lanes Leaves BudgetOk Join.
  change (join_bind (fun l=>fma_bind_chain (fp32_binding 0) (lane_block_bindings L P B tiles l)) tree=fp32_binding w) in Join.
  destruct (join_bind_words_inversion _ _ _ Join) as [Words W].
  assert (LeafIn:forall l,(l<P)%nat -> In l (join_leaves tree))
    by (intros l Lane;eapply Permutation_in;[symmetry;exact Leaves|apply in_seq;lia]).
  assert (LeafLane:forall l,In l (join_leaves tree) -> (l<P)%nat)
    by (intros l I;eapply Permutation_in in I;[|exact Leaves];apply in_seq in I;lia).
  assert (TermWords:forall x y,In (x,y) (concat (map L (tile_indices B))) -> exists a c,x=fp32_binding a /\ y=fp32_binding c).
  { intros x y I;apply in_concat in I as [l [Il I]];apply in_map_iff in Il as [b [<- Ib]].
    set (j:=block_lane P b).
    assert (J:(j<P)%nat) by (unfold j,block_lane;pose proof (Z.mod_pos_bound b (Z.of_nat P) ltac:(lia));lia).
    destruct (Words j (LeafIn j J)) as [u U].
    destruct (fma_bind_chain_words _ _ _ U) as [Each _];apply Each.
    rewrite lane_block_bindings_blocks by assumption.
    apply in_concat;exists (L b);split;[|exact I].
    apply in_map_iff;exists b;split;[unfold j;rewrite Nat.eqb_refl;reflexivity|exact Ib]. }
  exists (fma_chain 0 (map fma_term_word (concat (map L (tile_indices B)))));split;[apply fma_bind_chain_of_words,TermWords|].
  cbv zeta.
  destruct (lane_assignment L P B tiles Tiles Cover Lanes) as [assign [Bound LaneEq]].
  assert (Candidate:w=reassociated_candidate assign tree (map fma_term_word (concat (map L (tile_indices B))))).
  { rewrite W;unfold reassociated_candidate;apply join_eval_ext;intros l I.
    destruct (Words l I) as [u U];rewrite U.
    destruct (fma_bind_chain_words _ _ _ U) as [_ ->].
    rewrite LaneEq by (apply LeafLane,I);reflexivity. }
  rewrite Candidate.
  destruct BudgetOk as [[Ok Length]|[M [M0 [Fin [Len Norm]]]]].
  - apply (reassociated_fma_chains_budget _ assign P tree).
    + intros a c I;apply in_map_iff in I as [[x y] [E I]].
      destruct (TermWords x y I) as [a' [c' [-> ->]]];cbn in E;inversion E;subst.
      exact (Ok _ _ I a c eq_refl eq_refl).
    + rewrite length_map;exact Length.
    + exact Leaves.
    + exact Bound.
  - assert (FinAll:Forall (fun t=>term_finiteb t=true) (map fma_term_word (concat (map L (tile_indices B))))).
    { apply Forall_forall;intros [a c] I;apply in_map_iff in I as [[x y] [E I]].
      destruct (TermWords x y I) as [a' [c' [-> ->]]];cbn in E;inversion E;subst.
      exact (proj1 (Fin _ _ I a c eq_refl eq_refl)). }
    rewrite (terms_finiteb_forall _ FinAll).
    apply (reassociated_fma_wide_chains_budget _ assign P tree FinAll).
    + rewrite length_map;exact Len.
    + eapply Z.le_trans;[apply (norm_uniform_bound M _ M0)|rewrite length_map;exact Norm].
      intros [a c] I;apply in_map_iff in I as [[x y] [E I]].
      destruct (TermWords x y I) as [a' [c' [-> ->]]];cbn in E;inversion E;subst.
      exact (proj2 (Fin _ _ I a c eq_refl eq_refl)).
    + exact Leaves.
    + exact Bound.
Qed.
