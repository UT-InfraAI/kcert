(** * Output relation of the generalized TF32 convolution machine.
    For a guarded tile, the native chain of [ceil(K/8)] instructions and the declared source chain
    (the FP32 FMAs of the inside terms) meet at the same exact ideal of TF32 products, so their FP32
    words are within [tg_output_budget] units of [2^-149]. A tile that fails the guard publishes the
    source word itself. With a bias, both words then pass through the same FP32 addition of the
    channel's bias word ([tg_epilogue]). The device premise [a100_mma_tf32_numerical_conformance] is
    an explicit hypothesis. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvShape Tf32ConvOutput Tf32ConvRuns.
From Kcert.Analyses.numerics Require Import Tf32SourceChain Tf32MmaNumerics.
Import ListNotations.
Open Scope Z_scope.

(** Per-output budget in FP32 units of [2^-149]. *)
Definition tg_output_budget s w x b oc p :=
  budget_ceil (tf32_source_budget (tg_terms s) (tg_norm s w x b oc p)+
    tc_a100_budget (tg_steps s*10) (tg_norm s w x b oc p)) mma_tf32_seed_scale.
(** The A100 instances below are checked by conversion against the profile theorems; the
    budget recursion is compared by its arguments, never unfolded (#561). *)
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].
(** The budget of a TF32 m16n8k8 profile (#561); the A100 budget above is its A100 instance. *)
Definition tg_output_budget_at params s w x b oc p :=
  budget_ceil (tf32_source_budget (tg_terms s) (tg_norm s w x b oc p)+
    tc_budget params (tg_steps s*mma_tf32_rounding_allowances params) (tg_norm s w x b oc p)) mma_tf32_seed_scale.
Lemma tg_output_budget_profile : forall s w x b oc p,
  tg_output_budget s w x b oc p=tg_output_budget_at a100_mma_tf32_envelope_parameters s w x b oc p.
Proof. reflexivity. Qed.

(** ** A chain that skips terms is the chain of the kept terms *)
Lemma tg_fold_filter : forall (keep:nat->bool) (f:Z->nat->Z) l acc,
  fold_left (fun a k=>if keep k then f a k else a) l acc=fold_left f (filter keep l) acc.
Proof. intros keep f l;induction l as [|k l IH];intros acc;cbn;[reflexivity|destruct (keep k);cbn;apply IH]. Qed.
Lemma tg_fold_map : forall (A B C:Type) (f:A->B->A) (g:C->B) l acc,fold_left f (map g l) acc=fold_left (fun a y=>f a (g y)) l acc.
Proof. intros A B C f g l;induction l as [|y l IH];intros acc;cbn;[reflexivity|apply IH]. Qed.
Lemma tg_fold_nth : forall (f:Z->nat->Z) (L:list nat) acc,
  fold_left f L acc=fold_left (fun a i=>f a (nth i L 0%nat)) (seq 0 (List.length L)) acc.
Proof.
  intros f L;induction L as [|k L IH];intros acc;[reflexivity|].
  cbn [List.length seq fold_left nth];rewrite IH,<-seq_shift,tg_fold_map;reflexivity.
Qed.
Lemma tg_prefix_sum_ext : forall (f g:nat->Z) m,(forall i,(i<m)%nat -> f i=g i) -> tf32_prefix_sum f m=tf32_prefix_sum g m.
Proof.
  intros f g m;induction m as [|m IH];intros Same;cbn;[reflexivity|].
  rewrite IH by (intros;apply Same;lia);rewrite Same by lia;reflexivity.
Qed.
Lemma tg_prefix_abs_sum : forall f m,tf32_prefix_abs f m=tf32_prefix_sum (fun i=>Z.abs (f i)) m.
Proof. intros f m;induction m as [|m IH];cbn;[reflexivity|rewrite IH;reflexivity]. Qed.
Lemma tg_prefix_filter : forall (keep:nat->bool) (f:nat->Z) n,
  tf32_prefix_sum (fun i=>f (nth i (filter keep (seq 0 n)) 0%nat)) (List.length (filter keep (seq 0 n)))=
  zsum n (fun k=>if keep k then f k else 0).
Proof.
  intros keep f n;induction n as [|n IH];[reflexivity|].
  rewrite seq_S,filter_app,zsum_succ;cbn [filter];rewrite Nat.add_0_l.
  set (L:=filter keep (seq 0 n)) in *.
  destruct (keep n) eqn:Keep;cbn iota;cbn [filter app] in *.
  - assert (Len:List.length (L++[n])=S (List.length L)) by (rewrite length_app;cbn;lia).
    rewrite Len;cbn [tf32_prefix_sum].
    rewrite (app_nth2 L [n] 0%nat) by lia;rewrite Nat.sub_diag;cbn [nth].
    rewrite <-IH;f_equal;apply tg_prefix_sum_ext;intros i I;rewrite app_nth1 by lia;reflexivity.
  - rewrite app_nil_r,Z.add_0_r;exact IH.
Qed.
Lemma tg_filter_member : forall (keep:nat->bool) n i,(i<List.length (filter keep (seq 0 n)))%nat ->
  (nth i (filter keep (seq 0 n)) 0%nat<n)%nat /\ keep (nth i (filter keep (seq 0 n)) 0%nat)=true.
Proof.
  intros keep n i I;pose proof (nth_In (filter keep (seq 0 n)) 0%nat I) as Member.
  apply filter_In in Member as [Member Keep];apply in_seq in Member;split;[lia|exact Keep].
Qed.

(** The source chain of a guarded output is finite and within the sequential budget. *)
Lemma tg_guarded_source_error : forall s gm w x,tg_shape_validb s=true -> tg_geometry_validb s gm=true ->
  tc_words_valid w -> tc_words_valid x ->
  forall tile oc n,tg_guardb s gm w x tile=true -> (oc<tg_out_channels s)%nat -> (n<tg_slots gm)%nat -> tg_slot_activeb s gm tile n=true ->
  (forall k,(k<tg_terms s)%nat -> tc_okb (w (tg_weight_index s oc k))=true) ->
  let b:=tg_tile_batch s gm tile in let p:=tg_slot_position s gm tile n in
  exists us,floating_finite_units Binary32 (tg_source_chain s w x b oc p)=Some us /\
  Z.abs (mma_tf32_seed_scale*us-tg_ideal s w x b oc p)<=tf32_source_budget (tg_terms s) (tg_norm s w x b oc p).
Proof.
  intros s gm w x ShapeValid GeometryValid WeightsValid InputsValid tile oc n Guard Oc N A WS b p.
  pose proof (tg_shape_validb_facts s ShapeValid) as Shape.
  assert (Cols:(0<tg_cols gm)%nat).
  { unfold tg_geometry_validb in GeometryValid;repeat rewrite Bool.andb_true_iff in GeometryValid.
    destruct GeometryValid as [[[[[_ _] C] _] _] _];apply Nat.ltb_lt in C;exact C. }
  set (keep:=fun k=>tg_insideb s p k).
  set (L:=filter keep (seq 0 (tg_terms s))).
  set (a:=fun i=>tg_weight_word s w oc (nth i L 0%nat));set (c:=fun i=>tg_input_word s x b p (nth i L 0%nat)).
  assert (Chain:tg_source_chain s w x b oc p=tf32_chain_word a c (List.length L)).
  { unfold tg_source_chain,tg_source_step,tf32_chain_word.
    rewrite (tg_fold_filter keep (fun acc k=>fp32_fma_word (tf32_rna_word (w (tg_weight_index s oc k)))
      (tf32_rna_word (x (tg_input_index s b p k))) acc)).
    fold L;rewrite tg_fold_nth;reflexivity. }
  assert (Units:forall i,(i<List.length L)%nat ->
    floating_finite_units Binary32 (a i)=Some (tc_units (a i)) /\ floating_finite_units Binary32 (c i)=Some (tc_units (c i))).
  { intros i I;destruct (tg_filter_member keep (tg_terms s) i I) as [K Inside];fold L in K,Inside.
    split.
    - unfold a,tg_weight_word;apply tc_small_word_units;[apply WeightsValid|].
      pose proof (WS _ K) as Ok;apply Bool.andb_true_iff in Ok;tauto.
    - unfold c,tg_input_word;apply tc_small_word_units;[apply InputsValid|].
      pose proof (tg_guard_inputs s gm w x tile oc n 0 0 ShapeValid Guard ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
        ltac:(rewrite Nat.add_0_r;exact A) Cols _ K) as G;rewrite Nat.add_0_r in G;apply G,Inside. }
  assert (Sum:tf32_prefix_sum (fun i=>tc_units (a i)*tc_units (c i)) (List.length L)=tg_ideal s w x b oc p).
  { unfold a,c,L;rewrite (tg_prefix_filter keep (fun k=>tc_units (tg_weight_word s w oc k)*tc_units (tg_input_word s x b p k))).
    unfold tg_ideal,tg_term_units;reflexivity. }
  assert (Abs:tf32_prefix_abs (fun i=>tc_units (a i)*tc_units (c i)) (List.length L)=tg_norm s w x b oc p).
  { rewrite tg_prefix_abs_sum;unfold a,c,L.
    rewrite (tg_prefix_filter keep (fun k=>Z.abs (tc_units (tg_weight_word s w oc k)*tc_units (tg_input_word s x b p k)))).
    unfold tg_norm,tg_term_units;apply zsum_ext;intros k _;unfold keep;destruct (tg_insideb s p k);reflexivity. }
  assert (Len:(List.length L<=tg_terms s)%nat) by (unfold L;rewrite <-(length_seq (tg_terms s) 0) at 2;apply filter_length_le).
  assert (Norm:tf32_prefix_abs (fun i=>tc_units (a i)*tc_units (c i)) (List.length L)<=tf32_source_norm_limit).
  { rewrite Abs.
    pose proof (tg_norm_bound s gm w x tile oc n 0 0 ShapeValid WeightsValid InputsValid Guard ltac:(lia) ltac:(lia)
      ltac:(lia) ltac:(lia) ltac:(rewrite Nat.add_0_r;exact A) Cols ltac:(rewrite Nat.add_0_r;exact WS)) as Bound.
    rewrite !Nat.add_0_r in Bound;unfold tf32_source_norm_limit,tc_norm_limit in *;exact Bound. }
  destruct (tf32_chain_error a c (fun i=>tc_units (a i)) (fun i=>tc_units (c i)) (List.length L) Units
    ltac:(pose proof (tgs_terms _ Shape);unfold tf32_source_step_limit,tg_term_limit in *;lia) Norm) as [us [Units' Bound]].
  exists us;rewrite Chain;split;[exact Units'|].
  rewrite Sum,Abs in Bound;unfold mma_tf32_seed_scale.
  assert (Steps:tf32_source_budget (List.length L) (tg_norm s w x b oc p)<=tf32_source_budget (tg_terms s) (tg_norm s w x b oc p)).
  { unfold tf32_source_budget;apply accumulation_steps_monotone;[exact Len|lia|lia|].
    unfold tg_norm;rewrite <-(zsum_zero (tg_terms s));apply zsum_le;intros;apply Z.abs_nonneg. }
  lia.
Qed.

(** Guarded outputs: the native chain is within the output budget of the source chain. *)
Theorem tg_guarded_output_related_at : forall params,tc_profile_admissible params -> forall s gm w x,tg_shape_validb s=true -> tg_geometry_validb s gm=true ->
  tc_words_valid w -> tc_words_valid x -> 
  forall native tile oc n value,tg_guardb s gm w x tile=true -> (oc<tg_out_channels s)%nat -> (n<tg_slots gm)%nat -> tg_slot_activeb s gm tile n=true ->
  (forall k,(k<tg_terms s)%nat -> tc_okb (w (tg_weight_index s oc k))=true) ->
  mma_tf32_numerical_conformance params native ->
  tg_native_chain native s gm w x tile (16*(oc/16)) (8*(n/8)) (oc mod 16) (n mod 8) (seq 0 (tg_steps s)) 0 value ->
  tc_output_related (tg_output_budget_at params s w x (tg_tile_batch s gm tile) oc (tg_slot_position s gm tile n))
    (tg_source_chain s w x (tg_tile_batch s gm tile) oc (tg_slot_position s gm tile n)) value.
Proof.
  intros params Admissible s gm w x ShapeValid GeometryValid WeightsValid InputsValid native tile oc n value Guard Oc N A WS Conforming Chain;right.
  assert (Cols:(0<tg_cols gm)%nat).
  { unfold tg_geometry_validb in GeometryValid;repeat rewrite Bool.andb_true_iff in GeometryValid.
    destruct GeometryValid as [[[[[_ _] C] _] _] _];apply Nat.ltb_lt in C;exact C. }
  assert (Eoc:(16*(oc/16)+oc mod 16)%nat=oc) by (pose proof (Nat.div_mod oc 16 ltac:(lia));lia).
  assert (En:(8*(n/8)+n mod 8)%nat=n) by (pose proof (Nat.div_mod n 8 ltac:(lia));lia).
  destruct (tg_guarded_output_error_at s gm w x tile (16*(oc/16)) (8*(n/8)) (oc mod 16) (n mod 8) ShapeValid WeightsValid InputsValid
    Guard ltac:(apply Nat.mod_upper_bound;lia) ltac:(apply Nat.mod_upper_bound;lia) ltac:(rewrite Eoc;exact Oc)
    ltac:(rewrite En;exact N) ltac:(rewrite En;exact A) Cols ltac:(rewrite Eoc;exact WS) params Admissible native value Conforming Chain)
    as [un [Un NativeBound]].
  rewrite Eoc,En in NativeBound.
  destruct (tg_guarded_source_error s gm w x ShapeValid GeometryValid WeightsValid InputsValid tile oc n Guard Oc N A WS)
    as [us [Us SourceBound]].
  exists us,un;split;[exact Us|split;[exact Un|]].
  unfold tg_output_budget_at.
  exact (mma_tf32_source_endpoint_budget _ us un _ _ SourceBound NativeBound).
Qed.
Theorem tg_guarded_output_related : forall s gm w x,tg_shape_validb s=true -> tg_geometry_validb s gm=true ->
  tc_words_valid w -> tc_words_valid x -> 
  forall native tile oc n value,tg_guardb s gm w x tile=true -> (oc<tg_out_channels s)%nat -> (n<tg_slots gm)%nat -> tg_slot_activeb s gm tile n=true ->
  (forall k,(k<tg_terms s)%nat -> tc_okb (w (tg_weight_index s oc k))=true) ->
  a100_mma_tf32_numerical_conformance native ->
  tg_native_chain native s gm w x tile (16*(oc/16)) (8*(n/8)) (oc mod 16) (n mod 8) (seq 0 (tg_steps s)) 0 value ->
  tc_output_related (tg_output_budget s w x (tg_tile_batch s gm tile) oc (tg_slot_position s gm tile n))
    (tg_source_chain s w x (tg_tile_batch s gm tile) oc (tg_slot_position s gm tile n)) value.
Proof. exact (tg_guarded_output_related_at _ a100_tc_profile_admissible). Qed.

(** A finished reachable state publishes exactly one word per output: the epilogue of a native chain
    related to the source chain. *)
Theorem tg_finished_outputs_related_at : forall params,tc_profile_admissible params -> forall native s g rows grid w x e state,
  mma_tf32_numerical_conformance params native -> tg_shape_validb s=true -> tg_geometry_validb s g=true -> (0<grid)%nat ->
  tc_words_valid w -> tc_words_valid x -> 
  tg_run_inv native s g rows grid w x e state -> tg_finished s g rows grid state ->
  forall idx,(idx<rows*tg_out_plane s)%nat ->
  let r:=(idx/tg_out_plane s)%nat in let b:=(r/tg_out_channels s)%nat in let oc:=(r mod tg_out_channels s)%nat in
  let j:=(idx mod tg_out_plane s)%nat in
  exists v,tc_log_word (tg_log state) idx=Some v /\ exists chain,v=tg_epilogue s e oc chain /\
    tc_output_related (tg_output_budget_at params s w x b oc j) (tg_source_chain s w x b oc j) chain.
Proof.
  intros params Admissible native s g rows grid w x e state Conforming ShapeValid GeometryValid GridPositive WeightsValid InputsValid Inv Done idx Bound
    r b oc j.
  pose proof (tg_shape_validb_facts s ShapeValid) as Shape.
  pose proof (tg_finished_permutation native s g rows grid w x e ShapeValid GeometryValid GridPositive state Inv Done) as Perm.
  assert (In idx (map fst (tg_log state))) as Listed by (apply (Permutation_in _ (Permutation_sym Perm)),in_seq;lia).
  apply in_map_iff in Listed as [[i v] [E Member]];cbn in E;subst i.
  exists v;split;[exact (tc_log_word_in _ _ _ (tgi_nodup _ _ _ _ _ _ _ _ _ Inv) Member)|].
  destruct (tgi_sound _ _ _ _ _ _ _ _ _ Inv idx v Member) as [_ [_ [V [Values ->]]]].
  set (t:=tg_out_tile s g idx) in *.
  destruct (tg_tile_outputs_complete s g rows grid ShapeValid GeometryValid GridPositive idx V Bound) as [Tile Out].
  fold t in Tile,Out.
  destruct (tg_tile_outputs_member s g rows grid GridPositive _ _ _ _ Out) as [m [n [M [N [A [Ch [Ar [Idx Val]]]]]]]].
  rewrite Val.
  destruct (tg_slot_position_coordinates s g rows grid w x e ShapeValid GeometryValid GridPositive t n Tile A) as [Pp _].
  set (bt:=tg_tile_batch s g t) in *;set (ch:=tg_tile_channel s g t m) in *;set (p:=tg_slot_position s g t n) in *.
  pose proof (tg_out_plane_positive s Shape) as OP0.
  unfold tg_output_index in Idx.
  assert (R:r=(bt*tg_out_channels s+ch)%nat) by (unfold r;rewrite Idx;apply (tc_div_eq _ _ _ p);lia).
  assert (J:j=p) by (unfold j;rewrite Idx;apply (tc_mod_eq _ _ (bt*tg_out_channels s+ch));lia).
  assert (B:b=bt) by (unfold b;rewrite R;apply (tc_div_eq _ _ bt ch);lia).
  assert (O:oc=ch) by (unfold oc;rewrite R;apply (tc_mod_eq _ _ bt);lia).
  rewrite B,O,J.
  specialize (Values m n M N A Ch Ar);cbv zeta in Values;fold bt ch p in Values.
  destruct (tg_guardb s g w x t) eqn:Guard.
  - destruct Values as [chain [Chain Value]].
    exists chain;split;[exact Value|].
    exact (tg_guarded_output_related_at params Admissible s g w x ShapeValid GeometryValid WeightsValid InputsValid native t ch n chain Guard Ch N A
      (fun k K=>tg_guard_channel_weights s g w x t m k Guard M Ch K) Conforming Chain).
  - exists (tg_source_chain s w x bt ch p);split;[exact Values|left;reflexivity].
Qed.
Theorem tg_finished_outputs_related : forall native s g rows grid w x e state,
  a100_mma_tf32_numerical_conformance native -> tg_shape_validb s=true -> tg_geometry_validb s g=true -> (0<grid)%nat ->
  tc_words_valid w -> tc_words_valid x -> 
  tg_run_inv native s g rows grid w x e state -> tg_finished s g rows grid state ->
  forall idx,(idx<rows*tg_out_plane s)%nat ->
  let r:=(idx/tg_out_plane s)%nat in let b:=(r/tg_out_channels s)%nat in let oc:=(r mod tg_out_channels s)%nat in
  let j:=(idx mod tg_out_plane s)%nat in
  exists v,tc_log_word (tg_log state) idx=Some v /\ exists chain,v=tg_epilogue s e oc chain /\
    tc_output_related (tg_output_budget s w x b oc j) (tg_source_chain s w x b oc j) chain.
Proof. exact (tg_finished_outputs_related_at _ a100_tc_profile_admissible). Qed.
