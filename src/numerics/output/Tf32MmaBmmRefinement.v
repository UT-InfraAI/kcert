(** * The batched TF32 product ([contraction.tf32_mma_bmm], #1688) refines its admitted source.

    The kernel of emit/Tf32MmaBmmPrinter.v is the single-pass TF32 GEMM machine over the [batches*M] rows of all batches.
    The machine reads A directly and B through [bmm_b_words]: batch [b]'s slice is the caller's slice [b/g]
    ([bmm_b_word], whose index is inside the B view). Machine output [idx] is published at C word [bm_position d idx],
    [b*SC + m*N + n]; those words are distinct and inside the C view ([bmm_positions]).

    [source_api_tf32_mma_bmm_refinement_at] (guarded kernel) and [source_api_tf32_mma_bmm_premised_refinement_at]
    (guard-free kernel under the range and no-subnormal clauses on A and B): for every caller the contract accepts, the
    source run writes the declared chain of every active batch's outputs and nothing else, the machine has a finished
    run, and every maximal run is finished and publishes one word per output related to the source word
    ([bmm_word_related]):
    - a source that rounds its operands to TF32 ([GtTf32]): within [tm_output_budget_at];
    - an FP32 source ([GtFma], lowered under [tf32-rna/v1]): within [rna_tf32_mma_budget], for an output whose 2K operand
      words are finite and below [2^54]. The premised theorem discharges that condition from the clauses; the guarded
      kernel has no relation to the FP32 source at an output that reads a larger word.

    The device premises are hypotheses. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured
 ExecutionOutcome StaticTypes RuntimeTypes FloatingBits FloatingResult FloatingNumericalBudget.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.numerics Require Import FloatingUnits.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup
 LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm SplitTf32Gemm Tf32MmaGemm Tf32MmaGemmUnguarded.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.problem Require Import InputContract ValuePremise.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 execution.IterationFootprints memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput Tf32SourceTemplate Tf32SourceFold Tf32SourceIteration Tf32SourceValues.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry OrderedTileValue GemmSourceIteration.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Recipe Tf32MmaGemmRecipe.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output SplitTf32Runs Tf32MmaGemmOutput Tf32MmaGemmRuns Tf32MmaGemmPremiseRange.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32MmaGemmNumerics Tf32MmaGemmPremised Tf32SourceChain SplitTf32Words Tf32RnaChainRounding.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.tf32bmm Require Import BmmSourceTemplate BmmSourceValues BmmSourceLeaf BmmSourceKernel.
From Kcert.Analyses.plans Require Import Tf32MmaPlan.
From Kcert.Framework Require Import SourcePipeline SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
 SourceSubgroupAdmission SourceWarpFoldAdmission.
From Kcert.Core Require Import OrderedTileGemmRefinement MixedSourcePipeline WgmmaTmaRnePointwise Tf32MmaBmm.
From Kcert.Forms.round_tf32_rna Require Import Output.
From Kcert.Numerics.output Require Import Tf32MmaGemmNativeRefinement RoundTf32RnaComposition.
Import ListNotations.
Open Scope Z_scope.
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].

(** ** Output positions *)
Lemma bmm_index_split : forall d batches idx,0<bd_m d -> 0<bd_n d -> 0<=batches ->
  (idx<Z.to_nat batches*Z.to_nat (bd_m d)*Z.to_nat (bd_n d))%nat ->
  let r:=(idx/Z.to_nat (bd_n d))%nat in
  let b:=Z.of_nat (r/Z.to_nat (bd_m d)) in let m:=Z.of_nat (r mod Z.to_nat (bd_m d)) in let n:=Z.of_nat (idx mod Z.to_nat (bd_n d)) in
  0<=b<batches /\ 0<=m<bd_m d /\ 0<=n<bd_n d /\ Z.of_nat idx=(b*bd_m d+m)*bd_n d+n /\
  bm_position d idx=Z.to_nat (bd_c_index d b m n).
Proof.
  intros d batches idx M N Batches Idx r b m n.
  set (Mn:=Z.to_nat (bd_m d)) in *;set (Nn:=Z.to_nat (bd_n d)) in *.
  assert (HM:Z.of_nat Mn=bd_m d) by (unfold Mn;lia);assert (HN:Z.of_nat Nn=bd_n d) by (unfold Nn;lia).
  assert (Mn<>0%nat) by lia;assert (Nn<>0%nat) by lia.
  pose proof (Nat.div_mod idx Nn ltac:(assumption)) as E1;pose proof (Nat.mod_upper_bound idx Nn ltac:(assumption)) as U1.
  pose proof (Nat.div_mod r Mn ltac:(assumption)) as E2;pose proof (Nat.mod_upper_bound r Mn ltac:(assumption)) as U2.
  assert (R:(r<Z.to_nat batches*Mn)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
  assert (B:(r/Mn<Z.to_nat batches)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
  assert (Split:Z.of_nat idx=(b*bd_m d+m)*bd_n d+n).
  { unfold b,m,n;rewrite <-HM,<-HN;fold r in E1;rewrite E1 at 1;rewrite E2 at 1;lia. }
  split;[unfold b;lia|split;[unfold m;lia|split;[unfold n;lia|split;[exact Split|]]]].
  assert (Slot:0<=m*bd_n d+n<bd_m d*bd_n d) by (unfold m,n;nia).
  unfold bm_position,bd_c_index;f_equal;rewrite Split.
  replace ((b*bd_m d+m)*bd_n d+n) with (b*(bd_m d*bd_n d)+(m*bd_n d+n)) by ring.
  rewrite Z.div_add_l,Z.div_small by lia;rewrite (Z.add_comm (b*(bd_m d*bd_n d))),Z.mod_add,Z.mod_small by lia;ring.
Qed.

(** The published words are distinct and inside the C view. *)
Lemma bmm_batch_below : forall b batches cap,0<=b<batches -> 0<=batches<=cap -> 0<=b<cap.
Proof. lia. Qed.
Theorem bmm_positions : forall d cap ea eb ec batches,bd_sizes d cap ea eb ec -> 0<=batches<=cap ->
  let outputs:=seq 0 (Z.to_nat batches*Z.to_nat (bd_m d)*Z.to_nat (bd_n d)) in
  NoDup (map (bm_position d) outputs) /\ forall idx,In idx outputs -> Z.of_nat (bm_position d idx)<ec.
Proof.
  intros d cap ea eb ec batches Sizes Batches outputs;pose proof Sizes as S;destruct S.
  split.
  - apply NoDup_map_NoDup_ForallPairs;[|apply seq_NoDup].
    intros i j I J Same;apply in_seq in I as [_ I];apply in_seq in J as [_ J];cbn [Nat.add] in I,J.
    destruct (bmm_index_split d batches i ltac:(lia) ltac:(lia) ltac:(lia) I) as [Bi [Mi [Ni [Ei Pi]]]].
    destruct (bmm_index_split d batches j ltac:(lia) ltac:(lia) ltac:(lia) J) as [Bj [Mj [Nj [Ej Pj]]]].
    rewrite Pi,Pj in Same.
    pose proof (bd_c_index_range _ _ _ _ _ _ _ _ Sizes (bmm_batch_below _ _ _ Bi Batches) Mi Ni) as Ri.
    pose proof (bd_c_index_range _ _ _ _ _ _ _ _ Sizes (bmm_batch_below _ _ _ Bj Batches) Mj Nj) as Rj.
    apply Z2Nat.inj in Same;[|lia|lia].
    destruct (bm_split_position d _ _ _ (proj1 Bi) Mi Ni ltac:(lia)) as [A1 [A2 [A3 A4]]].
    destruct (bm_split_position d _ _ _ (proj1 Bj) Mj Nj ltac:(lia)) as [C1 [C2 [C3 C4]]].
    rewrite Same in A1,A2;rewrite A1 in C1;rewrite A2 in C2;rewrite C2 in A3,A4;rewrite A3 in C3;rewrite A4 in C4.
    apply Nat2Z.inj;rewrite Ei,Ej,C1,C3,C4;reflexivity.
  - intros idx I;apply in_seq in I as [_ I];cbn [Nat.add] in I.
    destruct (bmm_index_split d batches idx ltac:(lia) ltac:(lia) ltac:(lia) I) as [B [M [N [_ P]]]].
    rewrite P;pose proof (bd_c_index_range _ _ _ _ _ _ _ _ Sizes (bmm_batch_below _ _ _ B Batches) M N);lia.
Qed.

(** ** Operand words *)
Definition bmm_layout_shape d cap arith : gt_shape := rna_shape_with (bmm_shape d cap) arith.
Lemma bmm_layout_tf32 : forall d cap,bmm_layout_shape d cap GtTf32=bmm_shape d cap.
Proof. reflexivity. Qed.

(** Batch [b] reads A slice [b]. *)
Lemma bmm_a_index : forall d cap (r k:nat),0<bd_m d -> 0<=bd_sa d -> 0<=bd_p d ->
  Z.of_nat (gt_a_index (bmm_shape d cap) r k)=
  bd_a_index d (Z.of_nat (r/Z.to_nat (bd_m d))) (Z.of_nat (r mod Z.to_nat (bd_m d))) (Z.of_nat k).
Proof.
  intros d cap r k M SA P.
  unfold bmm_shape,tm_relayout,gt_a_index;cbn [gt_operands gt_pitch].
  match goal with |- context[tm_layout ?o]=>destruct (tm_layout_indices o) as (E1&E2&E3&E4&E5&E6&E7) end.
  rewrite E1,E4,E6,E7;cbn [gt_a_transposed gt_batch_rows gt_a_batched gt_a_batch_stride].
  unfold bd_a_index,bd_a_inner;destruct (bd_at d);rewrite ?Nat2Z.inj_add,?Nat2Z.inj_mul,?Z2Nat.id by lia;lia.
Qed.
(** Batch [b] reads B slice [b/g]. *)
Theorem bmm_b_word : forall d cap ea eb ec B (r k c:nat),bd_sizes d cap ea eb ec -> Z.of_nat k<bd_k d -> Z.of_nat c<bd_n d ->
  let b:=Z.of_nat (r/Z.to_nat (bd_m d)) in
  bmm_b_words d B (gt_b_index (bmm_shape d cap) r k c)=B (Z.to_nat (bd_b_index d b (Z.of_nat c) (Z.of_nat k))) /\
  (b<cap -> 0<=bd_b_index d b (Z.of_nat c) (Z.of_nat k)<eb).
Proof.
  intros d cap ea eb ec B r k c Sizes K C b.
  split;[|intros Batch;apply (bd_b_index_range _ _ _ _ _ _ _ _ Sizes);unfold b in *;lia].
  pose proof (bd_b_inner_range _ _ _ _ _ _ _ Sizes (conj (Nat2Z.is_nonneg c) C) (conj (Nat2Z.is_nonneg k) K)) as Inner.
  pose proof Sizes as S;destruct S.
  assert (Index:Z.of_nat (gt_b_index (bmm_shape d cap) r k c)=b*bd_sb d+bd_b_inner d (Z.of_nat c) (Z.of_nat k)).
  { unfold bmm_shape,tm_relayout,gt_b_index,gt_b_inner;cbn [gt_operands gt_columns].
    match goal with |- context[tm_layout ?o]=>destruct (tm_layout_indices o) as (E1&E2&E3&E4&E5&E6&E7) end.
    rewrite E2,E3,E4,E5;cbn [gt_b_transposed gt_b_pitch gt_batch_rows gt_batch_stride].
    destruct (Z.to_nat (bd_m d)) as [|M] eqn:Mn;[lia|].
    unfold b,bd_b_inner;destruct (bd_bt d);rewrite ?Nat2Z.inj_add,?Nat2Z.inj_mul,?Z2Nat.id by lia;lia. }
  unfold bmm_b_words;cbv zeta;f_equal;apply Nat2Z.inj.
  rewrite Nat2Z.inj_add,Nat2Z.inj_mul,!Nat2Z.inj_div,Nat2Z.inj_mod,Index,!Z2Nat.id by lia.
  rewrite Z.div_add_l,(Z.div_small (bd_b_inner d (Z.of_nat c) (Z.of_nat k))) by lia;rewrite (Z.add_comm (b*bd_sb d)),Z.mod_add,Z.mod_small by lia.
  rewrite Z.add_0_r.
  rewrite Z2Nat.id;[reflexivity|].
  unfold bd_b_index;pose proof (Z.div_pos b (bd_g d) ltac:(unfold b;lia) ltac:(lia));nia.
Qed.

(** The source word at an output position is the machine's declared output. *)
Theorem bmm_source_word : forall d cap ea eb ec arith a bw batches idx,bd_sizes d cap ea eb ec -> 0<=batches<=cap ->
  (idx<Z.to_nat batches*Z.to_nat (bd_m d)*Z.to_nat (bd_n d))%nat ->
  bm_word_at d arith a bw (bm_position d idx)=
  gt_output (bmm_layout_shape d cap arith) (fun i=>a (Z.of_nat i)) (bmm_b_words d (fun i=>bw (Z.of_nat i))) (Z.to_nat (bd_k d))
    (idx/Z.to_nat (bd_n d)) (idx mod Z.to_nat (bd_n d)).
Proof.
  intros d cap ea eb ec arith a bw batches idx Sizes Batches Idx;pose proof Sizes as S;destruct S.
  destruct (bmm_index_split d batches idx ltac:(lia) ltac:(lia) ltac:(lia) Idx) as [B [M [N [_ P]]]].
  rewrite P,(bm_word_at_index d arith a bw _ _ _ (proj1 B) M N ltac:(lia)).
  set (r:=(idx/Z.to_nat (bd_n d))%nat) in *;set (c:=(idx mod Z.to_nat (bd_n d))%nat) in *.
  change (gt_output (bmm_layout_shape d cap arith) (fun i=>a (Z.of_nat i)) (bmm_b_words d (fun i=>bw (Z.of_nat i))) (Z.to_nat (bd_k d)) r c)
    with (gt_chain (bmm_layout_shape d cap arith) (fun i=>a (Z.of_nat i)) (bmm_b_words d (fun i=>bw (Z.of_nat i))) (Z.to_nat (bd_k d)) r c).
  unfold bm_chain,gt_chain;change 0 with (Z.of_nat 0) at 1;rewrite tc_zfold_seq.
  apply gt_fold_ext;intros acc k K;apply in_seq in K as [_ K];cbn [Nat.add] in K.
  rewrite gm_word_step_shape;unfold bm_step.
  change (gt_arith (bmm_layout_shape d cap arith)) with arith.
  change (gt_a_index (bmm_layout_shape d cap arith) r k) with (gt_a_index (bmm_shape d cap) r k).
  change (gt_b_index (bmm_layout_shape d cap arith) r k c) with (gt_b_index (bmm_shape d cap) r k c).
  cbv beta;rewrite bmm_a_index by lia.
  destruct (bmm_b_word d cap ea eb ec (fun i=>bw (Z.of_nat i)) r k c Sizes ltac:(lia) ltac:(lia)) as [Word Range].
  rewrite Word,Z2Nat.id by (apply Range;lia);reflexivity.
Qed.

(** ** One output against the FP32 source *)
Definition bmm_operands_in_range s (A B:nat->Z) kact r c := forall t,(t<kact)%nat ->
  value_premise_wordb tm_premise_power (A (gt_a_index s r t))=true /\ value_premise_wordb tm_premise_power (B (gt_b_index s r t c))=true.
(** [rna_gemm_output] from the range of the words this output reads. *)
Theorem bmm_rounded_output : forall s A B kact r c,gt_mask s=GtMaskNone -> bmm_operands_in_range s A B kact r c -> (kact<=rna_premised_steps)%nat ->
  floating_budget_equiv Binary32 (rna_gemm_budget s A B kact r c)
    (gt_output (rna_shape_with s GtFma) A B kact r c) (gt_output (rna_shape_with s GtTf32) A B kact r c).
Proof.
  intros s A B kact r c Mask Range Steps.
  unfold gt_output,rna_gemm_budget;cbn [gt_mask rna_shape_with];rewrite Mask;cbn [gt_keepb].
  rewrite (gt_chain_fma_word (rna_shape_with s GtFma)) by reflexivity.
  rewrite (gt_chain_tf32_word (rna_shape_with s GtTf32)) by reflexivity.
  change (fun t=>A (gt_a_index (rna_shape_with s GtFma) r t)) with (rna_a_words s A r).
  change (fun t=>B (gt_b_index (rna_shape_with s GtFma) r t c)) with (rna_b_words s B r c).
  change (fun t=>A (gt_a_index (rna_shape_with s GtTf32) r t)) with (rna_a_words s A r).
  change (fun t=>B (gt_b_index (rna_shape_with s GtTf32) r t c)) with (rna_b_words s B r c).
  assert (Words:forall t,(t<kact)%nat ->
    floating_raw_valid Binary32 (rna_a_words s A r t) /\ tc_smallb (rna_a_words s A r t)=true /\
    floating_raw_valid Binary32 (rna_b_words s B r c t) /\ tc_smallb (rna_b_words s B r c t)=true).
  { intros t T;destruct (Range t T) as [Ar Br];destruct (rna_premise_word _ Ar) as [Va [Sa _]];
      destruct (rna_premise_word _ Br) as [Vb [Sb _]];exact (conj Va (conj Sa (conj Vb Sb))). }
  assert (Room:rna_chain_roomb (rna_a_words s A r) (rna_b_words s B r c) kact=true).
  { apply rna_chain_room_premised;[exact Steps|].
    intros t T;destruct (Range t T) as [Ar Br];split;[exact (proj2 (proj2 (rna_premise_word _ Ar)))|exact (proj2 (proj2 (rna_premise_word _ Br)))]. }
  destruct (rna_chain_rounding _ _ kact Words Room) as [x [y [X [Y Bound]]]].
  split;[apply rna_chain_budget_nonneg|].
  split;[eapply finite_units_valid;exact X|].
  split;[eapply finite_units_valid;exact Y|].
  right;exists x,y;exact (conj X (conj Y Bound)).
Qed.

(** A published word [v] against the source word of output [(r, c)]. *)
Definition bmm_word_related params s arith (A B:nat->Z) kact r c (source v:Z) : Prop := match arith with
  | GtFma=>bmm_operands_in_range s A B kact r c -> floating_budget_equiv Binary32 (rna_tf32_mma_budget params s A B kact r c) source v
  | _=>tc_output_related (tm_output_budget_at params s A B kact r c) source v end.
Definition bmm_outputs_related params d cap arith a bw batches (state:sg_state) :=
  let s:=bmm_shape d cap in let A:=fun i=>a (Z.of_nat i) in let B:=bmm_b_words d (fun i=>bw (Z.of_nat i)) in
  forall idx,(idx<Z.to_nat batches*Z.to_nat (bd_m d)*Z.to_nat (bd_n d))%nat ->
  exists v,sg_log_word (sg_log state) idx=Some v /\
    bmm_word_related params s arith A B (Z.to_nat (bd_k d)) (idx/Z.to_nat (bd_n d)) (idx mod Z.to_nat (bd_n d))
      (bm_word_at d arith a bw (bm_position d idx)) v.
Lemma bmm_outputs_from_machine : forall params d cap ea eb ec arith a bw batches state,bd_sizes d cap ea eb ec -> 0<=batches<=cap ->
  arith=GtFma \/ arith=GtTf32 -> bd_k d<=65536 ->
  tm_outputs_related_at params (bmm_shape d cap) (fun i=>a (Z.of_nat i)) (bmm_b_words d (fun i=>bw (Z.of_nat i)))
    (Z.to_nat batches*Z.to_nat (bd_m d)) (Z.to_nat (bd_k d)) state ->
  bmm_outputs_related params d cap arith a bw batches state.
Proof.
  intros params d cap ea eb ec arith a bw batches state Sizes Batches Arith K Related;cbv beta delta [bmm_outputs_related];intros s A B idx Idx.
  destruct (Related idx Idx) as [v [Log Word]].
  change (gt_columns (bmm_shape d cap)) with (Z.to_nat (bd_n d)) in Word.
  exists v;split;[exact Log|].
  rewrite (bmm_source_word d cap ea eb ec arith a bw batches idx Sizes Batches Idx).
  destruct Arith as [->| ->];cbn [bmm_word_related];[|exact Word].
  intros Range;unfold rna_tf32_mma_budget.
  apply rna_compose_word with (y:=gt_output (rna_shape_with s GtTf32) A B (Z.to_nat (bd_k d)) (idx/Z.to_nat (bd_n d)) (idx mod Z.to_nat (bd_n d)));
    [apply bmm_rounded_output;[reflexivity|exact Range|]|exact Word].
  unfold rna_premised_steps;apply Nat2Z.inj_le;rewrite Nat2Z.inj_pow,Z2Nat.id by (destruct Sizes;lia);exact K.
Qed.

(** ** The source run *)
Definition bmm_batches_value (values:list runtime_binding) batches (count:Z) := match batches with
  | BmmConstant constant=>count=constant
  | BmmArgument position=>nth_error values position=Some (ScalarBinding (Bits Index count)) end.

Theorem source_api_tf32_mma_bmm_source : forall target (session:source_session target) free schedule grid plan values entries,
  let original:=source_api_native_origin target session in
  bmm_plan_of free schedule grid original (session_schema _ session)=Some plan ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let d:=br_dims (bmp_recipe plan) in let arith:=br_arith (bmp_recipe plan) in let v:=bmp_views plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in let memory:=listed_memory entries in
  bd_sizes d (bmp_cap plan) (bv_ea v) (bv_eb v) (bv_ec v) /\ (arith=GtFma \/ arith=GtTf32) /\
  exists batches output_view aview bview allocation final,
  bmm_batches_value values (bmp_batches plan) batches /\ 0<=batches<=bmp_cap plan /\
  argument_view values (bv_a v)=Some aview /\ argument_view values (bv_b v)=Some bview /\ argument_view values (bv_c v)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  memory (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (bm_source_payload arith d cfg context memory aview bview)
      (map (bm_position d) (seq 0 (Z.to_nat batches*Z.to_nat (bd_m d)*Z.to_nat (bd_n d)))) (allocation_cells allocation))).
Proof.
  intros target session free schedule grid plan values entries original Selected Input d arith v cfg context memory.
  destruct (bmm_plan_of_sound _ _ _ _ _ _ Selected) as [Index [Recognized [Views [Bound [SizesChecked [Noalias _]]]]]].
  fold d v in SizesChecked,Noalias;apply bd_sizesb_sound in SizesChecked as Sizes.
  destruct (bm_recognize_sound _ _ Recognized) as [Body Checked].
  set (recipe:=bmp_recipe plan) in *;set (nest:=br_nest recipe) in *;set (body:=br_body recipe) in *.
  fold arith d in Checked.
  pose proof (bm_source_checkb_sound _ _ _ _ Checked) as Facts.
  split;[exact Sizes|split;[exact (bmf_arith_kind _ _ _ _ Facts)|]].
  set (parameters:=subgroup_origin_parameters original) in *.
  unfold bm_views_of in Views;cbv zeta in Views;fold nest body in Views.
  destruct (find_iteration_view parameters (bb_a body)) as [[[pa wa] ea]|] eqn:FindA;[|discriminate].
  destruct (find_iteration_view parameters (bb_b body)) as [[[pb wb] eb]|] eqn:FindB;[|discriminate].
  destruct (find_iteration_view parameters (wf_view (bn_syntax nest))) as [[[pc wc] ec]|] eqn:FindC;[|discriminate].
  destruct (_ && _) eqn:ViewChecks in Views;[|discriminate];injection Views as ViewsAre.
  apply Bool.andb_true_iff in ViewChecks as [ViewChecks ReadViews];apply Bool.andb_true_iff in ViewChecks as [ViewChecks OutputView].
  apply Bool.andb_true_iff in ViewChecks as [AView BView].
  destruct (find_iteration_view_sound _ _ _ _ _ FindA) as [a_type [AAt _]].
  destruct (find_iteration_view_sound _ _ _ _ _ FindB) as [b_type [BAt _]].
  destruct (find_iteration_view_sound _ _ _ _ _ FindC) as [c_type [CAt _]].
  assert (Pa:bv_a v=pa) by (unfold v;rewrite <-ViewsAre;reflexivity).
  assert (Pb:bv_b v=pb) by (unfold v;rewrite <-ViewsAre;reflexivity).
  assert (Pc:bv_c v=pc) by (unfold v;rewrite <-ViewsAre;reflexivity).
  rewrite Pa,Pb,Pc;rewrite Pc in Noalias.
  change (source_contract_index target=Index64) in Index.
  destruct (source_api_checked_input_contract _ _ _ _ _ Input) as [Contract Globals].
  change (input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd parameters) (session_schema _ session) values entries) in Contract.
  rewrite Index in Contract.
  destruct (source_api_execute_total _ _ _ _ _ Input) as [final Execute].
  pose proof Execute as Run;unfold source_api_execute in Run;rewrite Input in Run.
  unfold source_api_run in Run;cbn [initial_source_stage stage_checked] in Run.
  destruct (attach_arguments _ values) as [arguments| | | |] eqn:Attached;try discriminate.
  change (attach_arguments parameters values=Returned arguments) in Attached.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ (session_admission _ session)))
    as [Attributions [Unique [Integers [Identity [IdsChecked [Types [Program [FunctionCheck [Launch Rest]]]]]]]]].
  assert (ParameterEnvironment:parameter_environment parameters values (argument_environment arguments)).
  { eapply attached_parameter_environment;[exact Unique|exact Attached]. }
  assert (ContextChecked:check_execution_context Index64 (source_subgroup_context target)=Returned tt).
  { rewrite <-Index;apply serial_execution_context_checked;exact Launch. }
  change (eval_region_in_context
    (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    (source_contract_index target) (source_contract_memory target) (source_subgroup_context target) ReturnExit []
    (subgroup_origin_body original) (argument_environment arguments) (listed_memory entries)=Returned ([],final)) in Run.
  remember (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    as budget eqn:Budget in Run.
  rewrite Index,Body in Run.
  (* the batch count *)
  assert (Batches:exists batches,bmm_batches_value values (bmp_batches plan) batches /\ 0<=batches<=bmp_cap plan /\
    bm_batches_known nest d (argument_environment arguments) batches).
  { unfold bmm_batch_bound in Bound;cbv zeta in Bound;fold recipe nest d in Bound.
    destruct (bs_find _ _) as [form|] eqn:Found in Bound.
    - destruct (bl_constant form) as [constant|] eqn:Constant;[|discriminate];injection Bound as Cap Count.
      apply bl_constant_spec in Constant;subst form;apply bs_find_in in Found.
      exists constant;rewrite <-Count,<-Cap;split;[reflexivity|split;[|right;exact Found]].
      rewrite Cap;destruct Sizes;lia.
    - destruct (wf_parameter_position parameters _) as [position|] eqn:Position;[|discriminate].
      destruct (native_index_upper _ _ _ position) as [upper|] eqn:Upper;[|discriminate];injection Bound as Cap Count.
      destruct (native_index_upper_sound _ _ _ _ _ _ _ _ Contract Upper) as [batches [Value [_ [Range _]]]].
      destruct (wf_position_from_sound _ _ _ _ Position) as [_ [count_type At]];rewrite Nat.sub_0_r in At.
      destruct (ParameterEnvironment _ _ _ At) as [binding [Same Known]];rewrite Value in Same;injection Same as <-.
      exists batches;rewrite <-Count,<-Cap;split;[exact Value|split;[lia|left;exact Known]]. }
  destruct Batches as [batches [Value [Range Known]]].
  (* the views *)
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment AView) as [aview [Ha _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment BView) as [bview [Hb _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment OutputView) as [output_view [Hc _]].
  assert (Argument:forall id position ty view,nth_error parameters position=Some (id,ty) ->
    argument_environment arguments id=Some (FloatingMemrefBinding Binary32 view) -> argument_view values position=Some view).
  { intros id position ty view At Here;destruct (ParameterEnvironment _ _ _ At) as [binding [Bound' Same]].
    rewrite Here in Same;injection Same as <-;unfold argument_view;rewrite Bound';reflexivity. }
  pose proof (Argument _ _ _ _ CAt Hc) as Output.
  destruct (bm_source_kernel_bytes nest body arith d parameters pc cfg context (bmp_cap plan) (bv_ea v) (bv_eb v) (bv_ec v) Facts Sizes
    ContextChecked OutputView ReadViews (ex_intro _ c_type CAt) (argument_environment arguments) (session_schema _ session) values entries
    output_view aview bview batches budget [] final Contract Noalias ParameterEnvironment Output Ha Hb Known Range Run)
    as [_ [allocation [Present Bytes]]].
  exists batches,output_view,aview,bview,allocation,final.
  split;[exact Value|split;[exact Range|split;[exact (Argument _ _ _ _ AAt Ha)|split;[exact (Argument _ _ _ _ BAt Hb)|
    split;[exact Output|split;[exact Execute|split;[exact Present|exact Bytes]]]]]]].
Qed.

(** ** The refinement *)
(** What both kernels establish for an accepted caller; [step] and [run] are the guarded or the guard-free machine and [related] the relation of its outputs. *)
Definition bmm_refines params target (session:source_session target) plan values entries
    (step:gt_shape->gt_tile->(nat->Z)->(nat->Z)->nat->nat->nat->nat->sg_state->sg_state->Prop)
    (run:gt_shape->gt_tile->(nat->Z)->(nat->Z)->nat->nat->nat->list nat->sg_state->sg_state->Prop)
    (related:mma_tf32_parameters->bm_dims->Z->gt_arithmetic->(Z->Z)->(Z->Z)->Z->sg_state->Prop) : Prop :=
  let d:=br_dims (bmp_recipe plan) in let arith:=br_arith (bmp_recipe plan) in let v:=bmp_views plan in
  let s:=tmp_shape (bmp_print plan) in let t:=tmp_tile (bmp_print plan) in let grid:=tmp_grid (bmp_print plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in let memory:=listed_memory entries in
  exists batches output_view aview bview allocation final,
  bmm_batches_value values (bmp_batches plan) batches /\
  argument_view values (bv_a v)=Some aview /\ argument_view values (bv_b v)=Some bview /\ argument_view values (bv_c v)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  memory (view_allocation output_view)=Some allocation /\
  let outputs:=seq 0 (Z.to_nat batches*Z.to_nat (bd_m d)*Z.to_nat (bd_n d)) in
  let a:=tc_load_word cfg context memory aview in let bw:=tc_load_word cfg context memory bview in
  let A:=tc_view_words cfg context memory aview in let B:=bmm_b_words d (tc_view_words cfg context memory bview) in
  let rows:=(Z.to_nat batches*Z.to_nat (bd_m d))%nat in let kact:=Z.to_nat (bd_k d) in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun p=>encode_integer (config_byte_order cfg) Store32 (bm_word_at d arith a bw p))
      (map (bm_position d) outputs) (allocation_cells allocation))) /\
  NoDup (map (bm_position d) outputs) /\ (forall idx,In idx outputs -> Z.of_nat (bm_position d idx)<bv_ec v) /\
  (exists actions state,run s t A B rows kact grid actions sg_initial state /\ sg_finished s t rows grid state) /\
  (forall actions state,run s t A B rows kact grid actions sg_initial state ->
    (forall action next,~step s t A B rows kact grid action state next) ->
    sg_finished s t rows grid state /\ related params d (bmp_cap plan) arith a bw batches state).

Theorem source_api_tf32_mma_bmm_refinement_at : forall params,tm_profile_admissible params ->
  forall target (session:source_session target) schedule grid plan values entries native,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  bmm_plan_of false schedule grid (source_api_native_origin target session) (session_schema _ session)=Some plan ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  bmm_refines params target session plan values entries (tm_step native) (tm_run native) bmm_outputs_related.
Proof.
  intros params Admissible target session schedule grid plan values entries native Conforming Responds Selected Input.
  destruct (source_api_tf32_mma_bmm_source target session false schedule grid plan values entries Selected Input)
    as [Sizes [Arith [batches [output_view [aview [bview [allocation [final [Value [Range [Av [Bv [Cv [Execute [Present Bytes]]]]]]]]]]]]]]].
  destruct (bmm_plan_of_sound _ _ _ _ _ _ Selected) as [_ [_ [_ [_ [_ [_ [Count [_ [ShapeIs [TileIs [TileValid GridPos]]]]]]]]]]].
  unfold bmm_refines;cbv zeta.
  exists batches,output_view,aview,bview,allocation,final.
  split;[exact Value|split;[exact Av|split;[exact Bv|split;[exact Cv|split;[exact Execute|split;[exact Present|split;[exact Bytes|]]]]]]].
  destruct (bmm_positions _ _ _ _ _ _ Sizes Range) as [Distinct Inside].
  split;[exact Distinct|split;[exact Inside|]].
  rewrite <-TileIs in TileValid;set (t:=tmp_tile (bmp_print plan)) in *;clearbody t.
  rewrite ShapeIs in *;clear ShapeIs TileIs.
  set (d:=br_dims (bmp_recipe plan)) in *;set (cap:=bmp_cap plan) in *;set (s:=bmm_shape d cap) in *.
  set (cfg:=source_contract_memory target) in *;set (context:=source_subgroup_context target) in *.
  set (memory:=listed_memory entries) in *.
  set (A:=tc_view_words cfg context memory aview);set (B:=bmm_b_words d (tc_view_words cfg context memory bview)).
  set (n:=(Z.to_nat batches*Z.to_nat (bd_m d))%nat);set (k:=Z.to_nat (bd_k d)).
  assert (ValidA:tc_words_valid A) by (intros i;apply tc_load_word_valid).
  assert (ValidB:tc_words_valid B) by (intros i;apply tc_load_word_valid).
  assert (ShapeValid:tm_shape_validb s=true) by reflexivity.
  assert (RowsCap:(n<=gt_rows_cap s)%nat).
  { change (n<=Z.to_nat cap*Z.to_nat (bd_m d))%nat;apply Nat.mul_le_mono_r;lia. }
  assert (Limit:(k<=tm_kact_limit)%nat) by (unfold k;apply Nat2Z.inj_le;rewrite Z2Nat.id by (destruct Sizes;lia);exact Count).
  split.
  - exact (tm_finished_run_exists native s t A B n k _ ShapeValid TileValid RowsCap GridPos params Admissible Conforming Responds
      ValidA ValidB Limit sg_initial (tm_initial_inv native s t A B n k _ TileValid RowsCap GridPos)).
  - intros actions state Runs Maximal.
    pose proof (tm_run_inv_preserved native s t A B n k _ TileValid RowsCap GridPos actions sg_initial state
      (tm_initial_inv native s t A B n k _ TileValid RowsCap GridPos) Runs) as Inv.
    pose proof (tm_maximal_finished native s t A B n k _ ShapeValid TileValid RowsCap GridPos params Admissible Conforming Responds
      ValidA ValidB Limit state Inv Maximal) as Done.
    split;[exact Done|].
    eapply bmm_outputs_from_machine;[exact Sizes|exact Range|exact Arith|lia|].
    intros idx Idx r c.
    exact (tm_finished_outputs_related_at params Admissible native s t A B n k _ state Conforming ShapeValid TileValid RowsCap GridPos
      ValidA ValidB Limit Inv Done idx Idx).
Qed.

(** The clauses a guard-free binding requires give both operands' words. *)
Lemma bmm_domain_words : forall powers normals position cfg context memory values view,
  gfr_has_domain powers normals position=true ->
  value_premises_valid Index64 cfg (execution_access_context context) memory values powers ->
  normal_premises_valid Index64 cfg (execution_access_context context) memory values normals ->
  argument_view values position=Some view ->
  tm_words_in_range (tc_view_words cfg context memory view) /\ tc_words_normal (tc_view_words cfg context memory view).
Proof.
  intros powers normals position cfg context memory values view Domain Powers Normals View.
  unfold gfr_has_domain in Domain;apply Bool.andb_true_iff in Domain as [Power Normal].
  split;[exact (tm_premise_words_in_range cfg context memory values powers position view Powers Power View)|].
  apply existsb_exists in Normal as [clause [Member Same]];apply Nat.eqb_eq in Same.
  unfold normal_premises_valid in Normals;rewrite Forall_forall in Normals.
  destruct (Normals clause Member) as [other [Other Words]];rewrite Same,View in Other;injection Other as <-.
  intros i;unfold tc_view_words;rewrite tc_load_word_premise.
  destruct (premise_word _ _ _ _ _ _) as [raw|] eqn:Word;[exact (Words _ _ Word)|reflexivity].
Qed.

(** Every output the guard-free kernel publishes, related to its source word without a condition. *)
Definition bmm_outputs_bounded params d cap arith a bw batches (state:sg_state) :=
  let s:=bmm_shape d cap in let A:=fun i=>a (Z.of_nat i) in let B:=bmm_b_words d (fun i=>bw (Z.of_nat i)) in
  forall idx,(idx<Z.to_nat batches*Z.to_nat (bd_m d)*Z.to_nat (bd_n d))%nat ->
  let r:=(idx/Z.to_nat (bd_n d))%nat in let c:=(idx mod Z.to_nat (bd_n d))%nat in
  exists v,sg_log_word (sg_log state) idx=Some v /\
    (arith=GtFma -> floating_budget_equiv Binary32 (rna_tf32_mma_budget params s A B (Z.to_nat (bd_k d)) r c) (bm_word_at d arith a bw (bm_position d idx)) v) /\
    (arith=GtTf32 -> tc_output_related (tm_output_budget_at params s A B (Z.to_nat (bd_k d)) r c) (bm_word_at d arith a bw (bm_position d idx)) v).
Theorem bmm_outputs_related_bounded : forall params d cap arith cfg context memory aview bview batches state,
  tm_words_in_range (tc_view_words cfg context memory aview) -> tm_words_in_range (tc_view_words cfg context memory bview) ->
  bmm_outputs_related params d cap arith (tc_load_word cfg context memory aview) (tc_load_word cfg context memory bview) batches state ->
  bmm_outputs_bounded params d cap arith (tc_load_word cfg context memory aview) (tc_load_word cfg context memory bview) batches state.
Proof.
  intros params d cap arith cfg context memory aview bview batches state Ar Br Related;cbv beta delta [bmm_outputs_bounded];intros s A B idx Idx r c.
  destruct (Related idx Idx) as [v [Log Word]];exists v;split;[exact Log|].
  split;intros ->;cbn [bmm_word_related] in Word;[|exact Word].
  apply Word;intros t _;split;[apply Ar|apply Br].
Qed.

Theorem source_api_tf32_mma_bmm_premised_refinement_at : forall params,tmf_profile_admissible params ->
  forall target (session:source_session target) schedule grid plan values entries native powers normals,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  bmm_plan_of true schedule grid (source_api_native_origin target session) (session_schema _ session)=Some plan ->
  bmm_domainb powers normals plan=true ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values powers ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values normals ->
  bmm_refines params target session plan values entries (tm_step_native native) (tm_run_native native) bmm_outputs_bounded.
Proof.
  intros params Admissible target session schedule grid plan values entries native powers normals Conforming Responds Selected Domain Input Powers Normals.
  destruct (source_api_tf32_mma_bmm_source target session true schedule grid plan values entries Selected Input)
    as [Sizes [Arith [batches [output_view [aview [bview [allocation [final [Value [Range [Av [Bv [Cv [Execute [Present Bytes]]]]]]]]]]]]]]].
  destruct (bmm_plan_of_sound _ _ _ _ _ _ Selected) as [Index [_ [_ [_ [_ [_ [Count [_ [ShapeIs [TileIs [TileValid GridPos]]]]]]]]]]].
  change (source_contract_index target=Index64) in Index;rewrite Index in Powers,Normals.
  unfold bmm_domainb in Domain;apply Bool.andb_true_iff in Domain as [DomainA DomainB].
  destruct (bmm_domain_words _ _ _ _ _ _ _ _ DomainA Powers Normals Av) as [Ar An].
  destruct (bmm_domain_words _ _ _ _ _ _ _ _ DomainB Powers Normals Bv) as [Br0 Bn0].
  unfold bmm_refines;cbv zeta.
  exists batches,output_view,aview,bview,allocation,final.
  split;[exact Value|split;[exact Av|split;[exact Bv|split;[exact Cv|split;[exact Execute|split;[exact Present|split;[exact Bytes|]]]]]]].
  destruct (bmm_positions _ _ _ _ _ _ Sizes Range) as [Distinct Inside].
  split;[exact Distinct|split;[exact Inside|]].
  rewrite <-TileIs in TileValid;set (t:=tmp_tile (bmp_print plan)) in *;clearbody t.
  rewrite ShapeIs in *;clear ShapeIs TileIs.
  set (d:=br_dims (bmp_recipe plan)) in *;set (cap:=bmp_cap plan) in *;set (s:=bmm_shape d cap) in *.
  set (cfg:=source_contract_memory target) in *;set (context:=source_subgroup_context target) in *.
  set (memory:=listed_memory entries) in *.
  set (A:=tc_view_words cfg context memory aview) in *;set (B:=bmm_b_words d (tc_view_words cfg context memory bview)).
  set (n:=(Z.to_nat batches*Z.to_nat (bd_m d))%nat);set (k:=Z.to_nat (bd_k d)).
  assert (Br:tm_words_in_range B) by (intros i;apply Br0).
  assert (Bn:tc_words_normal B) by (intros i;apply Bn0).
  assert (ShapeValid:tm_shape_validb s=true) by reflexivity.
  assert (RowsCap:(n<=gt_rows_cap s)%nat).
  { change (n<=Z.to_nat cap*Z.to_nat (bd_m d))%nat;apply Nat.mul_le_mono_r;lia. }
  assert (Limit:(k<=tm_free_kact_limit)%nat) by (unfold k;apply Nat2Z.inj_le;rewrite Z2Nat.id by (destruct Sizes;lia);exact Count).
  split.
  - destruct (tmf_finished_run_exists native s t A B n k _ ShapeValid TileValid RowsCap GridPos params Admissible Conforming Responds
      Ar Br An Bn Limit sg_initial (tm_initial_inv native s t A B n k _ TileValid RowsCap GridPos)) as [actions [state [Runs Finished]]].
    exists actions,state;split;[apply (tm_run_discharged native s t A B n k _ Ar Br An Bn);exact Runs|exact Finished].
  - intros actions state Runs Maximal.
    apply (tm_run_discharged native s t A B n k _ Ar Br An Bn) in Runs.
    pose proof (tm_run_inv_preserved native s t A B n k _ TileValid RowsCap GridPos actions sg_initial state
      (tm_initial_inv native s t A B n k _ TileValid RowsCap GridPos) Runs) as Inv.
    assert (Stuck:forall action next,~tm_step native s t A B n k (tmp_grid (bmp_print plan)) action state next).
    { intros action next Step;apply (Maximal action next);apply (tm_step_discharged native s t A B n k _ Ar Br An Bn);exact Step. }
    pose proof (tmf_maximal_finished native s t A B n k _ ShapeValid TileValid RowsCap GridPos params Admissible Conforming Responds
      Ar Br An Bn Limit state Inv Stuck) as Done.
    split;[exact Done|].
    apply bmm_outputs_related_bounded;[exact Ar|exact Br0|].
    eapply bmm_outputs_from_machine;[exact Sizes|exact Range|exact Arith|exact Count|].
    intros idx Idx r c.
    exact (tmf_finished_outputs_related_at params Admissible native s t A B n k _ state Conforming ShapeValid TileValid RowsCap GridPos
      Ar Br An Bn Limit Inv Done idx Idx).
Qed.

(** ** The A100 binding
    A binding of the pass ([bmm_bind]) on the A100 profile: the component's own admitted session is the source. *)
Theorem tf32_mma_bmm_bound_refinement : forall target (component:source_pipeline_component target) powers normals schedule grid binding values entries native,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  bmm_bind target component powers normals false schedule grid=Some binding ->
  let session:=pipeline_session _ component in
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  bmm_refines a100_mma_tf32_envelope_parameters target session (bmb_plan binding) values entries (tm_step native) (tm_run native) bmm_outputs_related.
Proof.
  intros target component powers normals schedule grid binding values entries native Conforming Responds Bind session Input.
  destruct (bmm_bind_sound _ _ _ _ _ _ _ _ Bind) as [_ [Plan _]].
  exact (source_api_tf32_mma_bmm_refinement_at _ a100_tm_profile_admissible _ _ _ _ _ _ _ _ Conforming Responds Plan Input).
Qed.
Theorem tf32_mma_bmm_bound_premised_refinement : forall target (component:source_pipeline_component target) powers normals schedule grid binding values entries native,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  bmm_bind target component powers normals true schedule grid=Some binding ->
  let session:=pipeline_session _ component in
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values powers ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values normals ->
  bmm_refines a100_mma_tf32_envelope_parameters target session (bmb_plan binding) values entries (tm_step_native native) (tm_run_native native) bmm_outputs_bounded.
Proof.
  intros target component powers normals schedule grid binding values entries native Conforming Responds Bind session Input Powers Normals.
  destruct (bmm_bind_sound _ _ _ _ _ _ _ _ Bind) as [_ [Plan [Domain _]]].
  exact (source_api_tf32_mma_bmm_premised_refinement_at _ a100_tmf_profile_admissible _ _ _ _ _ _ _ _ _ _ Conforming Responds Plan
    (Domain eq_refl) Input Powers Normals).
Qed.
