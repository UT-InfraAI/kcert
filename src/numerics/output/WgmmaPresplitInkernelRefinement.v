(** * The in-kernel pre-split TF32 [wgmma] GEMM (emit/WgmmaPresplitGemmPrinter.v [wpi_native_body]) refines the
    immutable admitted split-TF32 GEMM source numerically, with the pre-split relation over the caller's A and B.

    The in-kernel form is the pre-split kernel without the pre-pass: its source is the ordered GEMM with the
    split body over the caller's [A] and [B] (the source of the A100 split GEMM), and its producer warpgroup
    splits the raw TMA tiles in shared memory. analyses/wgmma/WgmmaPresplitInkernel.v proves that the images
    it leaves are, word for word, the pre-split images over [presplit_words] of the operands it reads. This
    file composes that with the pre-split machine:

    - [wpi_a_view], [wpi_b_view]: the operand rows the boxes read, through the split shape's own index
      functions ([gt_a_index], [gt_b_index]; a batched B's row [b*N + c] is column [c] of batch [b]);
    - [wpi_row_shape]: the row-major split shape over those rows (A row-major and B transposed, both of pitch
      [K], B batched as the source's); its chain and its budget over the rows are the source's chain and budget
      over [A] and [B] ([wpi_chain], [wpi_budget]);
    - [wpi_matches], [wpi_bmatches]: the pre-split shape of the in-kernel plan ([wpi_presplit_shape]) matches
      the row shape for the [PresplitRows] stage, unbatched or batched
      (analyses/numerics/WgmmaPresplitCaller.v [gpc_matches], [gpc_bmatches]);
    - [wpi_caller_machine_at]: for every caller, the machine instance has a valid shape and plan, the
      in-kernel images are staged images of it under the guard, and every word a run publishes is the split
      chain of the caller's [A] and [B] or within [wsg_output_budget] of it ([wsg_outputs_related]): the
      pre-split relation of the separate-pre-pass pipeline (WgmmaPresplitCallerRefinement.v), over the same
      caller words;
    - [source_api_presplit_inkernel_refinement_at] (and [_documented]): the same at the source API, for every
      caller the original contract accepts, with the source run writing [gt_chain] at every active output.

    The device premise [wgmma_tf32_numerical_conformance params] is an explicit hypothesis, as for the
    pre-split kernel; there is no other premise: unlike the separate-pre-pass pipeline, no exact stage writes
    the hi and lo words, so the tested premise that it writes [presplit_words] is not needed. The
    correspondence between the printed MLIR/PTX and the machine (the TMA copies of the raw tiles, the
    transposing copy, the split arithmetic of the converter, its named barrier and proxy fence, the mbarriers
    and their phases, register reallocation, [wgmma] groups and waits, the promotion, the guard fold and the
    vote) remains the external printer and backend boundary. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured
 ExecutionOutcome StaticTypes RuntimeTypes FloatingBits.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup
 LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm WgmmaTf32Contraction WgmmaSplitTf32Contraction
 WgmmaExpandedTf32Contraction WgmmaWideContraction PresplitTf32Gemm WgmmaPresplitContraction PresplitStage.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput Tf32SourceTemplate Tf32SourceValues.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry GemmSourceTemplate GemmSourceFacts
 GemmSourceKernel GemmSourceValues GemmRecipe GemmSourceIteration GemmSourcePrefix.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaTf32Output WgmmaGemmPlan WgmmaSplitOutput WgmmaWidePlan
 WgmmaPresplitWords WgmmaPresplitPlan WgmmaPresplitInkernel.
From Kcert.Analyses.numerics Require Import WgmmaSplitNumerics WgmmaGemmNumerics WgmmaPresplitNumerics WgmmaPresplitCaller.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Emit Require Import WgmmaTf32GemmPrinter WgmmaWideGemmPrinter WgmmaPresplitGemmPrinter ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
 SourceSubgroupAdmission SourceWarpFoldAdmission.
From Kcert.Core Require Import OrderedTileGemmRefinement.
From Kcert.Numerics.output Require Import WgmmaPresplitNativeRefinement.
Import ListNotations.
Open Scope nat_scope.

(** ** The operand rows and the row shape *)
Definition wpi_a_view (gc:gt_shape) (A:nat->Z) : nat->nat->Z := fun r k=>A (gt_a_index gc r k).
Definition wpi_b_view (gc:gt_shape) (B:nat->Z) : nat->nat->Z :=
  fun row k=>B (gt_b_index gc (row/gt_columns gc*gt_batch_rows (gt_operands gc)) k (row mod gt_columns gc)).
Definition wpi_row_shape (gc:gt_shape) (K:nat) : gt_shape :=
  {|gt_rows_cap:=gt_rows_cap gc;gt_columns:=gt_columns gc;gt_pitch:=K;gt_arith:=GtSplitTf32;
    gt_operands:={|gt_a_transposed:=false;gt_b_transposed:=true;gt_b_pitch:=K;
      gt_batch_rows:=gt_batch_rows (gt_operands gc);gt_batch_stride:=gt_columns gc*K;
      gt_a_batched:=false;gt_a_batch_stride:=0;gt_batch_shift:=false|};gt_mask:=gt_mask gc|}.

Lemma wpi_a_word : forall gc K (A:nat->Z) r k,0<K -> k<K ->
  wpi_flat (wpi_a_view gc A) K (gt_a_index (wpi_row_shape gc K) r k)=A (gt_a_index gc r k).
Proof.
  intros gc K A r k Kpos Kk;unfold wpi_flat,wpi_a_view.
  change (gt_a_index (wpi_row_shape gc K) r k) with (r*K+k).
  destruct (gpc_row_index K r Kpos k Kk) as [D M];rewrite D,M;reflexivity.
Qed.
Lemma wpi_b_word : forall gc K (B:nat->Z) r k c,0<K -> k<K -> c<gt_columns gc ->
  wpi_flat (wpi_b_view gc B) K (gt_b_index (wpi_row_shape gc K) r k c)=B (gt_b_index gc r k c).
Proof.
  intros gc K B r k c Kpos Kk Cc;unfold wpi_flat,wpi_b_view.
  set (N:=gt_columns gc) in *.
  destruct (gt_batch_rows (gt_operands gc)) as [|p] eqn:Rb.
  - assert (I0:gt_b_index (wpi_row_shape gc K) r k c=c*K+k).
    { unfold gt_b_index,gt_b_inner;cbn [wpi_row_shape gt_operands gt_batch_rows gt_b_transposed gt_b_pitch];rewrite Rb;reflexivity. }
    rewrite I0;destruct (gpc_row_index K c Kpos k Kk) as [D M];rewrite D,M.
    rewrite (Nat.mod_small c N Cc).
    unfold gt_b_index;rewrite Rb;reflexivity.
  - assert (I1:gt_b_index (wpi_row_shape gc K) r k c=(r/S p*N+c)*K+k).
    { unfold gt_b_index,gt_b_inner;cbn [wpi_row_shape gt_operands gt_batch_rows gt_b_transposed gt_b_pitch gt_batch_stride
        gt_columns];rewrite Rb;fold N;nia. }
    rewrite I1;destruct (gpc_row_index K (r/S p*N+c) Kpos k Kk) as [D M];rewrite D,M.
    assert (Npos:N<>0) by lia.
    assert (Dq:(r/S p*N+c)/N=r/S p) by (rewrite (Nat.div_add_l (r/S p) N c Npos),(Nat.div_small c N Cc);apply Nat.add_0_r).
    assert (Mq:(r/S p*N+c) mod N=c) by (rewrite Nat.add_comm,Nat.Div0.mod_add;apply Nat.mod_small;exact Cc).
    rewrite Dq,Mq.
    unfold gt_b_index;rewrite Rb.
    replace (r/S p*S p/S p) with (r/S p) by (rewrite Nat.div_mul;lia).
    reflexivity.
Qed.

(** The source's chain over [A] and [B] is the row shape's chain over the rows. *)
Theorem wpi_chain : forall gc K (A B:nat->Z) kact r c,gt_arith gc=GtSplitTf32 -> 0<K -> kact<=K -> c<gt_columns gc ->
  gt_chain gc A B kact r c=gt_chain (wpi_row_shape gc K) (wpi_flat (wpi_a_view gc A) K) (wpi_flat (wpi_b_view gc B) K) kact r c.
Proof.
  intros gc K A B kact r c Arith Kpos Kact Cc;unfold gt_chain;apply wgg_fold_ext;intros acc j In;apply in_seq in In.
  rewrite wpi_a_word,wpi_b_word by lia.
  unfold gt_step;rewrite Arith;reflexivity.
Qed.
(** And so is its budget. *)
Theorem wpi_budget : forall params gc K (A B:nat->Z) kact r c,0<K -> kact<=K -> c<gt_columns gc ->
  wsg_output_budget params gc A B kact r c=
  wsg_output_budget params (wpi_row_shape gc K) (wpi_flat (wpi_a_view gc A) K) (wpi_flat (wpi_b_view gc B) K) kact r c.
Proof.
  intros params gc K A B kact r c Kpos Kact Cc;unfold wsg_output_budget.
  rewrite (sg_norm_words gc (wpi_row_shape gc K) A (wpi_flat (wpi_a_view gc A) K) B (wpi_flat (wpi_b_view gc B) K)
    kact r r c c);[reflexivity| |].
  - intros j J;symmetry;apply wpi_a_word;lia.
  - intros j J;symmetry;apply wpi_b_word;lia.
Qed.

(** ** The pre-split shape of the plan matches the row shape *)
Lemma wpi_pitch_presplit : forall K,wpi_pitch K=presplit_pitch K.
Proof. reflexivity. Qed.
Lemma wpi_batches_value : forall gc K,gps_batches (wpi_presplit_shape gc K)=wpi_batches gc.
Proof. reflexivity. Qed.
Lemma wpi_batches_rows : forall gc,0<gt_batch_rows (gt_operands gc) ->
  gt_rows_cap gc mod gt_batch_rows (gt_operands gc)=0 -> wpi_batches gc*gt_batch_rows (gt_operands gc)=gt_rows_cap gc.
Proof.
  intros gc P M;unfold wpi_batches;destruct (gt_batch_rows (gt_operands gc)) as [|p] eqn:Rb;[lia|].
  pose proof (Nat.div_mod (gt_rows_cap gc) (S p) ltac:(lia)) as E;rewrite M,Nat.add_0_r in E.
  replace ((gt_rows_cap gc+S p-1)/S p) with (gt_rows_cap gc/S p);[lia|].
  apply (Nat.div_unique _ _ _ p);lia.
Qed.
Theorem wpi_matches : forall gc K,gt_batch_rows (gt_operands gc)=0 ->
  gpc_matches (wpi_row_shape gc K) (wpi_presplit_shape gc K) PresplitRows PresplitRows (gt_rows_cap gc) K.
Proof.
  intros gc K Rb;split;cbn [wpi_row_shape wpi_presplit_shape gt_operands gt_batch_rows gps_columns gt_columns gps_pitch
    gps_a_lo gps_b_lo gps_batch_rows];try reflexivity.
  - split;cbn;try reflexivity;try exact Rb;split;reflexivity.
  - unfold wpi_batches;rewrite Rb;unfold wpi_pitch,presplit_pitch;nia.
  - exact Rb.
Qed.
Theorem wpi_bmatches : forall gc K,0<gt_batch_rows (gt_operands gc) ->
  gt_rows_cap gc mod gt_batch_rows (gt_operands gc)=0 ->
  gpc_bmatches (wpi_row_shape gc K) (wpi_presplit_shape gc K) PresplitRows PresplitRows
    (gt_batch_rows (gt_operands gc)) K (wpi_batches gc).
Proof.
  intros gc K P M;pose proof (wpi_batches_rows gc P M) as Rows.
  set (RB:=gt_batch_rows (gt_operands gc)) in *.
  split;cbn [wpi_row_shape wpi_presplit_shape gt_operands gt_batch_rows gps_columns gt_columns gps_pitch
    gps_a_lo gps_b_lo gps_batch_rows gps_batch_stride];fold RB;try reflexivity.
  - split;cbn;fold RB;try reflexivity;try exact P;try exact I.
    intros B r c k Rr Cc Kk;unfold presplit_operand,gt_b_index,gt_b_inner;cbn;fold RB.
    destruct RB as [|p];[lia|];f_equal;nia.
  - rewrite <-Rows at 1;unfold wpi_pitch,presplit_pitch;nia.
  - destruct (Nat.eqb RB 0) eqn:E;[apply Nat.eqb_eq in E;lia|reflexivity].
Qed.

(** ** The machine *)
Theorem wpi_caller_machine_at : forall params,wsp_profile_admissible params ->
  forall native fast gc K grid (A B:nat->Z) rows kact,
  wgmma_tf32_numerical_conformance params native -> (fast=true -> wpl_fast kact=true) ->
  gt_arith gc=GtSplitTf32 -> 0<gt_columns gc -> 0<K -> kact<=K -> presplit_pitch K<=wsp_depth_limit ->
  tc_words_valid A -> tc_words_valid B -> 0<rows -> rows<=gt_rows_cap gc ->
  gt_batch_rows (gt_operands gc) mod 128=0 ->
  (gt_batch_rows (gt_operands gc)=0 \/ gt_rows_cap gc mod gt_batch_rows (gt_operands gc)=0) ->
  let gs:=wpi_presplit_shape gc K in let s:=wpl_shape gs rows kact in let pad:=wgg_pad kact in
  let XA:=wpi_a_view gc A in let XB:=wpi_b_view gc B in
  let WA:=presplit_words PresplitRows (gt_rows_cap gc) K (wpi_flat XA K) in
  let WB:=presplit_words PresplitRows (gps_batches gs*gt_columns gc) K (wpi_flat XB K) in
  wsp_shape_validb s=true /\
  (forall base tile,wpl_base_validb base=true -> wg_plan_validb (wsp_shape s) (wpl_plan s grid base) tile=true) /\
  (forall base tile,(0<=base)%Z -> (base mod 1024=0)%Z -> wpl_batch gs s tile<gps_batches gs ->
    wpm_guardb fast s (wps_xa gs WA pad) (wps_xb gs (gps_b_at gs WB (wg_tile_row s tile)) pad) tile=true ->
    wg_staged (wsp_shape s) (wpl_plan s grid base) (wx_a s (wps_xa gs WA pad))
      (wx_b s (wps_xb gs (gps_b_at gs WB (wg_tile_row s tile)) pad)) tile
      (wpi_image_a XA K pad s grid base tile) (wpi_bimage_b gs XB K pad s grid base tile)) /\
  (forall base actions state,
    wpm_brun native fast s (wpl_plan s grid base) grid (wps_xa gs WA pad)
      (fun row=>wps_xb gs (gps_b_at gs WB row) pad) actions wg_initial state ->
    wsg_outputs_related params gc A B rows kact state).
Proof.
  intros params Admissible native fast gc K grid A B rows kact Conforming Weaker Arith Columns Kpos Kact Limit Av Bv Positive
    Rows Batch Whole gs s pad XA XB WA WB.
  destruct (presplit_pitch_bound K) as [Ge _].
  assert (VA:forall r k,floating_raw_valid Binary32 (XA r k)) by (intros r k;apply Av).
  assert (VB:forall r k,floating_raw_valid Binary32 (XB r k)) by (intros r k;apply Bv).
  pose proof (wpi_words_valid (gt_rows_cap gc) K XA VA) as WAv.
  pose proof (wpi_words_valid (gps_batches gs*gt_columns gc) K XB VB) as WBv.
  destruct (wps_caller_machine_at params Admissible native gs grid WA WB rows kact Conforming Columns
    ltac:(cbn [gs wpi_presplit_shape gps_pitch];rewrite wpi_pitch_presplit;lia)
    ltac:(cbn [gs wpi_presplit_shape gps_pitch];rewrite wpi_pitch_presplit;exact Limit)
    WAv WBv Positive Batch) as [Valid [Plan [Stage Run]]].
  fold gs s pad in Valid,Plan,Stage,Run.
  split;[exact Valid|split;[exact Plan|split]].
  - (* staging *)
    intros base tile B0 B1024 Bt Guard.
    apply (wpi_staged_ext _ _ _ _ _ (wpl_image_a gs WA pad s grid base tile) (wpl_bimage_b gs WB pad s grid base tile)).
    + intros st address;apply (wpi_image_a_presplit gs XA (gt_rows_cap gc) K WA).
      * reflexivity.
      * reflexivity.
      * unfold s,wpl_shape;simpl;lia.
      * exact Kpos.
      * intros i _;reflexivity.
    + intros st address;apply (wpi_bimage_b_presplit gs XB K);try reflexivity;try lia.
      cbn [gs wpi_presplit_shape gps_batch_stride gps_columns].
      destruct (Nat.eqb (gt_batch_rows (gt_operands gc)) 0) eqn:E;[|reflexivity].
      apply Nat.eqb_eq in E;unfold wpl_batch;cbn [gs wpi_presplit_shape gps_batch_rows];rewrite E,Nat.div_0_r;reflexivity.
    + exact (Stage base tile B0 B1024 Bt (wpi_guard_weaken _ _ _ _ _ _ Weaker Guard)).
  - (* the published words *)
    intros base actions state R index word In.
    destruct (wpl_shape_facts gs rows kact) as [M8 Depth];fold s in M8,Depth;fold pad in Depth.
    assert (LimitS:wg_depth s<=wsp_depth_limit).
    { apply (wsg_depth_limit kact s Depth);cbn [gs wpi_presplit_shape gps_pitch] in *;lia. }
    pose proof (wps_brun_related params Admissible native fast s (wpl_plan s grid base) grid gs WA WB pad kact actions
      wg_initial state Conforming (ww_tile_n_valid WwSplit) M8 LimitS Depth WAv WBv (wps_mod128_mod64 _ Batch)
      (fun index word In=>False_ind _ In) R) as Rel.
    assert (Av0:tc_words_valid (wpi_flat XA K)) by (intros i;apply VA).
    assert (Bv0:tc_words_valid (wpi_flat XB K)) by (intros i;apply VB).
    destruct (Nat.eq_dec (gt_batch_rows (gt_operands gc)) 0) as [Rb0|RbP].
    + (* unbatched *)
      assert (Unb:gps_batch_rows gs=0) by exact Rb0.
      pose proof (wps_boutputs_unbatched _ _ _ _ _ _ _ _ Unb Rel) as Rel0.
      assert (One:gps_batches gs=1) by (unfold gps_batches;rewrite Unb;reflexivity).
      assert (Wb:presplit_written PresplitRows (gps_columns gs) K (wpi_flat XB K) WB)
        by (intros i _;unfold WB;rewrite One,Nat.mul_1_l;reflexivity).
      destruct (wpc_outputs_caller params (wpi_row_shape gc K) gs PresplitRows PresplitRows (gt_rows_cap gc) K
        (wpi_flat XA K) (wpi_flat XB K) WA WB rows kact state (wpi_matches gc K Rb0) Av0 Bv0
        (fun i _=>eq_refl) Wb Kact Rows Rel0 index word In) as [row [col [Ro [C [E X]]]]].
      exists row,col;split;[exact Ro|split;[exact C|split;[exact E|]]].
      rewrite (wpi_chain gc K A B kact row col Arith Kpos Kact C),(wpi_budget params gc K A B kact row col Kpos Kact C).
      exact X.
    + (* batched *)
      assert (Rp:0<gt_batch_rows (gt_operands gc)) by lia.
      destruct Whole as [Contra|Whole];[lia|].
      pose proof (wpi_batches_rows gc Rp Whole) as BR.
      pose proof (wpi_bmatches gc K Rp Whole) as Match.
      assert (Wa:presplit_written PresplitRows (wpi_batches gc*gt_batch_rows (gt_operands gc)) K (wpi_flat XA K) WA)
        by (intros i _;unfold WA;rewrite BR;reflexivity).
      assert (Wb:presplit_written PresplitRows (wpi_batches gc*gps_columns gs) K (wpi_flat XB K) WB)
        by (intros i _;reflexivity).
      destruct (Rel index word In) as [row [col [Ro [C [E X]]]]].
      change (WgmmaTf32Contraction.wg_rows s) with rows in Ro;change (WgmmaTf32Contraction.wg_cols s) with (gt_columns gc) in C.
      exists row,col;split;[exact Ro|split;[exact C|split;[exact E|]]].
      assert (Rr:row<wpi_batches gc*gt_batch_rows (gt_operands gc)) by lia.
      unfold s,pad in X.
      rewrite (wpc_bbudget params (wpi_row_shape gc K) gs PresplitRows PresplitRows (gt_batch_rows (gt_operands gc)) K
        (wpi_batches gc) (wpi_flat XA K) (wpi_flat XB K) WA WB rows kact row col Match Av0 Bv0 Wa Wb Kact Rr C) in X.
      rewrite (gps_bchain_presplit (wpi_row_shape gc K) gs PresplitRows PresplitRows (gt_batch_rows (gt_operands gc)) K
        (wpi_batches gc) (wpi_flat XA K) (wpi_flat XB K) WA WB kact row col Match Av0 Bv0 Wa Wb Kact Rr C) in X.
      rewrite (wpi_chain gc K A B kact row col Arith Kpos Kact C),(wpi_budget params gc K A B kact row col Kpos Kact C).
      exact X.
Qed.

(** ** The source API *)
Lemma wpi_recipe_formb_facts : forall recipe,wpi_recipe_formb recipe=true ->
  gmr_arith recipe=GtSplitTf32 /\ gm_mask_of (gmr_syntax recipe)=GtMaskNone.
Proof.
  intros recipe F;unfold wpi_recipe_formb in F.
  destruct (gmr_arith recipe),(gm_mask_of (gmr_syntax recipe));try discriminate;split;reflexivity.
Qed.
Lemma wpi_gate_facts : forall gc rows_upper count_upper,wpi_shape_gateb gc rows_upper count_upper=true ->
  (0<rows_upper-1)%Z /\ (0<count_upper-1)%Z /\ presplit_pitch (Z.to_nat (count_upper-1))<=wsp_depth_limit /\
  gt_batch_rows (gt_operands gc) mod 128=0 /\
  (gt_batch_rows (gt_operands gc)=0 \/ Z.to_nat (rows_upper-1) mod gt_batch_rows (gt_operands gc)=0).
Proof.
  intros gc ru cu Gate;unfold wpi_shape_gateb in Gate;repeat rewrite Bool.andb_true_iff in Gate.
  destruct Gate as [[[[[[[[R C] _] Limit] _] _] _] Batch] _].
  apply Z.ltb_lt in R,C;apply Nat.leb_le in Limit.
  split;[exact R|split;[exact C|split;[exact Limit|]]].
  destruct (gt_batch_rows (gt_operands gc)) as [|p] eqn:Rb;[split;[reflexivity|left;reflexivity]|].
  repeat rewrite Bool.andb_true_iff in Batch;destruct Batch as [[[M128 _] Whole] _].
  apply Nat.eqb_eq in M128,Whole;split;[exact M128|right;exact Whole].
Qed.

Theorem source_api_presplit_inkernel_refinement_views_at : forall params,wsp_profile_admissible params ->
  forall target (session:source_session target) bits sites source function plan values entries native,
  wgmma_tf32_numerical_conformance params native ->
  let original:=source_api_native_origin target session in
  wpi_native_plan_of (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall given,gm_check_recipe function=Some given ->
  let gc:=wpip_shape plan in let K:=wpip_count plan in let grid:=wpip_grid plan in
  let gs:=wpi_presplit_shape gc K in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation final,
  nth_error values (gpos_rows (gmr_positions given))=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  nth_error values (gpos_count (gmr_positions given))=Some (ScalarBinding (Bits Index (Z.of_nat kact))) /\
  argument_view values (gpos_a (gmr_positions given))=Some aview /\
  argument_view values (gpos_b (gmr_positions given))=Some bview /\
  argument_view values (gpos_c (gmr_positions given))=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (gt_chain gc A B kact (index/gt_columns gc) (index mod gt_columns gc))) (seq 0 (rows*gt_columns gc))
      (allocation_cells allocation))) /\
  ((0<rows)%nat ->
    let fast:=wpi_fast (gt_a_batched (gt_operands gc)) kact rows (gt_rows_cap gc) in
    let s:=wpl_shape gs rows kact in let pad:=wgg_pad kact in
    let XA:=wpi_a_view gc A in let XB:=wpi_b_view gc B in
    let WA:=presplit_words PresplitRows (gt_rows_cap gc) K (wpi_flat XA K) in
    let WB:=presplit_words PresplitRows (gps_batches gs*gt_columns gc) K (wpi_flat XB K) in
    wsp_shape_validb s=true /\
    (forall base tile,wpl_base_validb base=true -> wg_plan_validb (wsp_shape s) (wpl_plan s grid base) tile=true) /\
    (forall base tile,(0<=base)%Z -> (base mod 1024=0)%Z -> (wpl_batch gs s tile<gps_batches gs)%nat ->
      wpm_guardb fast s (wps_xa gs WA pad) (wps_xb gs (gps_b_at gs WB (wg_tile_row s tile)) pad) tile=true ->
      wg_staged (wsp_shape s) (wpl_plan s grid base) (wx_a s (wps_xa gs WA pad))
        (wx_b s (wps_xb gs (gps_b_at gs WB (wg_tile_row s tile)) pad)) tile
        (wpi_image_a XA K pad s grid base tile) (wpi_bimage_b gs XB K pad s grid base tile)) /\
    (forall base actions state,
      wpm_brun native fast s (wpl_plan s grid base) grid (wps_xa gs WA pad)
        (fun row=>wps_xb gs (gps_b_at gs WB row) pad) actions wg_initial state ->
      wsg_outputs_related params gc A B rows kact state)).
Proof.
  intros params Admissible target session bits sites source function plan values entries native Conforming original Selected
    BoundPlan Input given Given gc K grid gs cfg context memory.
  destruct (wpi_native_plan_requires_recipe _ _ _ _ _ _ Selected)
    as [actual [recipe [Origin [Bits [Tma [GmRecipe [Matches [Flag [Form
      [block [gridz [a_extent [b_extent [c_extent [rows_upper [count_upper [Dimensions [AExtent [BExtent [CExtent
      [RowsSite [CountSite [ShapeIs [CountIs [Block [GridPositive [GridIs [Gate Extents]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  rewrite GmRecipe in Given;injection Given as <-.
  fold gc in ShapeIs,Gate,Extents;fold K in CountIs.
  destruct (wpi_recipe_formb_facts _ Form) as [ArithIs MaskIs].
  destruct (wpi_gate_facts _ _ _ Gate) as [RowsPos [CountPos [Limit [Batch Whole]]]].
  destruct (gm_check_recipe_sound _ _ GmRecipe) as [Decoded SourceRecipe].
  destruct (gm_source_recipe_sound _ _ _ _ _ _ SourceRecipe)
    as [Described [Ids [Arith [Dims [SourceChecked [APosition [BPosition [CPosition [RowsPosition [CountPosition
      [Views [RowsAt CountAt]]]]]]]]]]]].
  set (syntax:=gmr_syntax recipe) in *;set (ids:=gmr_ids recipe) in *;set (arith:=gmr_arith recipe) in *;
    set (d:=gmr_dims recipe) in *;set (positions:=gmr_positions recipe) in *.
  set (form:=gm_form_of syntax) in *.
  pose proof (gm_source_checkb_sound _ _ _ _ _ SourceChecked) as Facts.
  pose proof (gsf_columns_positive _ _ _ _ _ Facts) as ColumnsPositive.
  assert (Consistent:gm_batch_consistent form d).
  { split;[exact (gsf_brows_positive _ _ _ _ _ Facts)|intros Unbatched;exact (proj1 (gsf_batch_absent _ _ _ _ _ Facts Unbatched))]. }
  unfold gm_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[AView BView] OutputView] ReadViews].
  unfold gm_origin_matchesb in Matches.
  destruct (subgroup_origin_index original) eqn:Index;[discriminate|].
  apply Bool.andb_true_iff in Matches as [SameParameters Body].
  apply (list_equalb_spec _ _ subgroup_origin_parameter_eqb_spec) in SameParameters.
  apply structured_region_equalb_spec in Body.
  unfold wf_describe in Described.
  destruct (wf_parse _) as [parsed|];[|discriminate].
  destruct (structured_region_equalb _ (wf_kernel parsed)) eqn:Kernel_shape;[|discriminate];injection Described as Same;subst parsed.
  apply structured_region_equalb_spec in Kernel_shape.
  change (source_contract_index target=Index64) in Index.
  destruct (source_api_checked_input_contract _ _ _ _ _ Input) as [Contract Globals].
  change (input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (subgroup_origin_parameters original)) (session_schema _ session) values entries) in Contract.
  rewrite Index in Contract.
  destruct (source_api_execute_total _ _ _ _ _ Input) as [final Execute].
  pose proof Execute as Run;unfold source_api_execute in Run;rewrite Input in Run.
  unfold source_api_run in Run;cbn [initial_source_stage stage_checked] in Run.
  destruct (attach_arguments _ values) as [arguments| | | |] eqn:Attached;try discriminate.
  change (attach_arguments (subgroup_origin_parameters original) values=Returned arguments) in Attached.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ (session_admission _ session)))
    as [Attributions [Unique [Integers [Identity [IdsChecked [Types [Program [FunctionCheck [Launch Rest]]]]]]]]].
  assert (ParameterEnvironment:parameter_environment (subgroup_origin_parameters original) values (argument_environment arguments)).
  { eapply attached_parameter_environment;[exact Unique|exact Attached]. }
  assert (ContextChecked:check_execution_context Index64 (source_subgroup_context target)=Returned tt).
  { rewrite <-Index;apply serial_execution_context_checked;exact Launch. }
  change (eval_region_in_context
    (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    (source_contract_index target) (source_contract_memory target) (source_subgroup_context target) ReturnExit []
    (subgroup_origin_body original) (argument_environment arguments) (listed_memory entries)=Returned ([],final)) in Run.
  remember (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    as budget eqn:Budget in Run.
  rewrite Index,Body,Kernel_shape in Run.
  rewrite SameParameters in Contract,ParameterEnvironment.
  set (parameters:=decoded_function_parameters (gmr_decoded recipe)) in *.
  (* The caller bounds on [rows] and [kact]. *)
  destruct (gt_site_upper_member _ _ _ _ RowsSite) as [RowsMember RowsUpper].
  destruct (gt_site_upper_member _ _ _ _ CountSite) as [CountMember CountUpper].
  pose proof (subgroup_bound_plan_upper _ _ _ _ _ _ _ _ BoundPlan RowsMember) as RowsBound.
  pose proof (subgroup_bound_plan_upper _ _ _ _ _ _ _ _ BoundPlan CountMember) as CountBoundPlan.
  rewrite SameParameters in RowsBound,CountBoundPlan.
  destruct (native_index_upper_sound _ _ _ _ _ _ _ _ Contract RowsBound) as [rows [RowsValue [_ [RowsRange _]]]].
  destruct (native_index_upper_sound _ _ _ _ _ _ _ _ Contract CountBoundPlan) as [kact [CountValue [_ [CountRange _]]]].
  destruct (ParameterEnvironment _ _ _ RowsAt) as [rows_binding [RowsBinding RowsKnown]].
  rewrite RowsValue in RowsBinding;injection RowsBinding as <-.
  destruct (ParameterEnvironment _ _ _ CountAt) as [count_binding [CountBinding CountKnown]].
  rewrite CountValue in CountBinding;injection CountBinding as <-.
  (* Views. *)
  rewrite SameParameters in Flag;apply wf_noalias_mask_selected in Flag.
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment AView) as [aview [Ha _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment BView) as [bview [Hb _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment OutputView) as [output_view [ViewBound _]].
  destruct (wf_position_from_sound _ _ _ _ CPosition) as [_ [out_type ViewAt]];rewrite Nat.sub_0_r in ViewAt.
  destruct (ParameterEnvironment _ _ _ ViewAt) as [view_binding [ViewValue ViewKnown]].
  rewrite ViewBound in ViewKnown;injection ViewKnown as <-.
  assert (Output:argument_view values (gpos_c positions)=Some output_view)
    by (unfold argument_view;rewrite ViewValue;reflexivity).
  (* Source sizes. *)
  rewrite ShapeIs in Extents;unfold wg_recipe_shape in Extents.
  assert (Sizes:gm_source_sizes form d rows kact)
    by exact (gm_plan_sizes form arith d _ _ rows_upper count_upper a_extent b_extent c_extent rows kact Extents Consistent
      (gsf_ab_batched _ _ _ _ _ Facts)
      RowsUpper CountUpper RowsRange CountRange).
  set (N:=Z.of_nat (gmd_columns d)) in *.
  destruct (gm_source_kernel_bytes form arith syntax ids d parameters (gpos_c positions) cfg context Facts OutputView ReadViews
    (ex_intro _ out_type ViewAt) (argument_environment arguments) (session_schema _ session) values entries output_view aview bview
    rows kact budget [] final Contract Flag ParameterEnvironment Output ContextChecked Ha Hb RowsKnown ltac:(lia)
    CountKnown ltac:(lia) Sizes Run)
    as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows);set (k:=Z.to_nat kact).
  assert (Seq:Z.to_nat (rows*N)=(n*gmd_columns d)%nat) by (unfold n,N;lia).
  fold N in Bytes;rewrite Seq in Bytes.
  (* The machine shape is the source's. *)
  assert (MachineShape:gc=gm_machine_shape form arith d (gm_mask_of syntax) (Z.to_nat (rows_upper-1)))
    by (rewrite ShapeIs;reflexivity).
  assert (OutputChain:forall A B r c,gt_output gc A B k r c=gt_chain gc A B k r c).
  { intros A B r c;unfold gt_output;rewrite MachineShape;cbn [gt_mask gm_machine_shape];fold syntax in MaskIs;rewrite MaskIs;reflexivity. }
  assert (SourceWord:forall index,gm_source_word form arith syntax d cfg context memory aview bview kact index=
    gt_chain gc (tc_view_words cfg context memory aview) (tc_view_words cfg context memory bview) k
      (index/gt_columns gc) (index mod gt_columns gc)).
  { intros index;rewrite <-OutputChain,MachineShape;cbn [gm_machine_shape gt_columns].
    replace kact with (Z.of_nat k) by (unfold k;lia);apply gm_source_word_value;[exact ColumnsPositive|exact Consistent]. }
  assert (AArgument:argument_view values (gpos_a positions)=Some aview).
  { destruct (wf_position_from_sound _ _ _ _ APosition) as [_ [a_type AAt]];rewrite Nat.sub_0_r in AAt.
    destruct (ParameterEnvironment _ _ _ AAt) as [a_binding [AValue AKnown]].
    rewrite Ha in AKnown;injection AKnown as <-;unfold argument_view;rewrite AValue;reflexivity. }
  assert (BArgument:argument_view values (gpos_b positions)=Some bview).
  { destruct (wf_position_from_sound _ _ _ _ BPosition) as [_ [b_type BAt]];rewrite Nat.sub_0_r in BAt.
    destruct (ParameterEnvironment _ _ _ BAt) as [b_binding [BValue BKnown]].
    rewrite Hb in BKnown;injection BKnown as <-;unfold argument_view;rewrite BValue;reflexivity. }
  pose proof RowsValue as RowsArgument;replace rows with (Z.of_nat n) in RowsArgument by (unfold n;lia).
  pose proof CountValue as CountArgument;replace kact with (Z.of_nat k) in CountArgument by (unfold k;lia).
  exists n,k,output_view,aview,bview,allocation,final.
  split;[exact RowsArgument|split;[exact CountArgument|split;[exact AArgument|split;[exact BArgument|split;[exact Output|]]]]].
  split;[exact Execute|split;[exact Present|]].
  cbv zeta.
  assert (Columns:gt_columns gc=gmd_columns d) by (rewrite MachineShape;reflexivity).
  split.
  - (* the source bytes *)
    rewrite Columns.
    erewrite gt_reference_cells_ext;[exact Bytes|].
    intros index _;unfold gm_source_payload;rewrite SourceWord,Columns;reflexivity.
  - (* the machine *)
    intros Rows.
    assert (Valid:forall view,tc_words_valid (tc_view_words cfg context memory view))
      by (intros view i;apply tc_load_word_valid).
    assert (GcArith:gt_arith gc=GtSplitTf32) by (rewrite MachineShape;exact ArithIs).
    assert (RowsCap:gt_rows_cap gc=Z.to_nat (rows_upper-1)) by (rewrite MachineShape;reflexivity).
    assert (Kpos:(0<K)%nat) by (rewrite CountIs;lia).
    assert (Kk:(k<=K)%nat) by (unfold k;rewrite CountIs;lia).
    assert (Rn:(n<=gt_rows_cap gc)%nat) by (unfold n;rewrite RowsCap;lia).
    assert (LimitK:presplit_pitch K<=wsp_depth_limit) by (rewrite CountIs;exact Limit).
    assert (WholeC:gt_batch_rows (gt_operands gc)=0 \/ gt_rows_cap gc mod gt_batch_rows (gt_operands gc)=0)
      by (rewrite RowsCap;exact Whole).
    exact (wpi_caller_machine_at params Admissible native (wpi_fast (gt_a_batched (gt_operands gc)) k n (gt_rows_cap gc))
      gc K grid _ _ n k Conforming (wpi_fast_pre _ _ _ _) GcArith ltac:(rewrite Columns;exact ColumnsPositive) Kpos Kk
      LimitK (Valid aview) (Valid bview) Rows Rn Batch WholeC).
Qed.

Theorem source_api_presplit_inkernel_refinement_views_documented : forall target (session:source_session target) bits sites source
  function plan values entries native,
  h100_wgmma_tf32_documented_conformance native ->
  let original:=source_api_native_origin target session in
  wpi_native_plan_of (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall given,gm_check_recipe function=Some given ->
  let gc:=wpip_shape plan in let K:=wpip_count plan in let grid:=wpip_grid plan in
  let gs:=wpi_presplit_shape gc K in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation final,
  nth_error values (gpos_rows (gmr_positions given))=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  nth_error values (gpos_count (gmr_positions given))=Some (ScalarBinding (Bits Index (Z.of_nat kact))) /\
  argument_view values (gpos_a (gmr_positions given))=Some aview /\
  argument_view values (gpos_b (gmr_positions given))=Some bview /\
  argument_view values (gpos_c (gmr_positions given))=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (gt_chain gc A B kact (index/gt_columns gc) (index mod gt_columns gc))) (seq 0 (rows*gt_columns gc))
      (allocation_cells allocation))) /\
  ((0<rows)%nat ->
    let fast:=wpi_fast (gt_a_batched (gt_operands gc)) kact rows (gt_rows_cap gc) in
    let s:=wpl_shape gs rows kact in let pad:=wgg_pad kact in
    let XA:=wpi_a_view gc A in let XB:=wpi_b_view gc B in
    let WA:=presplit_words PresplitRows (gt_rows_cap gc) K (wpi_flat XA K) in
    let WB:=presplit_words PresplitRows (gps_batches gs*gt_columns gc) K (wpi_flat XB K) in
    wsp_shape_validb s=true /\
    (forall base tile,wpl_base_validb base=true -> wg_plan_validb (wsp_shape s) (wpl_plan s grid base) tile=true) /\
    (forall base tile,(0<=base)%Z -> (base mod 1024=0)%Z -> (wpl_batch gs s tile<gps_batches gs)%nat ->
      wpm_guardb fast s (wps_xa gs WA pad) (wps_xb gs (gps_b_at gs WB (wg_tile_row s tile)) pad) tile=true ->
      wg_staged (wsp_shape s) (wpl_plan s grid base) (wx_a s (wps_xa gs WA pad))
        (wx_b s (wps_xb gs (gps_b_at gs WB (wg_tile_row s tile)) pad)) tile
        (wpi_image_a XA K pad s grid base tile) (wpi_bimage_b gs XB K pad s grid base tile)) /\
    (forall base actions state,
      wpm_brun native fast s (wpl_plan s grid base) grid (wps_xa gs WA pad)
        (fun row=>wps_xb gs (gps_b_at gs WB row) pad) actions wg_initial state ->
      wsg_outputs_related wgmma_tf32_documented_parameters gc A B rows kact state)).
Proof. exact (source_api_presplit_inkernel_refinement_views_at _ wgmma_documented_split_admissible). Qed.
