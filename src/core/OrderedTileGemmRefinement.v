(** Native ordered FP32 tiled GEMM kernels (#252) refine the immutable
    admitted source exactly. For every caller accepted by the original
    contract: the source run writes the declared k-ascending chain of every
    active output and nothing else; the tiled machine has a finished run; and
    every maximal machine run is finished, publishes each active output
    exactly once with the source's own word, and publishes nothing else.

    No device premise is involved: every machine step is the source's own
    FP32 operation (one FMA, or a multiply then an add). *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured
 ExecutionOutcome StaticTypes RuntimeTypes.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup LaunchContext
 SerialInvocation.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceValues.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry OrderedTileRuns GemmSourceTemplate GemmSourceFacts
 GemmSourceKernel GemmSourceValues GemmRecipe GemmSourceIteration GemmSourcePrefix.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Emit Require Import ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
 SourceSubgroupAdmission SourceWarpFoldAdmission.
Import ListNotations.

(** Every active output's latest published word is the source's own word. *)
Definition gt_outputs_source s (source_word:nat->Z) (A B:nat->Z) rows kact (state:gt_state) :=
  gt_outputs_exact s A B rows kact state /\
  forall index,(index<rows*gt_columns s)%nat -> gt_log_word (gt_log state) index=Some (source_word index).

Lemma gt_reference_cells_ext : forall (f g:nat->list Z) outputs cells,
  (forall output,In output outputs -> f output=g output) ->
  warp_fold_reference_cells f outputs cells=warp_fold_reference_cells g outputs cells.
Proof.
  intros f g outputs cells;induction outputs as [|output older IH];intros Same;cbn [warp_fold_reference_cells];[reflexivity|].
  rewrite IH by (intros;apply Same;right;assumption);rewrite Same by (left;reflexivity);reflexivity.
Qed.
Lemma gt_site_upper_member : forall position identity sites upper,
  gt_site_upper position identity sites=Some upper -> In (position,identity,upper) sites /\ (0<upper<=gt_limit)%Z.
Proof.
  intros position identity sites upper Found;unfold gt_site_upper in Found.
  destruct (find (gt_bound_siteb position identity) sites) as [[[p i] u]|] eqn:F;[|discriminate].
  injection Found as <-.
  destruct (find_some _ _ F) as [Member Checked].
  unfold gt_bound_siteb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
  destruct Checked as [[[P I] U0] U1];apply Nat.eqb_eq in P,I;apply Z.ltb_lt in U0;apply Z.leb_le in U1;subst.
  split;[exact Member|lia].
Qed.

(** The selected extents bound every index the source computes (#411).
    The A terms, the B terms and the scalars are bounded separately (#457). *)
Ltac gm_extent_facts H :=
  repeat (rewrite Bool.andb_true_iff in H || rewrite Bool.orb_true_iff in H);
  repeat match type of H with _ /\ _=>let H':=fresh "E" in destruct H as [H H'] end;
  repeat match goal with
    | X:_ /\ _ |- _=>destruct X
    | X:(_ <=? _)%Z=true |- _=>apply Z.leb_le in X
    | X:(_ <? _)%Z=true |- _=>apply Z.ltb_lt in X end.

Lemma gm_plan_a_sizes : forall f arith d cap mask rows_upper count_upper a_extent b_extent c_extent rows kact,
  gt_extents_validb {|gt_rows_cap:=cap;gt_columns:=gmd_columns d;gt_pitch:=gmd_pitch d;gt_arith:=arith;
    gt_operands:=gm_layout f d;gt_mask:=mask|} (rows_upper-1) (count_upper-1) a_extent b_extent c_extent=true ->
  (0<rows_upper<=gt_limit)%Z -> (0<count_upper<=gt_limit)%Z ->
  (0<=rows<rows_upper)%Z -> (0<=kact<count_upper)%Z ->
  (gm_a_bound f d rows+gm_a_word f (gm_a_bound f d rows) rows (Z.of_nat (gmd_pitch d)) kact<=16*gt_limit)%Z.
Proof.
  intros f arith d cap mask ru cu ae be ce rows kact Extents RU CU R K.
  unfold gt_extents_validb in Extents;
    cbn [gt_operands gm_layout gt_a_transposed gt_b_transposed gt_b_pitch gt_batch_rows gt_batch_stride gt_pitch gt_columns
      gt_a_batched gt_a_batch_stride] in Extents.
  rewrite !tc_fast_z_spec in Extents.
  repeat rewrite Bool.andb_true_iff in Extents.
  destruct Extents as [[[[[[[[[[[[Apart _] _] _] AE] _] _] PL] _] _] RBL] _] SAL].
  apply Z.ltb_lt in AE,PL,RBL,SAL.
  unfold gm_a_bound,gm_at_row,gm_a_word;unfold gt_limit in *.
  set (P:=Z.of_nat (gmd_pitch d)) in *;set (RB:=Z.of_nat (gmd_brows d)) in *;set (SA:=Z.of_nat (gmd_astride d)) in *.
  assert (P0:(0<=P)%Z) by (unfold P;lia);assert (RB0:(0<=RB)%Z) by (unfold RB;lia);assert (SA0:(0<=SA)%Z) by (unfold SA;lia).
  assert (KP:(kact*P<=(cu-1)*P)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (RP:(rows*P<=(ru-1)*P)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (KP0:(0<=kact*P)%Z) by (apply Z.mul_nonneg_nonneg;lia).
  assert (RP0:(0<=rows*P)%Z) by (apply Z.mul_nonneg_nonneg;lia).
  destruct (gf_at f),(gf_ab f);cbn [andb negb] in Apart|-*;gm_extent_facts Apart.
  - (* a batched transposed A (#457) *)
    assert (D1:(rows/RB<=(ru-1-1)/RB+1)%Z).
    { rewrite <-(Z.div_add (ru-1-1) 1 RB) by lia;apply Z.div_le_mono;lia. }
    assert (D0:(-1<=(ru-1-1)/RB)%Z).
    { apply Z.div_le_lower_bound;lia. }
    assert (DA:(rows/RB*SA<=((ru-1-1)/RB+1)*SA)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
    assert (DA1:((-1)*SA<=(ru-1-1)/RB*SA)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
    assert (DA0:(0<=rows/RB*SA)%Z) by (apply Z.mul_nonneg_nonneg;[apply Z.div_pos|];lia).
    assert (KP1:((-1)*P<=(cu-1-1)*P)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
    lia.
  - lia.
  - (* a batched A (#425) *)
    assert (D1:(rows/RB<=(ru-1-1)/RB+1)%Z).
    { rewrite <-(Z.div_add (ru-1-1) 1 RB) by lia;apply Z.div_le_mono;lia. }
    assert (D0:(-1<=(ru-1-1)/RB)%Z).
    { apply Z.div_le_lower_bound;lia. }
    assert (DA:(rows/RB*SA<=((ru-1-1)/RB+1)*SA)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
    assert (DA1:((-1)*SA<=(ru-1-1)/RB*SA)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
    assert (DA0:(0<=rows/RB*SA)%Z) by (apply Z.mul_nonneg_nonneg;[apply Z.div_pos|];lia).
    assert (RBP0:(0<=(RB-1)*P)%Z) by (apply Z.mul_nonneg_nonneg;lia).
    lia.
  - lia.
Qed.

Lemma gm_plan_b_sizes : forall f arith d cap mask rows_upper count_upper a_extent b_extent c_extent rows kact,
  gt_extents_validb {|gt_rows_cap:=cap;gt_columns:=gmd_columns d;gt_pitch:=gmd_pitch d;gt_arith:=arith;
    gt_operands:=gm_layout f d;gt_mask:=mask|} (rows_upper-1) (count_upper-1) a_extent b_extent c_extent=true ->
  gm_batch_consistent f d ->
  (0<rows_upper<=gt_limit)%Z -> (0<count_upper<=gt_limit)%Z ->
  (0<=rows<rows_upper)%Z -> (0<=kact<count_upper)%Z ->
  (gm_b_word f (rows/Z.of_nat (gmd_brows d)*Z.of_nat (gmd_bstride d)) (Z.of_nat (gmd_columns d)) (Z.of_nat (gmd_bpitch d))
     (Z.of_nat (gmd_columns d)) kact+rows/Z.of_nat (gmd_brows d)*Z.of_nat (gmd_bstride d)<=16*gt_limit)%Z.
Proof.
  intros f arith d cap mask ru cu ae be ce rows kact Extents [Batched Unbatched] RU CU R K.
  unfold gt_extents_validb,gt_b_span in Extents;
    cbn [gt_operands gm_layout gt_a_transposed gt_b_transposed gt_b_pitch gt_batch_rows gt_batch_stride gt_pitch gt_columns
      gt_a_batched gt_a_batch_stride] in Extents.
  rewrite !tc_fast_z_spec in Extents;rewrite ?Nat2Z.inj_mul in Extents.
  repeat rewrite Bool.andb_true_iff in Extents.
  destruct Extents as [[[[[[[[[[[[Apart BPitch] BPart] _] _] BE] _] PL] NL] QL] _] SBL] _].
  apply Z.ltb_lt in BE,PL,NL,QL,SBL.
  unfold gt_limit in *.
  set (P:=Z.of_nat (gmd_pitch d)) in *;set (N:=Z.of_nat (gmd_columns d)) in *;set (Q:=Z.of_nat (gmd_bpitch d)) in *.
  set (SB:=Z.of_nat (gmd_bstride d)) in *.
  assert (P0:(0<=P)%Z) by (unfold P;lia);assert (N0:(0<=N)%Z) by (unfold N;lia);assert (Q0:(0<=Q)%Z) by (unfold Q;lia).
  assert (SB0:(0<=SB)%Z) by (unfold SB;lia).
  (* a row-major A without batches holds every K word of a row *)
  assert (KcP:gf_at f=false -> gf_ab f=false -> (cu-1<=P)%Z).
  { intros At Ab;rewrite At,Ab in Apart;cbv beta iota in Apart;apply Bool.andb_true_iff in Apart as [Kc _].
    apply Z.leb_le in Kc;exact Kc. }
  clear Apart.
  assert (KN:(kact*N<=(cu-1)*N)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (KN0:(0<=kact*N)%Z) by (apply Z.mul_nonneg_nonneg;lia).
  assert (NQ0:(0<=N*Q)%Z) by (apply Z.mul_nonneg_nonneg;lia).
  assert (Span:((if gf_bt f then N*Q+kact else kact*N+N)<=
    (if gf_bt f then N*Q else if orb (gf_at f) (gf_ab f) then (cu-1)*N else P*N)+gt_limit)%Z).
  { unfold gt_limit;destruct (gf_bt f);[lia|].
    destruct (gf_at f) eqn:At,(gf_ab f) eqn:Ab;cbn [orb];try lia.
    specialize (KcP eq_refl eq_refl).
    assert (kact*N<=P*N)%Z by (apply Z.mul_le_mono_nonneg_r;lia);lia. }
  unfold gt_limit in Span.
  assert (SpanL:(0<=(if gf_bt f then N*Q else if orb (gf_at f) (gf_ab f) then (cu-1)*N else P*N))%Z).
  { destruct (gf_bt f),(orb (gf_at f) (gf_ab f));apply Z.mul_nonneg_nonneg;lia. }
  clear KcP.
  unfold gm_b_word,gm_b_inner.
  set (span:=if gf_bt f then N*Q else if orb (gf_at f) (gf_ab f) then (cu-1)*N else P*N) in *.
  set (inner:=if gf_bt f then N*Q+kact else kact*N+N) in *.
  destruct (gf_batched f);cbv beta iota.
  - specialize (Batched eq_refl);clear Unbatched.
    destruct (gmd_brows d) as [|rb'] eqn:Rbd;[lia|].
    cbv beta iota in BPart.
    set (RB:=Z.of_nat (S rb')) in *.
    assert (RB0:(0<RB)%Z) by (unfold RB;lia).
    assert (D1:(rows/RB<=(ru-1-1)/RB+1)%Z).
    { rewrite <-(Z.div_add (ru-1-1) 1 RB) by lia;apply Z.div_le_mono;lia. }
    assert (D0:(-1<=(ru-1-1)/RB)%Z) by (apply Z.div_le_lower_bound;lia).
    assert (D2:(rows/RB<=(ru-1+RB-1)/RB)%Z) by (apply Z.div_le_mono;lia).
    assert (DS:(rows/RB*SB<=((ru-1-1)/RB+1)*SB)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
    assert (DS1:((-1)*SB<=(ru-1-1)/RB*SB)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
    assert (DS2:(rows/RB*SB<=(ru-1+RB-1)/RB*SB)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
    assert (DS0:(0<=rows/RB*SB)%Z) by (apply Z.mul_nonneg_nonneg;[apply Z.div_pos|];lia).
    assert (NQ2:((-1)*Q<=(N-1)*Q)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
    repeat (rewrite Bool.andb_true_iff in BPart || rewrite Bool.orb_true_iff in BPart).
    destruct BPart as [[S1 S2]|[Bt S3]];
      [apply Z.leb_le in S1,S2;lia|].
    (* #457: a transposed batched B whose batches interleave *)
    apply Z.leb_le in S3;unfold inner;rewrite Bt;cbv beta iota;lia.
  - specialize (Unbatched eq_refl);clear Batched.
    rewrite Unbatched in BPart|-*;cbv beta iota in BPart;change (Z.of_nat 0) with 0%Z;rewrite Z.div_0_r.
    apply Z.leb_le in BPart;lia.
Qed.

Lemma gm_plan_sizes : forall f arith d cap mask rows_upper count_upper a_extent b_extent c_extent rows kact,
  gt_extents_validb {|gt_rows_cap:=cap;gt_columns:=gmd_columns d;gt_pitch:=gmd_pitch d;gt_arith:=arith;
    gt_operands:=gm_layout f d;gt_mask:=mask|} (rows_upper-1) (count_upper-1) a_extent b_extent c_extent=true ->
  gm_batch_consistent f d -> (gf_ab f=true -> gf_batched f=true) ->
  (0<rows_upper<=gt_limit)%Z -> (0<count_upper<=gt_limit)%Z ->
  (0<=rows<rows_upper)%Z -> (0<=kact<count_upper)%Z ->
  gm_source_sizes f d rows kact.
Proof.
  intros f arith d cap mask ru cu ae be ce rows kact Extents Consistent AbForm RU CU R K.
  pose proof (gm_plan_a_sizes f arith d cap mask ru cu ae be ce rows kact Extents RU CU R K) as ABound.
  pose proof (gm_plan_b_sizes f arith d cap mask ru cu ae be ce rows kact Extents Consistent RU CU R K) as BBound.
  unfold gt_extents_validb in Extents;
    cbn [gt_operands gm_layout gt_a_transposed gt_b_transposed gt_b_pitch gt_batch_rows gt_batch_stride gt_pitch gt_columns
      gt_a_batched gt_a_batch_stride] in Extents.
  rewrite !tc_fast_z_spec in Extents.
  repeat rewrite Bool.andb_true_iff in Extents.
  destruct Extents as [[[[[[[[[[[[_ _] _] CE] _] _] CL] PL] NL] QL] RBL] SBL] SAL].
  apply Z.leb_le in CE;apply Z.ltb_lt in CL,PL,NL,QL,RBL,SBL,SAL.
  unfold gm_source_sizes;unfold gt_limit in *.
  set (N:=Z.of_nat (gmd_columns d)) in *.
  assert (N0:(0<=N)%Z) by (unfold N;lia).
  assert (RN:(rows*N<=(ru-1)*N)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
  lia.
Qed.

Theorem source_api_ordered_tile_gemm_refinement : forall target (session:source_session target) bits integers sites source function plan
  values entries,
  let original:=source_api_native_origin target session in
  gt_native_plan_of (Some original) bits integers
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let s:=gtp_shape plan in let tile:=gtp_tile plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows kact output_view aview bview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  let A:=tc_view_words cfg context memory aview in let B:=tc_view_words cfg context memory bview in
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order cfg) Store32
      (gt_output s A B kact (index/gt_columns s) (index mod gt_columns s))) (seq 0 (rows*gt_columns s))
      (allocation_cells allocation))) /\
  (exists actions state,gt_run s tile A B rows kact actions gt_initial state /\ gt_finished s tile state) /\
  (forall actions state,gt_run s tile A B rows kact actions gt_initial state ->
    (forall action next,~gt_machine_step s tile A B rows kact action state next) ->
    gt_finished s tile state /\
    gt_outputs_source s (fun index=>gt_output s A B kact (index/gt_columns s) (index mod gt_columns s)) A B rows kact state).
Proof.
  intros target session bits integers sites source function plan values entries original Selected BoundPlan Input
    s tile cfg context memory.
  destruct (gt_native_plan_requires_recipe _ _ _ _ _ _ _ Selected)
    as [actual [recipe [requested [blocks [Origin [Bits [Recipe [Requested [Matches [Flag [TileIs [BlocksIs
      [block [grid [a_extent [b_extent [c_extent [rows_upper [count_upper [Dimensions [AExtent [BExtent [CExtent
      [RowsSite [CountSite [ShapeIs [Valid [Printable [Layout [Block [Grid [Extents [_ _]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  injection Origin as <-.
  fold s in ShapeIs;fold tile in TileIs,Valid,Printable.
  destruct (gm_check_recipe_sound _ _ Recipe) as [Decoded SourceRecipe].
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
  fold s in Extents;rewrite ShapeIs in Extents.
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
  assert (MachineShape:s=gm_machine_shape form arith d (gm_mask_of syntax) (Z.to_nat (rows_upper-1)))
    by (rewrite ShapeIs;reflexivity).
  assert (SourceWord:forall index,gm_source_word form arith syntax d cfg context memory aview bview kact index=
    gt_output s (tc_view_words cfg context memory aview) (tc_view_words cfg context memory bview) k
      (index/gt_columns s) (index mod gt_columns s)).
  { intros index;rewrite MachineShape;cbn [gm_machine_shape gt_columns].
    replace kact with (Z.of_nat k) by (unfold k;lia);apply gm_source_word_value;[exact ColumnsPositive|exact Consistent]. }
  exists n,k,output_view,aview,bview,allocation,final.
  split;[exact Execute|split;[exact Present|]].
  cbv zeta.
  split.
  - (* the source bytes *)
    assert (Columns:gt_columns s=gmd_columns d) by (rewrite MachineShape;reflexivity).
    rewrite Columns.
    erewrite gt_reference_cells_ext;[exact Bytes|].
    intros index _;unfold gm_source_payload;rewrite SourceWord,Columns;reflexivity.
  - (* the machine *)
    pose proof (gt_validb_geometry _ _ Valid) as Geometry;rewrite <-TileIs in Geometry;fold s in Geometry.
    assert (RowsCap:(n<=gt_rows_cap s)%nat) by (rewrite ShapeIs;cbn [gt_rows_cap];unfold n;lia).
    split.
    + exact (gt_finished_run_exists s tile _ _ n k RowsCap).
    + intros actions state Runs Maximal.
      pose proof (gt_maximal_finished s tile _ _ n k state Maximal) as Done.
      split;[exact Done|].
      pose proof (gt_finished_outputs_exact s tile _ _ n k Geometry RowsCap actions state Runs Done) as Exact.
      split;[exact Exact|].
      intros index Below.
      destruct Exact as [_ [_ Words]].
      assert (Positive:(0<gt_columns s)%nat) by (rewrite MachineShape;exact ColumnsPositive).
      pose proof (Nat.div_mod_eq index (gt_columns s)) as Split.
      assert (R:(index/gt_columns s<n)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
      pose proof (Words ((index/gt_columns s)%nat) ((index mod gt_columns s)%nat) R (Nat.mod_upper_bound index (gt_columns s) ltac:(lia))) as W.
      replace (index/gt_columns s*gt_columns s+index mod gt_columns s)%nat with index in W by lia.
      exact W.
Qed.
