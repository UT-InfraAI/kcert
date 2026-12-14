(** * Stage refinement of [round_tf32_rna] on the ordered GEMM source (#1618).

    The FP32 stage (GEMM template, [GtFma] body) and its rewrite (the same template with the [GtTf32] body, same
    form, dimensions, positions and mask) are both admitted serial sources with the same parameters and contract.
    For every caller of the FP32 stage whose A and B words satisfy the input-range premise (finite, below [2^54]) and
    whose [kact] is at most [2^16] (a contract bound):

    - the FP32 stage's outcome is the caller memory with every active output replaced by the FP32 chain word;
    - the rewritten stage's outcome is the same memory with every active output replaced by the rounded chain word;
    - the two words of every active output are within [rna_gemm_budget] FP32 units ([floating_budget_equiv]).

    The run facts are those of [gm_source_kernel_bytes] for each stage, through the source's serial interpreter
    ([serial_stage_outcome_matches_evaluation]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured
 ExecutionOutcome StaticTypes RuntimeTypes FloatingBits FloatingNumericalBudget.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence
 LaunchContext SerialInvocation NormalizedInvocation.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm.
From Kcert.Spec.problem Require Import InputContract ValuePremise BaselineSource.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl execution.StructuredEquality
 memory.NativeIndexBounds integer.SubgroupCallerViews.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.integer Require Import I32SubgroupMemory.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceValues.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmSourceFacts GemmSourceIteration GemmSourceKernel
 GemmSourceValues GemmRecipe.
From Kcert.Analyses.split_tf32 Require Import Tf32MmaGemmPremiseRange.
From Kcert.Analyses.numerics Require Import Tf32RnaChainRounding.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceStageApi
 LaunchRefinement SourceSubgroupAdmission.
From Kcert.Forms.round_tf32_rna Require Import Output.
Import ListNotations.
Open Scope Z_scope.

Lemma rna_reference_cells_ext : forall (f g:nat->list Z) outputs cells,
  (forall output,In output outputs -> f output=g output) ->
  warp_fold_reference_cells f outputs cells=warp_fold_reference_cells g outputs cells.
Proof.
  intros f g outputs cells;induction outputs as [|output older IH];intros Same;cbn [warp_fold_reference_cells];[reflexivity|].
  rewrite IH by (intros;apply Same;right;assumption);rewrite Same by (left;reflexivity);reflexivity.
Qed.

(** ** Sizes are monotone in [rows] and [kact] *)
Lemma rna_div_mono : forall x y d,0<=x<=y -> 0<=d -> x/d<=y/d.
Proof.
  intros x y d Hxy Hd;destruct (Z.eq_dec d 0) as [->|Nz];[rewrite !Z.div_0_r;lia|apply Z.div_le_mono;lia].
Qed.
Lemma rna_sizes_mono : forall f d rows kact R K,0<=rows<=R -> 0<=kact<=K ->
  gm_source_sizes f d R K -> gm_source_sizes f d rows kact.
Proof.
  intros f d rows kact R K Hr Hk Sizes;unfold gm_source_sizes,gm_a_bound,gm_a_word,gm_b_word,gm_b_inner in *.
  set (pitch:=Z.of_nat (gmd_pitch d)) in *;set (n:=Z.of_nat (gmd_columns d)) in *;set (q:=Z.of_nat (gmd_bpitch d)) in *;
    set (rb:=Z.of_nat (gmd_brows d)) in *;set (sb:=Z.of_nat (gmd_bstride d)) in *;set (sa:=Z.of_nat (gmd_astride d)) in *.
  assert (0<=pitch) by (unfold pitch;lia);assert (0<=n) by (unfold n;lia);assert (0<=q) by (unfold q;lia);
    assert (0<=rb) by (unfold rb;lia);assert (0<=sb) by (unfold sb;lia);assert (0<=sa) by (unfold sa;lia).
  pose proof (rna_div_mono rows R rb Hr ltac:(lia)) as Div.
  assert (0<=rows/rb) by (apply Z_div_nonneg_nonneg;lia).
  destruct (gm_at_row f),(gf_ab f),(gf_at f),(gf_batched f),(gf_bt f);nia.
Qed.

Section Run.
Context (target:baseline_target).

Definition rna_kernel {source selector schema} (c:checked_serial_source target source selector schema) :=
  serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ c).
Definition rna_cfg := source_contract_memory target.
Definition rna_context := source_subgroup_context target.

(** One checked serial GEMM stage on one caller. *)
Theorem rna_source_run : forall source selector schema (c:checked_serial_source target source selector schema)
  syntax ids arith d positions ru cu values entries memory,
  source_contract_index target=Index64 ->
  gm_source_recipe (rna_kernel c)=Some (syntax,ids,arith,d,positions) ->
  native_argument_noaliasb (map snd (decoded_function_parameters (rna_kernel c))) schema (gpos_c positions)=true ->
  native_index_upper Index64 (map snd (decoded_function_parameters (rna_kernel c))) schema (gpos_rows positions)=Some ru ->
  native_index_upper Index64 (map snd (decoded_function_parameters (rna_kernel c))) schema (gpos_count positions)=Some cu ->
  gm_source_sizes (gm_form_of syntax) d (ru-1) (cu-1) ->
  source_stage_callers _ _ _ _ (SerialSourceStage c) (serial_input values entries) ->
  source_stage_outcome _ _ _ _ (SerialSourceStage c) (serial_input values entries) memory ->
  exists rows kact output_view aview bview allocation final,
  nth_error values (gpos_rows positions)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  nth_error values (gpos_count positions)=Some (ScalarBinding (Bits Index (Z.of_nat kact))) /\
  Z.of_nat kact<cu /\
  argument_view values (gpos_a positions)=Some aview /\
  argument_view values (gpos_b positions)=Some bview /\
  argument_view values (gpos_c positions)=Some output_view /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv (caller_result (serial_input values entries) final) memory /\
  let s:=gm_machine_shape (gm_form_of syntax) arith d (gm_mask_of syntax) O in
  let A:=tc_view_words rna_cfg rna_context (listed_memory entries) aview in
  let B:=tc_view_words rna_cfg rna_context (listed_memory entries) bview in
  byte_memory_equiv final (subgroup_output_memory (listed_memory entries) (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun index=>encode_integer (config_byte_order rna_cfg) Store32
      (gt_output s A B kact (index/gmd_columns d) (index mod gmd_columns d))) (seq 0 (rows*gmd_columns d))
      (allocation_cells allocation))).
Proof.
  intros source selector schema c syntax ids arith d positions ru cu values entries memory Index Recipe Noalias RowsUpper CountUpper
    SizesUpper Callers Outcome.
  destruct (gm_source_recipe_sound _ _ _ _ _ _ Recipe)
    as [Described [Ids [Arith [Dims [SourceChecked [APosition [BPosition [CPosition [RowsPosition [CountPosition
      [Views [RowsAt CountAt]]]]]]]]]]]].
  set (form:=gm_form_of syntax) in *.
  set (parameters:=decoded_function_parameters (rna_kernel c)) in *.
  pose proof (gm_source_checkb_sound _ _ _ _ _ SourceChecked) as Facts.
  pose proof (gsf_columns_positive _ _ _ _ _ Facts) as ColumnsPositive.
  assert (Consistent:gm_batch_consistent form d).
  { split;[exact (gsf_brows_positive _ _ _ _ _ Facts)|intros Unbatched;exact (proj1 (gsf_batch_absent _ _ _ _ _ Facts Unbatched))]. }
  pose proof Views as ViewsAll.
  unfold gm_views_checkb in Views;repeat rewrite Bool.andb_true_iff in Views.
  destruct Views as [[[AView BView] OutputView] ReadViews].
  (* The caller. *)
  destruct Callers as [values' [entries' [Same [Contract Globals]]]].
  unfold serial_input in Same;injection Same as <- <-.
  change (input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd parameters) schema values entries) in Contract.
  rewrite Index in Contract.
  assert (Check:source_stage_api_input_check _ _ _ _ (SerialSourceStage c) values entries=true).
  { unfold source_stage_api_input_check;apply Bool.andb_true_iff;split;[apply check_input_contract_spec|exact Globals].
    change (input_contract_valid (source_contract_index target) (source_contract_memory target)
      (map snd parameters) schema values entries);rewrite Index;exact Contract. }
  destruct (source_stage_api_execute_total _ _ _ _ (SerialSourceStage c) values entries Check) as [final Execute].
  unfold source_stage_api_execute,source_stage_api_run in Execute;rewrite Check in Execute.
  destruct (attach_arguments _ values) as [arguments| | | |] eqn:Attached;try discriminate.
  change (attach_arguments parameters values=Returned arguments) in Attached.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ c))
    as [Attributions [Unique [Integers [Identity [IdsChecked [Types [Program [FunctionCheck [Launch Rest]]]]]]]]].
  assert (ParameterEnvironment:parameter_environment parameters values (argument_environment arguments)).
  { eapply attached_parameter_environment;[exact Unique|exact Attached]. }
  assert (ContextChecked:check_execution_context Index64 rna_context=Returned tt).
  { rewrite <-Index;apply serial_execution_context_checked;exact Launch. }
  pose proof Execute as Run.
  change (eval_region_in_context
    (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ c)))
    (source_contract_index target) (source_contract_memory target) rna_context ReturnExit []
    (decoded_body (decoded_function_region (rna_kernel c))) (argument_environment arguments) (listed_memory entries)=Returned ([],final)) in Run.
  pose proof (serial_stage_outcome_matches_evaluation _ _ _ _ c values entries arguments _ final memory
    ltac:(change (input_contract_valid (source_contract_index target) (source_contract_memory target)
      (map snd parameters) schema values entries);rewrite Index;exact Contract) Globals Attached Run Outcome) as Result.
  remember (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ c))) as fuel eqn:Fuel in Run.
  rewrite Index in Run.
  unfold wf_describe in Described.
  destruct (wf_parse _) as [parsed|];[|discriminate].
  destruct (structured_region_equalb _ (wf_kernel parsed)) eqn:Kernel_shape;[|discriminate];injection Described as Same;subst parsed.
  apply structured_region_equalb_spec in Kernel_shape.
  rewrite Kernel_shape in Run.
  (* The caller bounds on [rows] and [kact]. *)
  destruct (native_index_upper_sound _ _ _ _ _ _ _ _ Contract RowsUpper) as [rows [RowsValue [_ [RowsRange _]]]].
  destruct (native_index_upper_sound _ _ _ _ _ _ _ _ Contract CountUpper) as [kact [CountValue [_ [CountRange _]]]].
  destruct (ParameterEnvironment _ _ _ RowsAt) as [rows_binding [RowsBinding RowsKnown]].
  rewrite RowsValue in RowsBinding;injection RowsBinding as <-.
  destruct (ParameterEnvironment _ _ _ CountAt) as [count_binding [CountBinding CountKnown]].
  rewrite CountValue in CountBinding;injection CountBinding as <-.
  (* Views. *)
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment AView) as [aview [Ha _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment BView) as [bview [Hb _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment OutputView) as [output_view [ViewBound _]].
  destruct (wf_position_from_sound _ _ _ _ CPosition) as [_ [out_type ViewAt]];rewrite Nat.sub_0_r in ViewAt.
  destruct (ParameterEnvironment _ _ _ ViewAt) as [view_binding [ViewValue ViewKnown]].
  rewrite ViewBound in ViewKnown;injection ViewKnown as <-.
  assert (Output:argument_view values (gpos_c positions)=Some output_view)
    by (unfold argument_view;rewrite ViewValue;reflexivity).
  assert (Sizes:gm_source_sizes form d rows kact) by (eapply rna_sizes_mono;[| |exact SizesUpper];lia).
  destruct (gm_source_kernel_bytes form arith syntax ids d parameters (gpos_c positions) rna_cfg rna_context Facts OutputView ReadViews
    (ex_intro _ out_type ViewAt) (argument_environment arguments) schema values entries output_view aview bview
    rows kact fuel [] final Contract Noalias ParameterEnvironment Output ContextChecked Ha Hb RowsKnown ltac:(lia)
    CountKnown ltac:(lia) Sizes Run)
    as [_ [allocation [Present Bytes]]].
  set (n:=Z.to_nat rows);set (k:=Z.to_nat kact).
  assert (Seq:Z.to_nat (rows*Z.of_nat (gmd_columns d))=(n*gmd_columns d)%nat) by (unfold n;lia).
  rewrite Seq in Bytes.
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
  split;[exact RowsArgument|split;[exact CountArgument|split;[unfold k;lia|]]].
  split;[exact AArgument|split;[exact BArgument|split;[exact Output|split;[exact Present|split;[exact Result|]]]]].
  cbv zeta.
  erewrite rna_reference_cells_ext;[exact Bytes|].
  intros index _;unfold gm_source_payload;f_equal.
  replace kact with (Z.of_nat k) by (unfold k;lia).
  rewrite (gm_source_word_value form arith syntax d O rna_cfg rna_context (listed_memory entries) aview bview k index
    ColumnsPositive Consistent).
  reflexivity.
Qed.
End Run.

(** ** The FP32 stage and its rounded rewrite *)
Section Stage.
Context (target:baseline_target).

(** The checked facts of a rounded pair: same template data except the arithmetic, same parameters, the output
    apart from the inputs, contract bounds on [rows] and [kact] (at most [2^16]), sizes at those bounds, and
    input-range premises of power at most [54] on A and B. *)
Record rna_pair_facts source next selector schema (before:checked_serial_source target source selector schema)
  (after:checked_serial_source target next selector schema) premises := {
  rp_syntax:warp_fold_syntax; rp_ids:gm_ids; rp_syntax':warp_fold_syntax; rp_ids':gm_ids;
  rp_dims:gm_dims; rp_positions:gm_positions; rp_rows_upper:Z; rp_count_upper:Z;
  rp_index:source_contract_index target=Index64;
  rp_parameters:decoded_function_parameters (rna_kernel target before)=decoded_function_parameters (rna_kernel target after);
  rp_before:gm_source_recipe (rna_kernel target before)=Some (rp_syntax,rp_ids,GtFma,rp_dims,rp_positions);
  rp_after:gm_source_recipe (rna_kernel target after)=Some (rp_syntax',rp_ids',GtTf32,rp_dims,rp_positions);
  rp_form:gm_form_of rp_syntax'=gm_form_of rp_syntax;
  rp_mask:gm_mask_of rp_syntax'=gm_mask_of rp_syntax;
  rp_noalias:native_argument_noaliasb (map snd (decoded_function_parameters (rna_kernel target before))) schema
    (gpos_c rp_positions)=true;
  rp_rows:native_index_upper Index64 (map snd (decoded_function_parameters (rna_kernel target before))) schema
    (gpos_rows rp_positions)=Some rp_rows_upper;
  rp_count:native_index_upper Index64 (map snd (decoded_function_parameters (rna_kernel target before))) schema
    (gpos_count rp_positions)=Some rp_count_upper;
  rp_count_limit:rp_count_upper-1<=65536;
  rp_sizes:gm_source_sizes (gm_form_of rp_syntax) rp_dims (rp_rows_upper-1) (rp_count_upper-1);
  rp_premise_a:tm_premise_coversb premises (gpos_a rp_positions)=true;
  rp_premise_b:tm_premise_coversb premises (gpos_b rp_positions)=true
}.

Definition rna_pair_shape source next selector schema before after premises
  (facts:rna_pair_facts source next selector schema before after premises) :=
  gm_machine_shape (gm_form_of (rp_syntax _ _ _ _ _ _ _ facts)) GtFma (rp_dims _ _ _ _ _ _ _ facts)
    (gm_mask_of (rp_syntax _ _ _ _ _ _ _ facts)) O.

(** The stage theorem. *)
Theorem rna_stage_refinement : forall source next selector schema before after premises
  (facts:rna_pair_facts source next selector schema before after premises) values entries reference actual,
  source_stage_callers _ _ _ _ (SerialSourceStage before) (serial_input values entries) ->
  value_premises_valid Index64 (rna_cfg target) (execution_access_context (rna_context target)) (listed_memory entries)
    values premises ->
  source_stage_outcome _ _ _ _ (SerialSourceStage before) (serial_input values entries) reference ->
  source_stage_outcome _ _ _ _ (SerialSourceStage after) (serial_input values entries) actual ->
  let s:=rna_pair_shape _ _ _ _ _ _ _ facts in
  let d:=rp_dims _ _ _ _ _ _ _ facts in
  exists rows kact output_view aview bview allocation fp32 rounded,
  let A:=tc_view_words (rna_cfg target) (rna_context target) (listed_memory entries) aview in
  let B:=tc_view_words (rna_cfg target) (rna_context target) (listed_memory entries) bview in
  let outputs:=fun s' index=>encode_integer (config_byte_order (rna_cfg target)) Store32
      (gt_output s' A B kact (index/gmd_columns d) (index mod gmd_columns d)) in
  argument_view values (gpos_c (rp_positions _ _ _ _ _ _ _ facts))=Some output_view /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv (caller_result (serial_input values entries) fp32) reference /\
  byte_memory_equiv (caller_result (serial_input values entries) rounded) actual /\
  byte_memory_equiv fp32 (subgroup_output_memory (listed_memory entries) (view_allocation output_view) allocation
    (warp_fold_reference_cells (outputs s) (seq 0 (rows*gmd_columns d)) (allocation_cells allocation))) /\
  byte_memory_equiv rounded (subgroup_output_memory (listed_memory entries) (view_allocation output_view) allocation
    (warp_fold_reference_cells (outputs (rna_shape_with s GtTf32)) (seq 0 (rows*gmd_columns d)) (allocation_cells allocation))) /\
  forall index,(index<rows*gmd_columns d)%nat ->
    floating_budget_equiv Binary32 (rna_gemm_budget s A B kact (index/gmd_columns d) (index mod gmd_columns d))
      (gt_output s A B kact (index/gmd_columns d) (index mod gmd_columns d))
      (gt_output (rna_shape_with s GtTf32) A B kact (index/gmd_columns d) (index mod gmd_columns d)).
Proof.
  intros source next selector schema before after premises facts values entries reference actual Callers Premises
    Reference Actual s d.
  destruct facts as [syntax ids syntax' ids' dims positions ru cu Index Parameters Before After Form Mask Noalias
    RowsUpper CountUpper CountLimit Sizes PremiseA PremiseB].
  unfold s,d,rna_pair_shape in *;cbn [rp_syntax rp_dims rp_positions] in *;clear s d.
  assert (CallersAfter:source_stage_callers _ _ _ _ (SerialSourceStage after) (serial_input values entries)).
  { apply (proj1 (source_stage_same_signature _ _ _ _ _ (SerialSourceStage before) (SerialSourceStage after) Parameters _));
      exact Callers. }
  destruct (rna_source_run target source selector schema before syntax ids GtFma dims positions ru cu values entries reference
    Index Before Noalias RowsUpper CountUpper Sizes Callers Reference)
    as [rows [kact [output_view [aview [bview [allocation [fp32 [Rows [Count [KactBound [Av [Bv [Cv [Present [Res Bytes]]]]]]]]]]]]]]].
  rewrite Parameters in Noalias,RowsUpper,CountUpper.
  rewrite <-Form in Sizes.
  destruct (rna_source_run target next selector schema after syntax' ids' GtTf32 dims positions ru cu values entries actual
    Index After Noalias RowsUpper CountUpper Sizes CallersAfter Actual)
    as [rows' [kact' [output_view' [aview' [bview' [allocation' [rounded [Rows' [Count' [_ [Av' [Bv' [Cv' [Present' [Res' Bytes']]]]]]]]]]]]]]].
  rewrite Rows in Rows';injection Rows' as Er;apply Nat2Z.inj in Er;subst rows'.
  rewrite Count in Count';injection Count' as Ek;apply Nat2Z.inj in Ek;subst kact'.
  rewrite Av in Av';injection Av' as <-.
  rewrite Bv in Bv';injection Bv' as <-.
  rewrite Cv in Cv';injection Cv' as <-.
  rewrite Present in Present';injection Present' as <-.
  rewrite Form,Mask in Bytes'.
  exists rows,kact,output_view,aview,bview,allocation,fp32,rounded.
  cbv zeta.
  split;[exact Cv|split;[exact Present|split;[exact Res|split;[exact Res'|split;[exact Bytes|split;[exact Bytes'|]]]]]].
  intros index _.
  assert (Steps:(kact<=rna_premised_steps)%nat).
  { unfold rna_premised_steps;apply Nat2Z.inj_le;rewrite Nat2Z.inj_pow;cbn;lia. }
  apply (rna_gemm_output (gm_machine_shape (gm_form_of syntax) GtFma dims (gm_mask_of syntax) O));
    [eapply tm_premise_words_in_range;[exact Premises|exact PremiseA|exact Av]
    |eapply tm_premise_words_in_range;[exact Premises|exact PremiseB|exact Bv]
    |exact Steps].
Qed.
End Stage.
