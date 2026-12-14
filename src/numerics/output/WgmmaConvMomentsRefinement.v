(** Caller views, source words and guard-free publications of the im2col [wgmma] conv with half-tile fragment
    moments (#988, moments part; analyses/tf32conv/WgmmaConvMomentsRecipe.v, emit/WgmmaConvMomentsPlan.v).

    The source is the retained serial reference of the request (forms/tf32_wgmma/Extension.v): its complete memory
    is the caller memory with the output view's [y] words of the active rows ([tg_value_word], as the plain conv's)
    and the (s1, s2) pair of every slot of every active row (the restated fragment fold
    [WgmmaFoldFragments.wmf_fold] of those [y] words, from the row's anchor word) written
    ([source_api_tf32_wgmma_conv_moments_refinement_views_at], from
    WgmmaConvMomentsKernel.wcmm_source_kernel_bytes). The machine half is the rows-guarded fused machine
    ([WgmmaFoldFragments.wmf_machine_words_budget_at]); [wmf_rows_complete_run] builds its exhausted runs and their
    completeness (every [y] word and every slot pair of an active row is published; a slot's writer is its own
    half-tile, [wmf_emitter], since every image spans exactly [slots] half-tiles). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured ExecutionOutcome StaticTypes RuntimeTypes FloatingBits.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction WgmmaTf32Contraction WgmmaConvContraction WgmmaConvUnguarded.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput Tf32SourceTemplate Tf32SourceIteration Tf32SourceValues Tf32MmaRecipe.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvFacts Tf32ConvShape Tf32ConvEvent Tf32ConvKernel Tf32ConvValues Tf32ConvRecipe.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics WgmmaConvNumerics WgmmaConvPremised WgmmaFoldOrders WgmmaFoldPublication WgmmaFoldFragments.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaTf32Output WgmmaConvPlan WgmmaConvFinishedCover WgmmaTileCover WgmmaConvSchedule.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Emit Require Import Tf32ConvPlan ContractBoundsPrinter SubgroupNativeAdmission WgmmaConvPrinter WgmmaConvFoldPlan WgmmaConvMomentsPlan.
From Kcert.Numerics.output Require Import Tf32ConvNativeRefinement WgmmaConvFoldRefinement WgmmaStoreCover WgmmaConvResponseRuns.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi SourceSubgroupAdmission SourceWarpFoldAdmission.
From Kcert.Analyses.correspondence Require Import OriginalInputOutputEvents.
From Kcert.Analyses.integer Require Import SubgroupInputPositions SubgroupContractInputs.
From Kcert.Analyses.tf32conv Require Import WgmmaConvFoldRecipe WgmmaConvMomentsRecipe WgmmaConvMomentsKernel.
Import ListNotations.
Open Scope nat_scope.

(** ** The source words *)
Definition wcmm_y_word s cfg ctx mem xv wv r p := tg_value_word s cfg ctx mem xv wv xv (r*tg_out_plane s+p).
(** The word stored at output address [i]: a [y] word below [ybase], else component [k mod 2] of slot
    [(k/2) mod slots] of row [(k/2)/slots], [k = i - ybase]. *)
Definition wcmm_source_word s slots ybase cfg ctx mem xv wv av (i:nat) : Z :=
  let plane:=tg_out_plane s in let oc:=tg_out_channels s in
  if i<?ybase then wcmm_y_word s cfg ctx mem xv wv (i/plane) (i mod plane) else
  let k:=i-ybase in let r:=(k/2)/slots in let j:=(k/2) mod slots in
  wmf_pair_word (k mod 2) (wmf_fold (tc_view_words cfg ctx mem av r) (wcmm_y_word s cfg ctx mem xv wv r)
    (wmf_frag plane (r/oc) j)).
Definition wcmm_pair_addresses rows slots ybase :=
  flat_map (fun r=>flat_map (fun j=>[ybase+2*(r*slots+j);S (ybase+2*(r*slots+j))]) (seq 0 slots)) (seq 0 rows).
Definition wcmm_written s rows slots ybase := seq 0 (rows*tg_out_plane s)++wcmm_pair_addresses rows slots ybase.
Definition wcmm_reference s slots ybase cfg ctx mem xv wv av ov alloc rows :=
  subgroup_output_memory mem (view_allocation ov) alloc
    (warp_fold_reference_cells (fun i=>encode_integer (config_byte_order cfg) Store32
      (wcmm_source_word s slots ybase cfg ctx mem xv wv av i)) (wcmm_written s rows slots ybase) (allocation_cells alloc)).

Definition wcmm_views r values rows ov xv wv av :=
  nth_error values (wcmm_rows_position r)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (wcmm_output_position r)=Some ov /\ argument_view values (wcmm_input_position r)=Some xv /\
  argument_view values (wcmm_weight_position r)=Some wv /\ argument_view values (wcmm_anchor_position r)=Some av.

Lemma wcmm_views_unique r values b ov xv wv av b' ov' xv' wv' av' :
  wcmm_views r values b ov xv wv av -> wcmm_views r values b' ov' xv' wv' av' ->
  b=b' /\ ov=ov' /\ xv=xv' /\ wv=wv' /\ av=av'.
Proof.
  intros [N [O [X [W A]]]] [N' [O' [X' [W' A']]]]. rewrite N in N';injection N' as H.
  apply Nat2Z.inj in H;repeat split;congruence.
Qed.

(** ** The geometry the plan checks *)
(** Every image of a row spans exactly [slots] half-tiles: the slots reach its last pixel, and a slot's writer is
    its own half-tile. *)
Lemma wcmm_uniform_image plane slots images b :
  wcmm_uniformb plane slots images=true -> b<images ->
  wmf_last plane b+1=wmf_first plane b+slots.
Proof.
  intros U B. unfold wcmm_uniformb in U. rewrite forallb_forall in U.
  specialize (U b ltac:(apply in_seq;lia)). apply Nat.eqb_eq in U.
  assert (wmf_first plane b<=wmf_last plane b).
  { unfold wmf_first,wmf_last. apply Nat.Div0.div_le_mono. destruct plane;[lia|].
    rewrite (Nat.mul_succ_l b (S plane)). lia. }
  lia.
Qed.
Lemma wcmm_uniform_slots_ok plane slots images b :
  0<plane -> wcmm_uniformb plane slots images=true -> b<images -> wmf_slots_ok plane slots b.
Proof.
  intros P U B. pose proof (wcmm_uniform_image _ _ _ _ U B) as E. unfold wmf_slots_ok.
  unfold wmf_last in E. pose proof (Nat.div_mod (S b*plane-1) 64 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (S b*plane-1) 64 ltac:(lia)). rewrite (Nat.mul_succ_l b plane) in *. lia.
Qed.
Lemma wcmm_uniform_emitter plane slots images b j :
  wcmm_uniformb plane slots images=true -> b<images -> j<slots -> wmf_emitter plane b j=wmf_first plane b+j.
Proof.
  intros U B J. pose proof (wcmm_uniform_image _ _ _ _ U B). unfold wmf_emitter. apply Nat.min_l. lia.
Qed.

(** ** The kernel's words are the source words *)
Lemma wcmm_y_value l s cfg ctx mem xv wv o :
  tg_source_facts (wcmm_conv l) (tg_propose (wcmm_conv l)) s -> tg_bias s=false -> tg_weight_flipped s=false ->
  wcmm_y l s cfg ctx mem xv wv (Z.of_nat o/Z.of_nat (tg_out_plane s)) (Z.of_nat o mod Z.of_nat (tg_out_plane s))=
  tg_value_word s cfg ctx mem xv wv xv o.
Proof.
  intros Facts NB NF.
  transitivity (tg_source_word (tg_propose (wcmm_conv l)) s cfg ctx mem xv wv xv o).
  - unfold tg_source_word,tg_event_word. rewrite NB,NF. reflexivity.
  - unfold tg_value_word. exact (tg_source_word_value _ _ s cfg ctx mem xv wv xv o Facts).
Qed.

Lemma wcmm_y_row l s cfg ctx mem xv wv r p :
  tg_source_facts (wcmm_conv l) (tg_propose (wcmm_conv l)) s -> tg_bias s=false -> tg_weight_flipped s=false ->
  p<tg_out_plane s ->
  wcmm_y l s cfg ctx mem xv wv (Z.of_nat r) (Z.of_nat p)=wcmm_y_word s cfg ctx mem xv wv r p.
Proof.
  intros Facts NB NF P. unfold wcmm_y_word. rewrite <-(wcmm_y_value l s cfg ctx mem xv wv _ Facts NB NF). f_equal.
  - rewrite Nat2Z.inj_add,Nat2Z.inj_mul. apply Z.div_unique with (r:=Z.of_nat p);lia.
  - rewrite Nat2Z.inj_add,Nat2Z.inj_mul. apply Z.mod_unique with (q:=Z.of_nat r);lia.
Qed.

Lemma wcmm_payload_value l s cfg ctx mem xv wv av slots ybase rows o :
  tg_source_facts (wcmm_conv l) (tg_propose (wcmm_conv l)) s -> tg_bias s=false -> tg_weight_flipped s=false ->
  (0<slots)%Z -> (0<=ybase)%Z -> rows*tg_out_plane s<=Z.to_nat ybase ->
  In o (wcmm_written s rows (Z.to_nat slots) (Z.to_nat ybase)) ->
  wcmm_payload l s slots ybase cfg ctx mem xv wv av o=
  encode_integer (config_byte_order cfg) Store32 (wcmm_source_word s (Z.to_nat slots) (Z.to_nat ybase) cfg ctx mem xv wv av o).
Proof.
  intros Facts NB NF S0 Y0 Below Member. unfold wcmm_payload. f_equal. unfold wcmm_word,wcmm_source_word.
  pose proof (tg_out_plane_positive _ (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts))) as P0.
  pose proof (tgs_oc _ (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts))) as OcR.
  set (plane:=tg_out_plane s) in *. set (oc:=tg_out_channels s) in *.
  set (sl:=Z.to_nat slots) in *. set (yb:=Z.to_nat ybase) in *.
  assert (SlZ:Z.of_nat sl=slots) by (unfold sl;lia). assert (YbZ:Z.of_nat yb=ybase) by (unfold yb;lia).
  unfold wcmm_written in Member. apply in_app_iff in Member as [Y|Pair].
  - apply in_seq in Y. assert (O:o<yb) by lia.
    rewrite (proj2 (Z.ltb_lt (Z.of_nat o) ybase) ltac:(lia)),(proj2 (Nat.ltb_lt o yb) O).
    rewrite (wcmm_y_value l s cfg ctx mem xv wv _ Facts NB NF). unfold wcmm_y_word. rewrite Nat.mul_comm,<-Nat.div_mod by lia. reflexivity.
  - unfold wcmm_pair_addresses in Pair. apply in_flat_map in Pair as [r [R Pair]]. apply in_flat_map in Pair as [j [J Pair]].
    apply in_seq in R,J.
    assert (Pick:exists comp,comp<2 /\ o=yb+2*(r*sl+j)+comp) by
      (destruct Pair as [E|[E|[]]];[exists 0|exists 1];split;lia).
    destruct Pick as [comp [Comp ->]].
    assert (Kn:(yb+2*(r*sl+j)+comp-yb)/2=r*sl+j /\ (yb+2*(r*sl+j)+comp-yb) mod 2=comp).
    { replace (yb+2*(r*sl+j)+comp-yb) with (comp+(r*sl+j)*2) by lia.
      rewrite Nat.div_add,Nat.Div0.mod_add by lia. rewrite Nat.div_small,Nat.mod_small by lia. split;reflexivity. }
    destruct Kn as [Kd Km].
    assert (Rd:(r*sl+j)/sl=r /\ (r*sl+j) mod sl=j).
    { rewrite Nat.add_comm,Nat.div_add,Nat.Div0.mod_add by lia. rewrite Nat.div_small,Nat.mod_small by lia. split;[lia|reflexivity]. }
    destruct Rd as [Rr Rj].
    rewrite (proj2 (Nat.ltb_ge (yb+2*(r*sl+j)+comp) yb) ltac:(lia)). rewrite Kd,Km,Rr,Rj.
    rewrite (proj2 (Z.ltb_ge (Z.of_nat (yb+2*(r*sl+j)+comp)) ybase) ltac:(lia)).
    set (K:=(Z.of_nat (yb+2*(r*sl+j)+comp)-ybase)%Z).
    assert (KE:(K=2*(Z.of_nat r*slots+Z.of_nat j)+Z.of_nat comp)%Z) by (unfold K;lia).
    assert (KD:(K/2=Z.of_nat r*slots+Z.of_nat j)%Z) by (rewrite KE;symmetry;apply Z.div_unique with (r:=Z.of_nat comp);lia).
    assert (KM:(K mod 2=Z.of_nat comp)%Z) by (rewrite KE;symmetry;apply Z.mod_unique with (q:=(Z.of_nat r*slots+Z.of_nat j)%Z);lia).
    rewrite KD,KM.
    replace ((Z.of_nat r*slots+Z.of_nat j)/slots)%Z with (Z.of_nat r) by (apply Z.div_unique with (r:=Z.of_nat j);lia).
    replace ((Z.of_nat r*slots+Z.of_nat j) mod slots)%Z with (Z.of_nat j) by (apply Z.mod_unique with (q:=Z.of_nat r);lia).
    (* the kernel's pair is the fragment fold *)
    assert (PairW:wcmm_pair l s cfg ctx mem xv wv av (Z.of_nat r) (Z.of_nat j)=
      wmf_fold (tc_view_words cfg ctx mem av r) (wcmm_y_word s cfg ctx mem xv wv r) (wmf_frag plane (r/oc) j)).
    { unfold wcmm_pair. fold plane oc.
      replace (Z.to_nat (Z.of_nat r/Z.of_nat oc*Z.of_nat plane/64+Z.of_nat j)%Z) with (wmf_first plane (r/oc)+j).
      2:{ unfold wmf_first. rewrite <-Nat2Z.inj_div,<-Nat2Z.inj_mul,<-(Nat2Z.inj_div _ 64),<-Nat2Z.inj_add,Nat2Z.id.
          reflexivity. }
      replace (Z.to_nat (Z.of_nat r/Z.of_nat oc*Z.of_nat plane)%Z) with (r/oc*plane)
        by (rewrite <-Nat2Z.inj_div,<-Nat2Z.inj_mul,Nat2Z.id;reflexivity).
      rewrite !Nat2Z.id. rewrite wcmm_cands_fragment. apply wmf_fold_ext.
      intros p Frag. destruct (wmf_frag_inside _ _ _ _ Frag) as [Pp _]. apply (wcmm_y_row l s cfg ctx mem xv wv _ _ Facts NB NF Pp). }
    rewrite PairW. unfold wmf_pair_word.
    destruct comp as [|[|]];[reflexivity|reflexivity|lia].
Qed.

Lemma wcmm_outputs_written s slots ybase rows :
  (0<=slots)%Z -> (0<=ybase)%Z -> (0<=rows)%Z ->
  wcmm_outputs s slots ybase rows=wcmm_written s (Z.to_nat rows) (Z.to_nat slots) (Z.to_nat ybase).
Proof.
  intros S0 Y0 R0. unfold wcmm_outputs,wcmm_written,wcmm_pairs,wcmm_pair_addresses. f_equal.
  - f_equal. rewrite Z2Nat.inj_mul,Nat2Z.id by lia. reflexivity.
  - apply flat_map_ext. intros r. apply flat_map_ext. intros j. unfold wcmm_pair_index.
    replace (Z.to_nat (ybase+2*(Z.of_nat r*slots+Z.of_nat j))) with (Z.to_nat ybase+2*(r*Z.to_nat slots+j));[reflexivity|].
    lia.
Qed.

(** Every image of an active row spans exactly [slots] half-tiles. *)
Definition wcmm_rows_uniform s slots rows := forall r,r<rows ->
  wmf_last (tg_out_plane s) (r/tg_out_channels s)+1=wmf_first (tg_out_plane s) (r/tg_out_channels s)+slots.

Lemma wcmm_cells_equiv mem out alloc first second :
  (forall a,first a=second a) ->
  byte_memory_equiv (subgroup_output_memory mem out alloc first) (subgroup_output_memory mem out alloc second).
Proof.
  intros Same id. unfold subgroup_output_memory,replace_allocation. destruct (Nat.eqb id out).
  - split;[reflexivity|exact Same].
  - destruct (mem id);[apply allocation_equiv_refl|exact I].
Qed.

Lemma wcmm_slots_ok_z plane slots b : wmf_slots_ok plane slots b ->
  ((Z.of_nat b+1)*Z.of_nat plane<=64*(Z.of_nat b*Z.of_nat plane/64+Z.of_nat slots))%Z.
Proof.
  unfold wmf_slots_ok,wmf_first. intros Ok. apply Nat2Z.inj_le in Ok.
  rewrite Nat2Z.inj_mul,Nat2Z.inj_succ in Ok. rewrite (Nat2Z.inj_mul 64),Nat2Z.inj_add,Nat2Z.inj_div,Nat2Z.inj_mul in Ok.
  change (Z.of_nat 64) with 64%Z in Ok. lia.
Qed.

(** A row below the capacity [cap] lies in one of its [ceil(cap/OC)] images. *)
Lemma wcmm_image_bound (oc:nat) (cap:Z) (rn:nat) : 0<oc -> (Z.of_nat rn<cap)%Z ->
  rn/oc<Z.to_nat ((cap+Z.of_nat oc-1)/Z.of_nat oc).
Proof.
  intros O R. apply Nat2Z.inj_lt. rewrite Nat2Z.inj_div,Z2Nat.id by (apply Z.div_pos;lia).
  assert (Q:(Z.of_nat rn/Z.of_nat oc+1<=(cap+Z.of_nat oc-1)/Z.of_nat oc)%Z).
  { apply Z.div_le_lower_bound;[lia|]. pose proof (Z.mul_div_le (Z.of_nat rn) (Z.of_nat oc) ltac:(lia)). lia. }
  lia.
Qed.

Theorem source_api_tf32_wgmma_conv_moments_refinement_views_at : forall params,tc_profile_admissible params ->
  forall target (session:source_session target) bits sites source function plan r values entries native,
  wgmma_tf32_numerical_conformance params native ->
  let original:=source_api_native_origin target session in
  wcmm_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original))
    (session_schema _ session)) sites function=Some (plan,r) ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let s:=wcp_shape (wcmmp_conv plan) in let g:=wcp_geometry (wcmmp_conv plan) in let grid:=wcp_grid (wcmmp_conv plan) in
  let cfg:=source_contract_memory target in let ctx:=source_subgroup_context target in let mem:=listed_memory entries in
  let slots:=wcmmp_slots plan in let ybase:=Z.to_nat (wcmmp_ybase plan) in
  exists rows ov xv wv av alloc final,wcmm_views r values rows ov xv wv av /\
    source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
    mem (view_allocation ov)=Some alloc /\
    byte_memory_equiv final (wcmm_reference s slots ybase cfg ctx mem xv wv av ov alloc rows) /\
    wcmm_rows_uniform s slots rows /\ rows*tg_out_plane s<=ybase /\
    let w:=tc_view_words cfg ctx mem wv in let x:=tc_view_words cfg ctx mem xv in
    let anchor:=tc_view_words cfg ctx mem av in
    forall base actions state,wcf_precondition true s rows w x ->
      wmf_fold_run_rows native s g rows (wc_plan s grid base) grid w x slots ybase anchor actions wc_initial state ->
      exists raw,wcf_run native s g rows (wc_plan s grid base) grid w x actions wc_initial raw /\
      incl (wc_log raw) (wc_log state) /\
      (forall i out,In (i,out) (wc_log state) -> In (i,out) (wc_log raw) \/
        wmf_rows_partial_words (tg_out_plane s) (tg_out_channels s) rows slots ybase anchor (wc_log raw) i out) /\
      forall j word,In (j,word) (wc_log raw) -> wc_published_related params s w x rows j word.
Proof.
  intros params Profile target session bits sites source f plan r values entries native Device original Selected Sites Input.
  destruct (wcmm_native_plan_sound _ _ _ _ _ _ _ Selected) as [Checked [Launch [Origin [Flag [OC [Depth [P64
    [grid [pp [xe [we [oe [ae [[[position id] upper] [-> [Member [Site _]]]]]]]]]]]]]]]]].
  intros shape geom grid' cfg ctx mem slotsN ybaseN. unfold shape,geom,grid',slotsN,ybaseN in *;clear shape geom grid' slotsN ybaseN.
  cbn [wcmm_make_plan wcmmp_conv wcp_shape wcp_geometry wcp_grid wcmmp_slots wcmmp_ybase] in *.
  set (s:=wcmm_shape r) in *.
  destruct (wcmm_check_recipe_sound _ _ Checked) as [Ref [Decode [Parse [Ids [Kernel [Facts [Check [SlotsC [YbaseC
    [GridC [XPos [WPos [APos [OPos [RPos PCheck]]]]]]]]]]]]]]].
  rewrite Ids in Facts,Check,XPos,WPos,PCheck.
  set (l:=wcmm_syntax r) in *. set (c:=wcmm_conv l) in *. set (cids:=tg_propose c) in *.
  set (ids:=wcmm_propose l) in *.
  set (parameters:=decoded_function_parameters (wcmm_decoded r)) in *.
  destruct (wcmm_source_fields _ _ _ _ _ _ Check) as [NB [NF [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [SP YP]]]]]]]]]]]]]]].
  unfold wcmm_origin_matchesb in Origin. destruct (subgroup_origin_index original) eqn:Index;[discriminate|].
  apply Bool.andb_true_iff in Origin as [Params Body].
  apply (list_equalb_spec _ _ subgroup_origin_parameter_eqb_spec) in Params. apply structured_region_equalb_spec in Body.
  fold parameters in Params. change (source_contract_index target=Index64) in Index.
  destruct (source_api_checked_input_contract _ _ _ _ _ Input) as [Contract Globals].
  change (input_contract_valid (source_contract_index target) cfg (map snd (subgroup_origin_parameters original))
    (session_schema _ session) values entries) in Contract. rewrite Index,Params in Contract.
  destruct (source_api_execute_total _ _ _ _ _ Input) as [final Execute].
  pose proof Execute as Run;unfold source_api_execute in Run;rewrite Input in Run.
  unfold source_api_run in Run;cbn [initial_source_stage stage_checked] in Run.
  destruct (attach_arguments _ values) as [args| | | |] eqn:Attached;try discriminate.
  change (attach_arguments (subgroup_origin_parameters original) values=Returned args) in Attached.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ (session_admission _ session)))
    as [_ [Unique [_ [_ [_ [_ [_ [_ [LaunchOk _]]]]]]]]].
  assert (Env:parameter_environment (subgroup_origin_parameters original) values (argument_environment args))
    by (eapply attached_parameter_environment;[exact Unique|exact Attached]).
  assert (ValidContext:check_execution_context Index64 ctx=Returned tt)
    by (rewrite <-Index;apply serial_execution_context_checked;exact LaunchOk).
  change (eval_region_in_context (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _
    (serial_source_plan _ _ _ _ (session_admission _ session)))) (source_contract_index target) cfg ctx ReturnExit []
    (subgroup_origin_body original) (argument_environment args) mem=Returned ([],final)) in Run.
  remember (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    as fuel eqn:Fuel in Run.
  rewrite Index,Body,Kernel in Run. rewrite Params in Env,Flag.
  apply wf_noalias_mask_selected in Flag.
  unfold wcmm_bound_siteb in Site. repeat rewrite Bool.andb_true_iff in Site.
  destruct Site as [[[[[[[[[[[[[Pos Id] Up] Cap] Below] YbH] Pairs] OeH] Ae] Xe] We] Uniform] SizesB] Cands].
  apply Nat.eqb_eq in Pos,Id;subst position id.
  rewrite !tc_fast_z_spec in *. repeat match goal with H:context[wcmm_shape r] |- _ => progress change (wcmm_shape r) with s in H end.
  apply Z.ltb_lt in Up,Cap,YbH,OeH,Cands. apply Z.leb_le in Below,Pairs,Ae,Xe,We.
  unfold tg_sizes_boundb in SizesB. rewrite !tc_fast_z_spec in SizesB. apply Z.ltb_lt in SizesB.
  pose proof (subgroup_bound_plan_upper _ _ _ _ _ _ _ _ Sites Member) as Upper. rewrite Params in Upper.
  destruct (native_index_upper_sound _ _ _ _ _ _ _ _ Contract Upper) as [n [N [Valid [Range _]]]].
  destruct (wf_position_from_sound _ _ _ _ RPos) as [_ [ty At]];rewrite Nat.sub_0_r in At.
  destruct (Env _ _ _ At) as [binding [Binding RowsArg]]. rewrite N in Binding;injection Binding as <-.
  unfold wcmm_parameters_checkb,tg_views_checkb in PCheck. rewrite (tgf_bias _ _ _ Facts),NB in PCheck.
  repeat rewrite Bool.andb_true_iff in PCheck.
  destruct PCheck as [[[[[[[XF WF] OF] _] Reads] AF] AnchorRead] _].
  destruct (wcm_view_at _ _ _ _ _ _ _ _ Contract Env XF XPos) as [xv [XA [X _]]].
  destruct (wcm_view_at _ _ _ _ _ _ _ _ Contract Env WF WPos) as [wv [WA [W _]]].
  destruct (wcm_view_at _ _ _ _ _ _ _ _ Contract Env AF APos) as [av [AA [A _]]].
  destruct (wcm_view_at _ _ _ _ _ _ _ _ Contract Env OF OPos) as [ov [OA [O [Element [Offset Strides]]]]].
  assert (Apart:forall read id v,subgroup_parameter_read_views_checkb parameters (wcmm_output_position r) read=true ->
    In id read -> argument_environment args id=Some (FloatingMemrefBinding Binary32 v) -> view_allocation v<>view_allocation ov).
  { intros read id v Safe InRead Known. exact (subgroup_parameter_read_view_separated _ _ _ _ _ _ _ _ _ _ _
      Contract Flag Env OA Safe id _ v InRead Known eq_refl). }
  destruct (caller_argument_view_valid _ _ _ _ _ _ _ _ Contract OA) as [_ [_ [alloc [Present _]]]].
  pose proof (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts)) as Shape.
  pose proof (tg_out_plane_positive s Shape) as Plane0. pose proof (tgs_oc _ Shape) as OcR.
  pose proof (tg_terms_positive s Shape) as Terms0. unfold tg_channel_limit in OcR.
  set (planeZ:=Z.of_nat (tg_out_plane s)) in *. set (ocZ:=Z.of_nat (tg_out_channels s)) in *.
  set (slots:=wcmm_slot_count r) in *. set (ybase:=wcmm_ybase r) in *.
  assert (Sizes:wcmm_sizes s slots ybase n).
  { unfold wcmm_sizes. fold planeZ ocZ.
    assert (Cap1:(n<=upper-1)%Z) by lia.
    assert (M1:(n*Z.of_nat (tg_in_channels s*tg_plane s)<=(upper-1)*Z.of_nat (tg_in_channels s*tg_plane s))%Z)
      by (apply Z.mul_le_mono_nonneg_r;lia).
    assert (M2:(n*planeZ<=(upper-1)*planeZ)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
    assert (M3:(n*slots<=(upper-1)*slots)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
    assert ((0<=n*planeZ)%Z) by (apply Z.mul_nonneg_nonneg;lia).
    rewrite Nat2Z.inj_mul in SizesB. fold planeZ ocZ in SizesB.
    split;[lia|]. split;[|split;[lia|split;lia]].
    rewrite <-Nat2Z.inj_mul in SizesB. lia. }
  assert (Images:forall rn,(Z.of_nat rn<upper-1)%Z ->
    rn/tg_out_channels s<Z.to_nat ((upper-1+ocZ-1)/ocZ)) by (intros;apply wcmm_image_bound;lia).
  assert (Cover:wcmm_slots_cover s slots n).
  { intros rz Rz. change (Z.of_nat (tg_out_channels s)) with ocZ. change (Z.of_nat (tg_out_plane s)) with planeZ.
    set (rn:=Z.to_nat rz). assert (RzE:rz=Z.of_nat rn) by (unfold rn;lia).
    set (b:=rn/tg_out_channels s).
    pose proof (wcmm_slots_ok_z _ _ _ (wcmm_uniform_slots_ok _ _ _ b Plane0 Uniform (Images rn ltac:(lia)))) as Ok.
    rewrite Z2Nat.id in Ok by lia. fold planeZ in Ok.
    rewrite RzE. replace (Z.of_nat rn/ocZ)%Z with (Z.of_nat b) by (unfold b,ocZ;rewrite Nat2Z.inj_div;reflexivity).
    exact Ok. }
  destruct (wcmm_source_kernel_bytes l s _ slots ybase cfg ctx ValidContext Check Facts n Sizes mem xv wv av ov
    (Apart _ _ _ Reads (or_introl eq_refl) X) (Apart _ _ _ Reads (or_intror (or_introl eq_refl)) W)
    (Apart _ _ _ AnchorRead (or_introl eq_refl) A) Element Offset Strides _ _ _ _ alloc Cover RowsArg X W A O Present Run)
    as [_ Bytes].
  exists (Z.to_nat n),ov,xv,wv,av,alloc,final.
  assert (NIs:Z.of_nat (Z.to_nat n)=n) by lia.
  split;[unfold wcmm_views;rewrite NIs;tauto|]. split;[exact Execute|]. split;[exact Present|].
  assert (BelowN:Z.to_nat n*tg_out_plane s<=Z.to_nat ybase).
  { apply Nat2Z.inj_le. rewrite Nat2Z.inj_mul,NIs,Z2Nat.id by lia. fold planeZ.
    assert ((n*planeZ<=(upper-1)*planeZ)%Z) by (apply Z.mul_le_mono_nonneg_r;lia). lia. }
  split.
  - eapply byte_memory_equiv_trans;[exact Bytes|]. apply wcmm_cells_equiv. intros a.
    rewrite (wcmm_outputs_written s slots ybase n) by lia.
    apply wf_reference_cells_ext. intros o InO. apply (wcmm_payload_value l s cfg ctx mem xv wv av slots ybase (Z.to_nat n));assumption.
  - split.
    + intros rn Rn. apply (wcmm_uniform_image _ _ (Z.to_nat ((upper-1+ocZ-1)/ocZ)));[exact Uniform|].
      apply Images. lia.
    + split;[exact BelowN|].
      cbv zeta. intros bas actions state Pre Machine.
      apply (wmf_machine_words_budget_at params Profile native s _ _ _ _ _ _ _ _ _ actions state Device
        (tgf_shape _ _ _ Facts) Depth (eq_refl:wc_linear wc_i2_geometry=true) ltac:(lia) (fun i=>tc_load_word_valid _ _ _ _ _)
        (fun i=>tc_load_word_valid _ _ _ _ _) Pre Machine).
Qed.

(** ** Finished runs of the fused machine
    Every [y] word and every slot pair of an active row is published by an exhausted run: a [y] word by the tile half
    holding its pixel, the pair of slot [j] of row [r] by the half-tile [b*plane/64 + j] of its image [b = r/OC]
    (its writer [wmf_emitter], since the image spans exactly [slots] half-tiles), which holds a pixel of the image. *)
Lemma wmf_rows_owner s g rows slots ybase anchor grid i :
  tg_shape_validb s=true -> tg_out_d s=1 -> wc_linear g=true -> 0<grid -> 0<tg_out_channels s ->
  wcmm_rows_uniform s slots rows -> In i (wcmm_written s rows slots ybase) ->
  exists u k,u<2*grid /\ u/2+k*grid<wc_tiles s g rows /\ forall value,exists word,
    In (i,word) (wmf_tile_stores_rows s g rows slots ybase anchor (u/2+k*grid) (u mod 2) value).
Proof.
  intros Valid D Linear G OC Uniform Member.
  set (plane:=tg_out_plane s) in *. set (oc:=tg_out_channels s) in *.
  pose proof (tg_out_plane_positive _ (tg_shape_validb_facts _ Valid)) as P0. fold plane in P0.
  set (images:=tg_active_batches s rows).
  assert (Image:forall r,r<rows -> r/oc<images).
  { intros r R. unfold images,tg_active_batches. fold oc.
    apply Nat.div_le_lower_bound;[lia|]. pose proof (Nat.Div0.mul_div_le r oc). lia. }
  assert (Tiles:forall pixel,pixel<images*plane -> pixel/128<wc_tiles s g rows).
  { intros pixel Px. unfold wc_tiles. rewrite Linear. fold images plane.
    replace (images*plane+127) with (images*plane+128-1) by lia. apply wg_cover_ceil;lia. }
  unfold wcmm_written in Member. apply in_app_iff in Member as [Y|Pair].
  - apply in_seq in Y. set (r:=i/plane). set (p:=i mod plane).
    assert (Ip:i=r*plane+p) by (unfold r,p;rewrite Nat.mul_comm;apply Nat.div_mod;lia).
    assert (Pp:p<plane) by (apply Nat.mod_upper_bound;lia).
    assert (R:r<rows) by (unfold r;apply Nat.Div0.div_lt_upper_bound;lia).
    set (b:=r/oc). set (c:=r mod oc).
    assert (Rbc:b*oc+c=r) by (unfold b,c;rewrite Nat.mul_comm;symmetry;apply Nat.div_mod;lia).
    assert (C:c<oc) by (apply Nat.mod_upper_bound;lia).
    set (pixel:=b*plane+p).
    destruct (wc_linear_owner pixel grid G) as [u [k [m [U [M [T Addr]]]]]].
    exists u,k. split;[exact U|]. split;[rewrite T;apply Tiles;unfold pixel;
      pose proof (Image r R) as Ib;fold b in Ib;nia|].
    intros value. eexists. unfold wmf_tile_stores_rows. apply in_or_app. left.
    pose proof (wfold_tile_operand s g rows b p c value Valid D Linear Pp C ltac:(fold oc;lia)) as Site.
    cbv zeta in Site. fold plane oc pixel in Site.
    unfold wfold_channel_site in Site. rewrite Rbc,<-Ip in Site.
    replace (pixel/128) with (u/2+k*grid) in Site by lia.
    replace ((pixel mod 128)/64) with (u mod 2) in Site.
    + exact Site.
    + pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
      assert (pixel mod 128=64*(u mod 2)+m) by (symmetry;apply Nat.mod_unique with (q:=u/2+k*grid);lia).
      rewrite H0. apply Nat.div_unique with (r:=m);lia.
  - unfold wcmm_pair_addresses in Pair. apply in_flat_map in Pair as [r [R Pair]]. apply in_flat_map in Pair as [j [J Pair]].
    apply in_seq in R,J. cbn [Nat.add] in R,J. destruct R as [_ R]. destruct J as [_ J].
    set (b:=r/oc). set (c:=r mod oc). set (H:=wmf_first plane b+j).
    pose proof (Uniform r R) as Ub. fold plane oc b in Ub.
    assert (Emit:wmf_emitter plane b j=H) by (unfold wmf_emitter,H;apply Nat.min_l;lia).
    assert (Below:64*H<images*plane).
    { pose proof (Image r R) as Ib. fold b in Ib. unfold H.
      assert (wmf_first plane b+j<=wmf_last plane b) by lia.
      assert (64*wmf_last plane b<=S b*plane-1).
      { unfold wmf_last. pose proof (Nat.Div0.mul_div_le (S b*plane-1) 64). lia. }
      assert (S b*plane<=images*plane) by (apply Nat.mul_le_mono_r;lia). rewrite Nat.mul_succ_l in *. lia. }
    set (pixel:=64*H).
    destruct (wc_linear_owner pixel grid G) as [u [k [m [U [M [T Addr]]]]]].
    assert (Hh:2*(u/2+k*grid)+u mod 2=H).
    { pose proof (Nat.mod_upper_bound u 2 ltac:(lia)). unfold pixel in Addr. lia. }
    exists u,k. split;[exact U|]. split;[rewrite T;apply Tiles;exact Below|].
    intros value. unfold wmf_tile_stores_rows. destruct Pair as [E|[E|[]]];subst i.
    + eexists. apply in_or_app. right. unfold wmf_tile_partials_rows. apply in_flat_map. exists r.
      split;[apply in_seq;lia|]. apply in_flat_map. exists j. split;[apply in_seq;lia|].
      fold plane oc b. rewrite Hh,Emit,Nat.eqb_refl. left. reflexivity.
    + eexists. apply in_or_app. right. unfold wmf_tile_partials_rows. apply in_flat_map. exists r.
      split;[apply in_seq;lia|]. apply in_flat_map. exists j. split;[apply in_seq;lia|].
      fold plane oc b. rewrite Hh,Emit,Nat.eqb_refl. right. left. f_equal. lia.
Qed.

Theorem wmf_rows_complete_run native s g rows grid w x slots ybase anchor :
  wgmma_tf32_native_responds native -> tc_words_valid x -> tc_words_valid w ->
  tg_shape_validb s=true -> tg_out_d s=1 -> wc_linear g=true -> 0<grid -> 0<tg_out_channels s ->
  wcmm_rows_uniform s slots rows ->
  let plan:=wc_plan s grid 0 in exists acts final,
  wmf_fold_run_rows native s g rows plan grid w x slots ybase anchor acts wc_initial final /\
  wc_schedule_exhausted (wc_tiles s g rows) grid final /\
  forall i,In i (wcmm_written s rows slots ybase) -> exists word,In (i,word) (wc_log final).
Proof.
  intros Responds X W Valid D Linear G OC Uniform plan.
  destruct (wc_schedule_from_tiles grid (wc_tiles s g rows) (wcf_staged s g rows plan w x)
    (wcf_unit_values native s g rows plan) (wmf_tile_stores_rows s g rows slots ybase anchor) G)
    as [acts [final [Run Done]]].
  - intros t h T H. destruct (wc_raw_tile_ready native s grid w t h (wc_unit_a s g rows x t h) Responds
        (wc_unit_a_valid _ _ _ _ _ _ X) W) as [a [b [v [Images All]]]].
    exists a,b,v;split;[exact Images|];intros m c M C _ _;apply All;assumption.
  - exists acts,final;split;[exact Run|];split;[exact Done|].
    intros i Member. eapply wc_finished_owner_publishes;[exact Run|exact Done|].
    apply wmf_rows_owner;assumption.
Qed.
