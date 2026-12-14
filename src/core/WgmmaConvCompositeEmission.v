(** * Async-sync-proved Hopper S3 [WgmmaConv] phase-store, folded-TMA, volume-slice, and compact-volume emission
    (KCert #1706 Wave 3 Slice 3a)

    Wraps [Tf32NativeEmission.wci_source_emission] and [CompactVolumeBinding.cvb_emit_phase] with the
    gated composites of emit/WgmmaConvCompositePrinter.v ([WgmmaConvComposite.wcc_gate_sound] and
    [WgmmaConvGuardedComposite.wcf_gate_sound]):
    - [WciConvProved]: guard-free im2col NHWC / 2D phase-interleaved store ([wcc_phase_text]);
    - [WciFoldedTmaProved]: folded TMA bulk-store epilogue ([wcf_function_text]);
    - [WciVolSliceProved]: guard-free volumetric owned phase slice ([wcc_vol_slice_text]);
    - [CvbConvProved]: guard-free compact NDHWC volumetric store ([wcc_compact_vol_text]).

    Every stage that fails its gate falls back identically to the legacy emitter
    ([wci_source_emission_labelled_legacy], [cvb_emit_phase_labelled_legacy]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedDeclarations NormalizedStructured NormalizedTypes.
From Kcert.Spec.target Require Import Baseline PtxEpochSched PtxMbarPhases PtxEpochBridge.
From Kcert.Spec.machine Require Import Tf32ConvContraction EpochState EpochStep.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses.staged Require Import PhasedRingDef AsyncWgmmaPhasedKernel AsyncWgmmaPhasedExt
  WgmmaConvComposite WgmmaConvGuardedComposite WgmmaConvSplitKComposite.
From Kcert.Emit Require Import NormalizedPrinter ContractBoundsPrinter Tf32MmaCompositePrinter
  WgmmaConvPrinter WgmmaConvEpiloguePrinter WgmmaPhaseStorePrinter WgmmaVolumePhaseSlicePrinter
  WgmmaConvMomentsPlan WgmmaCompactVolumePrinter CompactVolumePlan WgmmaConvCompositePrinter.
From Kcert.Framework Require Import SourceInputContract SourceApi SourcePipeline.
From Kcert.Core Require Import Tf32NativeEmission CompactVolumeBinding WgmmaConvSplitK.
Import ListNotations.
Open Scope string_scope.

(** ** 1. Phase-store, folded-TMA, and volumetric phase-slice emission *)

Inductive wci_conv_label :=
  | WciConvProved
  | WciFoldedTmaProved
  | WciVolSliceProved
  | WciMomentsProved
  | WciLegacy.

Definition wci_emit_module_labelled origin bits iw (include_noalias : bool) parameters schema dims source
    : wci_conv_label * option string :=
  if cache_module_contract_checkedb schema source then
    match wci_module_plan origin bits iw parameters schema dims source,
          contract_native_alignment_plan parameters schema source with
    | Some (virtual, sites, plan, ir), Some aligned =>
        if normalized_distinct_naturalsb (normalized_macro_module_bases virtual) &&
           normalized_int4_module_checkedb Index64 virtual then
          let flags := if include_noalias then native_noalias_mask (map snd parameters) schema
                       else map (fun _ => false) parameters in
          let prefix := native_bound_plan_text sites ++ native_alignment_plan_text aligned in
          match tmc_one_function virtual with
          | Some f =>
              if wci_bulk_storeb plan ir then
                match wcf_function_text flags prefix plan ir f with
                | Some text =>
                    (WciFoldedTmaProved,
                     print_normalized_module_scoped_packets_using_function (fun _ => Some text) virtual)
                | None => (WciLegacy, None)
                end
              else
                match wcc_phase_text flags prefix plan ir f with
                | Some text =>
                    (WciConvProved,
                     print_normalized_module_scoped_packets_using_function (fun _ => Some text) virtual)
                | None => (WciLegacy, None)
                end
          | None => (WciLegacy, None)
          end
        else (WciLegacy, None)
    | _, _ => (WciLegacy, None)
    end
  else (WciLegacy, None).

Lemma wci_emit_module_labelled_legacy : forall origin bits iw include_noalias parameters schema dims source out,
  wci_emit_module_labelled origin bits iw include_noalias parameters schema dims source = (WciLegacy, out) ->
  out = None.
Proof.
  intros origin bits iw include_noalias parameters schema dims source out H.
  unfold wci_emit_module_labelled in H.
  destruct (cache_module_contract_checkedb _ _); [|injection H as <-; reflexivity].
  destruct (wci_module_plan _ _ _ _ _ _ _) as [[[[virtual sites] plan] ir]|]; [|injection H as <-; reflexivity].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [|injection H as <-; reflexivity].
  destruct (_ && _); [|injection H as <-; reflexivity].
  destruct (tmc_one_function virtual) as [f|]; [|injection H as <-; reflexivity].
  destruct (wci_bulk_storeb plan ir).
  - destruct (wcf_function_text _ _ _ _ _); [discriminate | injection H as <-; reflexivity].
  - destruct (wcc_phase_text _ _ _ _ _); [discriminate | injection H as <-; reflexivity].
Qed.

Lemma wci_emit_module_labelled_proved : forall origin bits iw include_noalias parameters schema dims source out,
  wci_emit_module_labelled origin bits iw include_noalias parameters schema dims source = (WciConvProved, out) ->
  exists virtual sites plan ir f header body store c text,
    wci_module_plan origin bits iw parameters schema dims source = Some (virtual, sites, plan, ir) /\
    tmc_one_function virtual = Some f /\
    function_body f = NormalizedRegion header body /\
    wcc_phase_store_mode (wcip_ep plan) ir = Some store /\
    wcc_cfg_of (wcep_conv (wcip_ep plan)) store (tg_out_plane (wcp_shape (wcep_conv (wcip_ep plan)))) header = Some c /\
    wcc_gateb c (wcc_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) virtual /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wcc_rp c)) (wcc_trace c bo tc T C (wcc_kernel c)) /\
      thread_phased (pc_st0 (wcc_rp c)) (wcc_trace c bo tc T C (wcc_kernel c))).
Proof.
  intros origin bits iw include_noalias parameters schema dims source out H.
  unfold wci_emit_module_labelled in H.
  destruct (cache_module_contract_checkedb _ _); [|discriminate].
  destruct (wci_module_plan _ _ _ _ _ _ _) as [[[[virtual sites] plan] ir]|] eqn:MP; [|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [|discriminate].
  destruct (_ && _); [|discriminate].
  destruct (tmc_one_function virtual) as [f|] eqn:One; [|discriminate].
  destruct (wci_bulk_storeb plan ir) eqn:Bulk.
  - destruct (wcf_function_text _ _ _ _ _); discriminate.
  - destruct (wcc_phase_text _ _ _ _ _) as [text|] eqn:Text; [|discriminate].
    injection H as <-.
    unfold wcc_phase_text in Text. rewrite Bulk in Text.
    destruct (wcc_phase_store_mode (wcip_ep plan) ir) as [store|] eqn:Mode; [|discriminate].
    destruct (wcc_function_text_proved _ _ _ _ _ _ _ Text) as [header [body [c [Fb [Cfg [Gate Sound]]]]]].
    exists virtual, sites, plan, ir, f, header, body, store, c, text.
    split; [reflexivity|split; [exact One|split; [exact Fb|split; [exact Mode|split; [exact Cfg|split; [exact Gate|split; [reflexivity|exact Sound]]]]]]].
Qed.

Lemma wci_emit_module_labelled_folded_tma_proved : forall origin bits iw include_noalias parameters schema dims source out,
  wci_emit_module_labelled origin bits iw include_noalias parameters schema dims source = (WciFoldedTmaProved, out) ->
  exists virtual sites plan ir f header body c text,
    wci_module_plan origin bits iw parameters schema dims source = Some (virtual, sites, plan, ir) /\
    tmc_one_function virtual = Some f /\
    function_body f = NormalizedRegion header body /\
    wcf_cfg_of plan ir header = Some c /\
    wcf_gateb c (wcf_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) virtual /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wcf_rp c)) (wcf_trace c bo tc T C (wcf_kernel c)) /\
      thread_phased (pc_st0 (wcf_rp c)) (wcf_trace c bo tc T C (wcf_kernel c))).
Proof.
  intros origin bits iw include_noalias parameters schema dims source out H.
  unfold wci_emit_module_labelled in H.
  destruct (cache_module_contract_checkedb _ _); [|discriminate].
  destruct (wci_module_plan _ _ _ _ _ _ _) as [[[[virtual sites] plan] ir]|] eqn:MP; [|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [|discriminate].
  destruct (_ && _); [|discriminate].
  destruct (tmc_one_function virtual) as [f|] eqn:One; [|discriminate].
  destruct (wci_bulk_storeb plan ir) eqn:Bulk.
  - destruct (wcf_function_text _ _ _ _ _) as [text|] eqn:Text; [|discriminate].
    injection H as <-.
    destruct (wcf_function_text_proved _ _ _ _ _ _ Text) as [header [body [c [Fb [Cfg [Gate Sound]]]]]].
    exists virtual, sites, plan, ir, f, header, body, c, text.
    split; [reflexivity|split; [exact One|split; [exact Fb|split; [exact Cfg|split; [exact Gate|split; [reflexivity|exact Sound]]]]]].
  - destruct (wcc_phase_text _ _ _ _ _); discriminate.
Qed.

Definition vps_emit_module_labelled origin bits iw (include_noalias : bool) parameters schema dims source
    : wci_conv_label * option string :=
  if cache_module_contract_checkedb schema source then
    match vps_module_plan origin bits iw parameters schema dims source,
          contract_native_alignment_plan parameters schema source with
    | Some (virtual, sites, plan, slice), Some aligned =>
        if normalized_distinct_naturalsb (normalized_macro_module_bases virtual) &&
           normalized_int4_module_checkedb Index64 virtual then
          let flags := if include_noalias then native_noalias_mask (map snd parameters) schema
                       else map (fun _ => false) parameters in
          let prefix := native_bound_plan_text sites ++ native_alignment_plan_text aligned in
          match tmc_one_function virtual with
          | Some f =>
              match wcc_vol_slice_text flags prefix plan slice f with
              | Some text =>
                  (WciVolSliceProved,
                   print_normalized_module_scoped_packets_using_function (fun _ => Some text) virtual)
              | None => (WciLegacy, None)
              end
          | None => (WciLegacy, None)
          end
        else (WciLegacy, None)
    | _, _ => (WciLegacy, None)
    end
  else (WciLegacy, None).

Lemma vps_emit_module_labelled_legacy : forall origin bits iw include_noalias parameters schema dims source out,
  vps_emit_module_labelled origin bits iw include_noalias parameters schema dims source = (WciLegacy, out) ->
  out = None.
Proof.
  intros origin bits iw include_noalias parameters schema dims source out H.
  unfold vps_emit_module_labelled in H.
  destruct (cache_module_contract_checkedb _ _); [|injection H as <-; reflexivity].
  destruct (vps_module_plan _ _ _ _ _ _ _) as [[[[virtual sites] plan] slice]|]; [|injection H as <-; reflexivity].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [|injection H as <-; reflexivity].
  destruct (_ && _); [|injection H as <-; reflexivity].
  destruct (tmc_one_function virtual) as [f|]; [|injection H as <-; reflexivity].
  destruct (wcc_vol_slice_text _ _ _ _ _); [discriminate | injection H as <-; reflexivity].
Qed.

Lemma vps_emit_module_labelled_proved : forall origin bits iw include_noalias parameters schema dims source out,
  vps_emit_module_labelled origin bits iw include_noalias parameters schema dims source = (WciVolSliceProved, out) ->
  exists virtual sites plan slice f header body store c text,
    vps_module_plan origin bits iw parameters schema dims source = Some (virtual, sites, plan, slice) /\
    tmc_one_function virtual = Some f /\
    function_body f = NormalizedRegion header body /\
    wcc_cfg_of (wcep_conv plan) store (tg_out_plane (wcp_shape (wcep_conv plan))) header = Some c /\
    wcc_gateb c (wcc_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) virtual /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wcc_rp c)) (wcc_trace c bo tc T C (wcc_kernel c)) /\
      thread_phased (pc_st0 (wcc_rp c)) (wcc_trace c bo tc T C (wcc_kernel c))).
Proof.
  intros origin bits iw include_noalias parameters schema dims source out H.
  unfold vps_emit_module_labelled in H.
  destruct (cache_module_contract_checkedb _ _); [|discriminate].
  destruct (vps_module_plan _ _ _ _ _ _ _) as [[[[virtual sites] plan] slice]|] eqn:MP; [|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [|discriminate].
  destruct (_ && _); [|discriminate].
  destruct (tmc_one_function virtual) as [f|] eqn:One; [|discriminate].
  destruct (wcc_vol_slice_text _ _ _ _ _) as [text|] eqn:Text; [|discriminate].
  injection H as <-.
  unfold wcc_vol_slice_text in Text.
  destruct (wcc_epi_of_tre (wcep_epilogue plan)) as [epi|] eqn:Epi; [|discriminate].
  destruct (wcc_function_text_proved _ _ _ _ _ _ _ Text) as [header [body [c [Fb [Cfg [Gate Sound]]]]]].
  eexists virtual, sites, plan, slice, f, header, body, _, c, text.
  split; [reflexivity|split; [exact One|split; [exact Fb|split; [exact Cfg|split; [exact Gate|split; [reflexivity|exact Sound]]]]]].
Qed.

Definition wcmm_emit_module_labelled origin bits iw (include_noalias : bool) parameters schema dims source
    : wci_conv_label * option string :=
  if cache_module_contract_checkedb schema source then
    match wcmm_module_plan origin bits iw parameters schema dims source,
          contract_native_alignment_plan parameters schema source with
    | Some (virtual, sites, plan, _), Some aligned =>
        if normalized_distinct_naturalsb (normalized_macro_module_bases virtual) &&
           normalized_int4_module_checkedb Index64 virtual then
          let flags := if include_noalias then native_noalias_mask (map snd parameters) schema
                       else map (fun _ => false) parameters in
          let prefix := native_bound_plan_text sites ++ native_alignment_plan_text aligned in
          match tmc_one_function virtual with
          | Some f =>
              match wcmm_function_text flags prefix plan f with
              | Some text =>
                  (WciMomentsProved,
                   print_normalized_module_scoped_packets_using_function (fun _ => Some text) virtual)
              | None => (WciLegacy, None)
              end
          | None => (WciLegacy, None)
          end
        else (WciLegacy, None)
    | _, _ => (WciLegacy, None)
    end
  else (WciLegacy, None).

Lemma wcmm_emit_module_labelled_legacy : forall origin bits iw include_noalias parameters schema dims source out,
  wcmm_emit_module_labelled origin bits iw include_noalias parameters schema dims source = (WciLegacy, out) ->
  out = None.
Proof.
  intros origin bits iw include_noalias parameters schema dims source out H.
  unfold wcmm_emit_module_labelled in H.
  destruct (cache_module_contract_checkedb _ _); [|injection H as <-; reflexivity].
  destruct (wcmm_module_plan _ _ _ _ _ _ _) as [[[[virtual sites] plan] r]|]; [|injection H as <-; reflexivity].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [|injection H as <-; reflexivity].
  destruct (_ && _); [|injection H as <-; reflexivity].
  destruct (tmc_one_function virtual) as [f|]; [|injection H as <-; reflexivity].
  destruct (wcmm_function_text _ _ _ _); [discriminate | injection H as <-; reflexivity].
Qed.

Lemma wcmm_emit_module_labelled_proved : forall origin bits iw include_noalias parameters schema dims source out,
  wcmm_emit_module_labelled origin bits iw include_noalias parameters schema dims source = (WciMomentsProved, out) ->
  exists virtual sites plan r f header body c text,
    wcmm_module_plan origin bits iw parameters schema dims source = Some (virtual, sites, plan, r) /\
    tmc_one_function virtual = Some f /\
    function_body f = NormalizedRegion header body /\
    wcmm_cfg_of plan header = Some c /\
    wcmm_gateb c (wcm_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) virtual /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wcm_rp c)) (wcm_trace c bo tc T C (wcm_kernel c)) /\
      thread_phased (pc_st0 (wcm_rp c)) (wcm_trace c bo tc T C (wcm_kernel c))).
Proof.
  intros origin bits iw include_noalias parameters schema dims source out H.
  unfold wcmm_emit_module_labelled in H.
  destruct (cache_module_contract_checkedb _ _); [|discriminate].
  destruct (wcmm_module_plan _ _ _ _ _ _ _) as [[[[virtual sites] plan] r]|] eqn:MP; [|discriminate].
  destruct (contract_native_alignment_plan _ _ _) as [aligned|]; [|discriminate].
  destruct (_ && _); [|discriminate].
  destruct (tmc_one_function virtual) as [f|] eqn:One; [|discriminate].
  destruct (wcmm_function_text _ _ _ _) as [text|] eqn:Text; [|discriminate].
  injection H as <-.
  destruct (wcmm_function_text_proved _ _ _ _ _ Text) as [header [body [c [Fb [Cfg [Gate Sound]]]]]].
  exists virtual, sites, plan, r, f, header, body, c, text.
  split; [reflexivity|split; [exact One|split; [exact Fb|split; [exact Cfg|split; [exact Gate|split; [reflexivity|exact Sound]]]]]].
Qed.

Lemma wcmm_emit_module_labelled_only : forall origin bits iw include_noalias parameters schema dims source l o,
  wcmm_emit_module_labelled origin bits iw include_noalias parameters schema dims source = (l, o) ->
  l = WciMomentsProved \/ l = WciLegacy.
Proof.
  intros origin bits iw include_noalias parameters schema dims source l o H.
  unfold wcmm_emit_module_labelled in H.
  destruct (cache_module_contract_checkedb _ _); [|injection H as <- _; right; reflexivity].
  destruct (wcmm_module_plan _ _ _ _ _ _ _) as [[[[? ?] ?] ?]|]; [|injection H as <- _; right; reflexivity].
  destruct (contract_native_alignment_plan _ _ _) as [?|]; [|injection H as <- _; right; reflexivity].
  destruct (_ && _); [|injection H as <- _; right; reflexivity].
  destruct (tmc_one_function _); [|injection H as <- _; right; reflexivity].
  destruct (wcmm_function_text _ _ _ _); injection H as <- _; [left|right]; reflexivity.
Qed.

Definition wci_source_emission_labelled target session source dims include_noalias
    : wci_conv_label * option string :=
  let original := source_api_native_origin target session in
  if wci_targetb target then
    match wci_emit_module_labelled (Some original) (wci_address_bits target) (source_contract_index target)
            include_noalias (subgroup_origin_parameters original) (session_schema _ session) dims source with
    | (WciConvProved, out) => (WciConvProved, out)
    | (WciFoldedTmaProved, out) => (WciFoldedTmaProved, out)
    | (_, Some text) => (WciLegacy, Some text)
    | (_, None) =>
        match vps_emit_module_labelled (Some original) (wci_address_bits target) (source_contract_index target)
                include_noalias (subgroup_origin_parameters original) (session_schema _ session) dims source with
        | (WciVolSliceProved, out) => (WciVolSliceProved, out)
        | (_, Some text) => (WciLegacy, Some text)
        | (_, None) =>
            wcmm_emit_module_labelled (Some original) (wci_address_bits target) (source_contract_index target)
              include_noalias (subgroup_origin_parameters original) (session_schema _ session) dims source
        end
    end
  else (WciLegacy, None).

Lemma wci_emit_module_labelled_only : forall origin bits iw include_noalias parameters schema dims source l o,
  wci_emit_module_labelled origin bits iw include_noalias parameters schema dims source = (l, o) ->
  l = WciConvProved \/ l = WciFoldedTmaProved \/ l = WciLegacy.
Proof.
  intros origin bits iw include_noalias parameters schema dims source l o H.
  unfold wci_emit_module_labelled in H.
  destruct (cache_module_contract_checkedb _ _); [|injection H as <- _; right; right; reflexivity].
  destruct (wci_module_plan _ _ _ _ _ _ _) as [[[[? ?] ?] ?]|]; [|injection H as <- _; right; right; reflexivity].
  destruct (contract_native_alignment_plan _ _ _) as [?|]; [|injection H as <- _; right; right; reflexivity].
  destruct (_ && _); [|injection H as <- _; right; right; reflexivity].
  destruct (tmc_one_function _); [|injection H as <- _; right; right; reflexivity].
  destruct (wci_bulk_storeb _ _);
    [destruct (wcf_function_text _ _ _ _ _); injection H as <- _; [right; left|right; right]; reflexivity
    |destruct (wcc_phase_text _ _ _ _ _); injection H as <- _; [left|right; right]; reflexivity].
Qed.

Lemma vps_emit_module_labelled_only : forall origin bits iw include_noalias parameters schema dims source l o,
  vps_emit_module_labelled origin bits iw include_noalias parameters schema dims source = (l, o) ->
  l = WciVolSliceProved \/ l = WciLegacy.
Proof.
  intros origin bits iw include_noalias parameters schema dims source l o H.
  unfold vps_emit_module_labelled in H.
  destruct (cache_module_contract_checkedb _ _); [|injection H as <- _; right; reflexivity].
  destruct (vps_module_plan _ _ _ _ _ _ _) as [[[[? ?] ?] ?]|]; [|injection H as <- _; right; reflexivity].
  destruct (contract_native_alignment_plan _ _ _) as [?|]; [|injection H as <- _; right; reflexivity].
  destruct (_ && _); [|injection H as <- _; right; reflexivity].
  destruct (tmc_one_function _); [|injection H as <- _; right; reflexivity].
  destruct (wcc_vol_slice_text _ _ _ _ _); injection H as <- _; [left|right]; reflexivity.
Qed.

Theorem wci_source_emission_labelled_legacy : forall target session source dims include_noalias out,
  wci_source_emission_labelled target session source dims include_noalias = (WciLegacy, out) ->
  out = None.
Proof.
  intros target session source dims include_noalias out H.
  unfold wci_source_emission_labelled in H.
  destruct (wci_targetb target); [|injection H as <-; reflexivity].
  destruct (wci_emit_module_labelled _ _ _ _ _ _ _ _) as [l1 o1] eqn:E1.
  destruct (wci_emit_module_labelled_only _ _ _ _ _ _ _ _ _ _ E1) as [->|[->| ->]]; try discriminate.
  pose proof (wci_emit_module_labelled_legacy _ _ _ _ _ _ _ _ _ E1) as L1.
  subst o1.
  destruct (vps_emit_module_labelled _ _ _ _ _ _ _ _) as [l2 o2] eqn:E2.
  destruct (vps_emit_module_labelled_only _ _ _ _ _ _ _ _ _ _ E2) as [->| ->]; [discriminate|].
  pose proof (vps_emit_module_labelled_legacy _ _ _ _ _ _ _ _ _ E2) as L2.
  subst o2.
  exact (wcmm_emit_module_labelled_legacy _ _ _ _ _ _ _ _ _ H).
Qed.

Theorem wci_source_emission_labelled_proved : forall target session source dims include_noalias out,
  wci_source_emission_labelled target session source dims include_noalias = (WciConvProved, out) ->
  exists virtual sites plan ir f header body store c text,
    wci_module_plan (Some (source_api_native_origin target session)) (wci_address_bits target)
      (source_contract_index target) (subgroup_origin_parameters (source_api_native_origin target session))
      (session_schema _ session) dims source = Some (virtual, sites, plan, ir) /\
    tmc_one_function virtual = Some f /\
    function_body f = NormalizedRegion header body /\
    wcc_phase_store_mode (wcip_ep plan) ir = Some store /\
    wcc_cfg_of (wcep_conv (wcip_ep plan)) store (tg_out_plane (wcp_shape (wcep_conv (wcip_ep plan)))) header = Some c /\
    wcc_gateb c (wcc_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) virtual /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wcc_rp c)) (wcc_trace c bo tc T C (wcc_kernel c)) /\
      thread_phased (pc_st0 (wcc_rp c)) (wcc_trace c bo tc T C (wcc_kernel c))).
Proof.
  intros target session source dims include_noalias out H.
  unfold wci_source_emission_labelled in H.
  destruct (wci_targetb target); [|discriminate].
  destruct (wci_emit_module_labelled _ _ _ _ _ _ _ _) as [l1 o1] eqn:E1.
  destruct (wci_emit_module_labelled_only _ _ _ _ _ _ _ _ _ _ E1) as [->|[->| ->]]; try discriminate.
  - injection H as <-. exact (wci_emit_module_labelled_proved _ _ _ _ _ _ _ _ _ E1).
  - destruct o1; [discriminate|].
    destruct (vps_emit_module_labelled _ _ _ _ _ _ _ _) as [l2 o2] eqn:E2.
    destruct (vps_emit_module_labelled_only _ _ _ _ _ _ _ _ _ _ E2) as [->| ->]; [discriminate|].
    destruct o2; [discriminate|].
    destruct (wcmm_emit_module_labelled_only _ _ _ _ _ _ _ _ _ _ H); discriminate.
Qed.

Theorem wci_source_emission_labelled_folded_tma_proved : forall target session source dims include_noalias out,
  wci_source_emission_labelled target session source dims include_noalias = (WciFoldedTmaProved, out) ->
  exists virtual sites plan ir f header body c text,
    wci_module_plan (Some (source_api_native_origin target session)) (wci_address_bits target)
      (source_contract_index target) (subgroup_origin_parameters (source_api_native_origin target session))
      (session_schema _ session) dims source = Some (virtual, sites, plan, ir) /\
    tmc_one_function virtual = Some f /\
    function_body f = NormalizedRegion header body /\
    wcf_cfg_of plan ir header = Some c /\
    wcf_gateb c (wcf_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) virtual /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wcf_rp c)) (wcf_trace c bo tc T C (wcf_kernel c)) /\
      thread_phased (pc_st0 (wcf_rp c)) (wcf_trace c bo tc T C (wcf_kernel c))).
Proof.
  intros target session source dims include_noalias out H.
  unfold wci_source_emission_labelled in H.
  destruct (wci_targetb target); [|discriminate].
  destruct (wci_emit_module_labelled _ _ _ _ _ _ _ _) as [l1 o1] eqn:E1.
  destruct (wci_emit_module_labelled_only _ _ _ _ _ _ _ _ _ _ E1) as [->|[->| ->]]; try discriminate.
  - injection H as <-. exact (wci_emit_module_labelled_folded_tma_proved _ _ _ _ _ _ _ _ _ E1).
  - destruct o1; [discriminate|].
    destruct (vps_emit_module_labelled _ _ _ _ _ _ _ _) as [l2 o2] eqn:E2.
    destruct (vps_emit_module_labelled_only _ _ _ _ _ _ _ _ _ _ E2) as [->| ->]; [discriminate|].
    destruct o2; [discriminate|].
    destruct (wcmm_emit_module_labelled_only _ _ _ _ _ _ _ _ _ _ H); discriminate.
Qed.

Theorem wci_source_emission_labelled_vol_slice_proved : forall target session source dims include_noalias out,
  wci_source_emission_labelled target session source dims include_noalias = (WciVolSliceProved, out) ->
  exists virtual sites plan slice f header body store c text,
    vps_module_plan (Some (source_api_native_origin target session)) (wci_address_bits target)
      (source_contract_index target) (subgroup_origin_parameters (source_api_native_origin target session))
      (session_schema _ session) dims source = Some (virtual, sites, plan, slice) /\
    tmc_one_function virtual = Some f /\
    function_body f = NormalizedRegion header body /\
    wcc_cfg_of (wcep_conv plan) store (tg_out_plane (wcp_shape (wcep_conv plan))) header = Some c /\
    wcc_gateb c (wcc_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) virtual /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wcc_rp c)) (wcc_trace c bo tc T C (wcc_kernel c)) /\
      thread_phased (pc_st0 (wcc_rp c)) (wcc_trace c bo tc T C (wcc_kernel c))).
Proof.
  intros target session source dims include_noalias out H.
  unfold wci_source_emission_labelled in H.
  destruct (wci_targetb target); [|discriminate].
  destruct (wci_emit_module_labelled _ _ _ _ _ _ _ _) as [l1 o1] eqn:E1.
  destruct (wci_emit_module_labelled_only _ _ _ _ _ _ _ _ _ _ E1) as [->|[->| ->]]; try discriminate.
  destruct o1; [discriminate|].
  destruct (vps_emit_module_labelled _ _ _ _ _ _ _ _) as [l2 o2] eqn:E2.
  destruct (vps_emit_module_labelled_only _ _ _ _ _ _ _ _ _ _ E2) as [->| ->].
  - injection H as <-. exact (vps_emit_module_labelled_proved _ _ _ _ _ _ _ _ _ E2).
  - destruct o2; [discriminate|].
    destruct (wcmm_emit_module_labelled_only _ _ _ _ _ _ _ _ _ _ H); discriminate.
Qed.

Theorem wci_source_emission_labelled_moments_proved : forall target session source dims include_noalias out,
  wci_source_emission_labelled target session source dims include_noalias = (WciMomentsProved, out) ->
  exists virtual sites plan r f header body c text,
    wcmm_module_plan (Some (source_api_native_origin target session)) (wci_address_bits target)
      (source_contract_index target) (subgroup_origin_parameters (source_api_native_origin target session))
      (session_schema _ session) dims source = Some (virtual, sites, plan, r) /\
    tmc_one_function virtual = Some f /\
    function_body f = NormalizedRegion header body /\
    wcmm_cfg_of plan header = Some c /\
    wcmm_gateb c (wcm_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) virtual /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wcm_rp c)) (wcm_trace c bo tc T C (wcm_kernel c)) /\
      thread_phased (pc_st0 (wcm_rp c)) (wcm_trace c bo tc T C (wcm_kernel c))).
Proof.
  intros target session source dims include_noalias out H.
  unfold wci_source_emission_labelled in H.
  destruct (wci_targetb target); [|discriminate].
  destruct (wci_emit_module_labelled _ _ _ _ _ _ _ _) as [l1 o1] eqn:E1.
  destruct (wci_emit_module_labelled_only _ _ _ _ _ _ _ _ _ _ E1) as [->|[->| ->]]; try discriminate.
  destruct o1; [discriminate|].
  destruct (vps_emit_module_labelled _ _ _ _ _ _ _ _) as [l2 o2] eqn:E2.
  destruct (vps_emit_module_labelled_only _ _ _ _ _ _ _ _ _ _ E2) as [->| ->]; [discriminate|].
  destruct o2; [discriminate|].
  exact (wcmm_emit_module_labelled_proved _ _ _ _ _ _ _ _ _ H).
Qed.

(** ** 2. Compact volumetric phase emission *)

Inductive cvb_conv_label :=
  | CvbConvProved
  | CvbLegacy.

Definition wcv_emit_module_labelled origin bits width (include_noalias : bool) parameters schema dimensions source
    : cvb_conv_label * option string :=
  if cache_module_contract_checkedb schema source then
    match wcv_module_plan origin bits width parameters schema dimensions source with
    | Some (virtual, sites, aligned, plan, _) =>
        if normalized_distinct_naturalsb (normalized_macro_module_bases virtual) &&
           normalized_int4_module_checkedb Index64 virtual then
          let flags := if include_noalias then native_noalias_mask (map snd parameters) schema
                       else map (fun _ => false) parameters in
          let prefix := native_bound_plan_text sites ++ native_alignment_plan_text aligned in
          match tmc_one_function virtual with
          | Some f =>
              match wcc_compact_vol_text flags prefix plan f with
              | Some text =>
                  (CvbConvProved,
                   print_normalized_module_scoped_packets_using_function (fun _ => Some text) virtual)
              | None => (CvbLegacy, None)
              end
          | None => (CvbLegacy, None)
          end
        else (CvbLegacy, None)
    | None => (CvbLegacy, None)
    end
  else (CvbLegacy, None).

Definition cvb_emit_phase_labelled target (component : source_pipeline_component target) phase
    : cvb_conv_label * option string :=
  let session := pipeline_session _ component in
  let origin := source_api_native_origin target session in
  wcv_emit_module_labelled (Some origin) 64%Z Index64 true (subgroup_origin_parameters origin)
    (session_schema _ session) (132, 320)%Z (cvb_phase_source phase).

Theorem cvb_emit_phase_labelled_legacy : forall target (component : source_pipeline_component target) phase out,
  cvb_emit_phase_labelled target component phase = (CvbLegacy, out) ->
  out = None.
Proof.
  intros target component phase out H.
  unfold cvb_emit_phase_labelled, wcv_emit_module_labelled in H.
  destruct (cache_module_contract_checkedb _ _); [|injection H as <-; reflexivity].
  destruct (wcv_module_plan _ _ _ _ _ _ _) as [[[[[virtual sites] aligned] plan] rec]|]; [|injection H as <-; reflexivity].
  destruct (_ && _); [|injection H as <-; reflexivity].
  destruct (tmc_one_function virtual) as [f|]; [|injection H as <-; reflexivity].
  destruct (wcc_compact_vol_text _ _ _ _); [discriminate | injection H as <-; reflexivity].
Qed.

Theorem cvb_emit_phase_labelled_proved : forall target (component : source_pipeline_component target) phase out,
  cvb_emit_phase_labelled target component phase = (CvbConvProved, out) ->
  exists virtual sites aligned plan rec f header body c text,
    let session := pipeline_session _ component in
    let origin := source_api_native_origin target session in
    wcv_module_plan (Some origin) 64%Z Index64 (subgroup_origin_parameters origin)
      (session_schema _ session) (132, 320)%Z (cvb_phase_source phase) = Some (virtual, sites, aligned, plan, rec) /\
    tmc_one_function virtual = Some f /\
    function_body f = NormalizedRegion header body /\
    wcc_cfg_of plan WccStoreCompactVol wcvc_origin_plane header = Some c /\
    wcc_gateb c (wcc_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) virtual /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wcc_rp c)) (wcc_trace c bo tc T C (wcc_kernel c)) /\
      thread_phased (pc_st0 (wcc_rp c)) (wcc_trace c bo tc T C (wcc_kernel c))).
Proof.
  intros target component phase out H.
  unfold cvb_emit_phase_labelled, wcv_emit_module_labelled in H.
  destruct (cache_module_contract_checkedb _ _); [|discriminate].
  destruct (wcv_module_plan _ _ _ _ _ _ _) as [[[[[virtual sites] aligned] plan] rec]|] eqn:MP; [|discriminate].
  destruct (_ && _); [|discriminate].
  destruct (tmc_one_function virtual) as [f|] eqn:One; [|discriminate].
  destruct (wcc_compact_vol_text _ _ _ _) as [text|] eqn:Text; [|discriminate].
  injection H as <-.
  unfold wcc_compact_vol_text in Text.
  destruct (wcc_function_text_proved _ _ _ _ _ _ _ Text) as [header [body [c [Fb [Cfg [Gate Sound]]]]]].
  exists virtual, sites, aligned, plan, rec, f, header, body, c, text.
  split; [exact MP|split; [exact One|split; [exact Fb|split; [exact Cfg|split; [exact Gate|split; [reflexivity|exact Sound]]]]]].
Qed.

(** ** 3. Split-K NHWC im2col convolution partials emission *)

Inductive wcs_conv_label :=
  | WcsConvProved
  | WcsLegacy.

Definition wcs_partials_labelled_native (plan : wcs_plan) : wcs_conv_label * string :=
  match wcsk_emit_module wcs_partials_entry (wcs_conv plan)
          (wcs_grid plan) (wcs_splits plan) (Z.to_nat (wcs_channels plan))
          (wcs_tile_m plan) (wcs_ic plan) (wcs_sw plan) (wcs_cap plan) with
  | Some text => (WcsConvProved, text)
  | None => (WcsLegacy, "")
  end.

Theorem wcs_partials_labelled_native_legacy : forall plan out,
  wcs_partials_labelled_native plan = (WcsLegacy, out) ->
  out = "".
Proof.
  intros plan out H. unfold wcs_partials_labelled_native in H.
  destruct (wcsk_emit_module _ _ _ _ _ _ _ _ _); [discriminate | injection H as <-; reflexivity].
Qed.

Theorem wcs_partials_labelled_native_proved : forall plan out,
  wcs_partials_labelled_native plan = (WcsConvProved, out) ->
  exists c,
    wcsk_cfg_of (wcs_conv plan) (wcs_grid plan) (wcs_splits plan) (Z.to_nat (wcs_channels plan))
      (wcs_tile_m plan) (wcs_ic plan) (wcs_sw plan) (wcs_cap plan) = Some c /\
    wcsk_gateb c (wcsk_kernel c) = true /\
    out = wcsk_module wcs_partials_entry c (wcsk_body c (wcsk_kernel c)) /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (pc_st0 (wcsk_rp c)) (wcsk_trace c bo tc T C (wcsk_kernel c)) /\
      thread_phased (pc_st0 (wcsk_rp c)) (wcsk_trace c bo tc T C (wcsk_kernel c))).
Proof.
  intros plan out H. unfold wcs_partials_labelled_native in H.
  destruct (wcsk_emit_module _ _ _ _ _ _ _ _ _) as [text|] eqn:E; [|discriminate].
  injection H as <-. exact (wcsk_emit_module_proved _ _ _ _ _ _ _ _ _ _ E).
Qed.
