(** * Unified Minimal-TCB End-to-End Refinement for Scratchpad Tile Compilation
      (AWS Trainium [trn1@v0]/[trn2@v0] & Google TPU [tpu_v5e@v0]/[tpu_v6e@v0]).

    Layer 7 ([Kcert.Numerics.output], 0 TCB). Zero axioms, zero [Admitted],
    zero [Reals] (100% [Closed under the global context]).

    Connects the entire unified [scf.for]-to-Tile compiler pipeline into ONE
    verified entry point [compile_scratchpad_tile_slice]:
    1. Minimal two-state policy parsing ([parse_tile_numerical_policy]:
       ["exact"] or ["bounded"], rejecting all other strings).
    2. Verified source AST binding ([TileSourceBinders.bind_normalized_pipeline_slice]
       over [NormalizedDeclarations.decode_normalized_function] at
       [source_contract_index target]).
    3. Multi-stage scratchpad fusion & target scratchpad allocation gating
       ([TileStageFusion.resolve_and_fuse_slice], plus 4-stage shared-accumulator
       LoRA support matching [TileBackendCodegen.build_nki_fused_lora]).
    4. Minimal-TCB typed AST codegen & verified atomic emission
       ([TileBackendCodegen.compile_bound_tile_slice] exclusively through
       [NkiAtomicPrinter.emit_verified_nki_kernel] and
       [MosaicAtomicPrinter.emit_verified_mosaic_kernel]).

    End-to-end closed theorems:
    - [compile_scratchpad_tile_slice_rejects_cuda]
    - [compile_scratchpad_tile_slice_rejects_bad_policy]
    - [compile_scratchpad_tile_slice_trn2_flags_rejected_on_trn1]
    - [compile_scratchpad_tile_slice_rejects_live_intermediate]
    - [compile_scratchpad_tile_slice_exact_policy_sound]
    - [compile_scratchpad_tile_slice_nki_refined]
    - [compile_scratchpad_tile_slice_mosaic_refined] *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith QArith.QArith
  QArith.Qabs Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import
  NormalizedStructured NormalizedDeclarations PipelineProgram
  FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Spec.target Require Import
  Baseline MmaEnvelope MmaBFloatNumerics MmaFp8Numerics
  TrnScratchpad TrnTileLifecycle TrnTensorEngine TrnVectorActivation Trn2Extensions
  TpuScratchpad TpuDmaLifecycle TpuMxuNumerics TpuVpuApprox.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Spec.profiles.h100_v0 Require Import Baseline.
From Kcert.Spec.profiles.trn1_v0 Require Import Limits Baseline.
From Kcert.Spec.profiles.trn2_v0 Require Import Limits Baseline.
From Kcert.Spec.profiles.tpu_v5e_v0 Require Import Limits Baseline.
From Kcert.Spec.profiles.tpu_v6e_v0 Require Import Limits Baseline.
From Kcert.Analyses.trainium Require Import
  TrnLifecycleTheory TrnLayoutAndPaddingTheory
  TrnDomainDischargeTheory Trn2ExtensionsTheory.
From Kcert.Analyses.tpu Require Import
  TpuDmaLifecycleTheory TpuTileAndXluTheory TpuDomainDischargeTheory.
From Kcert.Analyses.tile Require Import
  ScratchpadTileIR TileSchedulePasses TileScratchpadAlloc
  TileScalarDag TileSourceBinders TileStageLowering TileStageFusion.
From Kcert.Emit Require Import
  NkiAtomicPrinter MosaicAtomicPrinter TileBackendCodegen.
Import ListNotations.
Local Open Scope Z_scope.

(** ** 1. Schedule Constructor & Extended Fusion Gate *)

Definition mk_tile_schedule_spec
    (superblock_m superblock_n : nat) (double_buffer : bool)
    (psum_banks : nat) (hoist_readonly : bool)
    (dual_engine_split : option Z)
    (offload_ve_to_se pack_128 fuse_exp_scale spmd_lnc2 fp8_double_row sbuf_ssa_unpin : bool)
    : tile_schedule_spec :=
  {| tss_superblock_m := superblock_m;
     tss_superblock_n := superblock_n;
     tss_double_buffer := double_buffer;
     tss_psum_banks := psum_banks;
     tss_hoist_readonly := hoist_readonly;
     tss_dual_engine_split := dual_engine_split;
     tss_offload_ve_to_se := offload_ve_to_se;
     tss_pack_128 := pack_128;
     tss_fuse_exp_scale := fuse_exp_scale;
     tss_spmd_lnc2 := spmd_lnc2;
     tss_fp8_double_row := fp8_double_row;
     tss_sbuf_ssa_unpin := sbuf_ssa_unpin |}.

(** Support both 3-stage LoRA ([resolve_and_fuse_slice]) and 4-stage LoRA
    ([gemm_w; gemm_a; gemm_b; elem_add]) with full schedule legality, policy
    gating, dead-intermediate checking, and target scratchpad allocation. *)
Definition resolve_and_fuse_4stage_lora
    (arch : string) (pol : tile_numerical_policy) (sched : tile_schedule_spec)
    (stages : list bound_pipeline_stage) (live_after_slice : list nat)
    : option (fused_slice_plan * tile_stage * list nat) :=
  if tile_schedule_target_legalb arch sched then
    match stages with
    | [s_w; s_a; s_b; s_add] =>
        match bps_bound s_w, bps_bound s_a, bps_bound s_b, match_elem_add_stage s_add with
        | BoundContraction wc, BoundContraction ac, BoundContraction bc, Some (e1, e2, _, _) =>
            if contraction_dims_posb wc && contraction_dims_posb ac && contraction_dims_posb bc &&
               (bc_batch wc =? bc_batch ac)%Z && (bc_n_q_heads wc =? bc_n_q_heads ac)%Z &&
               (bc_m wc =? bc_m ac)%Z && (bc_k wc =? bc_k ac)%Z &&
               (bc_batch wc =? bc_batch bc)%Z && (bc_n_q_heads wc =? bc_n_q_heads bc)%Z &&
               (bc_m wc =? bc_m bc)%Z && (bc_n wc =? bc_n bc)%Z && (bc_k bc =? bc_n ac)%Z then
              match stage_param_buf s_w (bc_lhs_buf wc),
                    stage_param_buf s_a (bc_lhs_buf ac),
                    stage_param_buf s_w (bc_out_buf wc),
                    stage_param_buf s_a (bc_out_buf ac),
                    stage_param_buf s_b (bc_lhs_buf bc),
                    stage_param_buf s_b (bc_out_buf bc) with
              | Some xw, Some xa, Some w_out, Some a_out, Some b_lhs, Some b_out =>
                  let add_ok :=
                    (Nat.eqb e1 w_out && Nat.eqb e2 b_out) ||
                    (Nat.eqb e1 b_out && Nat.eqb e2 w_out) in
                  let disc := [w_out; a_out; b_out] in
                  if add_ok && Nat.eqb xw xa && Nat.eqb a_out b_lhs &&
                     discarded_dead_after_sliceb disc live_after_slice then
                    match lower_fsp_shared_accum_sum arch sched s_w s_a s_b with
                    | Some ts =>
                        if tile_stage_policy_okb pol ts &&
                           verify_tile_arch_allocb arch (tst_body ts) then
                          Some (FspSharedAccumSum s_w s_a s_b, ts, disc)
                        else None
                    | None => None
                    end
                  else None
              | _, _, _, _, _, _ => None
              end
            else None
        | _, _, _, _ => None
        end
    | _ => None
    end
  else None.

Definition resolve_and_fuse_slice_ext
    (arch : string) (pol : tile_numerical_policy) (sched : tile_schedule_spec)
    (stages : list bound_pipeline_stage) (live_after_slice : list nat)
    : option (fused_slice_plan * tile_stage * list nat) :=
  match resolve_and_fuse_slice arch pol sched stages live_after_slice with
  | Some res => Some res
  | None => resolve_and_fuse_4stage_lora arch pol sched stages live_after_slice
  end.

Local Lemma resolve_and_fuse_slice_ext_sound :
  forall arch pol sched stages live_after_slice plan ts discarded,
    resolve_and_fuse_slice_ext arch pol sched stages live_after_slice =
      Some (plan, ts, discarded) ->
    tile_schedule_target_legalb arch sched = true /\
    tile_stage_policy_okb pol ts = true /\
    (forall b, In b discarded -> ~ In b live_after_slice) /\
    verify_tile_arch_allocb arch (tst_body ts) = true /\
    tile_alloc_sound_prop arch (tst_body ts).
Proof.
  intros arch pol sched stages live_after_slice plan ts discarded H.
  unfold resolve_and_fuse_slice_ext in H.
  destruct (resolve_and_fuse_slice arch pol sched stages live_after_slice) as [[[p0 t0] d0]|] eqn:Hbase.
  - injection H as <- <- <-.
    eapply resolve_and_fuse_slice_sound; exact Hbase.
  - unfold resolve_and_fuse_4stage_lora in H.
    destruct (tile_schedule_target_legalb arch sched) eqn:Hleg; [|discriminate].
    destruct stages as [|s_w [|s_a [|s_b [|s_add [|]]]]]; try discriminate.
    destruct (bps_bound s_w) as [wc| | |], (bps_bound s_a) as [ac| | |],
             (bps_bound s_b) as [bc| | |], (match_elem_add_stage s_add)
      as [[[[ea1 ea2] ea_out] ea_dt]|]; try discriminate.
    match type of H with
    | (if ?c then _ else None) = _ => destruct c; [|discriminate]
    end.
    destruct (stage_param_buf s_w (bc_lhs_buf wc)), (stage_param_buf s_a (bc_lhs_buf ac)),
             (stage_param_buf s_w (bc_out_buf wc)), (stage_param_buf s_a (bc_out_buf ac)),
             (stage_param_buf s_b (bc_lhs_buf bc)), (stage_param_buf s_b (bc_out_buf bc)); try discriminate.
    match type of H with
    | (if ?c then _ else None) = _ => destruct c eqn:Hchk; [|discriminate]
    end.
    destruct (lower_fsp_shared_accum_sum arch sched s_w s_a s_b) as [ts0|]; [|discriminate].
    destruct (tile_stage_policy_okb pol ts0 && verify_tile_arch_allocb arch (tst_body ts0))
      eqn:Hok; [|discriminate].
    injection H as <- <- <-.
    apply Bool.andb_true_iff in Hok as [Hpol Halloc].
    repeat rewrite Bool.andb_true_iff in Hchk.
    destruct Hchk as [[[_ _] _] Hdead].
    repeat split; try assumption.
    + intros b Hb Hlive.
      unfold discarded_dead_after_sliceb in Hdead.
      rewrite forallb_forall in Hdead.
      specialize (Hdead b Hb).
      apply Bool.negb_true_iff in Hdead.
      apply (proj2 (nat_inb_spec b live_after_slice)) in Hlive.
      exact (Bool.diff_true_false (eq_trans (eq_sym Hlive) Hdead)).
    + apply verify_tile_arch_allocb_sound. exact Halloc.
Qed.

(** ** 2. Top-Level Verified Scratchpad Tile Compiler *)

Definition compile_scratchpad_tile_slice_decoded
    (target : baseline_target) (pol_str : string)
    (sched : tile_schedule_spec) (sym : string)
    (prog : pipeline_program) (funcs : list decoded_function)
    (slice_ids : list nat) (live_after_slice : list nat)
    : option compiled_tile_artifact :=
  let arch := selection_architecture (selected_identity target) in
  if tile_schedule_target_legalb arch sched then
    match parse_tile_numerical_policy pol_str with
    | None => None
    | Some pol =>
        match bind_scf_pipeline_slice prog funcs slice_ids with
        | None => None
        | Some stages =>
            match resolve_and_fuse_slice_ext arch pol sched stages live_after_slice with
            | None => None
            | Some _ =>
                match compile_bound_tile_slice target pol sched sym stages live_after_slice with
                | None => None
                | Some art =>
                    if dead_intermediates_okb (cta_discarded_bufs art) live_after_slice
                    then Some art
                    else None
                end
            end
        end
    end
  else None.

Definition compile_scratchpad_tile_slice
    (target : baseline_target) (pol_str : string)
    (sched : tile_schedule_spec) (sym : string)
    (prog : pipeline_program) (funcs : list normalized_function)
    (slice_ids : list nat) (live_after_slice : list nat)
    : option compiled_tile_artifact :=
  let arch := selection_architecture (selected_identity target) in
  if tile_schedule_target_legalb arch sched then
    match parse_tile_numerical_policy pol_str with
    | None => None
    | Some pol =>
        match map_option (decode_normalized_function (source_contract_index target)) funcs with
        | None => None
        | Some decoded =>
            match bind_scf_pipeline_slice prog decoded slice_ids with
            | None => None
            | Some stages =>
                match resolve_and_fuse_slice_ext arch pol sched stages live_after_slice with
                | None => None
                | Some _ =>
                    match compile_bound_tile_slice target pol sched sym stages live_after_slice with
                    | None => None
                    | Some art =>
                        if dead_intermediates_okb (cta_discarded_bufs art) live_after_slice
                        then Some art
                        else None
                    end
                end
            end
        end
    end
  else None.

Local Lemma dead_intermediates_okb_sound : forall inter live,
  dead_intermediates_okb inter live = true ->
  forall b, In b inter -> ~ In b live.
Proof.
  intros inter live Hok b Hin Hlive.
  unfold dead_intermediates_okb in Hok.
  rewrite forallb_forall in Hok.
  specialize (Hok b Hin).
  apply Bool.negb_true_iff in Hok.
  apply (proj2 (nat_inb_spec b live)) in Hlive.
  exact (Bool.diff_true_false (eq_trans (eq_sym Hlive) Hok)).
Qed.

Local Lemma compile_bound_tile_slice_policy_name :
  forall target pol sched sym stages live art,
    compile_bound_tile_slice target pol sched sym stages live = Some art ->
    cta_policy art = tile_numerical_policy_name pol.
Proof.
  intros target pol sched sym stages live art H.
  unfold compile_bound_tile_slice in H.
  destruct (tile_schedule_target_legalb _ sched); [|discriminate].
  destruct (nki_target_gen target) as [ngen|].
  - destruct (build_nki_tile_slice ngen sched sym stages live) as [[[[nk disc] args] writes]|]; [|discriminate].
    unfold finalize_nki_artifact in H.
    destruct (nki_policy_okb pol (nk_body nk)); [|discriminate].
    destruct (emit_verified_nki_kernel target nk) as [[code man]|]; [|discriminate].
    injection H as <-. reflexivity.
  - destruct (mosaic_target_gen target) as [mgen|]; [|discriminate].
    destruct (build_mosaic_tile_slice mgen sched sym stages live) as [[[[mk disc] args] writes]|]; [|discriminate].
    unfold finalize_mosaic_artifact in H.
    destruct (mosaic_policy_okb pol (mk_body mk)); [|discriminate].
    destruct (emit_verified_mosaic_kernel target mk) as [[code man]|]; [|discriminate].
    injection H as <-. reflexivity.
Qed.

(** ** 3. Target Isolation, Policy Gating & Dead-Intermediate Rejection *)

Theorem compile_scratchpad_tile_slice_rejects_cuda :
  forall dev pol_str sched sym prog funcs slice_ids live,
    compile_scratchpad_tile_slice (a100_default_target dev) pol_str sched sym prog funcs slice_ids live = None /\
    compile_scratchpad_tile_slice (a100_floating_default_target dev) pol_str sched sym prog funcs slice_ids live = None /\
    compile_scratchpad_tile_slice (h100_default_target dev) pol_str sched sym prog funcs slice_ids live = None /\
    compile_scratchpad_tile_slice (h100_floating_default_target dev) pol_str sched sym prog funcs slice_ids live = None.
Proof.
  intros dev pol_str sched sym prog funcs slice_ids live.
  unfold compile_scratchpad_tile_slice.
  repeat split.
Qed.

Theorem compile_scratchpad_tile_slice_rejects_bad_policy :
  forall target pol_str sched sym prog funcs slice_ids live,
    pol_str <> "exact"%string ->
    pol_str <> "bounded"%string ->
    compile_scratchpad_tile_slice target pol_str sched sym prog funcs slice_ids live = None.
Proof.
  intros target pol_str sched sym prog funcs slice_ids live Hne1 Hne2.
  unfold compile_scratchpad_tile_slice.
  destruct (tile_schedule_target_legalb _ sched); [|reflexivity].
  rewrite (parse_tile_numerical_policy_rejects_other pol_str Hne1 Hne2).
  reflexivity.
Qed.

Theorem compile_scratchpad_tile_slice_trn2_flags_rejected_on_trn1 :
  forall dev pol_str sched sym prog funcs slice_ids live,
    (tss_spmd_lnc2 sched = true \/ tss_fp8_double_row sched = true) ->
    compile_scratchpad_tile_slice (trn1_default_target dev) pol_str sched sym prog funcs slice_ids live = None /\
    compile_scratchpad_tile_slice (trn1_floating_default_target dev) pol_str sched sym prog funcs slice_ids live = None.
Proof.
  intros dev pol_str sched sym prog funcs slice_ids live [Hlnc | Hfp8].
  - unfold compile_scratchpad_tile_slice, tile_schedule_target_legalb.
    rewrite Hlnc.
    split;
      cbn [trn1_default_target trn1_floating_default_target selected_identity
           trn1_selection trn1_floating_selection selection_architecture
           tile_arch_supported tile_arch_is_trn tile_arch_is_tpu
           String.eqb Ascii.eqb Bool.eqb negb orb andb];
      reflexivity.
  - unfold compile_scratchpad_tile_slice, tile_schedule_target_legalb.
    rewrite Hfp8.
    split;
      cbn [trn1_default_target trn1_floating_default_target selected_identity
           trn1_selection trn1_floating_selection selection_architecture
           tile_arch_supported tile_arch_is_trn tile_arch_is_tpu
           String.eqb Ascii.eqb Bool.eqb negb orb andb];
      rewrite Bool.andb_false_r; cbn [andb]; reflexivity.
Qed.

Theorem compile_scratchpad_tile_slice_rejects_live_intermediate :
  forall target pol_str sched sym prog funcs slice_ids live art,
    compile_scratchpad_tile_slice target pol_str sched sym prog funcs slice_ids live = Some art ->
    forall b, In b (cta_discarded_bufs art) -> ~ In b live.
Proof.
  intros target pol_str sched sym prog funcs slice_ids live art H.
  unfold compile_scratchpad_tile_slice in H.
  destruct (tile_schedule_target_legalb _ sched); [|discriminate].
  destruct (parse_tile_numerical_policy pol_str); [|discriminate].
  destruct (map_option _ funcs); [|discriminate].
  destruct (bind_scf_pipeline_slice prog _ slice_ids); [|discriminate].
  destruct (resolve_and_fuse_slice_ext _ _ sched _ live); [|discriminate].
  destruct (compile_bound_tile_slice target _ sched sym _ live) as [art0|]; [|discriminate].
  destruct (dead_intermediates_okb (cta_discarded_bufs art0) live) eqn:Hdead; [|discriminate].
  injection H as <-.
  apply dead_intermediates_okb_sound; exact Hdead.
Qed.

(** ** 4. Exact-Policy End-to-End Soundness (Zero Premises, Zero LUT/Contraction) *)

Theorem compile_scratchpad_tile_slice_exact_policy_sound :
  forall target sched sym prog funcs slice_ids live art,
    compile_scratchpad_tile_slice target "exact"%string sched sym prog funcs slice_ids live = Some art ->
    cta_policy art = "exact"%string /\
    cta_premises art = [] /\
    pipeline_program_wfb prog = true /\
    slice_ids <> [] /\
    tile_schedule_target_legalb (selection_architecture (selected_identity target)) sched = true /\
    (forall b, In b (cta_discarded_bufs art) -> ~ In b live) /\
    exists decoded stages plan ts disc,
      map_option (decode_normalized_function (source_contract_index target)) funcs = Some decoded /\
      bind_scf_pipeline_slice prog decoded slice_ids = Some stages /\
      List.length stages = List.length slice_ids /\
      Forall (bound_pipeline_stage_valid prog decoded) stages /\
      resolve_and_fuse_slice_ext (selection_architecture (selected_identity target))
        TilePolicyExact sched stages live = Some (plan, ts, disc) /\
      tile_stage_policy_okb TilePolicyExact ts = true /\
      (forall op, tile_op_in_ops op (tst_body ts) -> tile_op_exact_safe op) /\
      collect_tile_lut_obligations (tst_body ts) = [] /\
      tile_alloc_sound_prop (selection_architecture (selected_identity target)) (tst_body ts).
Proof.
  intros target sched sym prog funcs slice_ids live art H.
  unfold compile_scratchpad_tile_slice in H.
  destruct (tile_schedule_target_legalb (selection_architecture (selected_identity target)) sched)
    eqn:Hleg; [|discriminate].
  cbn [parse_tile_numerical_policy String.eqb Ascii.eqb Bool.eqb] in H.
  destruct (map_option (decode_normalized_function (source_contract_index target)) funcs)
    as [decoded|] eqn:Hdec; [|discriminate].
  destruct (bind_scf_pipeline_slice prog decoded slice_ids) as [stages|] eqn:Hbind; [|discriminate].
  destruct (resolve_and_fuse_slice_ext _ TilePolicyExact sched stages live)
    as [[[plan ts] disc]|] eqn:Hfuse; [|discriminate].
  destruct (compile_bound_tile_slice target TilePolicyExact sched sym stages live)
    as [art0|] eqn:Hcomp; [|discriminate].
  destruct (dead_intermediates_okb (cta_discarded_bufs art0) live) eqn:Hdead; [|discriminate].
  injection H as <-.
  pose proof (bind_scf_pipeline_slice_sound _ _ _ _ Hbind) as [Hwf [Hne [Hlen Hall]]].
  pose proof (resolve_and_fuse_slice_ext_sound _ _ _ _ _ _ _ _ Hfuse)
    as [_ [Hpol [_ [_ Halloc]]]].
  pose proof (compile_bound_tile_slice_policy_name _ _ _ _ _ _ _ Hcomp) as Hpolname.
  pose proof (compile_bound_tile_slice_exact_no_premises _ _ _ _ _ _ Hcomp) as Hnoprem.
  cbn [tile_numerical_policy_name] in Hpolname.
  repeat split; try assumption.
  - apply dead_intermediates_okb_sound; exact Hdead.
  - exists decoded, stages, plan, ts, disc.
    repeat split; try assumption.
    + intros op Hin.
      eapply tile_ops_policy_exact_sound; [exact Hpol | exact Hin].
    + apply tile_policy_exact_no_lut_obligations; exact Hpol.
Qed.

(** ** 5. Chained BF16 Systolic Accumulation Soundness (Trainium & TPU) *)

Inductive tile_bf16_accum_chain
    (params : mma_envelope_parameters)
    (native_accum : mma_dot -> Z -> Prop)
    : Z -> list (list Z * list Z) -> Z -> Prop :=
| TileBf16AccDone : forall acc,
    tile_bf16_accum_chain params native_accum acc [] acc
| TileBf16AccStep : forall acc lhs rhs mid rest final,
    mma_guardb bf16_mma_normal_spec params
      {| mma_left := lhs; mma_right := rhs; mma_accumulator := acc |} = true ->
    native_accum {| mma_left := lhs; mma_right := rhs; mma_accumulator := acc |} mid ->
    tile_bf16_accum_chain params native_accum mid rest final ->
    tile_bf16_accum_chain params native_accum acc ((lhs, rhs) :: rest) final.

Inductive tile_bf16_matmul_chain
    (params : mma_envelope_parameters)
    (native_overwrite : list Z -> list Z -> Z -> Prop)
    (native_accum : mma_dot -> Z -> Prop)
    (zero_bits : Z)
    : list (list Z * list Z) -> Z -> Prop :=
| TileBf16MatmulStart : forall lhs rhs first rest final,
    mma_guardb bf16_mma_normal_spec params
      {| mma_left := lhs; mma_right := rhs; mma_accumulator := zero_bits |} = true ->
    native_overwrite lhs rhs first ->
    tile_bf16_accum_chain params native_accum first rest final ->
    tile_bf16_matmul_chain params native_overwrite native_accum zero_bits ((lhs, rhs) :: rest) final.

Local Lemma tile_bf16_accum_chain_to_mma_chain : forall params native_accum seed steps final,
  mma_numerical_conformance bf16_mma_normal_spec params native_accum ->
  tile_bf16_accum_chain params native_accum seed steps final ->
  mma_chain bf16_mma_normal_spec params seed steps final.
Proof.
  intros params native_accum seed steps final Hconf Hch.
  induction Hch as [acc | acc lhs rhs mid rest final Hguard Hstep Hrest IH].
  - constructor.
  - eapply conforming_mma_chain_step; eassumption.
Qed.

Local Lemma tile_trn_fp32_pos_zero_units :
  floating_finite_units (mma_acc_format bf16_mma_normal_spec) trn_fp32_pos_zero = Some 0.
Proof.
  vm_compute. reflexivity.
Qed.

Local Lemma tile_tpu_fp32_pos_zero_units :
  floating_finite_units (mma_acc_format bf16_mma_normal_spec) tpu_fp32_pos_zero = Some 0.
Proof.
  vm_compute. reflexivity.
Qed.

Theorem tile_trn_bf16_matmul_chain_error :
  forall params native_overwrite native_accum steps final products,
    trn_nc_matmul_bf16_conformance params native_overwrite native_accum ->
    tile_bf16_matmul_chain params native_overwrite native_accum trn_fp32_pos_zero steps final ->
    mma_chain_products bf16_mma_normal_spec steps = Some products ->
    exists final_units,
      floating_finite_units (mma_acc_format bf16_mma_normal_spec) final = Some final_units /\
      Z.abs (mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units - mma_sum products) <=
        accumulation_error_budget (length steps * mma_rounding_allowances params)
          (mma_denominator params) (mma_flush_noise params) (mma_abs_sum products).
Proof.
  intros params native_overwrite native_accum steps final products [Hov Hacc] Hchain Hprod.
  inversion Hchain as [lhs rhs first rest final' Hguard Hfirst Hrest Heq1 Heq2]; subst.
  assert (Henv : mma_output_envelope bf16_mma_normal_spec params
    {| mma_left := lhs; mma_right := rhs; mma_accumulator := trn_fp32_pos_zero |} first).
  { apply Hov; [exact Hguard | split; [reflexivity | exact Hfirst]]. }
  assert (Hmchain : mma_chain bf16_mma_normal_spec params trn_fp32_pos_zero ((lhs, rhs) :: rest) final).
  { econstructor; [exact Henv | eapply tile_bf16_accum_chain_to_mma_chain; eassumption]. }
  pose proof (mma_chain_error bf16_mma_normal_spec params trn_fp32_pos_zero ((lhs, rhs) :: rest)
    final products 0 Hmchain Hprod tile_trn_fp32_pos_zero_units) as [final_units [Hfin Hbound]].
  replace (mma_scale (mma_seed_scale bf16_mma_normal_spec) 0) with 0 in Hbound
    by (rewrite mma_scale_mul; ring).
  rewrite Z.abs_0, !Z.add_0_l in Hbound.
  exists final_units. split; [exact Hfin | exact Hbound].
Qed.

Theorem tile_tpu_bf16_mxu_chain_error :
  forall params native_overwrite native_accum steps final products,
    tpu_mxu_bf16_conformance params native_overwrite native_accum ->
    tile_bf16_matmul_chain params native_overwrite native_accum tpu_fp32_pos_zero steps final ->
    mma_chain_products bf16_mma_normal_spec steps = Some products ->
    exists final_units,
      floating_finite_units (mma_acc_format bf16_mma_normal_spec) final = Some final_units /\
      Z.abs (mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units - mma_sum products) <=
        accumulation_error_budget (length steps * mma_rounding_allowances params)
          (mma_denominator params) (mma_flush_noise params) (mma_abs_sum products).
Proof.
  intros params native_overwrite native_accum steps final products [Hov Hacc] Hchain Hprod.
  inversion Hchain as [lhs rhs first rest final' Hguard Hfirst Hrest Heq1 Heq2]; subst.
  assert (Henv : mma_output_envelope bf16_mma_normal_spec params
    {| mma_left := lhs; mma_right := rhs; mma_accumulator := tpu_fp32_pos_zero |} first).
  { apply Hov; [exact Hguard | split; [reflexivity | exact Hfirst]]. }
  assert (Hmchain : mma_chain bf16_mma_normal_spec params tpu_fp32_pos_zero ((lhs, rhs) :: rest) final).
  { econstructor; [exact Henv | eapply tile_bf16_accum_chain_to_mma_chain; eassumption]. }
  pose proof (mma_chain_error bf16_mma_normal_spec params tpu_fp32_pos_zero ((lhs, rhs) :: rest)
    final products 0 Hmchain Hprod tile_tpu_fp32_pos_zero_units) as [final_units [Hfin Hbound]].
  replace (mma_scale (mma_seed_scale bf16_mma_normal_spec) 0) with 0 in Hbound
    by (rewrite mma_scale_mul; ring).
  rewrite Z.abs_0, !Z.add_0_l in Hbound.
  exists final_units. split; [exact Hfin | exact Hbound].
Qed.

(** ** 6. End-to-End AWS Trainium NKI Refinement Theorem ([trn1@v0] & [trn2@v0]) *)

Theorem compile_scratchpad_tile_slice_nki_refined :
  forall target pol_str sched sym prog funcs slice_ids live art,
    compile_scratchpad_tile_slice target pol_str sched sym prog funcs slice_ids live = Some art ->
    cta_backend art = "neuron-nki"%string ->
    pipeline_program_wfb prog = true /\
    slice_ids <> [] /\
    tile_schedule_target_legalb (selection_architecture (selected_identity target)) sched = true /\
    (forall b, In b (cta_discarded_bufs art) -> ~ In b live) /\
    (exists decoded stages,
       map_option (decode_normalized_function (source_contract_index target)) funcs = Some decoded /\
       bind_scf_pipeline_slice prog decoded slice_ids = Some stages /\
       List.length stages = List.length slice_ids /\
       Forall (bound_pipeline_stage_valid prog decoded) stages) /\
    (exists nk gen st',
       emit_verified_nki_kernel target nk = Some (cta_code art, cta_manifest_json art) /\
       nki_target_gen target = Some gen /\
       nki_stmts_ports_legalb gen (nk_body nk) = true /\
       trn_lifecycle_run gen (nki_target_sbuf_bytes gen) trn_lifecycle_init
         (extract_nki_lifecycle (nk_body nk)) = Some st' /\
       trn_lifecycle_inv (nki_target_sbuf_bytes gen) st' /\
       (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (forall kp A B m n,
       trn_systolic_dot kp (trn_stationary_transpose A) B m n = trn_logical_dot kp A B m n) /\
    (forall params native_overwrite native_accum steps final products,
       trn_nc_matmul_bf16_conformance params native_overwrite native_accum ->
       tile_bf16_matmul_chain params native_overwrite native_accum trn_fp32_pos_zero steps final ->
       mma_chain_products bf16_mma_normal_spec steps = Some products ->
       exists final_units,
         floating_finite_units (mma_acc_format bf16_mma_normal_spec) final = Some final_units /\
         Z.abs (mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units - mma_sum products) <=
           accumulation_error_budget (length steps * mma_rounding_allowances params)
             (mma_denominator params) (mma_flush_noise params) (mma_abs_sum products)) /\
    (forall params cap native_overwrite native_accum steps final products,
       mma_inner_dimension params = mma_inner_dimension cap ->
       trn2_nc_matmul_fp8_conformance params cap native_overwrite native_accum ->
       trn2_fp8_matmul_chain params native_overwrite native_accum steps final ->
       mma_chain_products e4m3_mma_spec steps = Some products ->
       exists final_units,
         floating_finite_units (mma_acc_format e4m3_mma_spec) final = Some final_units /\
         Z.abs (mma_scale (mma_seed_scale e4m3_mma_spec) final_units - mma_sum products) <=
           accumulation_error_budget (length steps * mma_rounding_allowances cap)
             (mma_denominator cap) (mma_flush_noise cap) (mma_abs_sum products)) /\
    (forall lut_params scale B eps_scaled xs ideal hw,
       0 < scale ->
       0 <= B ->
       0 < eps_scaled ->
       xs <> [] ->
       let env := lut_params TrnActRsqrt in
       0 < tde_lo_den env ->
       0 < tde_hi_den env ->
       tde_lo_num env * (scale * scale) <= eps_scaled * tde_lo_den env ->
       (B * B + eps_scaled) * tde_hi_den env <= tde_hi_num env * (scale * scale) ->
       Forall (fun x => Z.abs x <= B) xs ->
       let n := Z.of_nat (length xs) in
       trn_activation_conformance lut_params TrnActRsqrt (n * (scale * scale)) ideal hw ->
       let denom_num := trn_sum_squares xs + n * eps_scaled in
       trn_in_domain_q env denom_num (n * (scale * scale)) /\
       0 < tde_rel_err_den env /\
       Z.abs (hw denom_num - ideal denom_num) * tde_rel_err_den env <=
         tde_rel_err_num env * Z.abs (ideal denom_num)) /\
    (forall lut_params scale terms ideal hw,
       0 < scale ->
       let env := lut_params TrnActRecipVector in
       0 < tde_lo_den env ->
       0 < tde_hi_den env ->
       tde_lo_num env <= tde_lo_den env ->
       Z.of_nat (length terms) * tde_hi_den env <= tde_hi_num env ->
       Forall (fun t => 0 <= t <= scale) terms ->
       Exists (fun t => t = scale) terms ->
       trn_activation_conformance lut_params TrnActRecipVector scale ideal hw ->
       let row_sum := fold_right Z.add 0 terms in
       trn_in_domain_q env row_sum scale /\
       0 < tde_rel_err_den env /\
       Z.abs (hw row_sum - ideal row_sum) * tde_rel_err_den env <=
         tde_rel_err_num env * Z.abs (ideal row_sum)).
Proof.
  intros target pol_str sched sym prog funcs slice_ids live art H Hbe.
  unfold compile_scratchpad_tile_slice in H.
  destruct (tile_schedule_target_legalb (selection_architecture (selected_identity target)) sched)
    eqn:Hleg; [|discriminate].
  destruct (parse_tile_numerical_policy pol_str) as [pol|] eqn:Hpol; [|discriminate].
  destruct (map_option (decode_normalized_function (source_contract_index target)) funcs)
    as [decoded|] eqn:Hdec; [|discriminate].
  destruct (bind_scf_pipeline_slice prog decoded slice_ids) as [stages|] eqn:Hbind; [|discriminate].
  destruct (resolve_and_fuse_slice_ext _ pol sched stages live) as [[[plan ts] disc]|] eqn:Hfuse; [|discriminate].
  destruct (compile_bound_tile_slice target pol sched sym stages live) as [art0|] eqn:Hcomp; [|discriminate].
  destruct (dead_intermediates_okb (cta_discarded_bufs art0) live) eqn:Hdead; [|discriminate].
  injection H as <-.
  pose proof (bind_scf_pipeline_slice_sound _ _ _ _ Hbind) as [Hwf [Hne [Hlen Hall]]].
  pose proof (compile_bound_tile_slice_nki_lifecycle_sound _ _ _ _ _ _ _ Hcomp Hbe) as Hlife.
  split; [exact Hwf|].
  split; [exact Hne|].
  split; [reflexivity|].
  split; [apply dead_intermediates_okb_sound; exact Hdead|].
  split; [exists decoded, stages; repeat split; assumption|].
  split; [exact Hlife|].
  split; [intros kp A B m n; apply trn_stationary_transpose_dot_eq|].
  split; [intros params nov nacc steps final prods Hc Hch Hp; eapply tile_trn_bf16_matmul_chain_error; eassumption|].
  split; [intros params cap nov nacc steps final prods Hd Hc Hch Hp; eapply trn2_fp8_mma_chain_error; eassumption|].
  split.
  - intros lut_params scale B eps_scaled xs ideal hw Hsc HB Heps Hxs env Hld Hhd Hlo Hhi Hallx n Hconf denom_num.
    assert (Hdom : trn_in_domain_q env denom_num (n * (scale * scale))).
    { subst env n denom_num. eapply trn_rmsnorm_denom_in_rsqrt_domain; eassumption. }
    destruct (Hconf denom_num Hdom) as [Hden Herr].
    split; [exact Hdom | split; [exact Hden | exact Herr]].
  - intros lut_params scale terms ideal hw Hsc env Hld Hhd Hlo Hhi Hallt Hex Hconf row_sum.
    assert (Hdom : trn_in_domain_q env row_sum scale).
    { subst env row_sum. apply trn_softmax_sum_in_reciprocal_domain; assumption. }
    destruct (Hconf row_sum Hdom) as [Hden Herr].
    split; [exact Hdom | split; [exact Hden | exact Herr]].
Qed.

(** ** 7. End-to-End Google TPU Mosaic MLIR Refinement Theorem ([tpu_v5e@v0] & [tpu_v6e@v0]) *)

Theorem compile_scratchpad_tile_slice_mosaic_refined :
  forall target pol_str sched sym prog funcs slice_ids live art,
    compile_scratchpad_tile_slice target pol_str sched sym prog funcs slice_ids live = Some art ->
    cta_backend art = "mosaic-tpu"%string ->
    pipeline_program_wfb prog = true /\
    slice_ids <> [] /\
    tile_schedule_target_legalb (selection_architecture (selected_identity target)) sched = true /\
    (forall b, In b (cta_discarded_bufs art) -> ~ In b live) /\
    (exists decoded stages,
       map_option (decode_normalized_function (source_contract_index target)) funcs = Some decoded /\
       bind_scf_pipeline_slice prog decoded slice_ids = Some stages /\
       List.length stages = List.length slice_ids /\
       Forall (bound_pipeline_stage_valid prog decoded) stages) /\
    (exists mk gen st',
       emit_verified_mosaic_kernel target mk = Some (cta_code art, cta_manifest_json art) /\
       mosaic_target_gen target = Some gen /\
       mosaic_stmts_geom_okb gen (mk_body mk) = true /\
       tpu_dma_run (tpu_vmem_bytes_limit gen) tpu_dma_init
         (extract_mosaic_dma (mk_body mk)) = Some st' /\
       tpu_dma_inv (tpu_vmem_bytes_limit gen) st' /\
       (forall sem, tpu_dma_sem_validb sem = true -> tds_sems st' sem = DmaIdle)) /\
    (forall p, tpu_xlu_transpose_idx (tpu_xlu_transpose_idx p) = p) /\
    (forall dim k_active a b,
       (k_active <= dim)%nat ->
       tpu_padded_mxu_dot dim k_active a b = tpu_exact_dot k_active a b) /\
    (forall params native_overwrite native_accum steps final products,
       tpu_mxu_bf16_conformance params native_overwrite native_accum ->
       tile_bf16_matmul_chain params native_overwrite native_accum tpu_fp32_pos_zero steps final ->
       mma_chain_products bf16_mma_normal_spec steps = Some products ->
       exists final_units,
         floating_finite_units (mma_acc_format bf16_mma_normal_spec) final = Some final_units /\
         Z.abs (mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units - mma_sum products) <=
           accumulation_error_budget (length steps * mma_rounding_allowances params)
             (mma_denominator params) (mma_flush_noise params) (mma_abs_sum products)) /\
    (forall vpu_params scale B eps_scaled xs ideal hw,
       0 < scale ->
       0 <= B ->
       0 < eps_scaled ->
       xs <> [] ->
       let env := vpu_params TpuVpuRsqrt in
       0 < tpu_lo_den env ->
       0 < tpu_hi_den env ->
       tpu_lo_num env * (scale * scale) <= eps_scaled * tpu_lo_den env ->
       (B * B + eps_scaled) * tpu_hi_den env <= tpu_hi_num env * (scale * scale) ->
       Forall (fun x => Z.abs x <= B) xs ->
       let n := Z.of_nat (length xs) in
       tpu_vpu_conformance vpu_params TpuVpuRsqrt (n * (scale * scale)) ideal hw ->
       let denom_num := tpu_sum_squares xs + n * eps_scaled in
       tpu_in_domain_q env denom_num (n * (scale * scale)) /\
       0 < tpu_rel_err_den env /\
       Z.abs (hw denom_num - ideal denom_num) * tpu_rel_err_den env <=
         tpu_rel_err_num env * Z.abs (ideal denom_num)) /\
    (forall vpu_params scale terms ideal hw,
       0 < scale ->
       let env := vpu_params TpuVpuRecip in
       0 < tpu_lo_den env ->
       0 < tpu_hi_den env ->
       tpu_lo_num env <= tpu_lo_den env ->
       Z.of_nat (length terms) * tpu_hi_den env <= tpu_hi_num env ->
       Forall (fun t => 0 <= t <= scale) terms ->
       Exists (fun t => t = scale) terms ->
       tpu_vpu_conformance vpu_params TpuVpuRecip scale ideal hw ->
       let row_sum := fold_right Z.add 0 terms in
       tpu_in_domain_q env row_sum scale /\
       0 < tpu_rel_err_den env /\
       Z.abs (hw row_sum - ideal row_sum) * tpu_rel_err_den env <=
         tpu_rel_err_num env * Z.abs (ideal row_sum)).
Proof.
  intros target pol_str sched sym prog funcs slice_ids live art H Hbe.
  unfold compile_scratchpad_tile_slice in H.
  destruct (tile_schedule_target_legalb (selection_architecture (selected_identity target)) sched)
    eqn:Hleg; [|discriminate].
  destruct (parse_tile_numerical_policy pol_str) as [pol|] eqn:Hpol; [|discriminate].
  destruct (map_option (decode_normalized_function (source_contract_index target)) funcs)
    as [decoded|] eqn:Hdec; [|discriminate].
  destruct (bind_scf_pipeline_slice prog decoded slice_ids) as [stages|] eqn:Hbind; [|discriminate].
  destruct (resolve_and_fuse_slice_ext _ pol sched stages live) as [[[plan ts] disc]|] eqn:Hfuse; [|discriminate].
  destruct (compile_bound_tile_slice target pol sched sym stages live) as [art0|] eqn:Hcomp; [|discriminate].
  destruct (dead_intermediates_okb (cta_discarded_bufs art0) live) eqn:Hdead; [|discriminate].
  injection H as <-.
  pose proof (bind_scf_pipeline_slice_sound _ _ _ _ Hbind) as [Hwf [Hne [Hlen Hall]]].
  pose proof (compile_bound_tile_slice_mosaic_dma_sound _ _ _ _ _ _ _ Hcomp Hbe) as Hdma.
  split; [exact Hwf|].
  split; [exact Hne|].
  split; [reflexivity|].
  split; [apply dead_intermediates_okb_sound; exact Hdead|].
  split; [exists decoded, stages; repeat split; assumption|].
  split; [exact Hdma|].
  split; [exact tpu_xlu_transpose_idx_involution|].
  split; [intros dim k_active a b Hle; apply tpu_zero_padded_mxu_dot_eq; exact Hle|].
  split; [intros params nov nacc steps final prods Hc Hch Hp; eapply tile_tpu_bf16_mxu_chain_error; eassumption|].
  split.
  - intros vpu_params scale B eps_scaled xs ideal hw Hsc HB Heps Hxs env Hld Hhd Hlo Hhi Hallx n Hconf denom_num.
    assert (Hdom : tpu_in_domain_q env denom_num (n * (scale * scale))).
    { subst env n denom_num. eapply tpu_rmsnorm_denom_in_rsqrt_domain; eassumption. }
    destruct (Hconf denom_num Hdom) as [Hden Herr].
    split; [exact Hdom | split; [exact Hden | exact Herr]].
  - intros vpu_params scale terms ideal hw Hsc env Hld Hhd Hlo Hhi Hallt Hex Hconf row_sum.
    assert (Hdom : tpu_in_domain_q env row_sum scale).
    { subst env row_sum. apply tpu_softmax_sum_in_reciprocal_domain; assumption. }
    destruct (Hconf row_sum Hdom) as [Hden Herr].
    split; [exact Hdom | split; [exact Hden | exact Herr]].
Qed.
