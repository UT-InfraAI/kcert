(** * Verified 1 -> K source-to-source expansion checkers (Layer 6 — Kcert.Core).

    Provides decidable Coq checkers and strict 0-axiom soundness theorems for
    [Session.expand(stage, via=...)]:
    1. [program_expand_graph_check]: splices fresh [InternalAlloc] buffers with
       strictly unique [alloc_id]s and [K >= 1] serial stages into a
       [pipeline_program], verifying well-formedness, contract/provenance
       admissibility, and read/write confinement to the replaced stage's
       footprint plus the fresh internal scratch buffers.
    2. Per-strategy semantic checkers:
       - [program_expand_winograd_direct_check]: wraps [forms/winograd_f2x2_3x3/Extension.v]
         ([winograd_prepare] + [winograd_pack_module]), proved via [winograd_pass_preserves].
       - [program_expand_split_k_check] + [split_k_index_bijection].
       - [program_expand_nhwc_check] + [nhwc_layout_bijection].
       - [program_expand_bn_split_stats_check] + [bn_split_contiguous_bijection]
         / [bn_split_strided_bijection].
       - [program_expand_space_to_depth_check] + [space_to_depth_bijection].
       - [program_expand_winograd_gemm_check] + [winograd_tile_cover]. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeTypes NormalizedStructured NormalizedDeclarations StructuredIR PipelineProgram.
From Kcert.Spec.machine Require Import ByteMemory Memref.
From Kcert.Spec.problem Require Import InputContract ValuePremise BaselinePass SourceRefinement.
From Kcert.Framework Require Import SourceApi SourceAdmission SourceFamily SourceLaunch SourcePass SourcePipeline SourcePipelineFusion SourcePipelineChain ProgramSession ProgramSubgraph.
From Kcert.Forms.winograd_f2x2_3x3 Require Import Extension WeightPack.
From Kcert.Core Require Import ProgramCheck.
Import ListNotations.

(** ** 1. Graph-level 1 -> K expansion splicing and confinement checker. *)

Definition buffer_is_fresh_internalb (existing_ids : list nat) (b : pipeline_buffer) : bool :=
  match b with
  | InternalAlloc aid _ ext => (0 <? ext)%Z && negb (existsb (Nat.eqb aid) existing_ids)
  | _ => false
  end.

Definition stage_arg_buf_handles (call : pipeline_stage_call) (positions : list nat) : list nat :=
  flat_map (fun pos =>
    match nth_error (psc_args call) pos with
    | Some (StageBufferArg b) => [b]
    | _ => []
    end) positions.

Definition buf_in_or_freshb (allowed : list nat) (base_count : nat) (b : nat) : bool :=
  existsb (Nat.eqb b) allowed || (base_count <=? b)%nat.

Definition expand_stage_confinedb (orig : pipeline_stage_call) (base_count : nat)
    (cand : pipeline_stage_call) : bool :=
  let orig_reads := stage_arg_buf_handles orig (psc_reads orig) in
  let orig_writes := stage_arg_buf_handles orig (psc_writes orig) in
  let cand_reads := stage_arg_buf_handles cand (psc_reads cand) in
  let cand_writes := stage_arg_buf_handles cand (psc_writes cand) in
  forallb (buf_in_or_freshb orig_reads base_count) cand_reads &&
  forallb (buf_in_or_freshb orig_writes base_count) cand_writes.

Definition splice_at {A : Type} (pos : nat) (replacement : list A) (xs : list A) : list A :=
  firstn pos xs ++ replacement ++ skipn (S pos) xs.

Definition program_expand_graph_check (prog : pipeline_program) (pos : nat)
    (new_bufs : list pipeline_buffer) (new_stages : list pipeline_stage_call)
    : option pipeline_program :=
  if negb (pipeline_program_wfb prog) then None else
  match new_stages, nth_error (pp_stages prog) pos with
  | _ :: _, Some orig_stage =>
      let existing_ids := internal_alloc_ids (pp_buffers prog) in
      let base_count := List.length (pp_buffers prog) in
      if forallb (buffer_is_fresh_internalb existing_ids) new_bufs &&
         nodup_natb (internal_alloc_ids new_bufs) &&
         forallb (expand_stage_confinedb orig_stage base_count) new_stages
      then
        let prog' := {|
          pp_public_arity := pp_public_arity prog;
          pp_buffers := pp_buffers prog ++ new_bufs;
          pp_public_buffers := pp_public_buffers prog;
          pp_scalars := pp_scalars prog;
          pp_separations := pp_separations prog;
          pp_stages := splice_at pos new_stages (pp_stages prog)
        |} in
        if program_admit_check prog' then Some prog' else None
      else None
  | _, _ => None
  end.

Lemma resolve_buffer_fuel_app_prefix : forall fuel bufs extra b rb,
  resolve_buffer_fuel fuel bufs b = Some rb ->
  resolve_buffer_fuel fuel (bufs ++ extra) b = Some rb.
Proof.
  induction fuel as [|rest IH]; intros bufs extra b rb H; cbn [resolve_buffer_fuel] in H |- *; [discriminate|].
  destruct (nth_error bufs b) as [buf|] eqn:Enth; [|discriminate].
  assert (Hlt : (b < List.length bufs)%nat) by (apply nth_error_Some; congruence).
  rewrite nth_error_app1 by exact Hlt.
  rewrite Enth.
  destruct buf as [p elem ext|aid elem ext|base off len]; [exact H|exact H|].
  destruct ((base <? b)%nat && (0 <=? off)%Z && (0 <? len)%Z); [|discriminate].
  destruct (resolve_buffer_fuel rest bufs base) as [rb0|] eqn:Hbase; [|discriminate].
  rewrite (IH _ extra _ _ Hbase); exact H.
Qed.

Theorem program_expand_graph_check_sound : forall prog pos new_bufs new_stages prog',
  program_expand_graph_check prog pos new_bufs new_stages = Some prog' ->
  pipeline_program_wfb prog = true /\
  program_admit_check prog' = true /\
  NoDup (internal_alloc_ids (pp_buffers prog')) /\
  NoDup (map psc_id (pp_stages prog')) /\
  (forall b, In b new_bufs ->
    exists aid elem ext,
      b = InternalAlloc aid elem ext /\
      (0 < ext)%Z /\
      ~ In aid (internal_alloc_ids (pp_buffers prog))) /\
  (forall b rb, resolve_buffer (pp_buffers prog) b = Some rb ->
    resolve_buffer (pp_buffers prog') b = Some rb) /\
  exists orig_stage,
    nth_error (pp_stages prog) pos = Some orig_stage /\
    pp_stages prog' = splice_at pos new_stages (pp_stages prog) /\
    forall cand, In cand new_stages ->
      expand_stage_confinedb orig_stage (List.length (pp_buffers prog)) cand = true.
Proof.
  intros prog pos new_bufs new_stages prog' H.
  unfold program_expand_graph_check in H.
  destruct (pipeline_program_wfb prog) eqn:Hwf; [|discriminate].
  cbn in H.
  destruct new_stages as [|st0 st_rest]; [discriminate|].
  destruct (nth_error (pp_stages prog) pos) as [orig_stage|] eqn:Horig; [|discriminate].
  destruct (forallb (buffer_is_fresh_internalb (internal_alloc_ids (pp_buffers prog))) new_bufs &&
            nodup_natb (internal_alloc_ids new_bufs) &&
            forallb (expand_stage_confinedb orig_stage (List.length (pp_buffers prog))) (st0 :: st_rest))
    eqn:Hcond; [|discriminate].
  repeat rewrite Bool.andb_true_iff in Hcond.
  destruct Hcond as [[Hfresh Hnd_new] Hconf].
  match type of H with
  | (if program_admit_check ?p then Some ?p else None) = Some _ =>
      destruct (program_admit_check p) eqn:Hadm; [|discriminate];
      injection H as <-
  end.
  destruct (program_admit_check_sound _ Hadm) as [_ [Hnd_st [Hnd_int _]]].
  repeat split; try assumption.
  - intros b Hb; rewrite forallb_forall in Hfresh; specialize (Hfresh b Hb).
    destruct b as [p elem ext|aid elem ext|base off len]; cbn in Hfresh; try discriminate.
    apply Bool.andb_true_iff in Hfresh as [Hpos Hnot].
    apply Z.ltb_lt in Hpos; apply Bool.negb_true_iff in Hnot.
    exists aid, elem, ext; repeat split; try assumption.
    intro Hin.
    assert (T : existsb (Nat.eqb aid) (internal_alloc_ids (pp_buffers prog)) = true).
    { apply existsb_exists; exists aid; split; [exact Hin|apply Nat.eqb_refl]. }
    congruence.
  - intros b rb Hres; cbn [pp_buffers]; unfold resolve_buffer in *; apply resolve_buffer_fuel_app_prefix; exact Hres.
  - exists orig_stage; split; [reflexivity|split; [reflexivity|]].
    intros cand Hcand; rewrite forallb_forall in Hconf; apply Hconf; exact Hcand.
Qed.

(** ** 2. Helper predicates for checking decoded stage memref extents. *)

Definition component_param_extents target (c : source_pipeline_component target) : list (option Z) :=
  map (fun '(_, ty) =>
    match ty with
    | MemrefType m | FloatingMemrefType _ m =>
        match constraint_extents m with
        | [Some e] => Some e
        | _ => None
        end
    | _ => None
    end) (decoded_function_parameters (pipeline_component_kernel target c)).

Definition component_has_extentb target (c : source_pipeline_component target) (expected : Z) : bool :=
  existsb (fun opt => match opt with Some e => Z.eqb e expected | None => false end)
    (component_param_extents target c).

Definition buffer_extent_matchesb (prog : pipeline_program) (buf_id : nat) (expected : Z) : bool :=
  match resolve_buffer (pp_buffers prog) buf_id with
  | Some rb => Z.eqb (rb_len rb) expected
  | None => false
  end.

Definition stage_writes_internal_extentb (prog : pipeline_program) (call : pipeline_stage_call) (expected : Z) : bool :=
  existsb (fun b => buffer_is_internalb prog b && buffer_extent_matchesb prog b expected)
    (stage_arg_buf_handles call (psc_writes call)).

Definition stage_reads_internal_extentb (prog : pipeline_program) (call : pipeline_stage_call) (expected : Z) : bool :=
  existsb (fun b => buffer_is_internalb prog b && buffer_extent_matchesb prog b expected)
    (stage_arg_buf_handles call (psc_reads call)).

Definition component_all_memref_paramsb target (c : source_pipeline_component target) : bool :=
  forallb (fun '(_, ty) => parameter_is_memref_type ty)
    (decoded_function_parameters (pipeline_component_kernel target c)).

Fixpoint lookup_const_index (consts : list (nat * Z)) (id : nat) : option Z :=
  match consts with
  | [] => None
  | (k, v) :: rest => if Nat.eqb k id then Some v else lookup_const_index rest id
  end.

Fixpoint region_has_no_controlb (r : structured_region) : bool :=
  match r with
  | RegionEnd _ _ => true
  | RegionDo instr next =>
      match instr with
      | ForInstruction _ _ _ _ _ _ _ _ _
      | IfInstruction _ _ _ _ _
      | DimInstruction _ _ _ => false
      | _ => region_has_no_controlb next
      end
  end.

Fixpoint region_static_for_nest (consts : list (nat * Z)) (r : structured_region)
    : option (list (Z * Z * Z)) :=
  match r with
  | RegionEnd _ _ => Some []
  | RegionDo instr next =>
      match instr with
      | ScalarInstruction res op [] =>
          match scalar_instruction op, scalar_result op with
          | Constant z, Index => region_static_for_nest ((res, z) :: consts) next
          | _, _ => region_static_for_nest consts next
          end
      | ForInstruction lo hi st iv args _ _ _ body =>
          if negb (region_has_no_controlb next) then None
          else
            match lookup_const_index consts lo, lookup_const_index consts hi, lookup_const_index consts st with
            | Some zlo, Some zhi, Some zst =>
                let inner_consts :=
                  filter (fun '(k, _) => negb (existsb (Nat.eqb k) (iv :: args))) consts in
                match region_static_for_nest inner_consts body with
                | Some inner => Some ((zlo, zhi, zst) :: inner)
                | None => None
                end
            | _, _, _ => None
            end
      | IfInstruction _ _ _ _ _
      | DimInstruction _ _ _ => None
      | _ => region_static_for_nest consts next
      end
  end.

Definition triple_z_eqb (a b : Z * Z * Z) : bool :=
  let '((a1, a2), a3) := a in
  let '((b1, b2), b3) := b in
  Z.eqb a1 b1 && Z.eqb a2 b2 && Z.eqb a3 b3.

Lemma triple_z_eqb_spec : forall a b,
  triple_z_eqb a b = true <-> a = b.
Proof.
  intros [[a1 a2] a3] [[b1 b2] b3]; cbn; split; intro H.
  - repeat rewrite Bool.andb_true_iff in H; destruct H as [[H1 H2] H3].
    apply Z.eqb_eq in H1, H2, H3; subst; reflexivity.
  - injection H as -> -> ->; rewrite !Z.eqb_refl; reflexivity.
Qed.

Fixpoint list_triple_z_eqb (xs ys : list (Z * Z * Z)) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xr, y :: yr => triple_z_eqb x y && list_triple_z_eqb xr yr
  | _, _ => false
  end.

Lemma list_triple_z_eqb_spec : forall xs ys,
  list_triple_z_eqb xs ys = true <-> xs = ys.
Proof.
  induction xs as [|x xr IH]; intros [|y yr]; cbn; split; intro H; try reflexivity; try discriminate.
  - apply Bool.andb_true_iff in H as [Hx Hr].
    apply triple_z_eqb_spec in Hx; apply IH in Hr; subst; reflexivity.
  - injection H as -> ->; rewrite (proj2 (triple_z_eqb_spec _ _) eq_refl), (proj2 (IH _) eq_refl); reflexivity.
Qed.

Definition component_static_for_nest_matchesb target (c : source_pipeline_component target)
    (expected : list (Z * Z * Z)) : bool :=
  match region_static_for_nest [] (decoded_body (decoded_function_region (pipeline_component_kernel target c))) with
  | Some actual => list_triple_z_eqb actual expected
  | None => false
  end.

Lemma component_static_for_nest_matchesb_sound : forall target c expected,
  component_static_for_nest_matchesb target c expected = true ->
  region_static_for_nest [] (decoded_body (decoded_function_region (pipeline_component_kernel target c))) = Some expected.
Proof.
  intros target c expected H; unfold component_static_for_nest_matchesb in H.
  destruct (region_static_for_nest [] _) as [actual|]; [|discriminate].
  apply list_triple_z_eqb_spec in H; subst; reflexivity.
Qed.

(** ** 3. Strategy 1: [winograd_f2x2] (mode="direct", wrapping proved [Extension.winograd_prepare]). *)

Definition program_expand_winograd_direct_check target original selector schema
    (initial : checked_serial_source target original selector schema)
    (premises : list value_premise) : bool :=
  match winograd_prepare target original selector schema initial premises with
  | inl _ => true
  | inr _ => false
  end.

Theorem program_expand_winograd_direct_check_sound :
  forall target original selector schema (initial : checked_serial_source target original selector schema) premises,
  program_expand_winograd_direct_check target original selector schema initial premises = true ->
  exists c : winograd_candidate target original selector schema initial premises,
    forall digest receipt,
      let after := SerialSourceStage (wc_serial _ _ _ _ _ _ c) in
      source_stage_request _ _ _ _ after digest receipt = true ->
      program_family (source_stage_callers _ _ _ _ (SerialSourceStage initial))
        (source_stage_program _ _ _ _ after digest receipt).
Proof.
  intros target original selector schema initial premises H.
  unfold program_expand_winograd_direct_check in H.
  destruct (winograd_prepare target original selector schema initial premises) as [cand|err]; [|discriminate].
  exists cand; intros digest receipt after Hreq.
  eapply winograd_pass_preserves; exact Hreq.
Qed.

(** ** 4. Strategy 2: [split_k] (1 -> 2 partials + reduce, with K-slice index bijection). *)

Theorem split_k_index_bijection : forall slices ks k_idx,
  (0 < slices)%nat -> (0 < ks)%nat ->
  (k_idx < slices * ks)%nat ->
  let q := (k_idx / ks)%nat in
  let j := (k_idx mod ks)%nat in
  (q < slices)%nat /\ (j < ks)%nat /\ (q * ks + j = k_idx)%nat /\
  (forall q' j', (q' < slices)%nat -> (j' < ks)%nat -> (q' * ks + j' = k_idx)%nat -> q' = q /\ j' = j).
Proof.
  intros slices ks k_idx Hs Hks Hlt q j.
  pose proof (Nat.div_mod_eq k_idx ks) as Hdm.
  assert (Hj : (j < ks)%nat) by (unfold j; apply Nat.mod_upper_bound; lia).
  assert (Hq : (q < slices)%nat) by (unfold q; apply Nat.Div0.div_lt_upper_bound; lia).
  assert (Heq : (q * ks + j = k_idx)%nat) by (unfold q, j; lia).
  split; [exact Hq|split; [exact Hj|split; [exact Heq|]]].
  intros q' j' Hq' Hj' Hsum.
  assert (Hq_eq : q' = q).
  { unfold q; apply (Nat.div_unique k_idx ks q' j'); [exact Hj'|lia]. }
  subst q'; split; [reflexivity|lia].
Qed.

Definition program_expand_split_k_check target (prog' : pipeline_program)
    (orig partials reduce : source_pipeline_component target)
    (partials_call reduce_call : pipeline_stage_call)
    (m n k slices : nat) : bool :=
  let ks := (k / slices)%nat in
  (2 <=? slices)%nat && (0 <? m)%nat && (0 <? n)%nat && (0 <? k)%nat &&
  (0 <? ks)%nat && Nat.eqb (slices * ks) k &&
  pipeline_program_wfb prog' &&
  component_views_memrefb target orig &&
  component_views_memrefb target partials &&
  component_views_memrefb target reduce &&
  component_all_memref_paramsb target orig &&
  component_all_memref_paramsb target partials &&
  component_all_memref_paramsb target reduce &&
  Nat.eqb (List.length (decoded_function_parameters (pipeline_component_kernel target orig))) 3%nat &&
  Nat.eqb (List.length (decoded_function_parameters (pipeline_component_kernel target partials))) 3%nat &&
  Nat.eqb (List.length (decoded_function_parameters (pipeline_component_kernel target reduce))) 2%nat &&
  component_static_for_nest_matchesb target orig
    [(0%Z, Z.of_nat m, 1%Z); (0%Z, Z.of_nat n, 1%Z); (0%Z, Z.of_nat k, 1%Z)] &&
  component_static_for_nest_matchesb target partials
    [(0%Z, Z.of_nat (slices * m), 1%Z); (0%Z, Z.of_nat n, 1%Z); (0%Z, Z.of_nat ks, 1%Z)] &&
  component_static_for_nest_matchesb target reduce
    [(0%Z, Z.of_nat m, 1%Z); (0%Z, Z.of_nat n, 1%Z); (0%Z, Z.of_nat slices, 1%Z)] &&
  let ext_a := Z.of_nat (m * k) in
  let ext_b := Z.of_nat (n * k) in
  let ext_c := Z.of_nat (m * n) in
  let ext_ws := Z.of_nat (slices * m * n) in
  component_has_extentb target orig ext_a &&
  component_has_extentb target orig ext_b &&
  component_has_extentb target orig ext_c &&
  component_has_extentb target partials ext_a &&
  component_has_extentb target partials ext_b &&
  component_has_extentb target partials ext_ws &&
  component_has_extentb target reduce ext_ws &&
  component_has_extentb target reduce ext_c &&
  stage_writes_internal_extentb prog' partials_call ext_ws &&
  stage_reads_internal_extentb prog' reduce_call ext_ws.

Theorem program_expand_split_k_check_static_bounds :
  forall target prog' orig partials reduce partials_call reduce_call m n k slices,
  program_expand_split_k_check target prog' orig partials reduce partials_call reduce_call m n k slices = true ->
  component_all_memref_paramsb target orig = true /\
  component_all_memref_paramsb target partials = true /\
  component_all_memref_paramsb target reduce = true /\
  region_static_for_nest [] (decoded_body (decoded_function_region (pipeline_component_kernel target orig))) =
    Some [(0%Z, Z.of_nat m, 1%Z); (0%Z, Z.of_nat n, 1%Z); (0%Z, Z.of_nat k, 1%Z)] /\
  region_static_for_nest [] (decoded_body (decoded_function_region (pipeline_component_kernel target partials))) =
    Some [(0%Z, Z.of_nat (slices * m), 1%Z); (0%Z, Z.of_nat n, 1%Z); (0%Z, Z.of_nat (k / slices), 1%Z)] /\
  region_static_for_nest [] (decoded_body (decoded_function_region (pipeline_component_kernel target reduce))) =
    Some [(0%Z, Z.of_nat m, 1%Z); (0%Z, Z.of_nat n, 1%Z); (0%Z, Z.of_nat slices, 1%Z)].
Proof.
  intros target prog' orig partials reduce partials_call reduce_call m n k slices H.
  unfold program_expand_split_k_check in H; cbn zeta in H.
  repeat match goal with
  | Hx : (_ && _) = true |- _ => apply Bool.andb_true_iff in Hx as [? ?]
  end.
  repeat split; try assumption;
    apply component_static_for_nest_matchesb_sound; assumption.
Qed.

Theorem program_expand_split_k_check_sound :
  forall target prog' orig partials reduce partials_call reduce_call m n k slices,
  program_expand_split_k_check target prog' orig partials reduce partials_call reduce_call m n k slices = true ->
  (2 <= slices)%nat /\ (0 < m)%nat /\ (0 < n)%nat /\ (0 < k)%nat /\
  (0 < k / slices)%nat /\ (slices * (k / slices) = k)%nat /\
  pipeline_program_wfb prog' = true /\
  (forall k_idx, (k_idx < k)%nat ->
    let ks := (k / slices)%nat in
    (k_idx / ks < slices)%nat /\ (k_idx mod ks < ks)%nat /\
    ((k_idx / ks) * ks + k_idx mod ks = k_idx)%nat).
Proof.
  intros target prog' orig partials reduce partials_call reduce_call m n k slices H.
  unfold program_expand_split_k_check in H; cbn zeta in H.
  repeat match goal with
  | Hx : (_ && _) = true |- _ => apply Bool.andb_true_iff in Hx as [? ?]
  end.
  repeat match goal with
  | Hx : (_ <=? _)%nat = true |- _ => apply Nat.leb_le in Hx
  | Hx : (_ <? _)%nat = true |- _ => apply Nat.ltb_lt in Hx
  | Hx : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in Hx
  end.
  split; [lia|split; [lia|split; [lia|split; [lia|split; [lia|split; [lia|split; [assumption|]]]]]]].
  intros ki Hlt.
  assert (Hlt' : (ki < slices * (k / slices))%nat) by lia.
  destruct (split_k_index_bijection slices (k / slices) ki ltac:(lia) ltac:(lia) Hlt') as [Hq [Hj [Heq _]]].
  repeat split; assumption.
Qed.

(** ** 5. Strategy 3: [nhwc_layout] (1 -> 3 or 1 -> 4 NCHW <-> NHWC/KRSC conv expansion). *)

Theorem nhwc_layout_bijection : forall B C H W b c h w,
  (0 < B)%nat -> (0 < C)%nat -> (0 < H)%nat -> (0 < W)%nat ->
  (b < B)%nat -> (c < C)%nat -> (h < H)%nat -> (w < W)%nat ->
  let nchw := (((b * C + c) * H + h) * W + w)%nat in
  let nhwc := (((b * H + h) * W + w) * C + c)%nat in
  (nchw < B * C * H * W)%nat /\
  (nhwc < B * H * W * C)%nat /\
  (nhwc mod C = c)%nat /\
  ((nhwc / C) mod W = w)%nat /\
  (((nhwc / C) / W) mod H = h)%nat /\
  ((((nhwc / C) / W) / H) = b)%nat.
Proof.
  intros B C H W b c h w HB HC HH HW Hb Hc Hh Hw nchw nhwc.
  assert (Hbc : (b * C + c < B * C)%nat) by nia.
  assert (Hbch : ((b * C + c) * H + h < B * C * H)%nat) by nia.
  assert (Hnchw : (nchw < B * C * H * W)%nat) by (unfold nchw; nia).
  assert (Hbh : (b * H + h < B * H)%nat) by nia.
  assert (Hbhw : ((b * H + h) * W + w < B * H * W)%nat) by nia.
  assert (Hnhwc : (nhwc < B * H * W * C)%nat) by (unfold nhwc; nia).
  assert (HmodC : (nhwc mod C = c)%nat).
  { unfold nhwc; rewrite Nat.add_comm, Nat.Div0.mod_add; apply Nat.mod_small; exact Hc. }
  assert (HdivC : (nhwc / C = (b * H + h) * W + w)%nat).
  { unfold nhwc; rewrite Nat.div_add_l by lia; rewrite Nat.div_small by exact Hc; lia. }
  assert (HmodW : ((nhwc / C) mod W = w)%nat).
  { rewrite HdivC, Nat.add_comm, Nat.Div0.mod_add; apply Nat.mod_small; exact Hw. }
  assert (HdivW : ((nhwc / C) / W = b * H + h)%nat).
  { rewrite HdivC, Nat.div_add_l by lia; rewrite Nat.div_small by exact Hw; lia. }
  assert (HmodH : (((nhwc / C) / W) mod H = h)%nat).
  { rewrite HdivW, Nat.add_comm, Nat.Div0.mod_add; apply Nat.mod_small; exact Hh. }
  assert (HdivH : (((nhwc / C) / W) / H = b)%nat).
  { rewrite HdivW, Nat.div_add_l by lia; rewrite Nat.div_small by exact Hh; lia. }
  repeat split; assumption.
Qed.

Definition program_expand_nhwc_check target (prog' : pipeline_program)
    (orig : source_pipeline_component target)
    (cands : list (source_pipeline_component target))
    (cand_calls : list pipeline_stage_call)
    (b ic oc h w kh kw oh ow : nat) : bool :=
  (0 <? b)%nat && (0 <? ic)%nat && (0 <? oc)%nat &&
  (0 <? h)%nat && (0 <? w)%nat && (0 <? kh)%nat && (0 <? kw)%nat &&
  (0 <? oh)%nat && (0 <? ow)%nat &&
  pipeline_program_wfb prog' &&
  component_views_memrefb target orig &&
  forallb (component_views_memrefb target) cands &&
  let ext_x := Z.of_nat (b * ic * h * w) in
  let ext_w := Z.of_nat (oc * ic * kh * kw) in
  let ext_y := Z.of_nat (b * oc * oh * ow) in
  component_has_extentb target orig ext_x &&
  component_has_extentb target orig ext_w &&
  component_has_extentb target orig ext_y &&
  match cands, cand_calls with
  | [to_nhwc; w_krsc; conv_nhwc], [c_x; c_w; c_conv] =>
      component_has_extentb target to_nhwc ext_x &&
      component_has_extentb target w_krsc ext_w &&
      component_has_extentb target conv_nhwc ext_x &&
      component_has_extentb target conv_nhwc ext_w &&
      component_has_extentb target conv_nhwc ext_y &&
      stage_writes_internal_extentb prog' c_x ext_x &&
      stage_writes_internal_extentb prog' c_w ext_w &&
      stage_reads_internal_extentb prog' c_conv ext_x &&
      stage_reads_internal_extentb prog' c_conv ext_w
  | [to_nhwc; w_krsc; conv_nhwc; y_nchw], [c_x; c_w; c_conv; c_y] =>
      component_has_extentb target to_nhwc ext_x &&
      component_has_extentb target w_krsc ext_w &&
      component_has_extentb target conv_nhwc ext_x &&
      component_has_extentb target conv_nhwc ext_w &&
      component_has_extentb target conv_nhwc ext_y &&
      component_has_extentb target y_nchw ext_y &&
      stage_writes_internal_extentb prog' c_x ext_x &&
      stage_writes_internal_extentb prog' c_w ext_w &&
      stage_writes_internal_extentb prog' c_conv ext_y &&
      stage_reads_internal_extentb prog' c_y ext_y
  | _, _ => false
  end.

Theorem program_expand_nhwc_check_sound :
  forall target prog' orig cands cand_calls b ic oc h w kh kw oh ow,
  program_expand_nhwc_check target prog' orig cands cand_calls b ic oc h w kh kw oh ow = true ->
  (0 < b)%nat /\ (0 < ic)%nat /\ (0 < oc)%nat /\
  (0 < h)%nat /\ (0 < w)%nat /\ (0 < kh)%nat /\ (0 < kw)%nat /\
  (0 < oh)%nat /\ (0 < ow)%nat /\
  pipeline_program_wfb prog' = true /\
  (List.length cands = 3%nat \/ List.length cands = 4%nat).
Proof.
  intros target prog' orig cands cand_calls b ic oc h w kh kw oh ow H.
  unfold program_expand_nhwc_check in H; cbn zeta in H.
  repeat match goal with
  | Hx : (_ && _) = true |- _ => apply Bool.andb_true_iff in Hx as [? ?]
  end.
  repeat match goal with
  | Hx : (_ <? _)%nat = true |- _ => apply Nat.ltb_lt in Hx
  end.
  repeat split; try assumption.
  destruct cands as [|c1 [|c2 [|c3 [|c4 [|c5 cs]]]]]; destruct cand_calls as [|k1 [|k2 [|k3 [|k4 [|k5 ks]]]]];
    try discriminate; [left; reflexivity|right; reflexivity].
Qed.

(** ** 6. Strategy 4: [bn_split_stats] (1 -> 2..5 channel-split BatchNorm stats). *)

Theorem bn_split_contiguous_bijection : forall split chunk_len d,
  (0 < split)%nat -> (0 < chunk_len)%nat -> (d < split * chunk_len)%nat ->
  let s := (d / chunk_len)%nat in
  let i := (d mod chunk_len)%nat in
  (s < split)%nat /\ (i < chunk_len)%nat /\ (s * chunk_len + i = d)%nat.
Proof.
  intros split chunk_len d Hs Hc Hlt.
  destruct (split_k_index_bijection split chunk_len d Hs Hc Hlt) as [H1 [H2 [H3 _]]].
  repeat split; assumption.
Qed.

Theorem bn_split_strided_bijection : forall split chunk_len d,
  (0 < split)%nat -> (0 < chunk_len)%nat -> (d < split * chunk_len)%nat ->
  let i := (d / split)%nat in
  let s := (d mod split)%nat in
  (i < chunk_len)%nat /\ (s < split)%nat /\ (i * split + s = d)%nat.
Proof.
  intros split chunk_len d Hs Hc Hlt.
  assert (Hlt' : (d < chunk_len * split)%nat) by lia.
  destruct (split_k_index_bijection chunk_len split d Hc Hs Hlt') as [H1 [H2 [H3 _]]].
  repeat split; assumption.
Qed.

Definition program_expand_bn_split_stats_check target (prog' : pipeline_program)
    (orig : source_pipeline_component target)
    (cands : list (source_pipeline_component target))
    (cand_calls : list pipeline_stage_call)
    (channels spatial_count split : nat) : bool :=
  let chunk_len := (spatial_count / split)%nat in
  (2 <=? split)%nat && (0 <? channels)%nat && (0 <? spatial_count)%nat &&
  (0 <? chunk_len)%nat && Nat.eqb (split * chunk_len) spatial_count &&
  (2 <=? List.length cands)%nat && (List.length cands <=? 5)%nat &&
  Nat.eqb (List.length cands) (List.length cand_calls) &&
  pipeline_program_wfb prog' &&
  component_views_memrefb target orig &&
  forallb (component_views_memrefb target) cands &&
  let ext_x := Z.of_nat (channels * spatial_count) in
  let ext_c := Z.of_nat channels in
  let ext_part := Z.of_nat (channels * split) in
  component_has_extentb target orig ext_x &&
  component_has_extentb target orig ext_c &&
  existsb (fun c => stage_writes_internal_extentb prog' c ext_part) cand_calls &&
  existsb (fun c => stage_reads_internal_extentb prog' c ext_part) cand_calls.

Theorem program_expand_bn_split_stats_check_sound :
  forall target prog' orig cands cand_calls channels spatial_count split,
  program_expand_bn_split_stats_check target prog' orig cands cand_calls channels spatial_count split = true ->
  (2 <= split)%nat /\ (0 < channels)%nat /\ (0 < spatial_count)%nat /\
  (0 < spatial_count / split)%nat /\ (split * (spatial_count / split) = spatial_count)%nat /\
  (2 <= List.length cands <= 5)%nat /\
  pipeline_program_wfb prog' = true.
Proof.
  intros target prog' orig cands cand_calls channels spatial_count split H.
  unfold program_expand_bn_split_stats_check in H; cbn zeta in H.
  repeat match goal with
  | Hx : (_ && _) = true |- _ => apply Bool.andb_true_iff in Hx as [? ?]
  end.
  repeat match goal with
  | Hx : (_ <=? _)%nat = true |- _ => apply Nat.leb_le in Hx
  | Hx : (_ <? _)%nat = true |- _ => apply Nat.ltb_lt in Hx
  | Hx : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in Hx
  end.
  repeat split; try assumption; lia.
Qed.

(** ** 7. Strategy 5: [space_to_depth] (1 -> 3 strided conv -> stride-1 unpadded conv). *)

Theorem space_to_depth_bijection : forall s coord,
  (2 <= s)%nat ->
  let q := (coord / s)%nat in
  let ph := (coord mod s)%nat in
  (ph < s)%nat /\ (s * q + ph = coord)%nat /\
  (forall q' ph', (ph' < s)%nat -> (s * q' + ph' = coord)%nat -> q' = q /\ ph' = ph).
Proof.
  intros s coord Hs q ph.
  pose proof (Nat.div_mod_eq coord s) as Hdm.
  assert (Hph : (ph < s)%nat) by (unfold ph; apply Nat.mod_upper_bound; lia).
  assert (Heq : (s * q + ph = coord)%nat) by (unfold q, ph; lia).
  split; [exact Hph|split; [exact Heq|]].
  intros q' ph' Hph' Hsum.
  assert (Hq' : q' = q).
  { unfold q; apply (Nat.div_unique coord s q' ph'); [exact Hph'|lia]. }
  subst q'; split; [reflexivity|lia].
Qed.

Definition ceil_div (a b : nat) : nat := ((a + b - 1) / b)%nat.

Definition program_expand_space_to_depth_check target (prog' : pipeline_program)
    (orig : source_pipeline_component target)
    (cands : list (source_pipeline_component target))
    (cand_calls : list pipeline_stage_call)
    (b ic oc h w kh kw s ph pw oh ow : nat) : bool :=
  let h2 := ceil_div (h + 2 * ph) s in
  let w2 := ceil_div (w + 2 * pw) s in
  let kh2 := ceil_div kh s in
  let kw2 := ceil_div kw s in
  let ic2 := (ic * s * s)%nat in
  (2 <=? s)%nat && (0 <? b)%nat && (0 <? ic)%nat && (0 <? oc)%nat &&
  (0 <? h)%nat && (0 <? w)%nat && (0 <? kh)%nat && (0 <? kw)%nat &&
  (kh2 <=? h2)%nat && (kw2 <=? w2)%nat &&
  Nat.eqb (h2 - kh2 + 1) oh && Nat.eqb (w2 - kw2 + 1) ow &&
  pipeline_program_wfb prog' &&
  component_views_memrefb target orig &&
  forallb (component_views_memrefb target) cands &&
  let ext_x := Z.of_nat (b * ic * h * w) in
  let ext_w := Z.of_nat (oc * ic * kh * kw) in
  let ext_y := Z.of_nat (b * oc * oh * ow) in
  let ext_x2 := Z.of_nat (b * ic2 * h2 * w2) in
  let ext_w2 := Z.of_nat (oc * ic2 * kh2 * kw2) in
  component_has_extentb target orig ext_x &&
  component_has_extentb target orig ext_w &&
  component_has_extentb target orig ext_y &&
  match cands, cand_calls with
  | [s2d_x; s2d_w; conv_s1], [cx; cw; cc] =>
      component_has_extentb target s2d_x ext_x &&
      component_has_extentb target s2d_x ext_x2 &&
      component_has_extentb target s2d_w ext_w &&
      component_has_extentb target s2d_w ext_w2 &&
      component_has_extentb target conv_s1 ext_x2 &&
      component_has_extentb target conv_s1 ext_w2 &&
      component_has_extentb target conv_s1 ext_y &&
      stage_writes_internal_extentb prog' cx ext_x2 &&
      stage_writes_internal_extentb prog' cw ext_w2 &&
      stage_reads_internal_extentb prog' cc ext_x2 &&
      stage_reads_internal_extentb prog' cc ext_w2
  | _, _ => false
  end.

Theorem program_expand_space_to_depth_check_sound :
  forall target prog' orig cands cand_calls b ic oc h w kh kw s ph pw oh ow,
  program_expand_space_to_depth_check target prog' orig cands cand_calls b ic oc h w kh kw s ph pw oh ow = true ->
  (2 <= s)%nat /\
  (ceil_div (h + 2 * ph) s - ceil_div kh s + 1 = oh)%nat /\
  (ceil_div (w + 2 * pw) s - ceil_div kw s + 1 = ow)%nat /\
  List.length cands = 3%nat /\
  pipeline_program_wfb prog' = true.
Proof.
  intros target prog' orig cands cand_calls b ic oc h w kh kw s ph pw oh ow H.
  unfold program_expand_space_to_depth_check in H; cbn zeta in H.
  repeat match goal with
  | Hx : (_ && _) = true |- _ => apply Bool.andb_true_iff in Hx as [? ?]
  end.
  repeat match goal with
  | Hx : (_ <=? _)%nat = true |- _ => apply Nat.leb_le in Hx
  | Hx : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in Hx
  end.
  repeat split; try assumption.
  destruct cands as [|c1 [|c2 [|c3 [|c4 cs]]]]; destruct cand_calls as [|k1 [|k2 [|k3 [|k4 ks]]]];
    try discriminate; reflexivity.
Qed.

(** ** 8. Strategy 6: [winograd_f2x2] (mode="gemm", 1 -> 4 [U, V, M, Y]). *)

Theorem winograd_tile_cover : forall oh ow y x,
  (y < oh)%nat -> (x < ow)%nat ->
  let th := ceil_div oh 2 in
  let tw := ceil_div ow 2 in
  (y / 2 < th)%nat /\ (x / 2 < tw)%nat /\
  (2 * (y / 2) + y mod 2 = y)%nat /\ (2 * (x / 2) + x mod 2 = x)%nat.
Proof.
  intros oh ow y x Hy Hx th tw.
  pose proof (Nat.div_mod_eq y 2) as Hdy.
  pose proof (Nat.div_mod_eq x 2) as Hdx.
  unfold th, tw, ceil_div.
  repeat split; try lia.
  - apply Nat.Div0.div_lt_upper_bound.
    pose proof (Nat.div_mod_eq (oh + 2 - 1) 2);
    pose proof (Nat.mod_upper_bound (oh + 2 - 1) 2 ltac:(lia)); lia.
  - apply Nat.Div0.div_lt_upper_bound.
    pose proof (Nat.div_mod_eq (ow + 2 - 1) 2);
    pose proof (Nat.mod_upper_bound (ow + 2 - 1) 2 ltac:(lia)); lia.
Qed.

Definition program_expand_winograd_gemm_check target (prog' : pipeline_program)
    (orig : source_pipeline_component target)
    (cands : list (source_pipeline_component target))
    (cand_calls : list pipeline_stage_call)
    (b ic oc h w ph pw oh ow : nat) : bool :=
  let th := ceil_div oh 2 in
  let tw := ceil_div ow 2 in
  let tiles := (b * th * tw)%nat in
  (0 <? b)%nat && (0 <? ic)%nat && (0 <? oc)%nat &&
  (2 <=? h)%nat && (2 <=? w)%nat && (ph <=? 1)%nat && (pw <=? 1)%nat &&
  Nat.eqb (h + 2 * ph - 2) oh && Nat.eqb (w + 2 * pw - 2) ow &&
  (0 <? tiles)%nat &&
  pipeline_program_wfb prog' &&
  component_views_memrefb target orig &&
  forallb (component_views_memrefb target) cands &&
  let ext_x := Z.of_nat (b * ic * h * w) in
  let ext_w := Z.of_nat (oc * ic * 9) in
  let ext_y := Z.of_nat (b * oc * oh * ow) in
  let ext_u := Z.of_nat (16 * oc * ic) in
  let ext_v := Z.of_nat (16 * ic * tiles) in
  let ext_m := Z.of_nat (16 * oc * tiles) in
  component_has_extentb target orig ext_x &&
  component_has_extentb target orig ext_w &&
  component_has_extentb target orig ext_y &&
  match cands, cand_calls with
  | [u_st; v_st; m_st; y_st], [cu; cv; cm; cy] =>
      component_has_extentb target u_st ext_w &&
      component_has_extentb target u_st ext_u &&
      component_has_extentb target v_st ext_x &&
      component_has_extentb target v_st ext_v &&
      component_has_extentb target m_st ext_u &&
      component_has_extentb target m_st ext_v &&
      component_has_extentb target m_st ext_m &&
      component_has_extentb target y_st ext_m &&
      component_has_extentb target y_st ext_y &&
      stage_writes_internal_extentb prog' cu ext_u &&
      stage_writes_internal_extentb prog' cv ext_v &&
      stage_reads_internal_extentb prog' cm ext_u &&
      stage_reads_internal_extentb prog' cm ext_v &&
      stage_writes_internal_extentb prog' cm ext_m &&
      stage_reads_internal_extentb prog' cy ext_m
  | _, _ => false
  end.

Theorem program_expand_winograd_gemm_check_sound :
  forall target prog' orig cands cand_calls b ic oc h w ph pw oh ow,
  program_expand_winograd_gemm_check target prog' orig cands cand_calls b ic oc h w ph pw oh ow = true ->
  (2 <= h)%nat /\ (2 <= w)%nat /\ (ph <= 1)%nat /\ (pw <= 1)%nat /\
  (h + 2 * ph - 2 = oh)%nat /\ (w + 2 * pw - 2 = ow)%nat /\
  List.length cands = 4%nat /\
  pipeline_program_wfb prog' = true.
Proof.
  intros target prog' orig cands cand_calls b ic oc h w ph pw oh ow H.
  unfold program_expand_winograd_gemm_check in H; cbn zeta in H.
  repeat match goal with
  | Hx : (_ && _) = true |- _ => apply Bool.andb_true_iff in Hx as [? ?]
  end.
  repeat match goal with
  | Hx : (_ <=? _)%nat = true |- _ => apply Nat.leb_le in Hx
  | Hx : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in Hx
  end.
  repeat split; try assumption.
  destruct cands as [|c1 [|c2 [|c3 [|c4 [|c5 cs]]]]]; destruct cand_calls as [|k1 [|k2 [|k3 [|k4 [|k5 ks]]]]];
    try discriminate; reflexivity.
Qed.
