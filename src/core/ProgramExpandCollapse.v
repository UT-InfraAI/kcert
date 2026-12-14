(** * Checked K -> M expansion for the depth collapse of
    [ConvTranspose3d -> mean(dim=D)] (#1636, Layer 6 — Kcert.Core).

    [Session.expand(conv, via="collapse_conv_transpose_mean", through=mean)]
    replaces two contiguous serial stages, the transposed convolution and the
    depth mean, by three: the depth planes, the regrouped (or tap-summed)
    weights and a 2-D transposed convolution with the [/ O] and bias epilogue.

    1. [program_expand_range_graph_check] generalizes
       [program_expand_graph_check] to a contiguous range of [len] stages.  It
       splices fresh internal buffers and [K >= 1] candidate stages, confines
       candidate reads to the range's reads outside the [dropped] buffers (the
       range's intermediates) plus the fresh buffers, confines candidate
       writes to the range's writes plus the fresh buffers, and requires every
       buffer the range wrote and the candidates do not write to be listed in
       [dropped].  The worker checks [dropped] against the downstream stages
       with [program_subgraph_liveness_check].
    2. [program_expand_collapse_ctm_check] checks the PyTorch shape
       arithmetic, the operand extents of the original and candidate stages,
       and selects the uncropped form ([IC] channels) exactly when
       [ct_no_crop_b] holds and the cropped form ([IC * KD] channels)
       otherwise.  [program_expand_collapse_ctm_check_sound] yields the
       premises of [DepthCollapse.ct_collapse_mean],
       [DepthCollapse.ct_collapse_mean_no_crop] and the FP32 bounds of
       [DepthCollapseFp32]: [0 < O], [0 < KD], the output size, [O <= 2^24]
       (so [O] is an exact FP32 word) and, for the uncropped form,
       [ct_covers].
    3. With [tf32 = true] (the [fp32-collapse-tf32-conv/v1] form, whose bound is
       [DepthCollapseTf32]) the three candidates have the extents of the serial
       form (natural planes, [[IC*c, OC, KH*KW]] weights, the convolution writing
       the output) and the 2-D axes have unit stride and dilation, no output
       padding and [p < K]: the domain of the stride-1 gather form of
       [contraction.tf32_mma].  The serial and the four-stage FP32 GPU forms are
       accepted only with [tf32 = false]. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import PipelineProgram.
From Kcert.Framework Require Import SourcePipeline ProgramSession.
From Kcert.Forms.collapse_conv_transpose_mean Require Import DepthCollapse.
From Kcert.Core Require Import ProgramCheck ProgramExpandCheck.
Import ListNotations.

(** ** 1. Range splicing *)

Definition stage_range (stages : list pipeline_stage_call) (pos len : nat) : list pipeline_stage_call :=
  firstn len (skipn pos stages).

Definition range_reads (olds : list pipeline_stage_call) : list nat :=
  flat_map (fun s => stage_arg_buf_handles s (psc_reads s)) olds.
Definition range_writes (olds : list pipeline_stage_call) : list nat :=
  flat_map (fun s => stage_arg_buf_handles s (psc_writes s)) olds.

Definition memb (b : nat) (xs : list nat) : bool := existsb (Nat.eqb b) xs.

Definition expand_range_confinedb (reads writes dropped : list nat) (base_count : nat)
    (cand : pipeline_stage_call) : bool :=
  forallb (fun b => buf_in_or_freshb reads base_count b && negb (memb b dropped))
    (stage_arg_buf_handles cand (psc_reads cand)) &&
  forallb (buf_in_or_freshb writes base_count) (stage_arg_buf_handles cand (psc_writes cand)).

Definition splice_range {A : Type} (pos len : nat) (replacement : list A) (xs : list A) : list A :=
  firstn pos xs ++ replacement ++ skipn (pos + len) xs.

Definition program_expand_range_graph_check (prog : pipeline_program) (pos len : nat)
    (dropped : list nat) (new_bufs : list pipeline_buffer) (new_stages : list pipeline_stage_call)
    : option pipeline_program :=
  if negb (pipeline_program_wfb prog) then None else
  let olds := stage_range (pp_stages prog) pos len in
  if (len =? 0)%nat || negb (List.length olds =? len)%nat then None else
  match new_stages with
  | [] => None
  | _ :: _ =>
      let existing_ids := internal_alloc_ids (pp_buffers prog) in
      let base_count := List.length (pp_buffers prog) in
      let reads := range_reads olds in
      let writes := range_writes olds in
      let cand_writes := range_writes new_stages in
      if forallb (buffer_is_fresh_internalb existing_ids) new_bufs &&
         nodup_natb (internal_alloc_ids new_bufs) &&
         forallb (fun d => memb d writes) dropped &&
         forallb (fun b => memb b cand_writes || memb b dropped) writes &&
         forallb (expand_range_confinedb reads writes dropped base_count) new_stages
      then
        let prog' := {|
          pp_public_arity := pp_public_arity prog;
          pp_buffers := pp_buffers prog ++ new_bufs;
          pp_public_buffers := pp_public_buffers prog;
          pp_scalars := pp_scalars prog;
          pp_separations := pp_separations prog;
          pp_stages := splice_range pos len new_stages (pp_stages prog)
        |} in
        if program_admit_check prog' then Some prog' else None
      else None
  end.

Lemma memb_spec : forall b xs, memb b xs = true <-> In b xs.
Proof.
  intros b xs;unfold memb;rewrite existsb_exists;split.
  - intros [x [Hx E]];apply Nat.eqb_eq in E;rewrite E;exact Hx.
  - intros H;exists b;split;[exact H|apply Nat.eqb_refl].
Qed.

Theorem program_expand_range_graph_check_sound : forall prog pos len dropped new_bufs new_stages prog',
  program_expand_range_graph_check prog pos len dropped new_bufs new_stages = Some prog' ->
  let olds := stage_range (pp_stages prog) pos len in
  pipeline_program_wfb prog = true /\
  program_admit_check prog' = true /\
  (0 < len)%nat /\ List.length olds = len /\
  pp_buffers prog' = pp_buffers prog ++ new_bufs /\
  pp_stages prog' = splice_range pos len new_stages (pp_stages prog) /\
  (forall b, In b new_bufs ->
    exists aid elem ext,
      b = InternalAlloc aid elem ext /\ (0 < ext)%Z /\ ~ In aid (internal_alloc_ids (pp_buffers prog))) /\
  (forall d, In d dropped -> In d (range_writes olds)) /\
  (forall b, In b (range_writes olds) -> In b (range_writes new_stages) \/ In b dropped) /\
  (forall cand b, In cand new_stages -> In b (stage_arg_buf_handles cand (psc_reads cand)) ->
    ~ In b dropped /\ (In b (range_reads olds) \/ (List.length (pp_buffers prog) <= b)%nat)) /\
  (forall cand b, In cand new_stages -> In b (stage_arg_buf_handles cand (psc_writes cand)) ->
    In b (range_writes olds) \/ (List.length (pp_buffers prog) <= b)%nat).
Proof.
  intros prog pos len dropped new_bufs new_stages prog' H olds.
  unfold program_expand_range_graph_check in H.
  destruct (pipeline_program_wfb prog) eqn:Hwf;[|discriminate];cbn [negb] in H.
  fold olds in H.
  destruct ((len =? 0)%nat || negb (List.length olds =? len)%nat) eqn:Hlen;[discriminate|].
  apply Bool.orb_false_iff in Hlen as [L0 L1].
  apply Nat.eqb_neq in L0;apply Bool.negb_false_iff,Nat.eqb_eq in L1.
  destruct new_stages as [|st0 st_rest];[discriminate|].
  match type of H with
  | (if ?c then _ else None) = Some _ => destruct c eqn:Hcond;[|discriminate]
  end.
  match type of H with
  | (if program_admit_check ?p then Some ?p else None) = Some _ =>
      destruct (program_admit_check p) eqn:Hadm;[|discriminate];injection H as <-
  end.
  repeat rewrite Bool.andb_true_iff in Hcond.
  destruct Hcond as [[[[Hfresh _] Hdrop] Hcover] Hconf].
  rewrite forallb_forall in Hfresh,Hdrop,Hcover,Hconf.
  split;[reflexivity|split;[exact Hadm|split;[lia|split;[exact L1|split;[reflexivity|split;[reflexivity|]]]]]].
  split.
  { intros b Hb;specialize (Hfresh b Hb).
    destruct b as [p elem ext|aid elem ext|base off len'];cbn in Hfresh;try discriminate.
    apply Bool.andb_true_iff in Hfresh as [Hpos Hnot].
    apply Z.ltb_lt in Hpos;apply Bool.negb_true_iff in Hnot.
    exists aid,elem,ext;repeat split;try assumption.
    intro Hin.
    assert (T:existsb (Nat.eqb aid) (internal_alloc_ids (pp_buffers prog))=true).
    { apply existsb_exists;exists aid;split;[exact Hin|apply Nat.eqb_refl]. }
    congruence. }
  split;[intros d Hd;apply memb_spec,Hdrop,Hd|].
  split.
  { intros b Hb;specialize (Hcover b Hb);apply Bool.orb_true_iff in Hcover as [C|C];
      apply memb_spec in C;[left|right];exact C. }
  split.
  - intros cand b Hc Hb;specialize (Hconf cand Hc);apply Bool.andb_true_iff in Hconf as [R _].
    rewrite forallb_forall in R;specialize (R b Hb);apply Bool.andb_true_iff in R as [In1 NotD].
    split;[intro D;apply memb_spec in D;rewrite D in NotD;discriminate|].
    unfold buf_in_or_freshb in In1;apply Bool.orb_true_iff in In1 as [I|I];
      [left;apply existsb_exists in I as [x [Hx E]];apply Nat.eqb_eq in E;rewrite E;exact Hx
      |right;apply Nat.leb_le;exact I].
  - intros cand b Hc Hb;specialize (Hconf cand Hc);apply Bool.andb_true_iff in Hconf as [_ W].
    rewrite forallb_forall in W;specialize (W b Hb).
    unfold buf_in_or_freshb in W;apply Bool.orb_true_iff in W as [I|I];
      [left;apply existsb_exists in I as [x [Hx E]];apply Nat.eqb_eq in E;rewrite E;exact Hx
      |right;apply Nat.leb_le;exact I].
Qed.

(** ** 2. Shapes of the collapse *)

(** PyTorch's transposed-convolution output size,
    [(n - 1) * s - 2 * p + dil * (k - 1) + output_padding + 1]. *)
Definition ct_out_dim (n k s p dl op : nat) : nat :=
  ((n - 1) * s + dl * (k - 1) + op + 1 - 2 * p)%nat.

(** The shape is valid: positive extents and strides, [output_padding] below
    the stride or the dilation, and padding that leaves a positive output. *)
Definition ct_axis_okb (n k s p dl op : nat) : bool :=
  (0 <? n)%nat && (0 <? k)%nat && (0 <? s)%nat && (0 <? dl)%nat &&
  ((op <? s) || (op <? dl))%nat &&
  (2 * p <=? (n - 1) * s + dl * (k - 1) + op)%nat.

Lemma ct_axis_ok_out_pos : forall n k s p dl op,ct_axis_okb n k s p dl op = true ->
  (0 < ct_out_dim n k s p dl op)%nat.
Proof.
  intros n k s p dl op H;unfold ct_axis_okb in H;repeat rewrite Bool.andb_true_iff in H.
  destruct H as [_ P];apply Nat.leb_le in P;unfold ct_out_dim;lia.
Qed.

Definition ct_mk_axis (n s p dl : nat) : ct_axis :=
  {| ax_in := n; ax_stride := s; ax_pad := p; ax_dil := dl |}.

(** Channels of the collapsed problem: [1] per input channel when no depth tap
    is cropped, [KD] (one plane per tap) otherwise. *)
Definition ctm_planes (d kd sd pd dd od : nat) : nat :=
  if ct_no_crop_b (ct_mk_axis d sd pd dd) od kd then 1%nat else kd.

Definition fp32_exact_count : nat := Nat.pow 2 24.

(** The GPU form (#1636 follow-up) of a unit-stride, unit-dilation 2-D problem: the
    planes are stored spatially reversed with a zero halo of [P' = K - 1 - p] on each
    side, so the collapsed transposed convolution is the strict direct convolution of
    [contraction.ordered_fp32_conv] over them, in the original tap order, writing the
    reversed output; a fourth, elementwise stage un-reverses it and applies [/ O] and
    the bias. *)
Definition ctm_gpu_axisb (k s p dl op : nat) : bool :=
  (s =? 1)%nat && (dl =? 1)%nat && (op =? 0)%nat && (p <? k)%nat.

Definition ctm_gpu_padded (n k p : nat) : nat := (n + 2 * (k - 1 - p))%nat.

(** An extent as the [Z] product of its factors: [Z.of_nat] of the [nat] product
    recurses once per unit in the extracted code (a stack overflow at L2 #13's
    536,870,912-word intermediate); per factor it recurses at most by the largest
    dimension. *)
Definition ctm_z (factors : list nat) : Z :=
  fold_right (fun n acc => (Z.of_nat n * acc)%Z) 1%Z factors.

Lemma ctm_z_spec : forall factors,
  ctm_z factors = Z.of_nat (fold_right Nat.mul 1%nat factors).
Proof.
  induction factors as [|n rest IH];[reflexivity|].
  cbn [ctm_z fold_right] in *;unfold ctm_z in IH;rewrite IH,Nat2Z.inj_mul;reflexivity.
Qed.

Definition program_expand_collapse_ctm_check target (prog' : pipeline_program)
    (conv mean : source_pipeline_component target)
    (cands : list (source_pipeline_component target))
    (cand_calls : list pipeline_stage_call)
    (b ic oc d h w kd kh kw sd sh sw pd ph pw dd dh dw opd oph opw : nat) (has_bias tf32 : bool) : bool :=
  let od := ct_out_dim d kd sd pd dd opd in
  let oh := ct_out_dim h kh sh ph dh oph in
  let ow := ct_out_dim w kw sw pw dw opw in
  let c := ctm_planes d kd sd pd dd od in
  (0 <? b)%nat && (0 <? ic)%nat && (0 <? oc)%nat &&
  ct_axis_okb d kd sd pd dd opd && ct_axis_okb h kh sh ph dh oph && ct_axis_okb w kw sw pw dw opw &&
  (od <=? fp32_exact_count)%nat &&
  pipeline_program_wfb prog' &&
  component_views_memrefb target conv && component_views_memrefb target mean &&
  forallb (component_views_memrefb target) cands &&
  let ext_x := ctm_z [b; ic; d; h; w] in
  let ext_w := ctm_z [ic; oc; kd; kh; kw] in
  let ext_bias := Z.of_nat oc in
  let ext_t := ctm_z [b; oc; od; oh; ow] in
  let ext_y := ctm_z [b; oc; oh; ow] in
  let ext_x2 := ctm_z [b; ic; c; h; w] in
  let ext_w2 := ctm_z [ic; c; oc; kh; kw] in
  component_has_extentb target conv ext_x && component_has_extentb target conv ext_w &&
  (negb has_bias || component_has_extentb target conv ext_bias) &&
  component_has_extentb target conv ext_t &&
  component_has_extentb target mean ext_t && component_has_extentb target mean ext_y &&
  match cands, cand_calls with
  | [planes; weights; conv2], [cp; cw; cc] =>
      (negb tf32 || (ctm_gpu_axisb kh sh ph dh oph && ctm_gpu_axisb kw sw pw dw opw)) &&
      component_has_extentb target planes ext_x && component_has_extentb target planes ext_x2 &&
      component_has_extentb target weights ext_w && component_has_extentb target weights ext_w2 &&
      component_has_extentb target conv2 ext_x2 && component_has_extentb target conv2 ext_w2 &&
      (negb has_bias || component_has_extentb target conv2 ext_bias) &&
      component_has_extentb target conv2 ext_y &&
      stage_writes_internal_extentb prog' cp ext_x2 &&
      stage_writes_internal_extentb prog' cw ext_w2 &&
      stage_reads_internal_extentb prog' cc ext_x2 &&
      stage_reads_internal_extentb prog' cc ext_w2
  | [planes; weights; conv2; epi], [cp; cw; cc; ce] =>
      let ext_x2p := ctm_z [b; ic; c; ctm_gpu_padded h kh ph; ctm_gpu_padded w kw pw] in
      negb tf32 && ctm_gpu_axisb kh sh ph dh oph && ctm_gpu_axisb kw sw pw dw opw &&
      component_has_extentb target planes ext_x && component_has_extentb target planes ext_x2p &&
      component_has_extentb target weights ext_w && component_has_extentb target weights ext_w2 &&
      component_has_extentb target conv2 ext_x2p && component_has_extentb target conv2 ext_w2 &&
      component_has_extentb target conv2 ext_y &&
      component_has_extentb target epi ext_y &&
      (negb has_bias || component_has_extentb target epi ext_bias) &&
      stage_writes_internal_extentb prog' cp ext_x2p &&
      stage_writes_internal_extentb prog' cw ext_w2 &&
      stage_reads_internal_extentb prog' cc ext_x2p &&
      stage_reads_internal_extentb prog' cc ext_w2 &&
      stage_writes_internal_extentb prog' cc ext_y &&
      stage_reads_internal_extentb prog' ce ext_y
  | _, _ => false
  end.

Theorem program_expand_collapse_ctm_check_sound :
  forall target prog' conv mean cands cand_calls
    b ic oc d h w kd kh kw sd sh sw pd ph pw dd dh dw opd oph opw has_bias tf32,
  program_expand_collapse_ctm_check target prog' conv mean cands cand_calls
    b ic oc d h w kd kh kw sd sh sw pd ph pw dd dh dw opd oph opw has_bias tf32 = true ->
  let ad := ct_mk_axis d sd pd dd in
  let od := ct_out_dim d kd sd pd dd opd in
  (0 < od)%nat /\ (od <= fp32_exact_count)%nat /\ (0 < kd)%nat /\
  (0 < ct_out_dim h kh sh ph dh oph)%nat /\ (0 < ct_out_dim w kw sw pw dw opw)%nat /\
  ctm_planes d kd sd pd dd od = (if ct_no_crop_b ad od kd then 1%nat else kd) /\
  (ct_no_crop_b ad od kd = true -> ct_covers ad od kd) /\
  ((List.length cands = 3%nat /\ List.length cand_calls = 3%nat /\
    (tf32 = true -> sh = 1%nat /\ sw = 1%nat /\ dh = 1%nat /\ dw = 1%nat /\ oph = 0%nat /\ opw = 0%nat /\
      (ph < kh)%nat /\ (pw < kw)%nat)) \/
   (tf32 = false /\ List.length cands = 4%nat /\ List.length cand_calls = 4%nat /\
    sh = 1%nat /\ sw = 1%nat /\ dh = 1%nat /\ dw = 1%nat /\ oph = 0%nat /\ opw = 0%nat /\
    (ph < kh)%nat /\ (pw < kw)%nat)) /\
  pipeline_program_wfb prog' = true.
Proof.
  intros target prog' conv mean cands cand_calls b ic oc d h w kd kh kw sd sh sw pd ph pw dd dh dw opd oph opw has_bias tf32
    H ad od.
  unfold program_expand_collapse_ctm_check in H;cbn zeta in H.
  repeat match goal with
  | Hx : (_ && _) = true |- _ => apply Bool.andb_true_iff in Hx as [? ?]
  end.
  repeat match goal with
  | Hx : (_ <=? _)%nat = true |- _ => apply Nat.leb_le in Hx
  end.
  repeat match goal with
  | Hx : ct_axis_okb _ _ _ _ _ _ = true |- _ =>
      pose proof (ct_axis_ok_out_pos _ _ _ _ _ _ Hx);
      unfold ct_axis_okb in Hx;repeat rewrite Bool.andb_true_iff in Hx;
      destruct Hx as [[[[[? ?] ?] ?] ?] ?]
  end.
  repeat match goal with
  | Hx : (_ <? _)%nat = true |- _ => apply Nat.ltb_lt in Hx
  end.
  split;[assumption|split;[assumption|split;[assumption|split;[assumption|split;[assumption|]]]]].
  split;[reflexivity|].
  split;[apply ct_no_crop_covers|].
  destruct cands as [|c1 [|c2 [|c3 [|c4 [|c5 cs]]]]];destruct cand_calls as [|k1 [|k2 [|k3 [|k4 [|k5 ks]]]]];
    try discriminate.
  - split;[|assumption];left;split;[reflexivity|split;[reflexivity|]].
    intros T;subst tf32;cbn [negb orb] in *.
    repeat match goal with
    | Hx : (_ && _) = true |- _ => apply Bool.andb_true_iff in Hx as [? ?]
    | Hx : ctm_gpu_axisb _ _ _ _ _ = true |- _ =>
        unfold ctm_gpu_axisb in Hx;repeat rewrite Bool.andb_true_iff in Hx;
        destruct Hx as [[[? ?] ?] ?]
    | Hx : (_ =? _)%nat = true |- _ => apply Nat.eqb_eq in Hx
    | Hx : (_ <? _)%nat = true |- _ => apply Nat.ltb_lt in Hx
    end.
    repeat split;assumption.
  - repeat match goal with
    | Hx : (_ && _) = true |- _ => apply Bool.andb_true_iff in Hx as [? ?]
    | Hx : ctm_gpu_axisb _ _ _ _ _ = true |- _ =>
        unfold ctm_gpu_axisb in Hx;repeat rewrite Bool.andb_true_iff in Hx;
        destruct Hx as [[[? ?] ?] ?]
    | Hx : (_ =? _)%nat = true |- _ => apply Nat.eqb_eq in Hx
    | Hx : (_ <? _)%nat = true |- _ => apply Nat.ltb_lt in Hx
    | Hx : negb _ = true |- _ => apply Bool.negb_true_iff in Hx
    end.
    split;[right;repeat split;assumption|assumption].
Qed.
