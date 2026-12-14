(** Match the physical phase number and compact position to the numerical
    model of the original transposed convolution. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Tf32ConvContraction.
From Kcert.Spec.target Require Import WgmmaTf32Numerics.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import PhaseTailLayout WgmmaVolumeWord WgmmaPhaseWord
  WgmmaPhaseConv Tf32ConvPrerounded Tf32MmaNumerics Tf32ConvNumerics.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactOperand CompactNativeRun CompactTailAddress.
From Kcert.Numerics.output Require Import Tf32PipelineStage WgmmaSplitReduceCover.
Local Open Scope nat_scope.

Definition l49_axis extent coordinate :=
  {|wp3_extent:=extent;wp3_kernel:=3;wp3_pad:=1;wp3_output:=coordinate|}.

Lemma l49_axis_digits : forall extent coordinate,
  wp3_t (l49_axis extent coordinate)=S (coordinate mod 2) /\
  wp3_q (l49_axis extent coordinate)=coordinate/2+coordinate mod 2.
Proof.
  intros n coordinate. unfold l49_axis,wp3_t,wp3_q,wp3_parity,wpc_taps,wpc_residue,wpc_offset.
  cbn [wp3_kernel wp3_pad wp3_output].
  pose proof (Nat.mod_upper_bound coordinate 2 ltac:(lia)) as Parity.
  destruct (coordinate mod 2) as [|[|parity]]; simpl; (split;[reflexivity|lia]) || lia.
Qed.

Definition l49_logical_local d h w :=
  pt_local_of l49_pinned_size (pt_pack (pt_double l49_pinned_size) (pt_coords d h w)).

Lemma l49_phase_parity_from_shape : forall d h w,
  let shape:=l49_phase_shape (d mod 2) (h mod 2) (w mod 2) in
  4*tg_pad_d shape+2*tg_pad_h shape+tg_pad_w shape/32=l49_parity_bits d h w.
Proof.
  intros d h w shape. rewrite l49_parity_bits_decode.
  change (4*(S (d mod 2)-1)+2*(S (h mod 2)-1)+((S (w mod 2)-1)*32)/32=
    ((d mod 2*2+h mod 2)*2+w mod 2)).
  rewrite Nat.div_mul by lia.
  replace (S (d mod 2)-1) with (d mod 2) by lia.
  replace (S (h mod 2)-1) with (h mod 2) by lia.
  replace (S (w mod 2)-1) with (w mod 2) by lia. lia.
Qed.

Lemma l49_logical_local_bound : forall d h w,
  d<32 -> h<64 -> w<64 -> l49_logical_local d h w<l49_phase_size.
Proof.
  intros d h w D H W. unfold l49_logical_local,pt_local_of.
  assert (Point:pt_inside (pt_double l49_pinned_size) (pt_coords d h w)) by (split;[exact D|split;assumption]).
  rewrite pt_unpack_pack by exact Point.
  exact (pt_pack_bound _ _ (proj1 (pt_split_site _ _ Point))).
Qed.

Lemma l49_logical_phase_position : forall d h w,
  d<32 -> h<64 -> w<64 ->
  let dr:=d mod 2 in let hr:=h mod 2 in let wr:=w mod 2 in
  let x:=l49_axis 16 d in let y:=l49_axis 32 h in let z:=l49_axis 32 w in
  wp3_stage_shape 32 64 x y z false=l49_phase_shape dr hr wr /\
  wp3_stage_pos y z x false = l49_source_position dr hr wr (l49_logical_local d h w).
Proof.
  intros d h w D H W dr hr wr x y z.
  destruct (l49_axis_digits 16 d) as [TD QD]; fold x dr in TD,QD.
  destruct (l49_axis_digits 32 h) as [TH QH]; fold y hr in TH,QH.
  destruct (l49_axis_digits 32 w) as [TW QW]; fold z wr in TW,QW.
  assert (Point:pt_inside (pt_double l49_pinned_size) (pt_coords d h w)) by (split;[exact D|split;assumption]).
  assert (Half:pt_inside l49_pinned_size (pt_half (pt_coords d h w))).
  { exact (proj1 (pt_split_site _ _ Point)). }
  unfold wp3_stage_shape,wp3_stage_pos,wp3_stored_width,wp3_shift.
  rewrite Nat.add_0_r,TD,TH,TW,QD,QH,QW. split;[reflexivity|].
  unfold l49_logical_local,pt_local_of. rewrite pt_unpack_pack by exact Point.
  unfold l49_source_position,l49_padded_position.
  remember (pt_pack l49_pinned_size (pt_half (pt_coords d h w))) as local eqn:Local.
  assert (Decode:pt_unpack l49_pinned_size local=pt_half (pt_coords d h w))
    by (rewrite Local;now apply pt_unpack_pack).
  pose proof (f_equal pt_d Decode) as Depth. change (local/32/32=d/2) in Depth.
  rewrite Nat.Div0.div_div in Depth. change (local/1024=d/2) in Depth.
  pose proof (f_equal pt_h Decode) as Height. change ((local/32) mod 32=h/2) in Height.
  pose proof (f_equal pt_w Decode) as Width. change (local mod 32=w/2) in Width.
  now rewrite Depth,Height,Width.
Qed.

Lemma l49_phase_address_injective : forall b p c b' p' c',
  p<l49_phase_size -> p'<l49_phase_size -> c<64 -> c'<64 ->
  l49_phase_index b p c=l49_phase_index b' p' c' -> b=b' /\ p=p' /\ c=c'.
Proof.
  intros b p c b' p' c' P P' C C' Equal.
  unfold l49_phase_index in Equal.
  destruct (pt_divmod (b*l49_phase_size+p) 64 c C) as [A CA].
  destruct (pt_divmod (b'*l49_phase_size+p') 64 c' C') as [B CB].
  rewrite Equal,B in A. rewrite Equal,CB in CA.
  destruct (pt_divmod b _ p P) as [BA PA]. destruct (pt_divmod b' _ p' P') as [BB PB].
  rewrite <-A,BB in BA. rewrite <-A,PB in PA. auto.
Qed.

Theorem l49_checked_phase_word : forall d h w batch channel batches weights input wk xn rounded_w rounded_x value,
  d<32 -> h<64 -> w<64 -> batch<batches -> channel<64 ->
  let dr:=d mod 2 in let hr:=h mod 2 in let wr:=w mod 2 in
  let x:=l49_axis 16 d in let y:=l49_axis 32 h in let z:=l49_axis 32 w in
  let shape:=l49_phase_shape dr hr wr in let local:=l49_logical_local d h w in
  tc_words_valid wk -> tc_words_valid xn -> tc_words_small wk -> tc_words_small xn ->
  wp3_views 32 64 x y z batch channel false weights input wk xn ->
  tg_shape_validb shape=true ->
  tp_written (64*tg_terms shape) wk rounded_w ->
  tp_written (batches*(tg_in_channels shape*tg_plane shape)) xn rounded_x ->
  tc_output_related (tg_output_budget_at wgmma_tf32_documented_parameters shape rounded_w rounded_x
      batch channel (l49_source_position dr hr wr local))
    (tg_source_chain shape rounded_w rounded_x batch channel (l49_source_position dr hr wr local)) value ->
  wp3_phase_word 32 64 x y z batch channel false weights input value.
Proof.
  intros d h w batch channel batches weights input wk xn rounded_w rounded_x value D H W Batch Channel
    dr hr wr x y z shape local WV XV WS XS Views Shape Weights Input Related.
  destruct (l49_logical_phase_position d h w D H W) as [ShapeAt PositionAt].
  fold dr hr wr x y z shape local in ShapeAt,PositionAt.
  assert (DR:dr<2) by (apply Nat.mod_upper_bound;lia).
  assert (HR:hr<2) by (apply Nat.mod_upper_bound;lia).
  assert (WR:wr<2) by (apply Nat.mod_upper_bound;lia).
  unfold wp3_phase_word. rewrite ShapeAt,PositionAt.
  destruct (l49_axis_digits 16 d) as [TD QD]; fold x dr in TD,QD.
  destruct (l49_axis_digits 32 h) as [TH QH]; fold y hr in TH,QH.
  destruct (l49_axis_digits 32 w) as [TW QW]; fold z wr in TW,QW.
  unfold wp3_stored_width,wp3_shift. rewrite Nat.add_0_r,TW,TH,TD,QW,QH,QD.
  change (wp3_extent x) with 16. change (wp3_extent y) with 32. change (wp3_extent z) with 32.
  assert (D':d/2<16) by (apply Nat.Div0.div_lt_upper_bound;exact D).
  assert (H':h/2<32) by (apply Nat.Div0.div_lt_upper_bound;exact H).
  assert (W':w/2<32) by (apply Nat.Div0.div_lt_upper_bound;exact W).
  assert (Terms:tg_terms shape<=tg_term_limit).
  { unfold shape. destruct dr as [|[|dr]], hr as [|[|hr]], wr as [|[|wr]]; try lia; vm_compute; lia. }
  repeat (apply conj;[solve [lia|discriminate]|]).
  exists wk,xn. split;[exact WV|]. split;[exact XV|]. split;[exact WS|]. split;[exact XS|].
  split;[exact Views|].
  unfold wpc_rounded_stage. exists rounded_w,rounded_x,batches.
  split;[exact Shape|]. split;[exact Batch|]. split;[exact Channel|].
  exact (conj Weights (conj Input Related)).
Qed.

Theorem l49_phase_published_word : forall cfg cells log shape padded rows weights input batch local channel,
  local<l49_phase_size -> channel<64 ->
  (exists raw,In (l49_phase_index batch local channel,raw) log) ->
  (forall address raw,In (address,raw) log ->
    l49_log_word_related wgmma_tf32_documented_parameters shape padded rows weights input address raw) ->
  exists raw,
    read_bytes (wp_log_cells cfg log cells) (4*Z.of_nat (l49_phase_index batch local channel)) 4 =
      Returned (encode_integer (config_byte_order cfg) Store32 raw) /\
    tc_output_related
      (tg_output_budget_at wgmma_tf32_documented_parameters shape weights input batch channel (padded local))
      (tg_source_chain shape weights input batch channel (padded local)) raw.
Proof.
  intros cfg cells log shape padded rows weights input batch local channel Local Channel Cover Each.
  destruct (wp_latest_published _ _ Cover) as [raw [Latest Written]].
  exists raw. split; [now apply wp_latest_stored_bytes|].
  destruct (Each _ _ Written) as [b [p [c [Active [P [C [Equal Budget]]]]]]].
  destruct (l49_phase_address_injective _ _ _ _ _ _ Local P Channel C Equal) as [-> [-> ->]].
  exact Budget.
Qed.

(** The native channel consumer reads exactly the published byte slice for
    its selected phase. The word satisfies the original transposed-convolution
    relation with the same prepared input and filter views. *)
Theorem l49_channel_reads_published_phase : forall cfg cells log d h w batch channel batches rows
    weights input wk xn rounded_w rounded_x,
  d<32 -> h<64 -> w<64 -> batch<batches -> channel<64 ->
  let dr:=d mod 2 in let hr:=h mod 2 in let wr:=w mod 2 in
  let x:=l49_axis 16 d in let y:=l49_axis 32 h in let z:=l49_axis 32 w in
  let shape:=l49_phase_shape dr hr wr in let local:=l49_logical_local d h w in
  tc_words_valid wk -> tc_words_valid xn -> tc_words_small wk -> tc_words_small xn ->
  wp3_views 32 64 x y z batch channel false weights input wk xn ->
  tg_shape_validb shape=true ->
  tp_written (64*tg_terms shape) wk rounded_w ->
  tp_written (batches*(tg_in_channels shape*tg_plane shape)) xn rounded_x ->
  (exists raw,In (l49_phase_index batch local channel,raw) log) ->
  (forall address raw,In (address,raw) log ->
    l49_log_word_related wgmma_tf32_documented_parameters shape (l49_source_position dr hr wr)
      rows rounded_w rounded_x address raw) ->
  exists raw,
    read_bytes (wp_log_cells cfg log cells) (4*Z.of_nat (l49_phase_index batch local channel)) 4 =
      Returned (encode_integer (config_byte_order cfg) Store32 raw) /\
    wp3_phase_word 32 64 x y z batch channel false weights input raw.
Proof.
  intros cfg cells log d h w batch channel batches rows weights input wk xn rounded_w rounded_x
    D H W B C dr hr wr x y z shape local WV XV WS XS Views Valid Weight Input Cover Related.
  destruct (l49_phase_published_word cfg cells log shape (l49_source_position dr hr wr) rows rounded_w rounded_x
    batch local channel (l49_logical_local_bound d h w D H W) C Cover Related) as [raw [Bytes Word]].
  exists raw. split;[exact Bytes|].
  exact (l49_checked_phase_word d h w batch channel batches weights input wk xn rounded_w rounded_x raw
    D H W B C WV XV WS XS Views Valid Weight Input Word).
Qed.

Lemma l49_unpublished_word_untouched : forall cfg cells log index,
  (forall word,~In (index,word) log) ->
  read_bytes (wp_log_cells cfg log cells) (4*Z.of_nat index) 4 =
    read_bytes cells (4*Z.of_nat index) 4.
Proof.
  intros cfg cells log. induction log as [|[other word] rest IH];intros index Absent;[reflexivity|].
  cbn [wp_log_cells]. rewrite read_bytes_write_disjoint.
  - apply IH. intros value Member. apply (Absent value). now right.
  - assert (Different:index<>other).
    { intros Same. apply (Absent word). subst other. now left. }
    rewrite encode_integer_length.
    change (4*Z.of_nat index + 4 <= 4*Z.of_nat other \/ 4*Z.of_nat other + 4 <= 4*Z.of_nat index)%Z.
    lia.
Qed.

Theorem l49_inactive_phase_word_untouched : forall params cfg cells log shape padded rows weights input batch local channel,
  local<l49_phase_size -> channel<64 -> rows<=batch*64+channel ->
  (forall address raw,In (address,raw) log -> l49_log_word_related params shape padded rows weights input address raw) ->
  let address:=(4*Z.of_nat (l49_phase_index batch local channel))%Z in
  read_bytes (wp_log_cells cfg log cells) address 4 = read_bytes cells address 4.
Proof.
  intros params cfg cells log shape padded rows weights input batch local channel Local Channel Inactive Related address.
  apply l49_unpublished_word_untouched. intros value Member.
  destruct (Related _ _ Member) as (b & p & c & Active & P & C & Address & Budget).
  destruct (l49_phase_address_injective _ _ _ _ _ _ Local P Channel C Address) as [-> [-> ->]]. lia.
Qed.
