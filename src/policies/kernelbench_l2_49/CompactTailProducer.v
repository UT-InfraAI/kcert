(** Connect a selected compact phase publication to the decoded channel load. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Logic.FunctionalExtensionality Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory ExecutionOutcome FloatingBits.
From Kcert.Spec.machine Require Import AccessEvents ByteEncoding ByteMemory LaunchContext Memref MemoryEquivalence Tf32ConvContraction.
From Kcert.Spec.target Require Import WgmmaTf32Numerics.
From Kcert.Spec.numerics Require Import PolicyOperations.
From Kcert.Analyses.integer Require Import I32SubgroupMemory.
From Kcert.Analyses.numerics Require Import PhaseTailLayout WgmmaVolumeWord WgmmaPhaseWord Tf32ConvNumerics Tf32ConvPrerounded.
From Kcert.Analyses.phases Require Import ViewAccess WordMemory.
From Kcert.Analyses.readonly Require Import ReadonlyAllocationLocalTransport.
From Kcert.Analyses.tf32mma Require Import Tf32SourceIteration Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactNativeRun CompactOperand CompactPhaseWord CompactTailAddress
  CompactTailPixel CompactView.
From Kcert.Numerics.output Require Import Tf32PipelineStage.
Import ListNotations.
Local Open Scope nat_scope.

Lemma l49_pixel_phase_index : forall batch pixel channel d h w,
  pixel<131072 -> d<32 -> h<64 -> w<64 ->
  l49_output_digits pixel=(d,h,w) ->
  (l49_pixel_compact_base (Z.of_nat batch) (Z.of_nat pixel)+Z.of_nat channel)%Z=
    Z.of_nat (l49_phase_index batch (l49_logical_local d h w) channel).
Proof.
  intros batch pixel channel d h w Pixel D H W Digits.
  pose proof (l49_pixel_native_mapping batch pixel Pixel) as Map. rewrite Digits in Map. cbn beta iota in Map.
  rewrite (proj2 Map). unfold l49_phase_index,l49_logical_local,pt_local_of.
  rewrite pt_unpack_pack by (split;[exact D|split;assumption]).
  unfold l49_phase_size. cbn [pt_half pt_pack l49_pinned_size pt_d pt_h pt_w].
  change (64%Z) with (Z.of_nat 64). rewrite <-Nat2Z.inj_mul,<-Nat2Z.inj_add. f_equal.
  change ((((batch*16+d/2)*32+h/2)*32+w/2)*64+channel=
    (batch*16384+((d/2*32+h/2)*32+w/2))*64+channel).
  apply Nat2Z.inj. repeat first [rewrite Nat2Z.inj_add|rewrite Nat2Z.inj_mul].
  change (Z.of_nat 16384) with (16384%Z). ring.
Qed.

Lemma l49_phase_index_in_view : forall batch local channel,
  batch<16 -> local<l49_phase_size -> channel<64 ->
  (0<=Z.of_nat (l49_phase_index batch local channel)<l49_slice_words)%Z.
Proof.
  intros batch local channel Batch Local Channel. change (local<16384) in Local.
  change (0<=Z.of_nat ((batch*16384+local)*64+channel)<16777216)%Z.
  repeat first [rewrite Nat2Z.inj_add|rewrite Nat2Z.inj_mul].
  change (Z.of_nat 16384) with (16384%Z).
  apply Nat2Z.inj_lt in Local. change (Z.of_nat local<16384)%Z in Local. lia.
Qed.

Lemma l49_decoded_flat_word : forall cfg context memory descriptor extent allocation index raw,
  view_ready Index64 cfg (execution_access_context context) ReadAccess memory descriptor extent allocation ->
  (0<=index<extent)%Z -> floating_raw_valid Binary32 raw ->
  read_bytes (allocation_cells allocation) (4*index)%Z 4=Returned (encode_integer (config_byte_order cfg) Store32 raw) ->
  tc_load_word cfg context memory descriptor index=raw.
Proof.
  intros cfg context memory descriptor extent allocation index raw Ready Range Valid Bytes.
  change (0<=raw<2^32)%Z in Valid.
  pose proof (flat_traced_load _ _ _ _ _ _ _ _ _ Ready Range Bytes) as Read.
  change (encode_integer (config_byte_order cfg) Store32 raw) with (flat_store_bytes cfg raw) in Read.
  unfold tc_load_word,eval_runtime_memref_load.
  rewrite Read,(proj1 (load_stored_raw cfg raw Valid)). reflexivity.
Qed.

Lemma l49_producer_log_cells : forall cfg context memory phase_view allocation previous producer previous_allocation log,
  view_ready Index64 cfg (execution_access_context context) ReadAccess memory phase_view l49_slice_words allocation ->
  view_allocation phase_view=view_allocation producer ->
  one_allocation_agreement memory (wp_log_memory cfg previous producer previous_allocation log) (view_allocation phase_view) ->
  allocation_cells allocation=wp_log_cells cfg log (allocation_cells previous_allocation).
Proof.
  intros cfg context memory phase_view allocation previous producer previous_allocation log Ready Identity Memory.
  unfold one_allocation_agreement in Memory. rename Memory into Equivalent.
  rewrite (ready_found _ _ _ _ _ _ _ _ Ready) in Equivalent.
  unfold wp_log_memory,subgroup_output_memory in Equivalent. rewrite Identity,replace_allocation_same in Equivalent.
  apply functional_extensionality. exact (proj2 Equivalent).
Qed.

Theorem l49_decoded_channel_reads_producer : forall cfg context memory phase_views bias_view phase_view allocation
    previous producer previous_allocation log
    batch batches rows pixel channel d h w weights input wk xn rounded_w rounded_x,
  batch<batches -> batches<=16 -> pixel<131072 -> channel<64 -> d<32 -> h<64 -> w<64 ->
  l49_output_digits pixel=(d,h,w) ->
  nth_error phase_views (l49_parity_bits d h w)=Some phase_view ->
  view_ready Index64 cfg (execution_access_context context) ReadAccess memory phase_view l49_slice_words allocation ->
  view_allocation phase_view=view_allocation producer ->
  one_allocation_agreement memory (wp_log_memory cfg previous producer previous_allocation log) (view_allocation phase_view) ->
  let x:=l49_axis 16 d in let y:=l49_axis 32 h in let z:=l49_axis 32 w in
  let shape:=l49_phase_shape (d mod 2) (h mod 2) (w mod 2) in
  let local:=l49_logical_local d h w in
  tc_words_valid wk -> tc_words_valid xn -> tc_words_small wk -> tc_words_small xn ->
  wp3_views 32 64 x y z batch channel false weights input wk xn ->
  tg_shape_validb shape=true ->
  tp_written (64*tg_terms shape) wk rounded_w ->
  tp_written (batches*(tg_in_channels shape*tg_plane shape)) xn rounded_x ->
  (exists raw,In (l49_phase_index batch local channel,raw) log) ->
  (forall address raw,In (address,raw) log ->
    l49_log_word_related wgmma_tf32_documented_parameters shape (l49_source_position (d mod 2) (h mod 2) (w mod 2))
      rows rounded_w rounded_x address raw) ->
  exists raw,
    wp3_phase_word 32 64 x y z batch channel false weights input raw /\
    l49_pixel_logit cfg context memory phase_views bias_view (Z.of_nat batch) (Z.of_nat pixel) channel=
      policy_add raw (tc_load_word cfg context memory bias_view (Z.of_nat channel)).
Proof.
  intros cfg context memory phase_views bias_view phase_view allocation previous producer previous_allocation log
    batch batches rows pixel channel d h w weights input wk xn rounded_w rounded_x
    Batch Capacity Pixel Channel D H W Digits Selected Ready Identity Memory
    x y z shape local WV XV WS XS Views Valid Weight Input Cover Related.
  pose proof (l49_producer_log_cells _ _ _ _ _ _ _ _ _ Ready Identity Memory) as Backed.
  destruct (l49_channel_reads_published_phase cfg (allocation_cells previous_allocation) log d h w batch channel batches rows weights input wk xn
    rounded_w rounded_x D H W Batch Channel WV XV WS XS Views Valid Weight Input Cover Related) as [raw [Bytes Phase]].
  assert (Range:(0<=Z.of_nat (l49_phase_index batch local channel)<l49_slice_words)%Z).
  { apply l49_phase_index_in_view;[lia|apply l49_logical_local_bound;assumption|exact Channel]. }
  pose proof (proj1 (proj1 (wp3_phase_word_bound _ _ _ _ _ _ _ _ _ _ _ Phase))) as Raw.
  assert (Word:tc_load_word cfg context memory phase_view (Z.of_nat (l49_phase_index batch local channel))=raw).
  { eapply l49_decoded_flat_word;[exact Ready|exact Range|exact Raw|]. now rewrite Backed. }
  pose proof (l49_pixel_native_mapping batch pixel Pixel) as Mapping. rewrite Digits in Mapping. cbn beta iota in Mapping.
  pose proof (l49_pixel_phase_index batch pixel channel d h w Pixel D H W Digits) as Index.
  exists raw. split;[exact Phase|]. unfold l49_pixel_logit,policy_add. rewrite Index,(proj1 Mapping).
  assert (FromView:nth_error (map (fun descriptor=>tc_load_word cfg context memory descriptor
    (Z.of_nat (l49_phase_index batch local channel))) phase_views) (l49_parity_bits d h w)=Some raw).
  { rewrite nth_error_map,Selected. cbn [option_map]. now rewrite Word. }
  fold local. now rewrite (@nth_error_nth Z _ _ raw 0%Z FromView).
Qed.
