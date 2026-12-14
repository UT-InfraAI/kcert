(** Operand-class and coordinate facts for the packed four-stage Hopper
    TFloat32 ring. The byte layout uses the shared SW128 descriptor proof. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia ZArith.ZArith.
From Kcert.Spec.ir Require Import FloatingBits FloatingValue FloatingNumericalBudget.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Spec.target Require Import Tf32Numerics TmaMulticast TmaTfloat32Rne WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction WgmmaTf32Contraction.
From Kcert.Analyses.numerics Require Import Tf32SourceChain.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaRnaDirect.
Open Scope Z_scope.

Definition wrn_rawb word :=
  floating_raw_validb Binary32 word &&
  let bits:=word mod 2^31 in (bits=?0) || ((8388608<=?bits) && (bits<?1518338048)).

Lemma wrn_value_domain : forall power raw,power<=54 -> value_premise_wordb power raw=true ->
  normal_premise_wordb raw=true -> wrn_rawb raw=true.
Proof.
  intros power raw Power Value Normal.
  unfold value_premise_wordb in Value.
  destruct (floating_finite_units Binary32 raw) as [units|] eqn:Units;[|discriminate].
  apply Z.ltb_lt in Value.
  destruct (binary32_finite_units_fields _ _ Units) as [Valid [_ Abs]].
  assert (Limit:2^(power+149)<=2^203) by (apply Z.pow_le_mono_r;lia).
  unfold wrn_rawb;apply andb_true_iff;split.
  { apply floating_raw_validb_spec;exact Valid. }
  change (mma_tf32_not_subnormalb raw=true) in Normal.
  rewrite mma_tf32_not_subnormalb_magnitude in Normal.
  apply orb_true_iff in Normal as [Zero|Normal];[rewrite Zero;reflexivity|].
  apply Z.leb_le in Normal.
  apply orb_true_iff;right;apply andb_true_iff;split;[now apply Z.leb_le|apply Z.ltb_lt].
  rewrite binary32_magnitude_fields.
  pose proof (Z.mod_pos_bound raw (2^23) ltac:(lia)) as Fraction.
  pose proof (Z.mod_pos_bound (raw/2^23) (2^8) ltac:(lia)) as Exponent.
  set (e:=(raw/2^23) mod 2^8) in *;set (m:=raw mod 2^23) in *.
  destruct (e =? 0) eqn:Zero;[apply Z.eqb_eq in Zero;rewrite Zero;lia|].
  assert (Small:e<=180).
  { destruct (Z.le_gt_cases e 180) as [Le|Gt];[exact Le|exfalso].
    assert (2^180<=2^(e-1)) by (apply Z.pow_le_mono_r;lia).
    assert (2^23*2^180<=(2^23+m)*2^(e-1)) by (apply Z.mul_le_mono_nonneg;lia).
    change (2^23*2^180) with (2^203) in *;lia. }
  lia.
Qed.

Lemma wrn_raw_domain : forall w,wrn_rawb w=true -> tma_rne_inputb w=true.
Proof.
  intros w H;unfold wrn_rawb in H;unfold tma_rne_inputb.
  rewrite andb_true_iff in *;destruct H as [Bits Class];split;[exact Bits|].
  apply orb_true_iff in Class as [Zero|Normal];apply orb_true_iff;[left;exact Zero|right].
  rewrite andb_true_iff in *;destruct Normal as [Lo Hi].
  split;[exact Lo|apply Z.ltb_lt in Hi;apply Z.ltb_lt;lia].
Qed.

(** The direct caller's magnitude premise has more headroom than the
    general WGMMA guard. Round-to-nearest can reach the cutoff itself. *)
Lemma wrn_rounded_units_headroom : forall raw,wrn_rawb raw=true ->
  exists units,floating_finite_units Binary32 (tf32_rne_word raw)=Some units /\ Z.abs units<2^204.
Proof.
  intros raw Domain.
  destruct (tma_rne_word_facts raw (wrn_raw_domain raw Domain)) as [Valid _].
  unfold wrn_rawb in Domain; apply andb_true_iff in Domain as [_ Class].
  set (m:=raw mod 2^31) in *.
  assert (Input:m<1518338048) by
    (apply orb_true_iff in Class as [Zero|Normal];[apply Z.eqb_eq in Zero|
       apply andb_true_iff in Normal as [_ Normal];apply Z.ltb_lt in Normal];lia).
  pose proof (Z.mod_pos_bound raw (2^31) ltac:(lia)) as Range;fold m in Range.
  assert (Rounded:0<=tf32_rne_magnitude m<=1518338048).
  { unfold tf32_rne_magnitude;cbv zeta.
    assert (Floor:0<=m/8192<185344) by
      (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
    destruct ((4096<?m mod 8192) || ((m mod 8192=?4096) && Z.odd (m/8192)));lia. }
  set (word:=tf32_rne_word raw) in *.
  assert (Mag:word mod 2^31=tf32_rne_magnitude m).
  { unfold word,tf32_rne_word;fold m.
    pose proof (Z.div_mod raw (2^31) ltac:(lia)) as Div;fold m in Div.
    replace (raw-m+tf32_rne_magnitude m) with (tf32_rne_magnitude m+(raw/2^31)*2^31) by lia.
    rewrite Z.mod_add by lia;apply Z.mod_small;lia. }
  rewrite binary32_magnitude_fields in Mag.
  pose proof (Z.mod_pos_bound word (2^23) ltac:(lia)) as Fraction.
  assert (Exp:(word/2^23) mod 2^8<=181) by lia.
  destruct (floating_finite_units Binary32 word) as [units|] eqn:Units.
  - exists units;split;[reflexivity|].
    destruct (binary32_finite_units_fields _ _ Units) as [_ [_ Abs]];rewrite Abs.
    destruct (((word/2^23) mod 2^8)=?0) eqn:Zero.
    { eapply Z.lt_trans;[exact (proj2 Fraction)|apply Z.pow_lt_mono_r;lia]. }
    assert (Power:2^((word/2^23) mod 2^8-1)<=2^180) by (apply Z.pow_le_mono_r;lia).
    change (2^204) with (2^24*2^180).
    apply Z.le_lt_trans with ((2^23+word mod 2^23)*2^180).
    + apply Z.mul_le_mono_nonneg_l;lia.
    + apply Z.mul_lt_mono_pos_r;lia.
  - exfalso;eapply binary32_small_exponent_finite;[exact Valid|lia|exact Units].
Qed.

Definition wrn_deep_depth := (4096*8)%nat.
Definition wrn_deep_norm := 2^423.

Lemma wrn_deep_source_headroom :
  wrn_deep_norm+tf32_source_budget wrn_deep_depth wrn_deep_norm<=2^425.
Proof. vm_compute;discriminate. Qed.

Lemma wrn_deep_native_headroom :
  mma_tf32_inner_dimension wgmma_tf32_documented_parameters=8%nat /\
  tc_headroom_within_at wgmma_tf32_documented_parameters 4096 (2^425).
Proof. split;[reflexivity|split;vm_compute;discriminate]. Qed.

(** The ordered FP32 recurrence stays finite at 32768 terms under the
    current direct-RNE caller domain, independently of the TMA transport. *)
Theorem wrn_deep_source_chain : forall (a b:nat->Z) depth,
  (depth<=wrn_deep_depth)%nat ->
  (forall i,(i<depth)%nat -> wrn_rawb (a i)=true /\ wrn_rawb (b i)=true) ->
  let x:=fun i=>tf32_rne_word (a i) in
  let y:=fun i=>tf32_rne_word (b i) in
  let products:=fun i=>tc_units (x i)*tc_units (y i) in
  exists units,floating_finite_units Binary32 (tf32_chain_word x y depth)=Some units /\
    Z.abs (2^149*units-tf32_prefix_sum products depth)<=
      tf32_source_budget depth (tf32_prefix_abs products depth).
Proof.
  intros a b depth Depth Domain x y products.
  assert (Operands:forall i,(i<depth)%nat ->
    floating_finite_units Binary32 (x i)=Some (tc_units (x i)) /\
    floating_finite_units Binary32 (y i)=Some (tc_units (y i)) /\
    Z.abs (products i)<=2^408).
  { intros i Index;destruct (Domain i Index) as [A B].
    destruct (wrn_rounded_units_headroom _ A) as [u [U BoundU]].
    destruct (wrn_rounded_units_headroom _ B) as [v [V BoundV]].
    unfold products,x,y,tc_units;rewrite U,V;repeat split;try reflexivity.
    rewrite Z.abs_mul;change (2^408) with (2^204*2^204).
    apply Z.mul_le_mono_nonneg;lia. }
  assert (Prefix:forall n,(n<=depth)%nat -> tf32_prefix_abs products n<=Z.of_nat n*2^408).
  { induction n as [|n IH];intros N;[reflexivity|].
    destruct (Operands n ltac:(lia)) as [_ [_ Term]].
    cbn [tf32_prefix_abs];rewrite Nat2Z.inj_succ;specialize (IH ltac:(lia));lia. }
  eapply (tf32_chain_error_within wrn_deep_depth wrn_deep_norm);try assumption.
  - unfold wrn_deep_norm;lia.
  - exact wrn_deep_source_headroom.
  - intros i I;destruct (Operands i I) as [A [B _]];auto.
  - eapply Z.le_trans;[apply Prefix;lia|].
    unfold wrn_deep_norm;change (2^423) with (32768*2^408).
    unfold wrn_deep_depth in Depth;apply Z.mul_le_mono_nonneg_r;lia.
Qed.

Lemma wrn_rounded_guard : forall w,wrn_rawb w=true -> wg_operand_okb (tf32_rne_word w)=true.
Proof.
  intros w Raw. pose proof (wrn_raw_domain w Raw) as Domain.
  destruct (tma_rne_word_facts w Domain) as [Valid [Bits Class]].
  unfold wg_operand_okb;rewrite (tma_rne_word_fixed_for_wgmma w Domain).
  apply andb_true_iff;split.
  - unfold tc_smallb,tc_limit;rewrite tf32_land_magnitude;apply Z.ltb_lt.
    unfold wrn_rawb in Raw;apply andb_true_iff in Raw as [Word Range].
    pose proof (Z.mod_pos_bound w (2^31) ltac:(lia)) as Modulus.
    set (m:=w mod 2^31) in *.
    assert (Small:m<1518338048).
    { apply orb_true_iff in Range as [Zero|Normal].
      - apply Z.eqb_eq in Zero;lia.
      - apply andb_true_iff in Normal as [_ Hi];now apply Z.ltb_lt in Hi. }
    assert (Rounded:0<=tf32_rne_magnitude m<1535115264).
    { unfold tf32_rne_magnitude.
      pose proof (Z.div_mod m 8192 ltac:(lia)) as Split.
      pose proof (Z.mod_pos_bound m 8192 ltac:(lia)) as BitsLo.
      destruct ((4096<?m mod 8192) || ((m mod 8192=?4096) && Z.odd (m/8192)));lia. }
    unfold tf32_rne_word;fold m.
    pose proof (Z.div_mod w (2^31) ltac:(lia)) as Split;fold m in Split.
    replace (w-m+tf32_rne_magnitude m) with (tf32_rne_magnitude m+(w/2^31)*2^31) by lia.
    rewrite Z.mod_add,Z.mod_small;lia.
  - change (mma_tf32_not_subnormalb (tf32_rne_word w)=true).
    (* The Hopper operand condition is the binary32 no-subnormal check. *)
    destruct Class as [Zero|Normal];
      rewrite mma_tf32_not_subnormalb_magnitude;
      [rewrite Zero;reflexivity|apply orb_true_iff;right;apply Z.leb_le;lia].
Qed.

Definition wrn_map pitch rows :=
  {|mc_d0:=32;mc_d1:=pitch/32;mc_d2:=rows;mc_rows:=128|}.
Definition wrn_load dst row chunk mask :=
  {|mc_dst:=dst;mc_c:=0;mc_y:=chunk;mc_z:=row;mc_mask:=mask|}.
Definition wrn_slot base generation := base+49152*Z.of_nat (wgrn_stage_slot generation).

Lemma wrn_slot_alignment : forall base generation,
  base mod 1024=0 -> wrn_slot base generation mod 1024=0.
Proof.
  intros base gen Aligned;unfold wrn_slot.
  replace (49152*Z.of_nat (wgrn_stage_slot gen)) with ((48*Z.of_nat (wgrn_stage_slot gen))*1024) by lia.
  now rewrite Z.mod_add by lia.
Qed.

Lemma wrn_box_valid : forall dst row chunk mask pitch rows,
  0<=dst -> dst mod 1024=0 -> dst+16384<=2^18 ->
  32<=pitch<=16384 -> 0<=row -> row+128<=rows -> 0<=chunk<pitch/32 ->
  1<=mask<=3 -> tma_rne_boxb (wrn_map pitch rows) (wrn_load dst row chunk mask)=true.
Proof.
  intros dst row chunk mask pitch rows Addr Align Last Pitch Row Rows Chunk Mask.
  unfold tma_rne_boxb,wrn_map,wrn_load,mc_map_validb,mc_load_validb,mc_tx_bytes;cbn [mc_dst mc_d0 mc_d1 mc_d2 mc_rows mc_c mc_y mc_z mc_mask].
  assert (Limit:pitch/32<=512) by (apply Z.div_le_upper_bound;lia).
  assert (Chunks:0<pitch/32) by lia.
  rewrite Align;repeat rewrite andb_true_iff;repeat split;try reflexivity;
    try (apply Z.ltb_lt;lia);apply Z.leb_le;lia.
Qed.

Lemma wrn_deep_box_valid : forall dst row chunk mask rows,
  0<=dst -> dst mod 1024=0 -> dst+16384<=2^18 ->
  0<=row -> row+128<=rows -> 0<=chunk<1024 -> 1<=mask<=3 ->
  tma_deep_rne_boxb (wrn_map 32768 rows) (wrn_load dst row chunk mask)=true.
Proof.
  intros dst row chunk mask rows Addr Align Last Row Rows Chunk Mask.
  unfold tma_deep_rne_boxb,wrn_map,wrn_load,mc_map_validb,mc_load_validb,mc_tx_bytes.
  cbn [mc_dst mc_d0 mc_d1 mc_c mc_y mc_z mc_rows mc_d2 mc_mask].
  change (32768/32) with 1024.
  rewrite Align;repeat rewrite andb_true_iff;repeat split;try reflexivity;
    try (apply Z.ltb_lt;lia);apply Z.leb_le;lia.
Qed.

Lemma wrn_packed_source : forall pitch rows dst start chunk mask r k,
  pitch mod 32=0 ->
  mc_element (wrn_map pitch rows) (wrn_load dst start chunk mask) r k=(start+r)*pitch+32*chunk+k.
Proof.
  intros pitch rows dst start chunk mask r k Packed.
  unfold mc_element,wrn_map,wrn_load;cbn [mc_d0 mc_d1 mc_c mc_y mc_z].
  pose proof (Z.div_mod pitch 32 ltac:(lia)) as Pitch;rewrite Packed in Pitch;nia.
Qed.

(** Both column peers use the same complete A box, even at a partial
    active height. The descriptor is bounded by the declared capacity. *)
Lemma wrn_column_cluster_box_fits : forall rows capacity tile,
  (rows<=capacity)%nat -> (capacity mod 128=0)%nat ->
  (tile<(rows+127)/128)%nat -> (128*(tile+1)<=capacity)%nat.
Proof.
  intros rows capacity tile Active Aligned Tile.
  pose proof (Nat.div_mod capacity 128 ltac:(lia)) as C.
  pose proof (Nat.div_mod (rows+127) 128 ltac:(lia)) as R.
  rewrite Aligned in C;lia.
Qed.

Theorem wrn_landed_box_word : forall copy release pitch rows dst start chunk mask raw landed visible,
  h100_tma_tfloat32_rne_conformance copy ->
  mc_reads_before_reuse release ->
  copy (wrn_map pitch rows) (wrn_load dst start chunk mask) raw landed ->
  release wgrn_direct_ring landed visible ->
  tma_rne_boxb (wrn_map pitch rows) (wrn_load dst start chunk mask)=true ->
  pitch mod 32=0 ->
  forall cta r k,
    mc_inb (wrn_load dst start chunk mask) cta=true -> (cta<2)%nat ->
    0<=r<128 -> 0<=k<32 -> wrn_rawb (raw ((start+r)*pitch+32*chunk+k))=true ->
    visible cta (wg_xor_swizzle 3 (dst+128*r+4*k))=tf32_rne_word (raw ((start+r)*pitch+32*chunk+k)).
Proof.
  intros copy release pitch rows dst start chunk mask raw landed visible Rne Release Copy Wait Valid Packed
    cta r k Receiver Cta Row Term Domain.
  rewrite (Release _ _ _ wgrn_direct_ring_valid Wait cta _ Cta).
  change (landed cta (mc_address (wrn_load dst start chunk mask) r k)=tf32_rne_word (raw ((start+r)*pitch+32*chunk+k))).
  rewrite <- (wrn_packed_source pitch rows dst start chunk mask r k Packed) in Domain |- *.
  eapply Rne;try eassumption;apply wrn_raw_domain;exact Domain.
Qed.

Theorem wrn_column_cluster_input_word : forall copy release pitch rows capacity tile dst chunk raw landed visible,
  h100_tma_tfloat32_rne_conformance copy ->
  mc_reads_before_reuse release ->
  (rows<=capacity)%nat -> (capacity mod 128=0)%nat -> (tile<(rows+127)/128)%nat ->
  0<=dst -> dst mod 1024=0 -> dst+16384<=2^18 ->
  32<=pitch<=16384 -> pitch mod 32=0 -> 0<=chunk<pitch/32 ->
  copy (wrn_map pitch (Z.of_nat capacity)) (wrn_load dst (128*Z.of_nat tile) chunk 3) raw landed ->
  release wgrn_direct_ring landed visible ->
  forall cta r k,(cta<2)%nat -> 0<=r<128 -> 0<=k<32 ->
    wrn_rawb (raw ((128*Z.of_nat tile+r)*pitch+32*chunk+k))=true ->
    visible cta (wg_xor_swizzle 3 (dst+128*r+4*k))=
      tf32_rne_word (raw ((128*Z.of_nat tile+r)*pitch+32*chunk+k)).
Proof.
  intros copy release pitch rows capacity tile dst chunk raw landed visible Rne Release Active Capacity Tile
    Dst Align Fit Pitch Packed Chunk Copy Wait cta r k Cta Row Term Domain.
  pose proof (wrn_column_cluster_box_fits rows capacity tile Active Capacity Tile) as Fits.
  apply Nat2Z.inj_le in Fits;rewrite Nat2Z.inj_mul,Nat2Z.inj_add in Fits.
  eapply wrn_landed_box_word with (mask:=3) (rows:=Z.of_nat capacity);try eassumption.
  - apply wrn_box_valid;lia.
  - apply mc_inb_both;[reflexivity|exact Cta].
Qed.

Theorem wrn_deep_landed_box_word : forall copy release ring rows dst start chunk mask raw landed visible,
  h100_tma_tfloat32_rne_deep_conformance copy ->
  mc_reads_before_reuse release ->
  mc_ring_validb ring=true -> mr_ctas ring=2%nat ->
  copy (wrn_map 32768 rows) (wrn_load dst start chunk mask) raw landed ->
  release ring landed visible ->
  tma_deep_rne_boxb (wrn_map 32768 rows) (wrn_load dst start chunk mask)=true ->
  forall cta r k,mc_inb (wrn_load dst start chunk mask) cta=true -> (cta<2)%nat ->
  0<=r<128 -> 0<=k<32 -> wrn_rawb (raw ((start+r)*32768+32*chunk+k))=true ->
  visible cta (wg_xor_swizzle 3 (dst+128*r+4*k))=
    tf32_rne_word (raw ((start+r)*32768+32*chunk+k)).
Proof.
  intros copy release ring rows dst start chunk mask raw landed visible Rne Release Ring Ctas Copy Wait Valid
    cta r k Receiver Cta Row Term Domain.
  rewrite <- Ctas in Cta.
  rewrite (Release _ _ _ Ring Wait cta _ Cta).
  change (landed cta (mc_address (wrn_load dst start chunk mask) r k)=tf32_rne_word (raw ((start+r)*32768+32*chunk+k))).
  rewrite <- (wrn_packed_source 32768 rows dst start chunk mask r k eq_refl) in Domain |- *.
  eapply Rne;try eassumption;apply wrn_raw_domain;exact Domain.
Qed.

(** Each 128-row cluster loads one shared A box and two disjoint B
    boxes at consecutive 128-column origins. *)
Lemma wrn_deep_column_cluster_boxes : forall columns pair rank chunk da db,
  columns mod 256=0 -> 0<=pair<columns/256 -> 0<=rank<2 -> 0<=chunk<1024 ->
  0<=da -> da mod 1024=0 -> da+16384<=2^18 ->
  0<=db -> db mod 1024=0 -> db+16384<=2^18 ->
  tma_deep_rne_boxb (wrn_map 32768 128) (wrn_load da 0 chunk 3)=true /\
  tma_deep_rne_boxb (wrn_map 32768 columns)
    (wrn_load db (128*(2*pair+rank)) chunk (2^rank))=true.
Proof.
  intros columns pair rank chunk da db Packed Pair Rank Chunk DstA AlignedA FitsA DstB AlignedB FitsB.
  pose proof (Z.div_mod columns 256 ltac:(lia)) as Columns;rewrite Packed in Columns.
  assert (Mask:1<=2^rank<=3).
  { assert (RankCases:rank=0 \/ rank=1) by lia.
    destruct RankCases as [RankZero|RankOne];subst rank;cbn;lia. }
  split;apply wrn_deep_box_valid;lia.
Qed.

(** The row-paired deep route broadcasts the complete A box and places
    consecutive B boxes into the two halves of the shared weight tile. *)
Lemma wrn_deep_row_pair_boxes : forall columns tile rank chunk stage,
  columns mod 256=0 -> 0<=tile<columns/256 -> 0<=rank<2 -> 0<=chunk<1024 ->
  0<=stage -> stage mod 1024=0 -> stage+49152<=2^18 ->
  tma_deep_rne_boxb (wrn_map 32768 128) (wrn_load stage 0 chunk 3)=true /\
  tma_deep_rne_boxb (wrn_map 32768 columns)
    (wrn_load (stage+16384*(rank+1)) (256*tile+128*rank) chunk 3)=true.
Proof.
  intros columns tile rank chunk stage Packed Tile Rank Chunk Stage Aligned Fits.
  pose proof (Z.div_mod columns 256 ltac:(lia)) as Columns;rewrite Packed in Columns.
  split;apply wrn_deep_box_valid;try lia.
  replace (stage+16384*(rank+1)) with (stage+(16*(rank+1))*1024) by lia.
  now rewrite Z.mod_add by lia.
Qed.

Lemma wrn_deep_row_pair_owner : forall (row column columns:nat),
  (row<128)%nat -> (column<columns)%nat -> (columns mod 256=0)%nat ->
  (row/64<2 /\ column/256<columns/256 /\
    row=64*(row/64)+row mod 64 /\ column=256*(column/256)+column mod 256)%nat.
Proof.
  intros row column columns Row Column Packed.
  pose proof (Nat.div_mod columns 256 ltac:(lia)) as Columns;rewrite Packed in Columns.
  repeat split.
  - apply Nat.div_lt_upper_bound;lia.
  - apply Nat.div_lt_upper_bound;lia.
  - apply Nat.div_mod;lia.
  - apply Nat.div_mod;lia.
Qed.

(** Two consumer warpgroups address their 64 live lanes of the same
    128-row A box. The matrix slice selects eight of its 32 K terms. *)
Lemma wrn_a_descriptor_address : forall dst half slice row term,
  0<=dst -> dst mod 1024=0 -> 0<=half<2 -> (row<64)%nat -> (term<8)%nat ->
  wg_k_address (wgrn_operand_descriptor (dst+8192*half) slice) row term=
  wg_xor_swizzle 3 (dst+128*(64*half+Z.of_nat row)+4*Z.of_nat (8*slice+term)).
Proof.
  intros dst half slice row term D Aligned Half Row Term.
  assert (Offset:(dst+8192*half) mod 1024=0).
  { replace (8192*half) with ((8*half)*1024) by lia;now rewrite Z.mod_add by lia. }
  rewrite wgrn_descriptor_reads_swizzled_box by lia;f_equal;lia.
Qed.

(** Each 256-column B tile is formed from two disjoint 128-column boxes
    that reach both receivers. A WGMMA column maps to one such box. *)
Lemma wrn_b_descriptor_address : forall dst slice column term,
  0<=dst -> dst mod 1024=0 -> (column<256)%nat -> (term<8)%nat ->
  let peer:=(column/128)%nat in let local:=(column mod 128)%nat in
  (peer<2)%nat /\ (local<128)%nat /\
  wg_k_address (wgrn_operand_descriptor dst slice) column term=
  wg_xor_swizzle 3 (dst+16384*Z.of_nat peer+128*Z.of_nat local+4*Z.of_nat (8*slice+term)).
Proof.
  intros dst slice column term D Aligned Column Term peer local.
  split;[unfold peer;apply Nat.Div0.div_lt_upper_bound;lia|].
  split;[unfold local;apply Nat.mod_upper_bound;lia|].
  rewrite wgrn_descriptor_reads_swizzled_box by assumption;f_equal.
  pose proof (Nat.div_mod column 128 ltac:(lia)) as ColumnPosition.
  pose proof (f_equal Z.of_nat ColumnPosition) as At.
  rewrite Nat2Z.inj_add,Nat2Z.inj_mul in At;fold local peer in At;lia.
Qed.

Local Open Scope nat_scope.

Definition wrn_cluster_group (tile:nat) := tile/2.
Definition wrn_row_origin (cols tile rank half:nat) :=
  128*(2*(wrn_cluster_group tile/(cols/256))+rank)+64*half.
Definition wrn_column_origin (cols tile:nat) := 256*(wrn_cluster_group tile mod (cols/256)).
Definition wrn_live_tiles (rows cols:nat) := ((rows+255)/256)*2*(cols/256).

(** A column-first ordinal mapped to the existing row-first pair ordinal.
    The two CTAs of a cluster keep their original ranks. *)
Definition wrn_raster_pair rows columns ordinal :=
  (ordinal mod rows)*columns + ordinal/rows.

Definition wrn_raster_tile rows columns ordinal :=
  2*wrn_raster_pair rows columns (ordinal/2) + ordinal mod 2.

Lemma wrn_raster_pair_inverse : forall rows columns ordinal,
  ordinal<rows*columns ->
  wrn_raster_pair rows columns ordinal<rows*columns /\
  wrn_raster_pair columns rows (wrn_raster_pair rows columns ordinal)=ordinal.
Proof.
  intros rows columns ordinal Ordinal.
  assert (Rows:0<rows) by nia.
  assert (Columns:0<columns) by nia.
  pose proof (Nat.mod_upper_bound ordinal rows ltac:(lia)) as Row.
  assert (Column:ordinal/rows<columns) by (apply Nat.Div0.div_lt_upper_bound;nia).
  pose proof (Nat.div_mod ordinal rows ltac:(lia)) as OrdinalSplit.
  unfold wrn_raster_pair;split;[nia|].
  replace (ordinal mod rows*columns+ordinal/rows) with
    (ordinal/rows+(ordinal mod rows)*columns) by lia.
  rewrite Nat.Div0.mod_add,Nat.div_add by lia.
  rewrite (Nat.mod_small _ _ Column),(Nat.div_small _ _ Column).
  nia.
Qed.

Lemma wrn_raster_tile_parts : forall rows columns ordinal,
  wrn_raster_tile rows columns ordinal/2=wrn_raster_pair rows columns (ordinal/2) /\
  wrn_raster_tile rows columns ordinal mod 2=ordinal mod 2.
Proof.
  intros rows columns ordinal.
  pose proof (Nat.mod_upper_bound ordinal 2 ltac:(lia)) as Rank.
  unfold wrn_raster_tile.
  rewrite (Nat.mul_comm 2),Nat.add_comm,Nat.div_add,Nat.Div0.mod_add by lia.
  rewrite (Nat.div_small _ _ Rank),(Nat.mod_small _ _ Rank).
  lia.
Qed.

Lemma wrn_raster_tile_coordinates : forall rows columns ordinal,
  ordinal<2*(rows*columns) ->
  (wrn_raster_tile rows columns ordinal/2)/columns=(ordinal/2) mod rows /\
  (wrn_raster_tile rows columns ordinal/2) mod columns=(ordinal/2)/rows.
Proof.
  intros rows columns ordinal Ordinal.
  assert (Rows:0<rows) by nia.
  assert (Columns:0<columns) by nia.
  assert (Column:ordinal/2/rows<columns).
  { apply Nat.Div0.div_lt_upper_bound.
    apply Nat.Div0.div_lt_upper_bound;nia. }
  destruct (wrn_raster_tile_parts rows columns ordinal) as [Pair _].
  rewrite Pair;unfold wrn_raster_pair.
  rewrite Nat.add_comm,Nat.div_add,Nat.Div0.mod_add by lia.
  rewrite (Nat.div_small _ _ Column),(Nat.mod_small _ _ Column);lia.
Qed.

Theorem wrn_raster_tile_inverse : forall rows columns ordinal,
  ordinal<2*(rows*columns) ->
  wrn_raster_tile rows columns ordinal<2*(rows*columns) /\
  wrn_raster_tile columns rows (wrn_raster_tile rows columns ordinal)=ordinal.
Proof.
  intros rows columns ordinal Ordinal.
  pose proof (Nat.div_mod ordinal 2 ltac:(lia)) as Split.
  pose proof (Nat.mod_upper_bound ordinal 2 ltac:(lia)) as Rank.
  destruct (wrn_raster_pair_inverse rows columns (ordinal/2) ltac:(lia)) as [Pair Back].
  destruct (wrn_raster_tile_parts rows columns ordinal) as [Group SameRank].
  split.
  - unfold wrn_raster_tile;lia.
  - unfold wrn_raster_tile at 1;rewrite Group,SameRank,Back;lia.
Qed.

Lemma wrn_raster_one_row : forall columns ordinal,
  wrn_raster_tile 1 columns ordinal=ordinal.
Proof.
  intros columns ordinal.
  unfold wrn_raster_tile,wrn_raster_pair.
  rewrite Nat.mod_1_r,Nat.div_1_r.
  pose proof (Nat.div_mod ordinal 2 ltac:(lia));lia.
Qed.

Lemma wrn_cluster_strided_grid : forall bid trips grid,
  grid mod 2=0 ->
  (bid+trips*grid) mod 2=bid mod 2 /\
  wrn_cluster_group (bid+trips*grid)=bid/2+trips*(grid/2).
Proof.
  intros bid trips grid Even.
  pose proof (Nat.div_mod grid 2 ltac:(lia)) as G.
  rewrite Even,Nat.add_0_r in G.
  replace (trips*grid) with ((trips*(grid/2))*2) by nia.
  split.
  - rewrite Nat.Div0.add_mod,Nat.Div0.mod_mul,Nat.add_0_r,Nat.Div0.mod_mod;lia.
  - unfold wrn_cluster_group;rewrite Nat.div_add by lia;reflexivity.
Qed.

(** Recover the tile, CTA rank and warpgroup of each live output from its
    row and column. Cluster peers share the B column tile. *)
Theorem wrn_live_coordinate : forall rows cols row col,
  0<cols -> cols mod 256=0 -> row<rows -> col<cols ->
  exists tile half lr lc,
    tile<wrn_live_tiles rows cols /\ half<2 /\ lr<64 /\ lc<256 /\
    row=wrn_row_origin cols tile (tile mod 2) half+lr /\
    col=wrn_column_origin cols tile+lc.
Proof.
  intros rows cols row col Positive Packed Live Column.
  set (groups:=cols/256).
  set (group:=row/256*groups+col/256).
  set (rank:=row/128 mod 2).
  set (half:=row/64 mod 2).
  assert (GroupPositive:0<groups).
  { unfold groups;pose proof (Nat.div_mod cols 256 ltac:(lia));lia. }
  assert (ColumnGroup:col/256<groups).
  { unfold groups;apply Nat.Div0.div_lt_upper_bound;pose proof (Nat.div_mod cols 256 ltac:(lia));lia. }
  assert (RowGroup:row/256<(rows+255)/256).
  { pose proof (Nat.div_mod (rows+255) 256 ltac:(lia)).
    apply Nat.Div0.div_lt_upper_bound.
    pose proof (Nat.mod_upper_bound (rows+255) 256 ltac:(lia));lia. }
  assert (Rank:rank<2) by (unfold rank;apply Nat.mod_upper_bound;lia).
  assert (Half:half<2) by (unfold half;apply Nat.mod_upper_bound;lia).
  exists (2*group+rank),half,(row mod 64),(col mod 256);repeat split;try assumption;
    try (apply Nat.mod_upper_bound;lia).
  - unfold wrn_live_tiles;fold groups;unfold group;nia.
  - assert (TileGroup:wrn_cluster_group (2*group+rank)=group).
    { unfold wrn_cluster_group;rewrite Nat.add_comm,Nat.mul_comm,Nat.div_add by lia.
      rewrite Nat.div_small by exact Rank;lia. }
    assert (TileRank:(2*group+rank) mod 2=rank).
    { rewrite Nat.add_comm,Nat.mul_comm,Nat.Div0.mod_add by lia;apply Nat.mod_small,Rank. }
    unfold wrn_row_origin;rewrite TileGroup,TileRank;fold groups.
    replace group with (col/256+(row/256)*groups) by (unfold group;lia).
    rewrite Nat.div_add by lia.
    rewrite Nat.div_small by exact ColumnGroup;cbn [Nat.add].
    unfold half,rank.
    pose proof (Nat.div_mod row 64 ltac:(lia)).
    pose proof (Nat.div_mod (row/64) 2 ltac:(lia)).
    pose proof (Nat.div_mod (row/128) 2 ltac:(lia)).
    assert ((row/64)/2=row/128) by (rewrite Nat.Div0.div_div by lia;reflexivity).
    assert ((row/128)/2=row/256) by (rewrite Nat.Div0.div_div by lia;reflexivity).
    lia.
  - unfold wrn_column_origin,wrn_cluster_group.
    replace (2*group+rank) with (rank+group*2) by lia.
    rewrite Nat.div_add by lia;rewrite Nat.div_small by exact Rank;cbn [Nat.add].
    fold groups;replace group with (col/256+(row/256)*groups) by (unfold group;lia).
    rewrite Nat.Div0.mod_add,Nat.mod_small by lia;apply Nat.div_mod;lia.
Qed.

Theorem wrn_raster_live_coordinate : forall rows cols row col,
  0<cols -> cols mod 256=0 -> row<rows -> col<cols ->
  let row_groups:=(rows+255)/256 in let column_groups:=cols/256 in
  exists ordinal half lr lc,
    ordinal<wrn_live_tiles rows cols /\ half<2 /\ lr<64 /\ lc<256 /\
    row=wrn_row_origin cols (wrn_raster_tile row_groups column_groups ordinal)
      (ordinal mod 2) half+lr /\
    col=wrn_column_origin cols (wrn_raster_tile row_groups column_groups ordinal)+lc.
Proof.
  intros rows cols row col Positive Packed Live Column row_groups column_groups.
  destruct (wrn_live_coordinate rows cols row col Positive Packed Live Column)
    as (canonical&half&lr&lc&Bound&Half&LR&LC&Row&Col).
  assert (Tiles:wrn_live_tiles rows cols=2*(column_groups*row_groups)).
  { unfold wrn_live_tiles,row_groups,column_groups;nia. }
  destruct (wrn_raster_tile_inverse column_groups row_groups canonical ltac:(lia))
    as [Ordinal Back].
  destruct (wrn_raster_tile_parts column_groups row_groups canonical) as [_ Rank].
  exists (wrn_raster_tile column_groups row_groups canonical),half,lr,lc.
  rewrite Back,Rank;repeat split;lia.
Qed.

(** The final active cluster may touch inactive rows. It stays within the
    initialized, packed A map. Both B peer boxes fit the complete N tile. *)
Theorem wrn_scheduled_load_extent : forall live cap cols tile rank,
  live<=cap -> cap mod 256=0 -> 0<cols -> cols mod 256=0 ->
  tile<wrn_live_tiles live cols -> rank<2 ->
  wrn_row_origin cols tile rank 0+128<=cap /\
  wrn_column_origin cols tile+128*rank+128<=cols.
Proof.
  intros live cap cols tile rank Live Cap Positive Packed Tile Rank.
  set (groups:=cols/256).
  pose proof (Nat.div_mod cols 256 ltac:(lia)) as Cols;fold groups in Cols;rewrite Packed in Cols.
  pose proof (Nat.div_mod cap 256 ltac:(lia)) as Capacity;rewrite Cap in Capacity.
  assert (Groups:0<groups) by lia.
  set (last:=(live+255)/256).
  assert (Last:last<=cap/256).
  { unfold last;pose proof (Nat.div_mod (live+255) 256 ltac:(lia));lia. }
  unfold wrn_live_tiles in Tile;fold groups last in Tile.
  assert (Group:wrn_cluster_group tile<last*groups).
  { unfold wrn_cluster_group;apply Nat.Div0.div_lt_upper_bound;nia. }
  assert (Row:wrn_cluster_group tile/groups<last).
  { apply Nat.Div0.div_lt_upper_bound;nia. }
  pose proof (Nat.mod_upper_bound (wrn_cluster_group tile) groups ltac:(lia)) as Col.
  unfold wrn_row_origin,wrn_column_origin;fold groups;lia.
Qed.
