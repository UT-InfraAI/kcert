(** * The printed plan of the wide TF32 [wgmma] GEMM kernels (#598, part of #594 and #560).
    emit/WgmmaTf32GemmPrinter.v prints the wide kernels with 384 threads per
    block: a producer warpgroup and two consumer warpgroups. The block owns
    one [128 x NT] block tile at a time (spec/machine/WgmmaWideContraction.v).
    Consumer warpgroup [j] runs the chained [m64nNTk8] instructions of the
    [64]-row half [j]:
    - single TF32 ([WwSingle]): [NT = 256], one operand stage holds a K chunk
      of [32] source positions, read by 4 steps (slices [st mod 4]);
    - split TF32 ([WwSplit]): [NT = 192], one operand stage holds a K chunk of
      [16] source positions as hi and lo words, read by 6 steps of the
      expanded instance (the slices of [wsp_a_slice], [wsp_b_slice]).

    The operand ring of [ww_stages] stages starts at the 1024-byte aligned
    shared address [base]. A stage holds the A block tile ([128] rows of
    128 bytes, 16384 bytes: half [j] at [8192*j]) and then the B tile ([NT]
    rows of 128 bytes), each in the canonical K-major layout with the
    128-byte swizzle of analyses/wgmma/WgmmaGemmPlan.v. The block's chunks
    are numbered across its tiles: chunk [c] of its [count]-th tile is
    chunk [count*C + c], with [C] the chunks of a tile, and it uses stage
    [(count*C + c) mod ww_stages].

    This file defines the plan ([ww_plan]), its stages and the word indices
    the printer's rounding pass stores to, and proves:
    - the descriptors of the plan are valid for both kinds and every base the
      plan accepts ([ww_plan_valid]), so staged images exist
      ([ww_staging_exists], [wws_staging_exists], and [wxw_staging_exists]
      for any expanded words, #798);
    - their element addresses are the word indices of the rounding pass
      ([ww_a_address], [ww_b_address]; for split, [ww_split_a_position] and
      [ww_split_b_position] name the hi and lo words), and each descriptor is
      the encoding of its slice descriptor plus the stage address over 16
      ([ww_a_encode], [ww_b_encode]);
    - the wide caller instances are valid and have the source chains, exact
      dots, norms and guards of the [64 x 128] instances ([ww_shape_valid],
      [wws_shape_valid], [ww_source_value_chain], [wws_guard_source], ...);
    - the vector words of the single kernel's rounding pass: the four words of a 4-aligned K group are consecutive,
      4-aligned stage words ([ww_a_word_group], [ww_b_word_group]), and the vectorised guard is [wg_operand_okb]
      on every word ([ww_vword_guard]);
    - the paired epilogue: accumulator registers [2m] and [2m+1] are horizontally adjacent outputs of one row, with
      the even column first; for an even [N] both are in bounds together and at an even element offset
      ([ww_pair_row], [ww_pair_col], [ww_pair_even_column], [ww_pair_in_bounds], [ww_pair_offset_even]);
    analyses/numerics/WgmmaWideNumerics.v composes the output relation. The staging copies (TMA into the
    raw ring), the rounding pass, the mbarriers and their phases,
    [fence.proxy.async], [wgmma.fence], [wgmma.commit_group],
    [wgmma.wait_group], the named barriers and register reallocation are
    printer details outside the proofs, as the machine states. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm SplitTf32Gemm WgmmaTf32Contraction
  WgmmaSplitTf32Contraction WgmmaExpandedTf32Contraction WgmmaWideContraction.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaTf32Output WgmmaGemmPlan WgmmaSplitOutput.
From Kcert.Analyses.numerics Require Import WgmmaGemmNumerics.
Import ListNotations.
Open Scope nat_scope.

(** ** The two kernels *)
Inductive ww_kind := WwSingle | WwSplit | WwNarrow.
Definition ww_single_kind (narrow:bool) := if narrow then WwNarrow else WwSingle.
Definition ww_tile_n kind := match kind with WwSingle=>256 | WwSplit=>192 | WwNarrow=>128 end.
(** Source K positions of one operand stage. *)
Definition ww_chunk kind := match kind with WwSplit=>16 | _=>32 end.
(** Machine steps of one stage: 4 single steps, or 6 steps of the expanded split instance. *)
Definition ww_chunk_steps kind := match kind with WwSplit=>6 | _=>4 end.
Definition ww_stages kind := match kind with WwSplit=>3 | _=>2 end.
Definition ww_a_bytes : Z := 16384.
Definition ww_stage_bytes kind : Z := (ww_a_bytes+128*Z.of_nat (ww_tile_n kind))%Z.
Definition ww_ring_bytes kind : Z := (Z.of_nat (ww_stages kind)*ww_stage_bytes kind)%Z.

(** ** The machine instance of a caller
    K is padded in front to a multiple of 32, as for the [64 x 128] kernels
    ([wgg_depth]); [wgg_a] and [wgg_b] are the operand words. *)
Definition ww_shape kind (gs:gt_shape) (rows kact:nat) : wg_shape :=
  {|wg_rows:=rows;wg_cols:=gt_columns gs;wg_depth:=wgg_depth kact;wg_tile_n:=ww_tile_n kind|}.
(** The instance the plan indexes: the expanded instance for split. *)
Definition ww_instance kind s := match kind with WwSplit=>wsp_shape s | _=>s end.
Definition ww_tile_chunks kind s := wg_steps (ww_instance kind s)/ww_chunk_steps kind.

(** ** Tiles, halves and stages *)
Definition ww_row_tile s tile := tile/wg_col_tiles s.
Definition ww_half s tile := ww_row_tile s tile mod 2.
Definition ww_tile_block s tile := (ww_row_tile s tile/2)*wg_col_tiles s+tile mod wg_col_tiles s.
Definition ww_tile_count s grid tile := ww_tile_block s tile/grid.
Definition ww_stage kind s grid tile st :=
  (ww_tile_count s grid tile*ww_tile_chunks kind s+st/ww_chunk_steps kind) mod ww_stages kind.
Definition ww_a_slice kind st := match kind with WwSplit=>wsp_a_slice (st mod 6) | _=>st mod 4 end.
Definition ww_b_slice kind st := match kind with WwSplit=>wsp_b_slice (st mod 6) | _=>st mod 4 end.

(** ** Descriptors and the plan *)
Definition ww_stage_base kind base stage : Z := (base+Z.of_nat stage*ww_stage_bytes kind)%Z.
Definition ww_a_descriptor kind s grid (base:Z) tile st : wg_descriptor :=
  {|wg_start:=((ww_stage_base kind base (ww_stage kind s grid tile st)+8192*Z.of_nat (ww_half s tile)+
      32*Z.of_nat (ww_a_slice kind st))/16)%Z;
    wg_leading:=1;wg_stride:=64;wg_base_offset:=0;wg_swizzle_mode:=WgSwizzle128|}.
Definition ww_b_descriptor kind s grid (base:Z) tile st : wg_descriptor :=
  {|wg_start:=((ww_stage_base kind base (ww_stage kind s grid tile st)+ww_a_bytes+
      32*Z.of_nat (ww_b_slice kind st))/16)%Z;
    wg_leading:=1;wg_stride:=64;wg_base_offset:=0;wg_swizzle_mode:=WgSwizzle128|}.
Definition ww_plan kind s grid (base:Z) : wg_plan :=
  {|wg_plan_a:=ww_a_descriptor kind s grid base;wg_plan_b:=ww_b_descriptor kind s grid base|}.
(** A base the plan accepts: aligned to the swizzle atom, with the ring inside the 18-bit window. *)
Definition ww_base_validb kind (base:Z) :=
  (0<=?base)%Z && (base mod 1024=?0)%Z && (base+ww_ring_bytes kind<=?2^18)%Z.

(** ** The words the rounding pass stores
    Element [(r, kk)] of the A block tile ([r < 128], [kk < 32] its position in
    the stage row) and element [(n, kk)] of the B tile ([n < NT]) of stage
    [stage], as workgroup word indices from [base]. For split, source
    position [p < 16] of the chunk has its hi word at [kk = 16*(p/8) + p mod 8]
    and its lo word at [kk + 8]. *)
Definition ww_stage_words kind (stage:nat) : Z := (Z.of_nat stage*(ww_stage_bytes kind/4))%Z.
Definition ww_a_word_index kind stage (r kk:nat) : Z :=
  (ww_stage_words kind stage+wgg_swizzle_word (Z.of_nat ((r/8)*256+(r mod 8)*32+kk)))%Z.
Definition ww_b_word_index kind stage (n kk:nat) : Z :=
  (ww_stage_words kind stage+4096+wgg_swizzle_word (Z.of_nat ((n/8)*256+(n mod 8)*32+kk)))%Z.
Definition ww_split_position (p lo:nat) := 16*(p/8)+8*lo+p mod 8.

(** ** The constants of the two kinds *)
Lemma ww_stage_bytes_values : ww_stage_bytes WwSingle=49152%Z /\ ww_stage_bytes WwSplit=40960%Z /\ ww_stage_bytes WwNarrow=32768%Z.
Proof. repeat split;reflexivity. Qed.
Lemma ww_ring_bytes_values : ww_ring_bytes WwSingle=98304%Z /\ ww_ring_bytes WwSplit=122880%Z /\ ww_ring_bytes WwNarrow=65536%Z.
Proof. repeat split;reflexivity. Qed.
Lemma ww_tile_n_valid : forall kind,wg_tile_n_validb (ww_tile_n kind)=true.
Proof. intros [ | | ];reflexivity. Qed.
Lemma ww_stage_bound : forall kind s grid tile st,ww_stage kind s grid tile st<ww_stages kind.
Proof. intros [ | | ] s grid tile st;unfold ww_stage;apply Nat.mod_upper_bound;cbn;lia. Qed.
Lemma ww_half_bound : forall s tile,ww_half s tile<2.
Proof. intros;unfold ww_half;apply Nat.mod_upper_bound;lia. Qed.
Lemma ww_a_slice_bound : forall kind st,ww_a_slice kind st<4.
Proof.
  intros [ | | ] st;unfold ww_a_slice;try (apply Nat.mod_upper_bound;lia).
  unfold wsp_a_slice;pose proof (Nat.mod_upper_bound (st mod 6/3) 2 ltac:(lia));destruct (Nat.eqb _ 0);lia.
Qed.
Lemma ww_b_slice_bound : forall kind st,ww_b_slice kind st<4.
Proof.
  intros [ | | ] st;unfold ww_b_slice;try (apply Nat.mod_upper_bound;lia).
  unfold wsp_b_slice;pose proof (Nat.mod_upper_bound (st mod 6/3) 2 ltac:(lia));destruct (Nat.eqb _ 1);lia.
Qed.
(** A stage starts on a swizzle atom. *)
Lemma ww_stage_base_atom : forall kind base stage,(0<=base)%Z -> (base mod 1024=0)%Z ->
  (0<=ww_stage_base kind base stage)%Z /\ ww_stage_base kind base stage=(1024*(base/1024+Z.of_nat stage*(ww_stage_bytes kind/1024)))%Z.
Proof.
  intros kind base stage B0 B;pose proof (wgg_atom_base base B);unfold ww_stage_base.
  destruct ww_stage_bytes_values as [S1 [S2 S3]];destruct kind;[rewrite S1|rewrite S2|rewrite S3];
    change (49152/1024)%Z with 48%Z;change (40960/1024)%Z with 40%Z;change (32768/1024)%Z with 32%Z;lia.
Qed.

(** ** Validity of the plan *)
Lemma ww_unpack_base : forall kind base,ww_base_validb kind base=true ->
  (0<=base)%Z /\ (base mod 1024=0)%Z /\ (base+ww_ring_bytes kind<=2^18)%Z.
Proof.
  intros kind base V;unfold ww_base_validb in V;repeat rewrite Bool.andb_true_iff in V.
  destruct V as [[B0 B1024] Bw];apply Z.leb_le in B0,Bw;apply Z.eqb_eq in B1024;auto.
Qed.
Lemma ww_a_valid_at : forall kind base stage h q,ww_base_validb kind base=true ->
  stage<ww_stages kind -> h<2 -> q<4 ->
  wg_descriptor_validb {|wg_start:=((ww_stage_base kind base stage+8192*Z.of_nat h+32*Z.of_nat q)/16)%Z;
    wg_leading:=1;wg_stride:=64;wg_base_offset:=0;wg_swizzle_mode:=WgSwizzle128|} 64=true.
Proof.
  intros kind base stage h q V Sg H Q;destruct (ww_unpack_base kind base V) as [B0 [B Bw]].
  destruct (ww_stage_base_atom kind base stage B0 B) as [_ Eb].
  pose proof (Z.div_pos base 1024 ltac:(lia) ltac:(lia)).
  pose proof (wgg_atom_base base B);change (2^18)%Z with 262144%Z in Bw|-*;rewrite Eb.
  destruct ww_stage_bytes_values as [S1 [S2 S3]];destruct ww_ring_bytes_values as [R1 [R2 R3]].
  apply (wgg_swizzled_valid (base/1024+Z.of_nat stage*(ww_stage_bytes kind/1024)+8*Z.of_nat h) (Z.of_nat q));
    destruct kind;cbn [ww_stages] in Sg;
    rewrite ?S1,?S2,?S3,?R1,?R2,?R3 in *;change (49152/1024)%Z with 48%Z in *;change (40960/1024)%Z with 40%Z in *;change (32768/1024)%Z with 32%Z in *;
    try (change (Z.of_nat 64) with 64%Z);try lia;try reflexivity;f_equal;lia.
Qed.
Lemma ww_b_valid_at : forall kind base stage q,ww_base_validb kind base=true ->
  stage<ww_stages kind -> q<4 ->
  wg_descriptor_validb {|wg_start:=((ww_stage_base kind base stage+ww_a_bytes+32*Z.of_nat q)/16)%Z;
    wg_leading:=1;wg_stride:=64;wg_base_offset:=0;wg_swizzle_mode:=WgSwizzle128|} (ww_tile_n kind)=true.
Proof.
  intros kind base stage q V Sg Q;destruct (ww_unpack_base kind base V) as [B0 [B Bw]].
  destruct (ww_stage_base_atom kind base stage B0 B) as [_ Eb].
  pose proof (Z.div_pos base 1024 ltac:(lia) ltac:(lia)).
  pose proof (wgg_atom_base base B);change (2^18)%Z with 262144%Z in Bw|-*;rewrite Eb.
  destruct ww_stage_bytes_values as [S1 [S2 S3]];destruct ww_ring_bytes_values as [R1 [R2 R3]].
  apply (wgg_swizzled_valid (base/1024+Z.of_nat stage*(ww_stage_bytes kind/1024)+16) (Z.of_nat q));
    destruct kind;cbn [ww_stages ww_tile_n] in *;unfold ww_a_bytes;
    rewrite ?S1,?S2,?S3,?R1,?R2,?R3 in *;change (49152/1024)%Z with 48%Z in *;change (40960/1024)%Z with 40%Z in *;change (32768/1024)%Z with 32%Z in *;
    try (change (Z.of_nat 256) with 256%Z);try (change (Z.of_nat 192) with 192%Z);try lia;try reflexivity;f_equal;lia.
Qed.
Theorem ww_a_descriptor_valid : forall kind s grid base tile st,ww_base_validb kind base=true ->
  wg_descriptor_validb (ww_a_descriptor kind s grid base tile st) 64=true.
Proof.
  intros;apply ww_a_valid_at;[assumption|apply ww_stage_bound|apply ww_half_bound|apply ww_a_slice_bound].
Qed.
Theorem ww_b_descriptor_valid : forall kind s grid base tile st,ww_base_validb kind base=true ->
  wg_descriptor_validb (ww_b_descriptor kind s grid base tile st) (ww_tile_n kind)=true.
Proof. intros;apply ww_b_valid_at;[assumption|apply ww_stage_bound|apply ww_b_slice_bound]. Qed.
Lemma ww_instance_tile_n : forall kind gs rows kact,wg_tile_n (ww_instance kind (ww_shape kind gs rows kact))=ww_tile_n kind.
Proof. intros [ | | ];reflexivity. Qed.
(** The descriptors of the plan are valid for every tile, for both kinds. *)
Theorem ww_plan_valid : forall kind gs rows kact grid base tile,ww_base_validb kind base=true ->
  wg_plan_validb (ww_instance kind (ww_shape kind gs rows kact)) (ww_plan kind (ww_shape kind gs rows kact) grid base) tile=true.
Proof.
  intros kind gs rows kact grid base tile Valid;unfold wg_plan_validb;apply forallb_forall;intros st _.
  rewrite ww_instance_tile_n;cbn [ww_plan wg_plan_a wg_plan_b].
  rewrite ww_a_descriptor_valid,ww_b_descriptor_valid by exact Valid;reflexivity.
Qed.
(** Every tile has a staged image for each of its steps. *)
Theorem ww_staging_exists : forall narrow gs rows kact grid base a b tile,ww_base_validb (ww_single_kind narrow) base=true ->
  exists image_a image_b,wg_staged (ww_shape (ww_single_kind narrow) gs rows kact)
    (ww_plan (ww_single_kind narrow) (ww_shape (ww_single_kind narrow) gs rows kact) grid base) a b tile image_a image_b.
Proof.
  intros narrow gs rows kact grid base a b tile Valid.
  apply wg_staging_exists.
  destruct narrow;[exact (ww_plan_valid WwNarrow gs rows kact grid base tile Valid)|exact (ww_plan_valid WwSingle gs rows kact grid base tile Valid)].
Qed.
(** For any expanded words (#798), and for the split words. *)
Theorem wxw_staging_exists : forall gs rows kact grid base xa xb tile,ww_base_validb WwSplit base=true ->
  exists image_a image_b,wg_staged (wsp_shape (ww_shape WwSplit gs rows kact))
    (ww_plan WwSplit (ww_shape WwSplit gs rows kact) grid base)
    (wx_a (ww_shape WwSplit gs rows kact) xa) (wx_b (ww_shape WwSplit gs rows kact) xb) tile image_a image_b.
Proof. intros;apply wg_staging_exists,(ww_plan_valid WwSplit);assumption. Qed.
Theorem wws_staging_exists : forall gs rows kact grid base a b tile,ww_base_validb WwSplit base=true ->
  exists image_a image_b,wg_staged (wsp_shape (ww_shape WwSplit gs rows kact))
    (ww_plan WwSplit (ww_shape WwSplit gs rows kact) grid base)
    (wsp_a (ww_shape WwSplit gs rows kact) a) (wsp_b (ww_shape WwSplit gs rows kact) b) tile image_a image_b.
Proof. intros;apply wg_staging_exists,(ww_plan_valid WwSplit);assumption. Qed.
(** The wide split machine is the wide expanded machine at the split words (#798). *)
Theorem wws_run_expanded : forall native s plan grid a b actions start final,
  wws_run native s plan grid a b actions start final -> wxw_run native s plan grid (wsp_xa s a) (wsp_xb s b) actions start final.
Proof.
  intros native s plan grid a b actions start final Run;induction Run as [state|action actions state middle final Step Rest IH].
  - constructor.
  - destruct Step as [unit state image_a image_b value Unit tile Block Tile Staged Values].
    econstructor;[|exact IH];econstructor;eassumption.
Qed.

(** ** The element addresses of a step are the printed word indices
    The swizzle of a 256-row operand: rows [128 + r] are the rows [r] of a
    second 128-row tile 16384 bytes (4096 words) further. *)
Lemma ww_swizzle_word_shift : forall w,(0<=w<4096)%Z -> wgg_swizzle_word (4096+w)=(4096+wgg_swizzle_word w)%Z.
Proof.
  intros w W;unfold wgg_swizzle_word.
  assert (D:(((4096+w)/32) mod 8=(w/32) mod 8)%Z).
  { replace (4096+w)%Z with (w+128*32)%Z by lia;rewrite Z.div_add by lia.
    replace (w/32+128)%Z with (w/32+16*8)%Z by lia;apply Z.mod_add;lia. }
  rewrite D;pose proof (Z.mod_pos_bound (w/32) 8 ltac:(lia)).
  pose proof (wgg_lxor_low 1%Z w (((w/32) mod 8)*4)%Z 12%Z ltac:(lia) ltac:(lia)
    ltac:(change (2^12)%Z with 4096%Z;lia) ltac:(change (2^12)%Z with 4096%Z;lia)) as E.
  change (1*2^12)%Z with 4096%Z in E;exact E.
Qed.
Lemma ww_swizzle_offset : forall r q k,r<256 -> q<4 -> k<8 ->
  wg_xor_swizzle 3 (32*Z.of_nat q+Z.of_nat (r/8)*(16*64)+Z.of_nat (r mod 8)*128+4*Z.of_nat k)=
  (4*wgg_swizzle_word (Z.of_nat ((r/8)*256+(r mod 8)*32+(8*q+k))))%Z.
Proof.
  intros r q k R Q K;destruct (Nat.lt_ge_cases r 128) as [Lo|Hi];[apply wgg_swizzle_offset;assumption|].
  set (r':=r-128);assert (Er:r=r'+16*8) by (unfold r';lia);assert (R':r'<128) by (unfold r';lia).
  assert (D8:r/8=16+r'/8) by (rewrite Er,Nat.div_add by lia;lia).
  assert (M8:r mod 8=r' mod 8) by (rewrite Er;apply Nat.Div0.mod_add).
  rewrite D8,M8.
  replace (32*Z.of_nat q+Z.of_nat (16+r'/8)*(16*64)+Z.of_nat (r' mod 8)*128+4*Z.of_nat k)%Z
    with (16384+(32*Z.of_nat q+Z.of_nat (r'/8)*(16*64)+Z.of_nat (r' mod 8)*128+4*Z.of_nat k))%Z by lia.
  rewrite wgg_swizzle_base by (try reflexivity;lia).
  rewrite wgg_swizzle_offset by assumption.
  pose proof (Nat.mod_upper_bound r' 8 ltac:(lia)).
  assert (r'/8<16) by (apply Nat.Div0.div_lt_upper_bound;lia).
  replace (Z.of_nat ((16+r'/8)*256+r' mod 8*32+(8*q+k))) with (4096+Z.of_nat (r'/8*256+r' mod 8*32+(8*q+k)))%Z by lia.
  rewrite ww_swizzle_word_shift by lia;lia.
Qed.
Lemma ww_stage_words_bytes : forall kind stage,(4*ww_stage_words kind stage=Z.of_nat stage*ww_stage_bytes kind)%Z.
Proof.
  intros kind stage;unfold ww_stage_words;destruct ww_stage_bytes_values as [S1 [S2 S3]];
    destruct kind;[rewrite S1|rewrite S2|rewrite S3];change (49152/4)%Z with 12288%Z;change (40960/4)%Z with 10240%Z;change (32768/4)%Z with 8192%Z;lia.
Qed.
Lemma ww_exact_start : forall x q,(x mod 16=0)%Z -> (16*((x+32*q)/16)=x+32*q)%Z /\ ((x+32*q)/16=x/16+2*q)%Z.
Proof.
  intros x q M;pose proof (Z.div_mod x 16 ltac:(lia)) as E;rewrite M,Z.add_0_r in E.
  replace (x+32*q)%Z with ((x/16+2*q)*16)%Z by lia;rewrite Z.div_mul by lia;lia.
Qed.
Lemma ww_atom_mod16 : forall y,(y mod 1024=0)%Z -> (y mod 16=0)%Z.
Proof.
  intros y M;pose proof (Z.div_mod y 1024 ltac:(lia)) as E;rewrite M,Z.add_0_r in E.
  rewrite E;replace (1024*(y/1024))%Z with ((64*(y/1024))*16)%Z by lia;apply Z.mod_mul;lia.
Qed.
Lemma ww_row_split : forall h m,m<64 -> (64*h+m)/8=8*h+m/8 /\ (64*h+m) mod 8=m mod 8.
Proof.
  intros h m M;replace (64*h+m) with (m+(8*h)*8) by lia;rewrite Nat.div_add,Nat.Div0.mod_add by lia;split;lia.
Qed.
Lemma ww_a_address_at : forall kind base stage h q m k,(0<=base)%Z -> (base mod 1024=0)%Z ->
  h<2 -> q<4 -> m<64 -> k<8 ->
  wg_k_address {|wg_start:=((ww_stage_base kind base stage+8192*Z.of_nat h+32*Z.of_nat q)/16)%Z;
    wg_leading:=1;wg_stride:=64;wg_base_offset:=0;wg_swizzle_mode:=WgSwizzle128|} m k=
  (base+4*ww_a_word_index kind stage (64*h+m) (8*q+k))%Z.
Proof.
  intros kind base stage h q m k B0 B H Q M K;unfold wg_k_address,wg_linear_address;
    cbn [wg_start wg_leading wg_stride wg_swizzle_mode wg_swizzle_bits];change (wg_swizzle_width WgSwizzle128) with 128%Z.
  destruct (ww_stage_base_atom kind base stage B0 B) as [Sb0 Eb];set (sb:=ww_stage_base kind base stage) in *.
  assert (Sb:(sb mod 1024=0)%Z) by (rewrite Eb,Z.mul_comm;apply Z.mod_mul;lia).
  assert (X:((sb+8192*Z.of_nat h) mod 16=0)%Z).
  { apply ww_atom_mod16;replace (sb+8192*Z.of_nat h)%Z with (sb+(8*Z.of_nat h)*1024)%Z by lia;rewrite Z.mod_add by lia;exact Sb. }
  destruct (ww_exact_start _ (Z.of_nat q) X) as [Se _];rewrite Se.
  destruct (ww_row_split h m M) as [D8 M8].
  replace (sb+8192*Z.of_nat h+32*Z.of_nat q+Z.of_nat (m/8)*(16*64)+Z.of_nat (m mod 8)*128+4*Z.of_nat k)%Z
    with (sb+(32*Z.of_nat q+Z.of_nat ((64*h+m)/8)*(16*64)+Z.of_nat ((64*h+m) mod 8)*128+4*Z.of_nat k))%Z
    by (rewrite D8,M8;lia).
  rewrite wgg_swizzle_base by (try assumption;lia).
  rewrite ww_swizzle_offset by lia;unfold ww_a_word_index.
  pose proof (ww_stage_words_bytes kind stage);unfold sb,ww_stage_base;lia.
Qed.
Lemma ww_b_address_at : forall kind base stage q n k,(0<=base)%Z -> (base mod 1024=0)%Z ->
  q<4 -> n<ww_tile_n kind -> k<8 ->
  wg_k_address {|wg_start:=((ww_stage_base kind base stage+ww_a_bytes+32*Z.of_nat q)/16)%Z;
    wg_leading:=1;wg_stride:=64;wg_base_offset:=0;wg_swizzle_mode:=WgSwizzle128|} n k=
  (base+4*ww_b_word_index kind stage n (8*q+k))%Z.
Proof.
  intros kind base stage q n k B0 B Q Nn K;unfold wg_k_address,wg_linear_address;
    cbn [wg_start wg_leading wg_stride wg_swizzle_mode wg_swizzle_bits];change (wg_swizzle_width WgSwizzle128) with 128%Z.
  assert (Nt:n<256) by (destruct kind;cbn in Nn;lia).
  destruct (ww_stage_base_atom kind base stage B0 B) as [Sb0 Eb];set (sb:=ww_stage_base kind base stage) in *.
  unfold ww_a_bytes.
  assert (Sb:((sb+16384) mod 1024=0)%Z)
    by (rewrite Eb;replace (1024*(base/1024+Z.of_nat stage*(ww_stage_bytes kind/1024))+16384)%Z
          with ((base/1024+Z.of_nat stage*(ww_stage_bytes kind/1024)+16)*1024)%Z by lia;apply Z.mod_mul;lia).
  destruct (ww_exact_start _ (Z.of_nat q) (ww_atom_mod16 _ Sb)) as [Se _];rewrite Se.
  replace (sb+16384+32*Z.of_nat q+Z.of_nat (n/8)*(16*64)+Z.of_nat (n mod 8)*128+4*Z.of_nat k)%Z
    with (sb+16384+(32*Z.of_nat q+Z.of_nat (n/8)*(16*64)+Z.of_nat (n mod 8)*128+4*Z.of_nat k))%Z by lia.
  rewrite wgg_swizzle_base by (try assumption;lia).
  rewrite ww_swizzle_offset by lia;unfold ww_b_word_index.
  pose proof (ww_stage_words_bytes kind stage);unfold sb,ww_stage_base;lia.
Qed.
(** Element [(m, k)] of the A operand of a step is the word of row [64*half + m]
    of the A block tile at K position [8*slice + k] of the step's stage; element
    [(n, k)] of the B operand is the word of row [n] of the B tile. For single
    TF32 the slice is [st mod 4] ([ww_a_slice WwSingle st] is [st mod 4] by
    definition); for split it is [wsp_a_slice (st mod 6)] (resp. [wsp_b_slice]). *)
Theorem ww_a_address : forall kind s grid base tile st m k,(0<=base)%Z -> (base mod 1024=0)%Z -> m<64 -> k<8 ->
  wg_k_address (ww_a_descriptor kind s grid base tile st) m k=
  (base+4*ww_a_word_index kind (ww_stage kind s grid tile st) (64*ww_half s tile+m) (8*ww_a_slice kind st+k))%Z.
Proof. intros;apply ww_a_address_at;try assumption;[apply ww_half_bound|apply ww_a_slice_bound]. Qed.
Theorem ww_b_address : forall kind s grid base tile st n k,(0<=base)%Z -> (base mod 1024=0)%Z ->
  n<ww_tile_n kind -> k<8 ->
  wg_k_address (ww_b_descriptor kind s grid base tile st) n k=
  (base+4*ww_b_word_index kind (ww_stage kind s grid tile st) n (8*ww_b_slice kind st+k))%Z.
Proof. intros;apply ww_b_address_at;try assumption;apply ww_b_slice_bound. Qed.
(** For split, the K position [8*slice + k] of a step is the hi or lo word of a
    source position of the chunk ([ww_split_position]): A reads the lo word for
    part 0, B for part 1, of position [8*((st mod 6)/3) + k]. *)
Theorem ww_split_a_position : forall st k,k<8 ->
  8*ww_a_slice WwSplit st+k=ww_split_position (8*((st mod 6)/3)+k) (if Nat.eqb ((st mod 6) mod 3) 0 then 1 else 0).
Proof.
  intros st k K;unfold ww_a_slice,wsp_a_slice,ww_split_position.
  pose proof (Nat.mod_upper_bound st 6 ltac:(lia)).
  assert (Hh:(st mod 6)/3<2) by (apply Nat.Div0.div_lt_upper_bound;lia).
  rewrite (Nat.mod_small ((st mod 6)/3) 2 Hh).
  replace (8*((st mod 6)/3)+k) with (k+((st mod 6)/3)*8) by lia;rewrite Nat.div_add,Nat.Div0.mod_add by lia.
  rewrite (Nat.div_small k 8 K),(Nat.mod_small k 8 K);destruct (Nat.eqb _ 0);lia.
Qed.
Theorem ww_split_b_position : forall st k,k<8 ->
  8*ww_b_slice WwSplit st+k=ww_split_position (8*((st mod 6)/3)+k) (if Nat.eqb ((st mod 6) mod 3) 1 then 1 else 0).
Proof.
  intros st k K;unfold ww_b_slice,wsp_b_slice,ww_split_position.
  pose proof (Nat.mod_upper_bound st 6 ltac:(lia)).
  assert (Hh:(st mod 6)/3<2) by (apply Nat.Div0.div_lt_upper_bound;lia).
  rewrite (Nat.mod_small ((st mod 6)/3) 2 Hh).
  replace (8*((st mod 6)/3)+k) with (k+((st mod 6)/3)*8) by lia;rewrite Nat.div_add,Nat.Div0.mod_add by lia.
  rewrite (Nat.div_small k 8 K),(Nat.mod_small k 8 K);destruct (Nat.eqb _ 1);lia.
Qed.

(** ** The vector words of the single kernel's rounding pass (P2)
    The 128-byte swizzle only permutes 16-byte chunks: the four words of a 4-aligned K group [4c .. 4c+3] of a stage
    row are consecutive stage words, starting on 16 bytes, at chunk [c XOR (row mod 8)]. The printer moves such a group
    with one 16-byte load and store ([ww_a_vector_index], [ww_b_vector_index]). *)
Lemma ww_swizzle_atom_split : forall H L,(0<=H)%Z -> (0<=L<256)%Z ->
  wgg_swizzle_word (H*256+L)=(H*256+Z.lxor L ((L/32)*4))%Z.
Proof.
  intros H L HH HL;unfold wgg_swizzle_word.
  assert (D:(((H*256+L)/32) mod 8=L/32)%Z).
  { replace (H*256+L)%Z with (L+(H*8)*32)%Z by lia;rewrite Z.div_add by lia.
    replace (L/32+H*8)%Z with (L/32+H*8)%Z by lia;rewrite Z.mod_add by lia;apply Z.mod_small;
    split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]. }
  rewrite D;assert (Hm:(0<=(L/32)*4<2^8)%Z) by (split;[apply Z.mul_nonneg_nonneg;[apply Z.div_pos;lia|lia]|];
    change (2^8)%Z with 256%Z;pose proof (Z.div_lt_upper_bound L 32 8 ltac:(lia) ltac:(lia));lia).
  pose proof (wgg_lxor_low H L ((L/32)*4)%Z 8%Z ltac:(lia) HH ltac:(change (2^8)%Z with 256%Z;lia) Hm) as E.
  change (2^8)%Z with 256%Z in E;exact E.
Qed.
Definition ww_group_checkb :=
  forallb (fun l=>let L:=(4*Z.of_nat l)%Z in forallb (fun u=>let u:=Z.of_nat u in
    Z.eqb (Z.lxor (L+u) (((L+u)/32)*4)) (Z.lxor L ((L/32)*4)+u) && Z.eqb (Z.lxor L ((L/32)*4) mod 4) 0)
    (seq 0 4)) (seq 0 64).
Lemma ww_group_check : ww_group_checkb=true.
Proof. vm_compute;reflexivity. Qed.
Lemma ww_swizzle_group : forall w u,(0<=w)%Z -> (w mod 4=0)%Z -> (0<=u<4)%Z ->
  wgg_swizzle_word (w+u)=(wgg_swizzle_word w+u)%Z /\ (wgg_swizzle_word w mod 4=0)%Z.
Proof.
  intros w u W W4 U.
  set (H:=(w/256)%Z);set (L:=(w mod 256)%Z).
  assert (EW:w=(H*256+L)%Z) by (unfold H,L;pose proof (Z.div_mod w 256 ltac:(lia));lia).
  assert (HL:(0<=H)%Z) by (apply Z.div_pos;lia).
  assert (L0:(0<=L<256)%Z) by (apply Z.mod_pos_bound;lia).
  clearbody H L.
  assert (L4:(L mod 4=0)%Z).
  { destruct (Z.mod_divide w 4 ltac:(lia)) as [Hd _];destruct (Hd W4) as [k Hk].
    replace L with ((k-64*H)*4)%Z by lia;apply Z.mod_mul;lia. }
  assert (Lu:(0<=L+u<256)%Z).
  { destruct (Z.mod_divide L 4 ltac:(lia)) as [Hd _];destruct (Hd L4) as [k2 Hk2];lia. }
  pose proof ww_group_check as C;unfold ww_group_checkb in C;rewrite forallb_forall in C.
  assert (Cl:=C (Z.to_nat (L/4)) ltac:(apply in_seq;split;[lia|];pose proof (Z.div_lt_upper_bound L 4 64 ltac:(lia) ltac:(lia));lia)).
  rewrite forallb_forall in Cl;assert (Cu:=Cl (Z.to_nat u) ltac:(apply in_seq;lia)).
  rewrite Z2Nat.id in Cu by (apply Z.div_pos;lia);rewrite Z2Nat.id in Cu by lia.
  replace (4*(L/4))%Z with L in Cu by (pose proof (Z.div_mod L 4 ltac:(lia));lia).
  apply Bool.andb_true_iff in Cu as [Cu1 Cu2];apply Z.eqb_eq in Cu1,Cu2.
  rewrite EW;replace (H*256+L+u)%Z with (H*256+(L+u))%Z by lia.
  rewrite (ww_swizzle_atom_split H L HL L0),(ww_swizzle_atom_split H (L+u) HL Lu).
  split;[rewrite Cu1;lia|].
  replace ((H*256+Z.lxor L ((L/32)*4)) mod 4)%Z with ((Z.lxor L ((L/32)*4)) mod 4)%Z by
    (rewrite Z.add_comm;replace (H*256)%Z with ((64*H)*4)%Z by lia;rewrite Z.mod_add by lia;reflexivity).
  exact Cu2.
Qed.
Definition ww_vector_checkb :=
  forallb (fun rm=>forallb (fun c=>
    Z.eqb (Z.lxor (Z.of_nat (rm*32+4*c)) ((Z.of_nat (rm*32+4*c)/32)*4)) (Z.of_nat (rm*32+4*Nat.lxor c rm)))
    (seq 0 8)) (seq 0 8).
Lemma ww_vector_check : ww_vector_checkb=true.
Proof. vm_compute;reflexivity. Qed.
Lemma ww_swizzle_vector : forall H rm c,0<=H -> rm<8 -> c<8 ->
  wgg_swizzle_word (Z.of_nat (H*256+rm*32+4*c))=Z.of_nat (H*256+rm*32+4*Nat.lxor c rm).
Proof.
  intros H rm c HH Rm C.
  pose proof ww_vector_check as V;unfold ww_vector_checkb in V;rewrite forallb_forall in V.
  assert (V1:=V rm ltac:(apply in_seq;lia));rewrite forallb_forall in V1;assert (V2:=V1 c ltac:(apply in_seq;lia)).
  apply Z.eqb_eq in V2.
  assert (Lb:(0<=Z.of_nat (rm*32+4*c)<256)%Z) by lia.
  replace (Z.of_nat (H*256+rm*32+4*c)) with (Z.of_nat H*256+Z.of_nat (rm*32+4*c))%Z by lia.
  rewrite (ww_swizzle_atom_split (Z.of_nat H) _ ltac:(lia) Lb),V2;lia.
Qed.
Lemma ww_stage_words_mod4 : forall kind stage,(ww_stage_words kind stage mod 4=0)%Z.
Proof.
  intros kind stage;unfold ww_stage_words;destruct ww_stage_bytes_values as [S1 [S2 S3]];destruct kind;[rewrite S1|rewrite S2|rewrite S3];
    [change (49152/4)%Z with (3072*4)%Z|change (40960/4)%Z with (2560*4)%Z|change (32768/4)%Z with (2048*4)%Z];
    rewrite Z.mul_assoc;apply Z.mod_mul;lia.
Qed.
(** The A words of the K group [4c .. 4c+3] of row [r] are the 4 consecutive words from [ww_a_vector_index], which
    is 4-aligned. *)
Definition ww_a_vector_index kind stage r c : Z :=
  (ww_stage_words kind stage+Z.of_nat ((r/8)*256+(r mod 8)*32+4*Nat.lxor c (r mod 8)))%Z.
Definition ww_b_vector_index kind stage n c : Z :=
  (ww_stage_words kind stage+4096+Z.of_nat ((n/8)*256+(n mod 8)*32+4*Nat.lxor c (n mod 8)))%Z.
Lemma ww_mod4_nat : forall a b c:nat,(Z.of_nat (a*256+b*32+4*c) mod 4=0)%Z.
Proof.
  intros a b c;replace (a*256+b*32+4*c) with (4*(a*64+b*8+c)) by lia;rewrite Nat2Z.inj_mul;
    change (Z.of_nat 4) with 4%Z;rewrite Z.mul_comm;apply Z.mod_mul;lia.
Qed.
Lemma ww_vector_mod4 : forall a b c,b<8 -> c<8 -> (Z.of_nat (a*256+b*32+4*Nat.lxor c b) mod 4=0)%Z.
Proof. intros;apply ww_mod4_nat. Qed.
Theorem ww_a_word_group : forall kind stage r c u,c<8 -> u<4 ->
  ww_a_word_index kind stage r (4*c+u)=(ww_a_vector_index kind stage r c+Z.of_nat u)%Z /\
  (ww_a_vector_index kind stage r c mod 4=0)%Z.
Proof.
  intros kind stage r c u C U;unfold ww_a_word_index,ww_a_vector_index.
  assert (Rm:r mod 8<8) by (apply Nat.mod_upper_bound;lia).
  assert (Eq:Z.of_nat (r/8*256+r mod 8*32+(4*c+u))=(Z.of_nat (r/8*256+r mod 8*32+4*c)+Z.of_nat u)%Z) by lia.
  assert (Vn:wgg_swizzle_word (Z.of_nat (r/8*256+r mod 8*32+4*c))=Z.of_nat (r/8*256+r mod 8*32+4*Nat.lxor c (r mod 8)))
    by (apply ww_swizzle_vector;lia).
  pose proof (ww_mod4_nat (r/8) (r mod 8) c) as M4.
  pose proof (ww_swizzle_group (Z.of_nat (r/8*256+r mod 8*32+4*c)) (Z.of_nat u) ltac:(lia) M4 ltac:(lia)) as [G1 G2].
  pose proof (ww_stage_words_mod4 kind stage) as S.
  rewrite Eq,G1,Vn in *;split;[lia|].
  rewrite Z.add_mod by lia;rewrite S,G2;reflexivity.
Qed.
Theorem ww_b_word_group : forall kind stage n c u,c<8 -> u<4 ->
  ww_b_word_index kind stage n (4*c+u)=(ww_b_vector_index kind stage n c+Z.of_nat u)%Z /\
  (ww_b_vector_index kind stage n c mod 4=0)%Z.
Proof.
  intros kind stage n c u C U;unfold ww_b_word_index,ww_b_vector_index.
  assert (Rm:n mod 8<8) by (apply Nat.mod_upper_bound;lia).
  assert (Eq:Z.of_nat (n/8*256+n mod 8*32+(4*c+u))=(Z.of_nat (n/8*256+n mod 8*32+4*c)+Z.of_nat u)%Z) by lia.
  assert (Vn:wgg_swizzle_word (Z.of_nat (n/8*256+n mod 8*32+4*c))=Z.of_nat (n/8*256+n mod 8*32+4*Nat.lxor c (n mod 8)))
    by (apply ww_swizzle_vector;lia).
  pose proof (ww_mod4_nat (n/8) (n mod 8) c) as M4.
  pose proof (ww_swizzle_group (Z.of_nat (n/8*256+n mod 8*32+4*c)) (Z.of_nat u) ltac:(lia) M4 ltac:(lia)) as [G1 G2].
  pose proof (ww_stage_words_mod4 kind stage) as S.
  rewrite Eq,G1,Vn in *;split;[lia|].
  match goal with |- ((_+_+?x) mod 4=0)%Z => assert (K:((4096+x) mod 4=0)%Z) by (rewrite Z.add_mod by lia;rewrite G2;reflexivity);
    rewrite <-Z.add_assoc;rewrite Z.add_mod by lia;rewrite S,K;reflexivity end.
Qed.

(** ** The printed descriptors
    The printer computes a descriptor at run time as the encoding of the
    slice descriptor ([wg_start = 2*slice], [ww_slice_descriptor]) plus
    [(stage_address + 8192*half) >> 4] (A) or [(stage_address + 16384) >> 4]
    (B), with [stage_address = ww_stage_base kind base stage]. *)
Definition ww_slice_descriptor (slice:nat) : wg_descriptor :=
  {|wg_start:=(2*Z.of_nat slice)%Z;wg_leading:=1;wg_stride:=64;wg_base_offset:=0;wg_swizzle_mode:=WgSwizzle128|}.
Lemma ww_stage_base_mod16 : forall kind base stage,(base mod 16=0)%Z -> (ww_stage_base kind base stage mod 16=0)%Z.
Proof.
  intros kind base stage B;unfold ww_stage_base;pose proof (Z.div_mod base 16 ltac:(lia)) as E;rewrite B,Z.add_0_r in E.
  destruct ww_stage_bytes_values as [S1 [S2 S3]];destruct kind;[rewrite S1|rewrite S2|rewrite S3];rewrite E;
    [replace (16*(base/16)+Z.of_nat stage*49152)%Z with ((base/16+Z.of_nat stage*3072)*16)%Z by lia
    |replace (16*(base/16)+Z.of_nat stage*40960)%Z with ((base/16+Z.of_nat stage*2560)*16)%Z by lia
    |replace (16*(base/16)+Z.of_nat stage*32768)%Z with ((base/16+Z.of_nat stage*2048)*16)%Z by lia];
    apply Z.mod_mul;lia.
Qed.
Theorem ww_a_encode : forall kind s grid base tile st,(base mod 16=0)%Z ->
  wg_descriptor_encode (ww_a_descriptor kind s grid base tile st)=
  (wg_descriptor_encode (ww_slice_descriptor (ww_a_slice kind st))+
   (ww_stage_base kind base (ww_stage kind s grid tile st)+8192*Z.of_nat (ww_half s tile))/16)%Z.
Proof.
  intros kind s grid base tile st B;unfold wg_descriptor_encode;
    cbn [ww_a_descriptor ww_slice_descriptor wg_start wg_leading wg_stride wg_base_offset wg_swizzle_mode].
  assert (X:((ww_stage_base kind base (ww_stage kind s grid tile st)+8192*Z.of_nat (ww_half s tile)) mod 16=0)%Z).
  { replace (8192*Z.of_nat (ww_half s tile))%Z with ((512*Z.of_nat (ww_half s tile))*16)%Z by lia.
    rewrite Z.mod_add by lia;apply ww_stage_base_mod16,B. }
  destruct (ww_exact_start _ (Z.of_nat (ww_a_slice kind st)) X) as [_ E];rewrite E;lia.
Qed.
Theorem ww_b_encode : forall kind s grid base tile st,(base mod 16=0)%Z ->
  wg_descriptor_encode (ww_b_descriptor kind s grid base tile st)=
  (wg_descriptor_encode (ww_slice_descriptor (ww_b_slice kind st))+
   (ww_stage_base kind base (ww_stage kind s grid tile st)+ww_a_bytes)/16)%Z.
Proof.
  intros kind s grid base tile st B;unfold wg_descriptor_encode;
    cbn [ww_b_descriptor ww_slice_descriptor wg_start wg_leading wg_stride wg_base_offset wg_swizzle_mode].
  assert (X:((ww_stage_base kind base (ww_stage kind s grid tile st)+ww_a_bytes) mod 16=0)%Z).
  { unfold ww_a_bytes;replace 16384%Z with (1024*16)%Z by reflexivity.
    rewrite Z.mod_add by lia;apply ww_stage_base_mod16,B. }
  destruct (ww_exact_start _ (Z.of_nat (ww_b_slice kind st)) X) as [_ E];rewrite E;lia.
Qed.

(** ** The shape of a caller *)
Theorem ww_shape_valid : forall narrow gs rows kact,0<rows -> 0<gt_columns gs -> kact<=wg_depth_limit ->
  wg_shape_validb (ww_shape (ww_single_kind narrow) gs rows kact)=true.
Proof.
  intros narrow gs rows kact R C K;pose proof (wgg_shape_valid gs rows kact R C K) as V.
  unfold wg_shape_validb in *;cbn [ww_shape wgg_shape wg_tile_n wg_depth wg_rows wg_cols] in *.
  rewrite (ww_tile_n_valid (ww_single_kind narrow));change (wg_tile_n_validb wgg_tile_n) with true in V;exact V.
Qed.
Theorem wws_shape_valid : forall gs rows kact,0<rows -> 0<gt_columns gs -> kact<=wsp_depth_limit ->
  wsp_shape_validb (ww_shape WwSplit gs rows kact)=true.
Proof.
  intros gs rows kact R C K;pose proof (wsg_shape_valid gs rows kact R C K) as V.
  unfold wsp_shape_validb in *;cbn [ww_shape wgg_shape wg_tile_n wg_depth wg_rows wg_cols] in *.
  rewrite (ww_tile_n_valid WwSplit);change (wg_tile_n_validb wgg_tile_n) with true in V;exact V.
Qed.

(** ** The caller instance
    The wide instances differ from [wgg_shape] only in the tile width, so the
    source chains, the exact dots and norms of the caller are those of
    analyses/wgmma/WgmmaGemmPlan.v and WgmmaSplitOutput.v; the guard of a wide
    split tile gives the split source guard of each of its active terms. *)
Theorem ww_source_value_chain : forall narrow gs A B kact rows row col,
  gt_arith gs=GtTf32 -> gt_batch_rows (gt_operands gs)=0 ->
  wg_source_value (ww_shape (ww_single_kind narrow) gs rows kact) (wgg_a gs A kact) (wgg_b gs B kact) row col=gt_chain gs A B kact row col.
Proof. intros narrow gs A B kact rows row col Arith Unbatched;exact (wgg_source_value_chain gs A B kact rows row col Arith Unbatched). Qed.
Theorem wws_source_value_chain : forall gs A B rows kact,
  gt_arith gs=GtSplitTf32 -> gt_batch_rows (gt_operands gs)=0 -> forall row col,
  wsp_source_value (ww_shape WwSplit gs rows kact) (wgg_a gs A kact) (wgg_b gs B kact) row col=gt_chain gs A B kact row col.
Proof. intros gs A B rows kact Split Unbatched row col;exact (wsg_source_value_chain gs A B rows kact Split Unbatched row col). Qed.
Theorem wws_ideal_identity : forall gs A B rows kact,gt_batch_rows (gt_operands gs)=0 -> forall row col,
  wg_ideal (wsp_shape (ww_shape WwSplit gs rows kact)) (wsp_a (ww_shape WwSplit gs rows kact) (wgg_a gs A kact))
    (wsp_b (ww_shape WwSplit gs rows kact) (wgg_b gs B kact)) row col=sg_ideal gs A B kact row col.
Proof. intros gs A B rows kact Unbatched row col;exact (wsg_ideal_identity gs A B rows kact Unbatched row col). Qed.
Theorem wws_norm_identity : forall gs A B rows kact,gt_batch_rows (gt_operands gs)=0 -> forall row col,
  wg_norm (wsp_shape (ww_shape WwSplit gs rows kact)) (wsp_a (ww_shape WwSplit gs rows kact) (wgg_a gs A kact))
    (wsp_b (ww_shape WwSplit gs rows kact) (wgg_b gs B kact)) row col=sg_norm gs A B kact row col.
Proof. intros gs A B rows kact Unbatched row col;exact (wsg_norm_identity gs A B rows kact Unbatched row col). Qed.
Lemma ww_depth_mod8 : forall kind gs rows kact,wg_depth (ww_shape kind gs rows kact) mod 8=0.
Proof. intros;exact (wgg_depth_mod8 gs rows kact). Qed.
Lemma ww_a_term : forall kind gs A rows kact row k,k<wg_depth (ww_shape kind gs rows kact) ->
  wgg_a gs A kact (wg_index (ww_shape kind gs rows kact) row k)=
  if Nat.ltb k (wgg_pad kact) then 0%Z else A (gt_a_index gs row (k-wgg_pad kact)).
Proof. intros kind gs A rows kact row k K;exact (wsg_a_term gs A rows kact row k K). Qed.
Lemma ww_b_term : forall kind gs B rows kact col k,k<wg_depth (ww_shape kind gs rows kact) ->
  wgg_b gs B kact (wg_index (ww_shape kind gs rows kact) col k)=
  if Nat.ltb k (wgg_pad kact) then 0%Z else B (gt_b_index gs 0 (k-wgg_pad kact) col).
Proof. intros kind gs B rows kact col k K;exact (wsg_b_term gs B rows kact col k K). Qed.
Theorem wws_guard_source : forall gs A B rows kact,gt_batch_rows (gt_operands gs)=0 ->
  let s:=ww_shape WwSplit gs rows kact in
  forall tile m n,wsp_guardb s (wgg_a gs A kact) (wgg_b gs B kact) tile=true -> m<64 -> n<wg_tile_n s ->
  wg_tile_row s tile+m<wg_rows s -> wg_tile_col s tile+n<wg_cols s ->
  forall j,j<kact ->
  sg_smallb (A (gt_a_index gs (wg_tile_row s tile+m) j))=true /\
  sg_smallb (B (gt_b_index gs (wg_tile_row s tile+m) j (wg_tile_col s tile+n)))=true.
Proof.
  intros gs A B rows kact Unbatched s tile m n Guard M N R C j J.
  set (a:=wgg_a gs A kact) in *;set (b:=wgg_b gs B kact) in *.
  set (k:=wgg_pad kact+j).
  assert (Dsplit:wg_depth s=wgg_pad kact+kact) by exact (wsg_depth_split gs rows kact).
  assert (Kd:k<wg_depth s) by (unfold k;rewrite Dsplit;lia).
  assert (Gl:forall k3,k3<3*wg_depth s ->
    wg_operand_okb (wsp_a s a (wg_index (wsp_shape s) (wg_tile_row s tile+m) k3))=true)
    by (intros k3 K3;exact (wgg_guard_left (wsp_shape s) _ _ tile m Guard M R k3 K3)).
  assert (Gr:forall k3,k3<3*wg_depth s ->
    wg_operand_okb (wsp_b s b (wg_index (wsp_shape s) (wg_tile_col s tile+n) k3))=true)
    by (intros k3 K3;exact (wgg_guard_right (wsp_shape s) _ _ tile n Guard N C k3 K3)).
  assert (Raw:forall p,p<3 -> exists k3,k3<3*wg_depth s /\ wsp_part k3=p /\ wsp_term k3=k)
    by (intros p P;destruct (wsg_k3_raw gs rows kact Unbatched k p Kd P) as [K3 [Pp Pt]];
        eexists;split;[exact K3|split;[exact Pp|exact Pt]]).
  assert (At:a (wg_index s (wg_tile_row s tile+m) k)=A (gt_a_index gs (wg_tile_row s tile+m) j)).
  { unfold a,s;rewrite ww_a_term by exact Kd;assert (Ge:Nat.ltb k (wgg_pad kact)=false) by (apply Nat.ltb_ge;unfold k;lia).
    rewrite Ge;unfold k;f_equal;f_equal;lia. }
  assert (Bt:b (wg_index s (wg_tile_col s tile+n) k)=B (gt_b_index gs (wg_tile_row s tile+m) j (wg_tile_col s tile+n))).
  { unfold b,s;rewrite ww_b_term by exact Kd;assert (Ge:Nat.ltb k (wgg_pad kact)=false) by (apply Nat.ltb_ge;unfold k;lia).
    rewrite Ge,(wsg_b_index_row gs Unbatched (wg_tile_row (ww_shape WwSplit gs rows kact) tile+m));unfold k;f_equal;f_equal;lia. }
  destruct (Raw 0 ltac:(lia)) as [d0 [D0 [P0 T0]]];destruct (Raw 1 ltac:(lia)) as [d1 [D1 [P1 T1]]].
  pose proof (Gl d0 D0) as Ald;pose proof (Gl d1 D1) as Alr;pose proof (Gr d0 D0) as Brr;pose proof (Gr d1 D1) as Brd.
  rewrite wsp_a_at in Ald,Alr by assumption;rewrite wsp_b_at in Brr,Brd by assumption;cbv zeta in Ald,Alr,Brr,Brd.
  rewrite P0,T0 in Ald,Brr;rewrite P1,T1 in Alr,Brd;cbn [Nat.eqb] in Ald,Alr,Brr,Brd.
  rewrite At in Ald,Alr;rewrite Bt in Brr,Brd.
  unfold wg_operand_okb in Ald,Alr,Brr,Brd;unfold sg_smallb,wsp_difference in *.
  apply Bool.andb_true_iff in Ald as [Ald _];apply Bool.andb_true_iff in Alr as [Alr _].
  apply Bool.andb_true_iff in Brr as [Brr _];apply Bool.andb_true_iff in Brd as [Brd _].
  rewrite Ald,Alr,Brr,Brd;split;reflexivity.
Qed.

(** ** The guard of the vectorised pass (P2)
    The printer folds, for each raw word [x] of the chunk, [|x| < 2^56] (the magnitude bits [m < tc_limit = 0x5B800000];
    an FP32 compare, false for a NaN) and [(2*x - 0x2000) mod 2^32 >= 0xffc000] ([2*x] shifted left by one). The
    second compare is exactly "the rounded word is zero or normal" for a word that passes the first. So the two
    compares are [wg_operand_okb] on every word. *)
Local Open Scope Z_scope.
Lemma ww_vword_guard : forall raw,(0<=raw<4294967296)%Z ->
  wg_operand_okb raw=((Z.land raw tf32_magnitude_mask <? tc_limit)%Z &&
    (16760832 <=? (2*raw-8192) mod 4294967296)%Z)%bool.
Proof.
  intros raw R.
  set (m:=Z.land raw tf32_magnitude_mask).
  assert (Mdef:m=raw mod 2147483648) by (unfold m;change tf32_magnitude_mask with (Z.ones 31);rewrite Z.land_ones by lia;reflexivity).
  assert (M0:(0<=m<2147483648)%Z) by (rewrite Mdef;apply Z.mod_pos_bound;lia).
  assert (Raw:raw=(raw/2147483648*2147483648+m)%Z) by (rewrite Mdef;pose proof (Z.div_mod raw 2147483648 ltac:(lia));lia).
  set (sg:=(raw/2147483648)%Z) in *.
  assert (Sg:(0<=sg<2)%Z) by (unfold sg;split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
  clearbody sg.
  unfold wg_operand_okb,tc_smallb;fold m.
  destruct (m <? tc_limit)%Z eqn:Sm;[|reflexivity].
  apply Z.ltb_lt in Sm;unfold tc_limit in Sm;cbn [andb].
  assert (NN:tf32_nan_wordb raw=false) by (unfold tf32_nan_wordb;fold m;apply Z.ltb_ge;unfold tf32_infinity_bits;lia).
  unfold tf32_rna_word;rewrite NN;cbn [negb];
    rewrite tf32_land_keep by (unfold tf32_half_unit;lia).
  set (q:=((m+4096)/8192)%Z).
  assert (Q:(8192*q<=m+4096<8192*q+8192)%Z) by (unfold q;pose proof (Z.div_mod (m+4096) 8192 ltac:(lia));
    pose proof (Z.mod_pos_bound (m+4096) 8192 ltac:(lia));lia).
  assert (Rna:(raw+tf32_half_unit-(raw+tf32_half_unit) mod 8192=sg*2147483648+8192*q)%Z)
    by (unfold tf32_half_unit;
        assert (X:((raw+4096) mod 8192=(m+4096) mod 8192)%Z) by (rewrite Raw;replace (sg*2147483648+m+4096)%Z with ((m+4096)+(sg*262144)*8192)%Z by lia;rewrite Z.mod_add by lia;reflexivity);
        rewrite X;pose proof (Z.div_mod (m+4096) 8192 ltac:(lia));unfold q;lia).
  rewrite Rna;clear Rna.
  unfold wgmma_tf32_not_subnormalb,floating_classify,floating_unpack.
  change (floating_fraction_capacity Binary32) with 8388608%Z;change (floating_exponent_capacity Binary32) with 256%Z.
  cbn [floating_exponent floating_fraction].
  clearbody q.
  assert (Qb:(0<=q<190000)%Z) by lia.
  assert (Ex:(((sg*2147483648+8192*q)/8388608) mod 256=q/1024)%Z).
  { replace (sg*2147483648+8192*q)%Z with (8192*(q mod 1024)+(q/1024+sg*256)*8388608)%Z by (pose proof (Z.div_mod q 1024 ltac:(lia));lia).
    pose proof (Z.mod_pos_bound q 1024 ltac:(lia)).
    rewrite Z.div_add,Z.div_small by lia;rewrite Z.add_0_l,Z.mod_add by lia;apply Z.mod_small;
    split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]. }
  assert (Fr:((sg*2147483648+8192*q) mod 8388608=8192*(q mod 1024))%Z).
  { replace (sg*2147483648+8192*q)%Z with (8192*(q mod 1024)+(q/1024+sg*256)*8388608)%Z by (pose proof (Z.div_mod q 1024 ltac:(lia));lia).
    pose proof (Z.mod_pos_bound q 1024 ltac:(lia)).
    rewrite Z.mod_add by lia;apply Z.mod_small;lia. }
  rewrite Ex,Fr.
  assert (Y:((2*raw-8192) mod 4294967296=(if (m<?4096)%Z then 4294959104+2*m else 2*m-8192))%Z).
  { destruct (Z.ltb_spec m 4096).
    - replace (2*raw-8192)%Z with ((4294959104+2*m)+(sg-1)*4294967296)%Z by (rewrite Raw;lia);
      rewrite Z.mod_add by lia;apply Z.mod_small;lia.
    - replace (2*raw-8192)%Z with ((2*m-8192)+sg*4294967296)%Z by (rewrite Raw;lia);
      rewrite Z.mod_add by lia;apply Z.mod_small;lia. }
  rewrite Y.
  destruct (Z.eqb_spec (q/1024) 0) as [E0|E0].
  - destruct (Z.eqb_spec (8192*(q mod 1024)) 0) as [F0|F0].
    + assert (m<4096)%Z by (assert (q=0) by (pose proof (Z.div_mod q 1024 ltac:(lia));lia);lia).
      destruct (Z.ltb_spec m 4096);[|lia];symmetry;apply Z.leb_le;lia.
    + assert (4096<=m<8384512)%Z by (pose proof (Z.div_mod q 1024 ltac:(lia));pose proof (Z.mod_pos_bound q 1024 ltac:(lia));lia).
      destruct (Z.ltb_spec m 4096);[lia|];symmetry;apply Z.leb_gt;lia.
  - assert (8384512<=m)%Z by (pose proof (Z.div_mod q 1024 ltac:(lia));pose proof (Z.mod_pos_bound q 1024 ltac:(lia));
      assert (1024<=q) by lia;lia).
    destruct (Z.eqb_spec (q/1024) (256-1));[exfalso;pose proof (Z.div_mod q 1024 ltac:(lia));pose proof (Z.mod_pos_bound q 1024 ltac:(lia));lia|].
    destruct (Z.ltb_spec m 4096);[exfalso;lia|];transitivity true;[reflexivity|symmetry;apply Z.leb_le;lia].
Qed.

(** ** The paired epilogue
    Registers [2m] and [2m+1] of thread [t] are the outputs [(r, c)] and [(r, c+1)] of one row, [c] even. For an even
    row width [N], [c < N] gives [c+1 < N], so one guard covers both words, and the element offset [r*N + c] is even,
    so the 8-byte store is 8-byte aligned when the base of C is. The printer emits one [st.v2] under that guard
    instead of two scalar stores under two guards: the same two words at the same addresses. *)
Section Pair.
Local Open Scope nat_scope.
Ltac divfacts x d := pose proof (Nat.div_mod_eq x d);pose proof (Nat.mod_upper_bound x d ltac:(lia)).
Lemma ww_pair_row : forall t m,wg_d_row t (2*m+1)=wg_d_row t (2*m).
Proof. intros;unfold wg_d_row.
  assert (E:(2*m+1)/2=(2*m)/2) by (divfacts (2*m+1) 2;divfacts (2*m) 2;lia).
  rewrite E;reflexivity. Qed.
Lemma ww_pair_col : forall t m,wg_d_col t (2*m+1)=wg_d_col t (2*m)+1.
Proof. intros;unfold wg_d_col.
  assert (E:(2*m+1)/4=(2*m)/4) by (divfacts (2*m+1) 4;divfacts (2*m) 4;lia).
  assert (F:(2*m+1) mod 2=1) by (divfacts (2*m+1) 2;lia).
  assert (G:(2*m) mod 2=0) by (divfacts (2*m) 2;lia).
  rewrite E,F,G;lia. Qed.
Lemma ww_pair_even_column : forall t m,(wg_d_col t (2*m)) mod 2=0.
Proof. intros;unfold wg_d_col.
  assert (G:(2*m) mod 2=0) by (divfacts (2*m) 2;lia).
  rewrite G;divfacts (8*((2*m)/4)+2*(t mod 4)+0) 2;lia. Qed.
Lemma ww_pair_in_bounds : forall t m n c,n mod 2=0 -> c=wg_d_col t (2*m) -> c<n -> c+1<n.
Proof. intros t m n c N C Lt;pose proof (ww_pair_even_column t m);subst c;
  divfacts n 2;divfacts (wg_d_col t (2*m)) 2;lia. Qed.
Lemma ww_pair_offset_even : forall t m n r,n mod 2=0 -> (r*n+wg_d_col t (2*m)) mod 2=0.
Proof. intros t m n r N;pose proof (ww_pair_even_column t m).
  rewrite Nat.Div0.add_mod,Nat.Div0.mul_mod,N,H,Nat.mul_0_r;reflexivity. Qed.
End Pair.
