(** * Pure plan, tile geometry, text helpers, and selection for ordered FP32 tiled GEMM (#252, #1706 Wave 4).

    Retains only the non-synchronizing plan record ([gt_print_plan]), tile geometry
    predicates ([gt_print_tileb], [gt_print_layoutb], [gt_group_m_validb],
    [gt_stagger_k8_validb]), text helpers ([gt_text], [gt_dec], [gt_string], ...),
    and checked recipe selection ([gt_native_plan_of], [gt_native_plan_requires_recipe]).
    The legacy raw-string synchronizing kernel printer ([emit/OrderedTileGemmPrinter.v])
    was deleted once every A100 (449/449) and GH200 (319/319) parity record reached
    >= 0.95x through the proved sync-SMEM composite ([analyses/staged/OrderedTileSmemComposite.v]). *)

From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding.
From Kcert.Spec.machine Require Import OrderedTileGemm Tf32MmaGemm.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmRecipe.
From Kcert.Analyses.split_tf32 Require Import Tf32MmaGemmOrder.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
Import ListNotations.
Open Scope string_scope.

(** What the printer needs: the machine shape and tile, the occupancy hint,
    the SSA identities of the five source parameters and the view extents. *)
Record gt_print_plan := {
  gtp_shape:gt_shape;
  gtp_tile:gt_tile;
  gtp_blocks:nat;          (* nvvm.minctasm hint *)
  gtp_register_vector_store:bool;
  gtp_group_m:bool;

  gtp_stagger_k8:bool;
  gtp_a:nat;gtp_b:nat;gtp_c:nat;gtp_rows:nat;gtp_count:nat;
  gtp_a_extent:Z;gtp_b_extent:Z;gtp_c_extent:Z
}.

(** Printer-specific geometry. A rows are fetched [AKW] consecutive K words
    per thread group; B rows in strips of [BW] consecutive columns, [BW] the
    gcd of the thread count and [BN] (which is [min NT BN] whenever that
    divides both; #411 admits the other widths, such as [BN = 192]). *)
Definition gt_apad := 4%nat.
Definition gt_akw t := if Nat.eqb (gt_bk t mod 8) 0 then 8%nat else gt_bk t.
Definition gt_a_pitch t := (gt_bm t+gt_apad)%nat.
Definition gt_a_count t := (gt_bm t*gt_bk t/gt_threads t)%nat.
Definition gt_b_count t := (gt_bn t*gt_bk t/gt_threads t)%nat.
Definition gt_a_rows_per_pass t := (gt_threads t/gt_akw t)%nat.
Definition gt_b_width t := Nat.gcd (gt_threads t) (gt_bn t).
Definition gt_b_rows_per_pass t := (gt_threads t/gt_b_width t)%nat.
Definition gt_b_strips t := (gt_bn t/gt_b_width t)%nat.
Definition gt_a_scratch t := (2*gt_bk t*gt_a_pitch t)%nat.
Definition gt_b_scratch t := (2*gt_bk t*gt_bn t)%nat.
(** Static shared memory of a block, in bytes. *)
Definition gt_shared_bytes t := (4*(gt_a_scratch t+gt_b_scratch t))%nat.
Definition gt_print_tileb (limit:nat) t :=
  (gt_threads t<=?1024)%nat && (32<=?gt_threads t)%nat &&
  Nat.eqb (gt_bm t*gt_bk t mod gt_threads t) 0 && Nat.eqb (gt_bn t*gt_bk t mod gt_threads t) 0 &&
  Nat.eqb (gt_threads t mod gt_b_width t) 0 && Nat.eqb (gt_bn t mod gt_b_width t) 0 &&
  Nat.eqb (gt_bk t mod gt_b_rows_per_pass t) 0 &&
  Nat.eqb (gt_threads t mod gt_akw t) 0 && Nat.eqb (gt_bk t mod gt_akw t) 0 &&
  Nat.eqb (gt_bm t mod gt_a_rows_per_pass t) 0 && (gt_shared_bytes t<=?limit)%nat && (gt_bk t<=?64)%nat &&
  (gt_tm t*gt_tn t<=?128)%nat.

(** Operand layouts (#411). A transposed A window is fetched in K rows of
    [AW] consecutive tile rows (as B is in the row-major layout) and stored
    into the same K-major A buffer. A transposed B window is fetched in
    columns of [BKW] consecutive K words (as A is in the row-major layout)
    and stored K-major into a B buffer padded to [BN+4] words per K row. *)
Definition gt_at_width t := Nat.gcd (gt_threads t) (gt_bm t).
Definition gt_at_rows_per_pass t := (gt_threads t/gt_at_width t)%nat.
Definition gt_at_strips t := (gt_bm t/gt_at_width t)%nat.
Definition gt_bt_kw t := gt_akw t.
Definition gt_bt_columns_per_pass t := (gt_threads t/gt_bt_kw t)%nat.
Definition gt_bt_groups t := (gt_bk t/gt_bt_kw t)%nat.
Definition gt_b_pad s := if gt_b_transposed (gt_operands s) then 4%nat else 0%nat.
Definition gt_bs_pitch s t := (gt_bn t+gt_b_pad s)%nat.
Definition gt_b_scratch_of s t := (2*gt_bk t*gt_bs_pitch s t)%nat.
Definition gt_shared_bytes_of s t := (4*(gt_a_scratch t+gt_b_scratch_of s t))%nat.
(** The CUDA-core kernel prints the strict bodies only; the split-TF32 body
    (#433) is mapped by [contraction.split_tf32_mma] and printed by
    emit/SplitTf32GemmPrinter.v, and the single-TF32 body (#581) by
    [contraction.tf32_wgmma] and emit/WgmmaTf32GemmPrinter.v. *)
Definition gt_strict_arithb s := match gt_arith s with GtSplitTf32 | GtTf32=>false | _=>true end.
Definition gt_print_layoutb (limit:nat) s t :=
  gt_strict_arithb s &&
  (if gt_a_transposed (gt_operands s) then
     Nat.eqb (gt_threads t mod gt_at_width t) 0 && Nat.eqb (gt_bm t mod gt_at_width t) 0 &&
     Nat.eqb (gt_bk t mod gt_at_rows_per_pass t) 0 else true) &&
  (if gt_b_transposed (gt_operands s) then
     Nat.eqb (gt_threads t mod gt_bt_kw t) 0 && Nat.eqb (gt_bk t mod gt_bt_kw t) 0 &&
     Nat.eqb (gt_bn t mod gt_bt_columns_per_pass t) 0 else true) &&
  (gt_shared_bytes_of s t<=?limit)%nat.

(** Eight neighboring CTAs share a transposed B tile. Complete groups permit
    the fixed-divisor form of the checked group-M permutation. *)
Definition gt_group_m_validb s t :=
  gt_b_transposed (gt_operands s) && negb (gt_a_transposed (gt_operands s)) &&
  Nat.eqb (gt_batch_rows (gt_operands s)) 0 &&
  (1<?gt_tiles_n s t)%nat && (0<?gt_tiles_m s t)%nat &&
  Nat.eqb (gt_tiles_m s t mod tm_group) 0.

Definition gt_group_m_tile_of columns slot :=
  let span:=(tm_group*columns)%nat in
  let local:=(slot mod span)%nat in
  ((slot/span*tm_group+local mod tm_group)*columns+local/tm_group)%nat.

Lemma gt_group_m_tile_of_matches : forall rows columns slot,
  (0<columns)%nat -> (rows mod tm_group=0)%nat -> (slot<rows*columns)%nat ->
  gt_group_m_tile_of columns slot=tm_order_tile_of rows columns slot.
Proof.
  intros rows columns slot Columns Divisible Slot.
  pose proof (Nat.div_mod rows tm_group ltac:(unfold tm_group; discriminate)) as Rows.
  rewrite Divisible,Nat.add_0_r in Rows.
  assert (Bound:(slot/(tm_group*columns)<rows/tm_group)%nat).
  { apply Nat.Div0.div_lt_upper_bound.
    rewrite <- Nat.mul_assoc,(Nat.mul_comm columns (rows/tm_group)),Nat.mul_assoc,<- Rows.
    exact Slot. }
  assert (Full:(Nat.min (rows-slot/(tm_group*columns)*tm_group) tm_group=tm_group)%nat).
  { apply Nat.min_r.
    assert (Before:(tm_group*S (slot/(tm_group*columns)) <= rows)%nat).
    { rewrite Rows. apply Nat.mul_le_mono_l; exact Bound. }
    rewrite Nat.mul_succ_r in Before.
    rewrite (Nat.mul_comm (slot/(tm_group*columns)) tm_group); lia. }
  unfold gt_group_m_tile_of,tm_order_tile_of; cbv zeta; now rewrite Full.
Qed.

Lemma gt_group_m_complete : forall s t,
  gt_group_m_validb s t=true ->
  (forall slot, (slot<gt_grid s t)%nat ->
    (gt_group_m_tile_of (gt_tiles_n s t) slot<gt_grid s t)%nat /\
    tm_order_slot_of (gt_tiles_m s t) (gt_tiles_n s t)
      (gt_group_m_tile_of (gt_tiles_n s t) slot)=slot) /\
  (forall tile, (tile<gt_grid s t)%nat ->
    let slot:=tm_order_slot_of (gt_tiles_m s t) (gt_tiles_n s t) tile in
    (slot<gt_grid s t)%nat /\ gt_group_m_tile_of (gt_tiles_n s t) slot=tile).
Proof.
  intros s t Valid; unfold gt_group_m_validb in Valid.
  repeat rewrite andb_true_iff in Valid.
  destruct Valid as [[[_ Columns] _] Divisible].
  apply Nat.ltb_lt in Columns; apply Nat.eqb_eq in Divisible.
  assert (Positive:(0<gt_tiles_n s t)%nat) by lia.
  unfold gt_grid; split.
  - intros slot Slot. rewrite gt_group_m_tile_of_matches with (rows:=gt_tiles_m s t) by lia.
    apply tm_order_tile_slot_raw; lia.
  - intros tile Tile; cbv zeta.
    destruct (tm_order_slot_tile_raw (gt_tiles_m s t) (gt_tiles_n s t) Positive tile Tile) as [Slot Inverse].
    split; [exact Slot|]. rewrite gt_group_m_tile_of_matches with (rows:=gt_tiles_m s t) by lia.
    exact Inverse.
Qed.

Definition gt_stagger_k8_validb s t :=
  (match gt_arith s with GtFma=>true | _=>false end) &&
  negb (gt_a_transposed (gt_operands s)) && gt_b_transposed (gt_operands s) &&
  Nat.eqb (gt_batch_rows (gt_operands s)) 0 &&
  Nat.eqb (gt_bm t) 128 && Nat.eqb (gt_bn t) 128 && Nat.eqb (gt_bk t) 8 &&
  Nat.eqb (gt_tm t) 16 && Nat.eqb (gt_tn t) 8.

(** ** Text helpers. A text is a list of lines. *)
Definition gt_text := list string.
Local Infix "+++" := (@app string) (right associativity, at level 60).
Definition gt_join (texts:list gt_text) : gt_text := List.concat texts.
(** One string from a text: [gt_concat_onto] prepends pieces in reverse
    order onto an accumulator, so it recurses only into one line at a time. *)
Fixpoint gt_prepend (piece acc:string) : string := match piece with
  | EmptyString=>acc | String c rest=>String c (gt_prepend rest acc) end.
Fixpoint gt_concat_onto (reversed:list string) (acc:string) : string := match reversed with
  | []=>acc | piece::rest=>gt_concat_onto rest (gt_prepend piece acc) end.
Definition gt_string (text:gt_text) : string := gt_concat_onto (rev_append text []) "".
(** Index arithmetic with an inline constant operand. *)

(** ** Selection
    The tiled kernel is printed only for a stage whose recipe is checked,
    whose scalar reference equals the immutable original, with 64-bit
    indices, a no-alias output, a valid tile geometry whose launch is the
    stage's own, and caller bounds on [rows] and [kact] whose staged reads and
    stores fit the views. *)
Definition gt_parameter_extent (function:normalized_function) position : option Z :=
  match nth_error (function_parameters function) position with
  | Some (_,NormalizedFloatingMemref Binary32 _ [Some extent] _)=>Some extent
  | _=>None end.
(** The requested tile: [BM; BN; BK; WM; WN; LM; blocks]. *)
Definition gt_requested_tile (integers:list Z) : option (gt_tile*nat) := match integers with
  | [bm;bn;bk;wm;wn;lm;blocks]=>
    if (0<?bm)%Z && (bm<=?1024)%Z && (0<?bn)%Z && (bn<=?1024)%Z && (0<?bk)%Z && (bk<=?64)%Z &&
      (0<?wm)%Z && (wm<=?1024)%Z && (0<?wn)%Z && (wn<=?1024)%Z && (0<?lm)%Z && (lm<=?32)%Z &&
      (0<?blocks)%Z && (blocks<=?32)%Z then
      Some ({|gt_bm:=Z.to_nat bm;gt_bn:=Z.to_nat bn;gt_bk:=Z.to_nat bk;gt_wm:=Z.to_nat wm;gt_wn:=Z.to_nat wn;gt_lm:=Z.to_nat lm|},
        Z.to_nat blocks)
    else None
  | _=>None end.
(** The host appends the native selector after the tile integers. Selector
    1 retains register staging with vector output stores. Selectors 2 and 3
    selected the cp.async ring, which was retired (#1697): like every other
    selector, they are no request. *)
Definition gt_split_request (integers:list Z) : list Z := match integers with
  | [a;b;c;d;e;f;g;h]=>if (h=?1)%Z then [a;b;c;d;e;f;g] else []
  | _=>integers end.
Definition gt_register_vector_storeb (integers:list Z) :=
  match integers with
  | [_;_;_;_;_;_;_;selector]=>Z.eqb selector 1
  | _=>false end.
Definition gt_group_mb (integers:list Z) :=
  match integers with
  | [bm;bn;bk;wm;wn;lm;blocks;selector]=>Z.eqb selector 4
  | _=>false end.
Definition gt_stagger_k8b (integers:list Z) := match integers with
  | [bm;bn;bk;wm;wn;lm;blocks;selector]=>Z.eqb selector 5
  | _=>false end.
Definition gt_split_ordered_request (integers:list Z) :=
  if gt_group_mb integers || gt_stagger_k8b integers then firstn 7 integers else gt_split_request integers.
(** The request strings: none (the default kernel), or [register-vector-store]
    (register staging with vector output stores). The strings [cp-async],
    [cp-async; 2] and [cp-async; 3] selected the retired cp.async ring
    (#1697); they are no request, and the host refuses them with a message
    that names the proved register-staged stage-0 kernel. *)
Definition gt_request_stringsb (names:list string) : bool := match names with
  | []=>true
  | [name]=>String.eqb name "register-vector-store"
  | _=>false end.
Definition gt_group_m_requestb names :=
  match names with [name]=>String.eqb name "group-m" | _=>false end.
Definition gt_stagger_k8_requestb names :=
  match names with [name]=>String.eqb name "stagger-k8" | _=>false end.
Definition gt_ordered_request_stringsb names :=
  gt_group_m_requestb names || gt_stagger_k8_requestb names || gt_request_stringsb names.
Definition gt_limit : Z := 1099511627776.  (* 2^40 *)
Definition gt_bound_siteb position identity (site:nat*nat*Z) :=
  let '(p,i,upper):=site in Nat.eqb p position && Nat.eqb i identity && (0<?upper)%Z && (upper<=?gt_limit)%Z.
Definition gt_site_upper position identity (sites:list (nat*nat*Z)) : option Z :=
  match find (gt_bound_siteb position identity) sites with Some (_,_,upper)=>Some upper | None=>None end.
(** The view extents a launch reads and writes (#411). With row and K
    capacities [Rc] and [Kc]: a row-major A spans [Rc*P] words with [Kc <= P],
    a transposed A [Kc*P] words with [Rc <= P], a batched A (#425) ends at
    [((Rc-1)/RB)*SA + (RB-1)*P + Kc], a batched transposed A (#457) at
    [((Rc-1)/RB)*SA + (Kc-1)*P + RB] with [RB <= P]; one B batch spans [P*N] words
    (both operands row-major), [Kc*N] (transposed or batched A) or [N*Q] (transposed B,
    with [Kc <= Q]); a batched B spans [ceil(Rc/RB)] batches of [SB] words,
    each at least one B span, or (#457) is a transposed B whose last batch
    ends at [((Rc-1)/RB)*SB + (N-1)*Q + Kc] (the K slices of a transposed B
    interleave). *)
Definition gt_b_span s (count_cap:Z) : Z :=
  let o:=gt_operands s in
  if gt_b_transposed o then tc_fast_z (gt_columns s*gt_b_pitch o)
  else if gt_a_transposed o || gt_a_batched o then (count_cap*tc_fast_z (gt_columns s))%Z else tc_fast_z (gt_pitch s*gt_columns s).
Definition gt_extents_validb s (rows_cap count_cap a_extent b_extent c_extent:Z) :=
  let o:=gt_operands s in let P:=tc_fast_z (gt_pitch s) in let N:=tc_fast_z (gt_columns s) in
  (if gt_a_transposed o then
     if gt_a_batched o then
       (* a batched transposed A (#457): the last batch's last K row ends at [((Rc-1)/RB)*SA + (Kc-1)*P + RB] *)
       let RB:=tc_fast_z (gt_batch_rows o) in
       (0<?RB)%Z && (RB<=?P)%Z && ((rows_cap-1)/RB*tc_fast_z (gt_a_batch_stride o)+(count_cap-1)*P+RB<=?a_extent)%Z
     else (rows_cap<=?P)%Z && (count_cap*P<=?a_extent)%Z
   else if gt_a_batched o then
     (* a batched A (#425): the last row of the last batch ends at [((Rc-1)/RB)*SA + (RB-1)*P + Kc] *)
     let RB:=tc_fast_z (gt_batch_rows o) in
     (0<?RB)%Z && ((rows_cap-1)/RB*tc_fast_z (gt_a_batch_stride o)+(RB-1)*P+count_cap<=?a_extent)%Z
   else (count_cap<=?P)%Z && (rows_cap*P<=?a_extent)%Z) &&
  (if gt_b_transposed o then (count_cap<=?tc_fast_z (gt_b_pitch o))%Z else true) &&
  match gt_batch_rows o with
  | O=>(gt_b_span s count_cap<=?b_extent)%Z
  | S _=>let RB:=tc_fast_z (gt_batch_rows o) in let SB:=tc_fast_z (gt_batch_stride o) in
    (gt_b_span s count_cap<=?SB)%Z && ((rows_cap+RB-1)/RB*SB<=?b_extent)%Z ||
    gt_b_transposed o && ((rows_cap-1)/RB*SB+(N-1)*tc_fast_z (gt_b_pitch o)+count_cap<=?b_extent)%Z end &&
  (rows_cap*N<=?c_extent)%Z &&
  (a_extent<?gt_limit)%Z && (b_extent<?gt_limit)%Z && (c_extent<?gt_limit)%Z &&
  (P<?gt_limit)%Z && (N<?gt_limit)%Z && (tc_fast_z (gt_b_pitch o)<?gt_limit)%Z &&
  (tc_fast_z (gt_batch_rows o)<?gt_limit)%Z && (tc_fast_z (gt_batch_stride o)<?gt_limit)%Z &&
  (tc_fast_z (gt_a_batch_stride o)<?gt_limit)%Z.
Definition gt_native_plan_of origin (bits:Z) (integers:list Z) (flags:list bool) sites function : option gt_print_plan :=
  match origin with
  | Some original=>if Z.eqb bits 64 then match gm_check_recipe function,gt_requested_tile (gt_split_ordered_request integers) with
    | Some recipe,Some (tile,blocks)=>
      let d:=gmr_dims recipe in let positions:=gmr_positions recipe in let syntax:=gmr_syntax recipe in
      let parameters:=decoded_function_parameters (gmr_decoded recipe) in
      if gm_origin_matchesb original recipe && nth (gpos_c positions) flags false then
      match wf_launch_dimensions function,gt_parameter_extent function (gpos_a positions),
        gt_parameter_extent function (gpos_b positions),gt_parameter_extent function (gpos_c positions),
        gt_site_upper (gpos_rows positions) (wf_rows syntax) sites,gt_site_upper (gpos_count positions) (wf_count syntax) sites with
      | Some (block,grid),Some a_extent,Some b_extent,Some c_extent,Some rows_upper,Some count_upper=>
        let s:={|gt_rows_cap:=Z.to_nat (rows_upper-1);gt_columns:=gmd_columns d;gt_pitch:=gmd_pitch d;gt_arith:=gmr_arith recipe;
          gt_operands:=gm_layout (gm_form_of syntax) d;gt_mask:=gm_mask_of syntax|} in
        if gt_validb s tile && gt_print_tileb (subgroup_origin_workgroup_bytes original) tile && gt_print_layoutb (subgroup_origin_workgroup_bytes original) s tile &&
          (negb (gt_stagger_k8b integers) || gt_stagger_k8_validb s tile) &&
          (negb (gt_group_mb integers) || gt_group_m_validb s tile) &&
          Z.eqb block (tc_fast_z (gt_threads tile)) && Z.eqb grid (tc_fast_z (gt_grid s tile)) &&
          gt_extents_validb s (rows_upper-1) (count_upper-1) a_extent b_extent c_extent then
          Some {|gtp_shape:=s;gtp_tile:=tile;gtp_blocks:=blocks;
            gtp_register_vector_store:=gt_register_vector_storeb integers;gtp_group_m:=gt_group_mb integers;gtp_stagger_k8:=gt_stagger_k8b integers;
            gtp_a:=fst (nth (gpos_a positions) parameters (0%nat,ScalarType Index));
            gtp_b:=fst (nth (gpos_b positions) parameters (0%nat,ScalarType Index));
            gtp_c:=fst (nth (gpos_c positions) parameters (0%nat,ScalarType Index));
            gtp_rows:=fst (nth (gpos_rows positions) parameters (0%nat,ScalarType Index));
            gtp_count:=fst (nth (gpos_count positions) parameters (0%nat,ScalarType Index));
            gtp_a_extent:=a_extent;gtp_b_extent:=b_extent;gtp_c_extent:=c_extent|}
        else None
      | _,_,_,_,_,_=>None end else None
    | _,_=>None end else None
  | None=>None end.

(** The single function of a module, if it has exactly one. *)
Definition gt_module_function source := match module_items source with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>Some function | _=>None end
  | _=>None end.

(** The tiled kernel is printed only for a selected recipe. *)
Theorem gt_native_plan_requires_recipe : forall origin bits integers flags sites function plan,
  gt_native_plan_of origin bits integers flags sites function=Some plan ->
  exists original recipe tile blocks,origin=Some original /\ bits=64%Z /\ gm_check_recipe function=Some recipe /\
  gt_requested_tile (gt_split_ordered_request integers)=Some (tile,blocks) /\
  gm_origin_matchesb original recipe=true /\ nth (gpos_c (gmr_positions recipe)) flags false=true /\
  gtp_tile plan=tile /\ gtp_blocks plan=blocks /\
  exists block grid a_extent b_extent c_extent rows_upper count_upper,
  wf_launch_dimensions function=Some (block,grid) /\
  gt_parameter_extent function (gpos_a (gmr_positions recipe))=Some a_extent /\
  gt_parameter_extent function (gpos_b (gmr_positions recipe))=Some b_extent /\
  gt_parameter_extent function (gpos_c (gmr_positions recipe))=Some c_extent /\
  gt_site_upper (gpos_rows (gmr_positions recipe)) (wf_rows (gmr_syntax recipe)) sites=Some rows_upper /\
  gt_site_upper (gpos_count (gmr_positions recipe)) (wf_count (gmr_syntax recipe)) sites=Some count_upper /\
  gtp_shape plan={|gt_rows_cap:=Z.to_nat (rows_upper-1);gt_columns:=gmd_columns (gmr_dims recipe);
    gt_pitch:=gmd_pitch (gmr_dims recipe);gt_arith:=gmr_arith recipe;
    gt_operands:=gm_layout (gm_form_of (gmr_syntax recipe)) (gmr_dims recipe);gt_mask:=gm_mask_of (gmr_syntax recipe)|} /\
  gt_validb (gtp_shape plan) tile=true /\ gt_print_tileb (subgroup_origin_workgroup_bytes original) tile=true /\ gt_print_layoutb (subgroup_origin_workgroup_bytes original) (gtp_shape plan) tile=true /\
  block=tc_fast_z (gt_threads tile) /\ grid=tc_fast_z (gt_grid (gtp_shape plan) tile) /\
  gt_extents_validb (gtp_shape plan) (rows_upper-1) (count_upper-1) a_extent b_extent c_extent=true /\
  gtp_a plan=fst (nth (gpos_a (gmr_positions recipe)) (decoded_function_parameters (gmr_decoded recipe)) (0%nat,ScalarType Index)) /\
  gtp_rows plan=fst (nth (gpos_rows (gmr_positions recipe)) (decoded_function_parameters (gmr_decoded recipe)) (0%nat,ScalarType Index)).
Proof.
  intros origin bits integers flags sites function plan Selected;unfold gt_native_plan_of in Selected.
  destruct origin as [original|];[|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|];[|discriminate].
  destruct (gm_check_recipe function) as [recipe|] eqn:Recipe;[|discriminate].
  destruct (gt_requested_tile (gt_split_ordered_request integers)) as [[tile blocks]|] eqn:Requested;[|discriminate].
  destruct (gm_origin_matchesb original recipe && _) eqn:Origin;[|discriminate].
  apply Bool.andb_true_iff in Origin as [Origin Flag].
  destruct (wf_launch_dimensions function) as [[block grid]|] eqn:Dims;[|discriminate].
  destruct (gt_parameter_extent function (gpos_a _)) as [ae|] eqn:Ae;[|discriminate].
  destruct (gt_parameter_extent function (gpos_b _)) as [be|] eqn:Be;[|discriminate].
  destruct (gt_parameter_extent function (gpos_c _)) as [ce|] eqn:Ce;[|discriminate].
  destruct (gt_site_upper _ (wf_rows _) sites) as [ru|] eqn:Ru;[|discriminate].
  destruct (gt_site_upper _ (wf_count _) sites) as [cu|] eqn:Cu;[|discriminate].
  match type of Selected with (if ?g then _ else _)=_=>destruct g eqn:Gate;[|discriminate] end.
  repeat rewrite Bool.andb_true_iff in Gate.
  destruct Gate as [[[[[[[Valid Print] Layout] _] _] Block] Grid] Extents].
  injection Selected as <-.
  apply Z.eqb_eq in Block,Grid.
  exists original,recipe,tile,blocks;repeat split;try assumption;try reflexivity.
  exists block,grid,ae,be,ce,ru,cu;repeat split;first [assumption|reflexivity].
Qed.
