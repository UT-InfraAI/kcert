(** One CTA per row for the original biased AvgPool16, GELU, scale and
    ordered maximum. The materialized RNE producer remains a separate launch. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import FloatingValue FloatingConversions FloatingCompute FloatingOps FloatingSoftware.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.numerics Require Import PooledOrderedMax.
From Kcert.Analyses.ordered_gemm Require Import StableRowSyntax.
From Kcert.Framework Require Import SourcePipeline.
From Kcert.Core Require Import WgmmaStableRowSource WgmmaStableRowEmission WgmmaRnaGroupNormSource
  NativeKernelModule WgmmaWidePointwiseFusion WgmmaTmaRnePointwise.
From Kcert.Emit Require Import NormalizedPrinter WgmmaTf32GemmPrinter WgmmaWideGemmPrinter WgmmaRnaDirectPrinter.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.

Definition prm_width := 8192.
Definition prm_windows := 512.
Definition prm_threads := 128.
Definition prm_packet_width := 8.
Definition prm_packets := 64.
Definition prm_row_tile := 32.
Definition prm_shared_words := prm_windows+2*prm_packets.
Definition prm_shared_bytes := 4*prm_shared_words.
Definition prm_entry := "pooled_row_max".

Definition prm_multiply := FloatBinary Binary32 NearestEven ComputeMultiply.
Definition prm_linear matrix bias :=
  {|stable_body:=[StableLoad matrix StableElement;StableLoad bias StableColumn;
                  StableApply stable_add [StableLocal 0;StableLocal 1]];
    stable_result:=StableLocal 2|}.
Definition prm_finish :=
  {|stable_body:=[StableApply stable_div [StableCarry;StableLiteral 1098907648];
    StableApply prm_multiply [StableLocal 0;StableLiteral 1060439283];
    StableApply (FloatSoftwareUnary SoftwareFP32ErfApproxV1) [StableLocal 1];
    StableApply prm_multiply [StableLocal 0;StableLiteral 1056964608];
    StableApply stable_add [StableLiteral 1065353216;StableLocal 2];
    StableApply prm_multiply [StableLocal 3;StableLocal 4];
    StableApply prm_multiply [StableLocal 5;StableLiteral 1073741824]];
    stable_result:=StableLocal 6|}.

Record prm_plan := {
  prm_gemm:ww_print_plan;
  prm_a:nat; prm_b:nat; prm_matrix:nat; prm_bias:nat;
  prm_rows:source_pipeline_argument; prm_depth:source_pipeline_argument;
  prm_pool:srb_fold; prm_maximum:srb_fold
}.
Definition prm_capacity plan := gt_rows_cap (wwp_shape (prm_gemm plan)).
Definition prm_intermediate plan := srb_fold_output (prm_pool plan).
Definition prm_output plan := srb_fold_output (prm_maximum plan).
Definition prm_arguments plan :=
  [PipelineArgument (prm_matrix plan);PipelineArgument (prm_bias plan);
   PipelineArgument (prm_output plan);prm_rows plan].

Definition prm_bind target (gemm pool maximum:source_pipeline_component target) powers normals grid :=
  match gfr_pipeline_plan target gemm grid with
  | Some (wide,_)=>
    let shape:=wwp_shape wide in let capacity:=gt_rows_cap shape in
    let bindings:=pipeline_arguments _ gemm in
    if Nat.eqb (gt_columns shape) prm_width && Nat.ltb 0 capacity && Nat.leb capacity 65535 &&
       Nat.eqb (capacity mod prm_row_tile) 0 &&
       gfr_has_domain powers normals (wwp_a_position wide) &&
       gfr_has_domain powers normals (wwp_b_position wide)
    then match wgn_pointer_arg bindings (wwp_a_position wide),wgn_pointer_arg bindings (wwp_b_position wide),
       wgn_pointer_arg bindings (wwp_c_position wide),nth_error bindings (wwp_rows_position wide),
       nth_error bindings (wwp_count_position wide),
       srb_fold_decode target pool StableSum prm_width 16 1 prm_windows 16 prm_width
         (capacity*prm_width) capacity (capacity*prm_windows),
       srb_fold_decode target maximum StableMax (prm_row_tile*prm_windows) prm_windows 1
         prm_row_tile prm_windows prm_windows (capacity*prm_windows) capacity capacity with
    | Some a,Some b,Some matrix,Some rows,Some depth,Some leaf,Some finish=>
      match stable_body (srb_fold_term leaf) with
      | StableLoad _ StableElement::StableLoad bias StableColumn::_=>
        if stable_program_eqb (srb_fold_term leaf) (prm_linear matrix bias) &&
           stable_program_eqb (srb_fold_post leaf) prm_finish &&
           stable_program_eqb (srb_fold_term finish) (srb_single_leaf (srb_fold_output leaf)) &&
           stable_program_eqb (srb_fold_post finish) srb_plain
        then Some {|prm_gemm:=wide;prm_a:=a;prm_b:=b;prm_matrix:=matrix;prm_bias:=bias;
                    prm_rows:=rows;prm_depth:=depth;prm_pool:=leaf;prm_maximum:=finish|}
        else None
      | _=>None end
    | _,_,_,_,_,_,_=>None end else None
  | None=>None end.

Definition prm_activity plan values :=
  match wgn_bound_index values (prm_rows plan),wgn_bound_index values (prm_depth plan),
        wgn_bound_index values (srb_fold_outer (prm_pool plan)),
        wgn_bound_index values (srb_fold_outer (prm_maximum plan)) with
  | Some rows,Some depth,Some pool,Some tiles=>
    (0<=?rows)%Z && (rows<=?Z.of_nat (prm_capacity plan))%Z &&
    Z.eqb rows pool && Z.eqb rows (tiles*Z.of_nat prm_row_tile) &&
    ((Z.eqb rows 0 && ((0<=?depth) && (depth<=?Z.of_nat (gt_pitch (wwp_shape (prm_gemm plan)))))%Z) ||
      Z.eqb depth (Z.of_nat (gt_pitch (wwp_shape (prm_gemm plan)))))
  | _,_,_,_=>false end.

Definition prm_caller_check plan values entries :=
  let wide:=prm_gemm plan in let rows:=prm_capacity plan in
  prm_activity plan values &&
  match wgn_pointer_ranges entries values [prm_matrix plan;prm_intermediate plan;prm_output plan]
          [rows*prm_width;rows*prm_windows;rows],
        wgn_pointer_ranges entries values [prm_a plan;prm_b plan;prm_bias plan]
          [Z.to_nat (wwp_a_extent wide);Z.to_nat (wwp_b_extent wide);prm_width] with
  | Some writes,Some reads=>wgn_ranges_disjoint writes &&
      forallb (fun view=>forallb (wgn_ranges_separate view) reads) writes
  | _,_=>false end.

Theorem prm_activity_matches_original : forall plan values,
  prm_activity plan values=true -> exists rows tiles,
  wgn_bound_index values (prm_rows plan)=Some rows /\
  wgn_bound_index values (srb_fold_outer (prm_pool plan))=Some rows /\
  wgn_bound_index values (srb_fold_outer (prm_maximum plan))=Some tiles /\
  rows=(tiles*Z.of_nat prm_row_tile)%Z.
Proof.
  intros plan values Checked. unfold prm_activity in Checked.
  destruct (wgn_bound_index values (prm_rows plan)) as [rows|];[|discriminate].
  destruct (wgn_bound_index values (prm_depth plan)) as [depth|];[|discriminate].
  destruct (wgn_bound_index values (srb_fold_outer (prm_pool plan))) as [pool|];[|discriminate].
  destruct (wgn_bound_index values (srb_fold_outer (prm_maximum plan))) as [tiles|];[|discriminate].
  repeat rewrite andb_true_iff in Checked. destruct Checked as [[[[_ _] Pool] Tiles] _].
  apply Z.eqb_eq in Pool,Tiles. subst pool. exists rows,tiles;auto.
Qed.

Definition prm_packet_indices :=
  map (fun packet=>seq (packet*prm_packet_width) prm_packet_width) (seq 0 prm_packets).

Lemma prm_packet_indices_cover : List.concat prm_packet_indices=seq 0 prm_windows.
Proof. reflexivity. Qed.

Lemma prm_concat_map : forall (pooled:nat->Z) lists,
  List.concat (map (map pooled) lists)=map pooled (List.concat lists).
Proof. intros pooled lists;induction lists as [|item rest IH];cbn;[reflexivity|]. now rewrite map_app,IH. Qed.

Theorem prm_packets_match_row : forall (pooled:nat->Z) seed,
  fold_left (pool_apply_packet pool_fp32_ole)
    (map (fun packet=>pool_maximum_packet pool_fp32_ole pool_fp32_unordered (map pooled packet))
      prm_packet_indices) seed =
  fold_left (pool_maximum_step pool_fp32_ole) (map pooled (seq 0 prm_windows)) seed.
Proof.
  intros pooled seed. rewrite <- map_map.
  rewrite pool_fp32_packets_preserve_raw_maximum, prm_concat_map, prm_packet_indices_cover. reflexivity.
Qed.

Lemma prm_window_publication_complete : forall window,
  window<prm_windows -> exists thread step, thread<prm_threads /\ step<4 /\ window=step*prm_threads+thread.
Proof.
  unfold prm_windows,prm_threads;intros window Bound.
  exists (window mod 128),(window/128). split;[apply Nat.mod_upper_bound;lia|].
  split;[apply Nat.Div0.div_lt_upper_bound;lia|]. rewrite Nat.mul_comm;apply Nat.div_mod;lia.
Qed.

Lemma prm_window_publication_unique : forall t u s v,
  t<prm_threads -> u<prm_threads -> s*prm_threads+t=v*prm_threads+u -> t=u /\ s=v.
Proof. unfold prm_threads;intros;lia. Qed.

Lemma prm_access_bounds : forall capacity row window tap packet member,
  row<capacity -> window<prm_windows -> tap<16 -> packet<prm_packets -> member<prm_packet_width ->
  row*prm_width+window*16+tap<capacity*prm_width /\ window*16+tap<prm_width /\
  packet*prm_packet_width+member<prm_windows /\
  prm_windows+packet<prm_windows+prm_packets /\ prm_windows+prm_packets+packet<prm_shared_words.
Proof.
  intros capacity row window tap packet member Row Window Tap Packet Member.
  assert (Column:window*16+tap<prm_width).
  { eapply Nat.lt_le_trans with (m:=(S window)*16).
    - rewrite Nat.mul_succ_l;lia.
    - change ((S window)*16<=prm_windows*16). apply Nat.mul_le_mono_r;lia. }
  split.
  { eapply Nat.lt_le_trans with (m:=(S row)*prm_width).
    - rewrite Nat.mul_succ_l;lia.
    - apply Nat.mul_le_mono_r;lia. }
  split;[exact Column|].
  unfold prm_shared_words,prm_windows,prm_packets,prm_packet_width in *;lia.
Qed.

Definition prm_type words := srb_f32_type words.
