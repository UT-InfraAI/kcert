(** * Computable certificate of the static kernel facts.
    The certificate decodes the candidate's tile, lanes and join tree,
    the root constants and loop ranges, the readonly input views that the
    caller contract separates from the output view, and the scope and
    transport facts of every shared instruction list. Each fact is checked
    by computation; the pass accepts the candidate only when every check
    succeeds. *)
From Stdlib Require Import Lists.List Lists.ListDec ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar FloatingBits RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import KernelArguments.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.numerics Require Import ReassociatedFmaChains.
From Kcert.Analyses.readonly Require Import ReadonlyRegion.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax CandidateSyntax ScopedPrefix MemoryTransport TreeSemantics LaneRun
  Provenance Nf4Provenance ConstantPrefix RowSimulation KernelSimulation KernelChecks TileCertificate.
Import ListNotations.
Open Scope Z_scope.

Section Certificate.
Variable iw:index_width.
Variable params:list parameter.
Variable premises:list value_premise.
Variable separations:list (nat*nat).
Variable shape:fma_source_shape.
Variable candidate:fma_candidate_shape.

Definition fma_roots := shape_prefix shape++candidate_extra candidate.
Definition fma_lanes := Z.of_nat (length (candidate_lanes candidate)).
Definition option_z_is (value:option Z) (expected:Z) := match value with Some actual=>Z.eqb actual expected | None=>false end.
Definition fma_constantsb (blocks tiles subs:Z) :=
  option_z_is (fma_index_constant fma_roots (loop_lower (shape_fold shape))) 0 &&
  option_z_is (fma_index_constant fma_roots (loop_upper (shape_fold shape))) blocks &&
  option_z_is (fma_index_constant fma_roots (loop_step (shape_fold shape))) 1 &&
  option_z_is (fma_index_constant fma_roots (loop_lower (shape_sub shape))) 0 &&
  option_z_is (fma_index_constant fma_roots (loop_upper (shape_sub shape))) subs &&
  option_z_is (fma_index_constant fma_roots (loop_step (shape_sub shape))) 1 &&
  option_z_is (fma_f32_constant fma_roots (shape_fold_initial shape)) 0 &&
  option_z_is (fma_index_constant fma_roots (candidate_tiles candidate)) tiles &&
  option_z_is (fma_index_constant fma_roots (candidate_width candidate)) (32*fma_lanes) &&
  option_z_is (fma_index_constant fma_roots (candidate_thirty_two candidate)) 32 &&
  forallb (fun pair=>option_z_is (fma_index_constant fma_roots (lane_offset (snd pair))) (32*fst pair)) (candidate_lane_list candidate).
Definition fma_rangesb (blocks tiles subs:Z) :=
  (0<?blocks) && (0<=?tiles) && (blocks<=?tiles*fma_lanes) &&
  (tiles*(32*fma_lanes)+32*fma_lanes<?scalar_modulus iw Index) &&
  (blocks<?scalar_half iw Index) && (tiles<?scalar_half iw Index) && (0<=?subs) && (subs<?scalar_half iw Index) &&
  Nat.leb 1 (length (candidate_lanes candidate)).
Definition fma_provenance_budgetb (blocks subs:Z) : bool :=
  let count:=(Z.to_nat blocks*(Z.to_nat subs*length (shape_term_fmas shape)))%nat in
  (fma_provenanceb shape && Nat.leb count 2304) ||
  match nf4_provenanceb params premises shape with
  | Some (Bs,Bx)=>Z.leb (Z.of_nat count) 65536 && Z.leb (Z.of_nat count*2^(Bs+Bx+298)) (2^420)
  | None=>false end.
Definition fma_parameter_id (position:nat) := fst (nth position params (0%nat,ScalarType Index)).
Definition fma_separated_position (out position:nat) :=
  Nat.ltb position (length params) && existsb (fun pair=>Nat.eqb (fst pair) position && Nat.eqb (snd pair) out) separations.
Definition fma_store_parameterb (out:nat) :=
  match nth_error params out with
  | Some (id,FloatingMemrefType Binary32 _)=>Nat.eqb id (shape_store_view shape)
  | _=>false end.
Definition fma_header_ids :=
  [loop_lower (shape_outer shape);loop_upper (shape_outer shape);loop_step (shape_outer shape);
   loop_induction (shape_outer shape);loop_lower (shape_row shape);loop_upper (shape_row shape);loop_step (shape_row shape)].

Record fma_kernel_static := {
  ks_tile:fma_tile_static shape candidate;
  ks_base:nat; ks_out:nat; ks_positions:list nat; ks_tree:join_tree;
  ks_blocks:Z; ks_tiles:Z; ks_subs:Z;
  ks_views:=map fma_parameter_id ks_positions;
  ks_inner:=kernel_unbound shape (tile_inner_ids _ _ ks_tile);
  ks_Tree:describe_join_tree (candidate_fulls candidate) (shape_fold_result shape) (candidate_tree candidate)=Some ks_tree;
  ks_FullsDistinct:NoDup (candidate_fulls candidate);
  ks_Provenance:fma_provenance_budgetb ks_blocks ks_subs=true;
  ks_SetupScoped:scoped_prefix (below ks_base) (fun id=>id) (shape_row_setup shape) (shape_row_setup shape);
  ks_PostScoped:scoped_prefix (post_scope ks_base shape) (fun id=>id) (shape_row_post shape) (shape_row_post shape);
  ks_BlockScoped:scoped_prefix (below ks_base) (fun id=>id) (shape_block_prefix shape) (shape_block_prefix shape);
  ks_TermScoped:scoped_prefix (below ks_base) (fun id=>id) (shape_term_prefix shape) (shape_term_prefix shape);
  ks_OuterSetupScoped:scoped_prefix (below ks_base) (fun id=>id) (shape_outer_setup shape) (shape_outer_setup shape);
  ks_Transport:forallb (transport_instructionb ks_views)
    (shape_row_setup shape++shape_row_post shape++(shape_block_prefix shape++shape_term_prefix shape)++
     shape_prefix shape++shape_outer_setup shape)=true;
  ks_ViewsScoped:forallb (post_scopeb ks_base shape) ks_views=true;
  ks_ShapeIds:forallb (belowb ks_base) (fma_shape_ids shape)=true;
  ks_StoreIds:forallb (post_scopeb ks_base shape) (shape_store_view shape::shape_store_indices shape)=true;
  ks_HeaderIds:forallb (belowb ks_base) fma_header_ids=true;
  ks_PostKeeps:memberb (shape_fold_result shape) (runtime_prefix_result_ids (shape_row_post shape))=false;
  ks_FreshResults:forallb (fun id=>Nat.eqb id (shape_fold_result shape) || negb (belowb ks_base id))
    (candidate_fulls candidate++runtime_prefix_result_ids (candidate_tree candidate))=true;
  ks_SetupAvoids:forallb (fun id=>negb (memberb id (tile_inner_ids _ _ ks_tile)) &&
    negb (Nat.eqb id (loop_induction (shape_fold shape))) && negb (Nat.eqb id (shape_fold_carry shape)))
    (runtime_prefix_result_ids (shape_row_setup shape))=true;
  ks_ExtraReadonly:forallb readonly_primitiveb (candidate_extra candidate)=true;
  ks_ExtraFresh:forallb (fun id=>negb (belowb ks_base id)) (runtime_prefix_result_ids (candidate_extra candidate))=true;
  ks_UnboundFresh:forallb (fun id=>negb (Nat.eqb id (loop_induction (shape_outer shape))) &&
    negb (Nat.eqb id (loop_induction (shape_row shape))) && negb (memberb id (runtime_prefix_result_ids (shape_outer_setup shape))))
    ks_inner=true;
  ks_UnboundRoot:forallb (fun id=>negb (memberb id (map fst params)) && negb (memberb id (runtime_prefix_result_ids fma_roots)))
    ks_inner=true;
  ks_Constants:fma_constantsb ks_blocks ks_tiles ks_subs=true;
  ks_Ranges:fma_rangesb ks_blocks ks_tiles ks_subs=true;
  ks_Store:fma_store_parameterb ks_out=true;
  ks_Positions:forallb (fma_separated_position ks_out) ks_positions=true;
  ks_ParametersDistinct:NoDup (map fst params)
}.

Fixpoint fma_find_position (id:nat) (items:list parameter) : option nat :=
  match items with
  | []=>None
  | (head,_)::rest=>if Nat.eqb head id then Some O else option_map S (fma_find_position id rest) end.
Definition fma_minimum (ids:list nat) := match ids with []=>O | head::rest=>fold_left Nat.min rest head end.

Definition certify_fma_kernel : option fma_kernel_static.
Proof.
  destruct (certify_tile_static shape candidate) as [tile|];[|exact None].
  destruct (describe_join_tree (candidate_fulls candidate) (shape_fold_result shape) (candidate_tree candidate)) as [tree|] eqn:Tree;
    [|exact None].
  destruct (NoDup_dec Nat.eq_dec (candidate_fulls candidate)) as [Fulls|];[|exact None].
  destruct (NoDup_dec Nat.eq_dec (map fst params)) as [Distinct|];[|exact None].
  destruct (fma_find_position (shape_store_view shape) params) as [out|];[|exact None].
  destruct (fma_index_constant fma_roots (loop_upper (shape_fold shape))) as [blocks|];[|exact None].
  destruct (fma_index_constant fma_roots (candidate_tiles candidate)) as [tiles|];[|exact None].
  destruct (fma_index_constant fma_roots (loop_upper (shape_sub shape))) as [subs|];[|exact None].
  destruct (fma_provenance_budgetb blocks subs) eqn:Provenance;[|exact None].
  pose (base:=fma_minimum (runtime_prefix_result_ids (candidate_extra candidate))).
  pose (positions:=filter (fun position=>fma_separated_position out position && negb (Nat.eqb position out)) (seq 0 (length params))).
  destruct (certify_scoped_below base (shape_row_setup shape)) as [SetupScoped|];[|exact None].
  destruct (certify_scoped_post base shape (shape_row_post shape)) as [PostScoped|];[|exact None].
  destruct (certify_scoped_below base (shape_block_prefix shape)) as [BlockScoped|];[|exact None].
  destruct (certify_scoped_below base (shape_term_prefix shape)) as [TermScoped|];[|exact None].
  destruct (certify_scoped_below base (shape_outer_setup shape)) as [OuterScoped|];[|exact None].
  destruct (forallb (transport_instructionb (map fma_parameter_id positions))
    (shape_row_setup shape++shape_row_post shape++(shape_block_prefix shape++shape_term_prefix shape)++
     shape_prefix shape++shape_outer_setup shape)) eqn:Transport;[|exact None].
  destruct (forallb (post_scopeb base shape) (map fma_parameter_id positions)) eqn:ViewsScoped;[|exact None].
  destruct (forallb (belowb base) (fma_shape_ids shape)) eqn:ShapeIds;[|exact None].
  destruct (forallb (post_scopeb base shape) (shape_store_view shape::shape_store_indices shape)) eqn:StoreIds;[|exact None].
  destruct (forallb (belowb base) fma_header_ids) eqn:HeaderIds;[|exact None].
  destruct (memberb (shape_fold_result shape) (runtime_prefix_result_ids (shape_row_post shape))) eqn:PostKeeps;[exact None|].
  destruct (forallb (fun id=>Nat.eqb id (shape_fold_result shape) || negb (belowb base id))
    (candidate_fulls candidate++runtime_prefix_result_ids (candidate_tree candidate))) eqn:Fresh;[|exact None].
  destruct (forallb (fun id=>negb (memberb id (tile_inner_ids _ _ tile)) &&
    negb (Nat.eqb id (loop_induction (shape_fold shape))) && negb (Nat.eqb id (shape_fold_carry shape)))
    (runtime_prefix_result_ids (shape_row_setup shape))) eqn:SetupAvoids;[|exact None].
  destruct (forallb readonly_primitiveb (candidate_extra candidate)) eqn:ExtraReadonly;[|exact None].
  destruct (forallb (fun id=>negb (belowb base id)) (runtime_prefix_result_ids (candidate_extra candidate))) eqn:ExtraFresh;[|exact None].
  destruct (forallb (fun id=>negb (Nat.eqb id (loop_induction (shape_outer shape))) &&
    negb (Nat.eqb id (loop_induction (shape_row shape))) && negb (memberb id (runtime_prefix_result_ids (shape_outer_setup shape))))
    (kernel_unbound shape (tile_inner_ids _ _ tile))) eqn:UnboundFresh;[|exact None].
  destruct (forallb (fun id=>negb (memberb id (map fst params)) && negb (memberb id (runtime_prefix_result_ids fma_roots)))
    (kernel_unbound shape (tile_inner_ids _ _ tile))) eqn:UnboundRoot;[|exact None].
  destruct (fma_constantsb blocks tiles subs) eqn:Constants;[|exact None].
  destruct (fma_rangesb blocks tiles subs) eqn:Ranges;[|exact None].
  destruct (fma_store_parameterb out) eqn:Store;[|exact None].
  destruct (forallb (fma_separated_position out) positions) eqn:Positions;[|exact None].
  exact (Some {|ks_tile:=tile;ks_base:=base;ks_out:=out;ks_positions:=positions;ks_tree:=tree;
    ks_blocks:=blocks;ks_tiles:=tiles;ks_subs:=subs;
    ks_Tree:=Tree;ks_FullsDistinct:=Fulls;ks_Provenance:=Provenance;
    ks_SetupScoped:=SetupScoped;ks_PostScoped:=PostScoped;ks_BlockScoped:=BlockScoped;ks_TermScoped:=TermScoped;
    ks_OuterSetupScoped:=OuterScoped;ks_Transport:=Transport;ks_ViewsScoped:=ViewsScoped;ks_ShapeIds:=ShapeIds;
    ks_StoreIds:=StoreIds;ks_HeaderIds:=HeaderIds;ks_PostKeeps:=PostKeeps;ks_FreshResults:=Fresh;ks_SetupAvoids:=SetupAvoids;
    ks_ExtraReadonly:=ExtraReadonly;ks_ExtraFresh:=ExtraFresh;ks_UnboundFresh:=UnboundFresh;ks_UnboundRoot:=UnboundRoot;
    ks_Constants:=Constants;ks_Ranges:=Ranges;ks_Store:=Store;ks_Positions:=Positions;ks_ParametersDistinct:=Distinct|}).
Defined.
End Certificate.
