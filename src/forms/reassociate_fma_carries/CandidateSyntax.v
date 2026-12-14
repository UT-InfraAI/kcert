(** * Decoded shape of the reassociated candidate.
    The candidate keeps every instruction of the original except the fold,
    adds root constants before the outer loop, and replaces the fold by a tile
    loop with one carry per lane and a join tree whose root binds the original
    fold result. A lane is a capture prefix, a renamed copy of the block
    prefix, and a renamed sub-block loop whose body guards a renamed copy of
    the original sub-block body with the lane activity flag. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits FloatingMode FloatingCompute FloatingOps RuntimeBinding StructuredIR.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax.
Import ListNotations.
Open Scope nat_scope.

Record fma_lane_shape := {
  lane_tile_base:nat; lane_virtual:nat; lane_raw:nat; lane_block:nat; lane_active:nat;
  lane_mul:scalar_operation; lane_add:scalar_operation; lane_div:scalar_operation; lane_rem:scalar_operation; lane_less:scalar_operation;
  lane_offset:nat;
  lane_captures:list structured_instruction;
  lane_prefix:list structured_instruction;
  lane_sub:fma_loop_header;
  lane_sub_carry:nat;
  lane_carry:nat;
  lane_sum:nat;
  lane_guard:nat;
  lane_term:structured_region
}.
Record fma_candidate_shape := {
  candidate_extra:list structured_instruction;
  candidate_tiles:nat;
  candidate_width:nat;
  candidate_thirty_two:nat;
  candidate_tile:nat;
  candidate_lanes:list fma_lane_shape;
  candidate_fulls:list nat;
  candidate_tree:list structured_instruction
}.
Definition render_lane_index (shape:fma_source_shape) (candidate:fma_candidate_shape) (lane:fma_lane_shape) :=
  [ScalarInstruction (lane_tile_base lane) (lane_mul lane) [candidate_tile candidate;candidate_width candidate];
   ScalarInstruction (lane_virtual lane) (lane_add lane) [lane_tile_base lane;lane_offset lane];
   ScalarInstruction (lane_raw lane) (lane_div lane) [lane_virtual lane;candidate_thirty_two candidate];
   ScalarInstruction (lane_block lane) (lane_rem lane) [lane_raw lane;loop_upper (shape_fold shape)];
   ScalarInstruction (lane_active lane) (lane_less lane) [lane_raw lane;loop_upper (shape_fold shape)]]++lane_captures lane.
Definition render_lane_sub (lane:fma_lane_shape) :=
  ForInstruction (loop_lower (lane_sub lane)) (loop_upper (lane_sub lane)) (loop_step (lane_sub lane)) (loop_induction (lane_sub lane))
    [lane_sub_carry lane] [lane_carry lane] [lane_sum lane] [fma_f32]
    (RegionDo (IfInstruction (lane_active lane) [lane_guard lane] [fma_f32] (lane_term lane) (RegionEnd YieldExit [lane_sub_carry lane]))
      (RegionEnd YieldExit [lane_guard lane])).
Definition render_lane shape candidate lane :=
  render_lane_index shape candidate lane++lane_prefix lane++[render_lane_sub lane].
Definition render_candidate_tile (shape:fma_source_shape) (candidate:fma_candidate_shape) :=
  ForInstruction (loop_lower (shape_fold shape)) (candidate_tiles candidate) (loop_step (shape_fold shape)) (candidate_tile candidate)
    (map lane_carry (candidate_lanes candidate)) (repeat (shape_fold_initial shape) (length (candidate_lanes candidate)))
    (candidate_fulls candidate) (repeat fma_f32 (length (candidate_lanes candidate)))
    (fma_region_of (flat_map (render_lane shape candidate) (candidate_lanes candidate)) YieldExit (map lane_sum (candidate_lanes candidate))).
Definition render_fma_candidate (shape:fma_source_shape) (candidate:fma_candidate_shape) :=
  render_fma_kernel shape (candidate_extra candidate) (render_candidate_tile shape candidate::candidate_tree candidate).

(** ** Recovering the candidate shape from the decoded body *)
Fixpoint fma_split_at {A} (count:nat) (items:list A) : option (list A*list A) :=
  match count,items with
  | O,_=>Some ([],items)
  | S rest,head::tail=>match fma_split_at rest tail with Some (first,second)=>Some (head::first,second) | None=>None end
  | S _,[]=>None end.
Definition propose_lane (prefix_length capture_count:nat) (instructions:list structured_instruction) : option fma_lane_shape :=
  match fma_split_at 5 instructions with
  | Some ([ScalarInstruction tile_base mul [_;_];ScalarInstruction virtual add [_;offset];ScalarInstruction raw div [_;_];
           ScalarInstruction block rem [_;_];ScalarInstruction active less [_;_]],rest)=>
    match fma_split_at capture_count rest with
    | Some (captures,rest)=>match fma_split_at prefix_length rest with
      | Some (prefix,[ForInstruction lower upper step induction [sub_carry] [carry] [sum] [_]
          (RegionDo (IfInstruction _ [guard] [_] term _) _)])=>
        Some {|lane_tile_base:=tile_base;lane_virtual:=virtual;lane_raw:=raw;lane_block:=block;lane_active:=active;
          lane_mul:=mul;lane_add:=add;lane_div:=div;lane_rem:=rem;lane_less:=less;lane_offset:=offset;lane_captures:=captures;
          lane_prefix:=prefix;lane_sub:={|loop_lower:=lower;loop_upper:=upper;loop_step:=step;loop_induction:=induction|};
          lane_sub_carry:=sub_carry;lane_carry:=carry;lane_sum:=sum;lane_guard:=guard;lane_term:=term|}
      | _=>None end
    | None=>None end
  | _=>None end.
Fixpoint propose_lanes (fuel:nat) (lane_length prefix_length capture_count:nat) (instructions:list structured_instruction)
  : option (list fma_lane_shape) :=
  match instructions,fuel with
  | [],_=>Some []
  | _,O=>None
  | _,S fuel=>match fma_split_at lane_length instructions with
    | Some (chunk,rest)=>match propose_lane prefix_length capture_count chunk,propose_lanes fuel lane_length prefix_length capture_count rest with
      | Some lane,Some lanes=>Some (lane::lanes) | _,_=>None end
    | None=>None end end.
Definition propose_fma_candidate (shape:fma_source_shape) (capture_count:nat) (body:structured_region) : option fma_candidate_shape :=
  let '(root,_,_):=fma_region_spine body in
  match fma_split_at (length (shape_prefix shape)) root with
  | Some (_,rest)=>match fma_split_last rest with
    | Some (extra,outer)=>match fma_void_loop outer with
      | Some (_,outer_body)=>let '(outer_instructions,_,_):=fma_region_spine outer_body in
        match fma_split_last outer_instructions with
        | Some (_,row)=>match fma_void_loop row with
          | Some (_,row_body)=>let '(row_instructions,_,_):=fma_region_spine row_body in
            match fma_split_at (length (shape_row_setup shape)) row_instructions with
            | Some (_,ForInstruction _ tiles _ tile carries _ fulls _ tile_body::rest)=>
              match fma_split_at (length rest-length (shape_row_post shape)-1) rest with
              | Some (tree,_)=>let '(tile_instructions,_,_):=fma_region_spine tile_body in
                let lane_length:=5+capture_count+length (shape_block_prefix shape)+1 in
                match propose_lanes (length tile_instructions) lane_length (length (shape_block_prefix shape)) capture_count tile_instructions,
                  tile_instructions with
                | Some lanes,ScalarInstruction _ _ [_;width]::_::ScalarInstruction _ _ [_;thirty_two]::_=>
                  Some {|candidate_extra:=extra;candidate_tiles:=tiles;candidate_width:=width;candidate_thirty_two:=thirty_two;
                    candidate_tile:=tile;candidate_lanes:=lanes;candidate_fulls:=fulls;candidate_tree:=tree|}
                | _,_=>None end
              | None=>None end
            | _=>None end
          | None=>None end
        | None=>None end
      | None=>None end
    | None=>None end
  | None=>None end.
Definition describe_fma_candidate (shape:fma_source_shape) (capture_count:nat) (body:structured_region) : option fma_candidate_shape :=
  match propose_fma_candidate shape capture_count body with
  | Some candidate=>if structured_region_equalb (render_fma_candidate shape candidate) body then Some candidate else None
  | None=>None end.
Theorem describe_fma_candidate_sound : forall shape capture_count body candidate,
  describe_fma_candidate shape capture_count body=Some candidate -> body=render_fma_candidate shape candidate.
Proof.
  intros shape capture_count body candidate Described;unfold describe_fma_candidate in Described.
  destruct (propose_fma_candidate shape capture_count body) as [proposed|];[|discriminate].
  destruct (structured_region_equalb (render_fma_candidate shape proposed) body) eqn:Same;[|discriminate].
  injection Described as <-;apply structured_region_equalb_spec in Same;symmetry;exact Same.
Qed.
