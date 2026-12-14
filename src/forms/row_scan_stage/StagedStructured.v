(** * Decoded form of the staged row-scan candidate.
    The structure mirrors [StagedNormalized] instruction by instruction; the pass
    checks that the actual decoder produces exactly this region. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits FloatingMode FloatingCompute FloatingOps RuntimeTypes StructuredIR.
From Kcert.Spec.target Require Import Barrier.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses.phases Require Import ScalarSteps.
From Kcert.Forms.row_scan_stage Require Import StagedNormalized.
Import ListNotations.
Open Scope Z_scope.

Record staged_shape := {
  shape_rows_per_block:nat;
  shape_chunks:nat;
  shape_columns:Z;
  shape_initial_bits:Z;
  shape_operation:floating_operation;
  shape_acc_first:bool;
  shape_exclusive:bool;   (* the scan stores the carry before applying the operation *)
  shape_reverse:bool;     (* scan position c of a row is column C-1-c *)
  shape_masked:bool;      (* the element is x times the converted byte of a 32-bit mask word *)
  shape_weight_signed:bool;
  shape_weight_mode:floating_rounding;
  shape_product_mode:floating_rounding;
  shape_product_code:floating_compute_binary_operation;
}.
(** A masked scan converts the mask byte to FP32 and multiplies the input element by it. *)
Definition shape_weight (shape:staged_shape) :=
  FloatFromInteger (shape_weight_signed shape) W32 Binary32 (shape_weight_mode shape).
Definition shape_product (shape:staged_shape) := FloatBinary Binary32 (shape_product_mode shape) (shape_product_code shape).

(** The column of scan position [column]: itself, or mirrored for a reverse scan. *)
Definition s_flip (shape:staged_shape) (column:Z) :=
  if shape_reverse shape then (shape_columns shape-1-column)%Z else column.

Section Structured.
Variable shape:staged_shape.
Local Notation R:=(shape_rows_per_block shape).
Local Notation K:=(shape_chunks shape).
Definition s_width:=(32*Z.of_nat K)%Z.
Definition s_pitch:=(s_width+1)%Z.
Definition s_members:=seq 0 R.
Definition s_chunks:=seq 0 K.
Definition s_pairs:=list_prod s_members s_chunks.
Definition s_pair (pair:nat*nat):=(fst pair*K+snd pair)%nat.
(** A masked scan's mask words: one per lane per four chunks, in a second tile of pitch [8K+1]. *)
Definition s_wchunks:=seq 0 (K/4).
Definition s_wpairs:=list_prod s_members s_wchunks.
Definition s_wpair (pair:nat*nat):=(fst pair*(K/4)+snd pair)%nat.
Definition s_mpitch:=(8*Z.of_nat K+1)%Z.

Definition s_constant id value:=ScalarInstruction id (index_constant value) [].
Definition s_add id left right:=ScalarInstruction id (index_binary Add) [left;right].
(** Positions advance along the scan order: up the row, or down it for a reverse scan. *)
Definition s_step_code:=if shape_reverse shape then Sub else Add.
Definition s_step id left right:=ScalarInstruction id (index_binary s_step_code) [left;right].
Definition s_offset_value chunk:=if shape_reverse shape then shape_columns shape-1-32*Z.of_nat chunk else 32*Z.of_nat chunk.
Definition s_multiply id left right:=ScalarInstruction id (index_binary Mul) [left;right].
Definition s_below id left right:=ScalarInstruction id index_below [left;right].
Definition s_both id left right:=ScalarInstruction id flag_both [left;right].
Definition s_choose id condition yes no:=ScalarInstruction id index_select [condition;yes;no].
Definition s_float id raw:=FloatingInstruction id (FloatConstant Binary32 raw) [].
Definition s_query id kind:=GpuIdentityInstruction id {|identity_kind:=kind;identity_axis:=AxisX;identity_result:=Index;
  identity_operands:=[];identity_properties:=[]|} [].
Definition s_barrier site:=BarrierInstruction {|barrier_site:=site;barrier_operand_types:=[];barrier_result_types:=[];
  barrier_properties:=[]|} [].
Definition s_block instructions ending:=fold_right RegionDo ending instructions.
Definition f32_type:=FloatingType Binary32.
Definition s_operation id acc value:=
  FloatingInstruction id (shape_operation shape) (if shape_acc_first shape then [acc;value] else [value;acc]).
(** The masked element's 32-bit scalar operations. *)
Definition index_to_word := {|scalar_instruction:=Cast IndexCastU;scalar_operands:=[Index];scalar_result:=Integer W32;scalar_properties:=[]|}.
Definition word_binary opcode := {|scalar_instruction:=Binary opcode;scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W32;
  scalar_properties:=[]|}.
Definition word_constant value := {|scalar_instruction:=Constant value;scalar_operands:=[];scalar_result:=Integer W32;scalar_properties:=[]|}.
Definition s_masked {A} (items:list A) := if shape_masked shape then items else [].

Definition s_member_setup member:=[
  s_constant (id_member member) (Z.of_nat member);s_add (id_row member) id_first (id_member member);
  s_below (id_active member) (id_row member) id_rows;s_multiply (id_row_base member) (id_row member) id_columns].
Definition s_chunk_setup chunk:=[s_constant (id_offset chunk) (s_offset_value chunk);s_step (id_column chunk) (id_offset chunk) id_lane].
Definition s_pair_setup (pair:nat*nat):=let p:=s_pair pair in [
  s_add (id_global p) (id_row_base (fst pair)) (id_column (snd pair));
  s_constant (id_cell_offset p) (Z.of_nat (fst pair)*s_pitch+32*Z.of_nat (snd pair));
  s_add (id_tile_cell p) (id_cell_offset p) id_lane].
Definition s_first_load (pair:nat*nat):=let p:=s_pair pair in
  IfInstruction (id_active (fst pair)) [id_first_value p] [f32_type]
    (RegionDo (LoadInstruction id_branch id_input [id_global p]) (RegionEnd YieldExit [id_branch]))
    (RegionEnd YieldExit [id_filler]).
(** The masked prefix: word constants, then each member's word row, each word chunk's column, each word pair's
    index and cell, and its first word, loaded as a bit pattern. *)
Definition s_mask_constants:=[
  s_constant id_four 4;s_constant id_eight 8;ScalarInstruction id_byte_mask (word_constant 255) [];
  s_constant id_mpitch s_mpitch;s_constant id_wcolumns (shape_columns shape/4);s_multiply id_own_mbase id_lane id_mpitch].
Definition s_word_member_setup member:=[s_multiply (id_row_wbase member) (id_row member) id_wcolumns].
Definition s_word_chunk_setup chunk:=[s_constant (id_woffset chunk) (32*Z.of_nat chunk);s_add (id_wcolumn chunk) (id_woffset chunk) id_lane].
Definition s_word_pair_setup (pair:nat*nat):=let w:=s_wpair pair in [
  s_add (id_wglobal w) (id_row_wbase (fst pair)) (id_wcolumn (snd pair));
  s_constant (id_wcell_offset w) (Z.of_nat (fst pair)*s_mpitch+32*Z.of_nat (snd pair));
  s_add (id_wcell w) (id_wcell_offset w) id_lane].
Definition s_word_branch index:=
  RegionDo (LoadInstruction id_wraw id_mask [index])
  (RegionDo (FloatingInstruction id_wbranch (FloatBitcast true Binary32) [id_wraw]) (RegionEnd YieldExit [id_wbranch])).
Definition s_word_first_load (pair:nat*nat):=let w:=s_wpair pair in
  IfInstruction (id_active (fst pair)) [id_wfirst w] [f32_type] (s_word_branch (id_wglobal w)) (RegionEnd YieldExit [id_filler]).
Definition s_mask_prefix:=s_mask_constants++flat_map s_word_member_setup s_members++flat_map s_word_chunk_setup s_wchunks++
  flat_map s_word_pair_setup s_wpairs++map s_word_first_load s_wpairs.
Definition s_base_prefix:=[
  s_constant id_zero 0;s_constant id_one 1;s_constant id_group (Z.of_nat R);s_constant id_width s_width;
  s_constant id_pitch s_pitch;s_constant id_columns (shape_columns shape);
  s_float id_initial (shape_initial_bits shape);s_float id_filler 0;
  s_query id_lane GpuThreadId;s_query id_block GpuBlockId;
  s_multiply id_first id_block id_group;s_add id_own_row id_first id_lane;
  s_below id_owner_lane id_lane id_group;s_below id_owner_active id_own_row id_rows;
  s_both id_owner id_owner_lane id_owner_active;s_multiply id_own_base id_lane id_pitch;
  s_choose id_scan_bound id_owner id_width id_zero]++
  flat_map s_member_setup s_members++flat_map s_chunk_setup s_chunks++flat_map s_pair_setup s_pairs++map s_first_load s_pairs.
Definition s_prefix:=s_base_prefix++s_masked s_mask_prefix.

Definition s_word_stores member:=
  map (fun chunk=>StoreInstruction id_mtile (id_wcarried (s_wpair (member,chunk))) [id_wcell (s_wpair (member,chunk))]) s_wchunks.
Definition s_copy_in member:=
  IfInstruction (id_active member) [] []
    (s_block (map (fun chunk=>StoreInstruction id_tile (id_carried (s_pair (member,chunk))) [id_tile_cell (s_pair (member,chunk))]) s_chunks++
      s_masked (s_word_stores member))
      (RegionEnd YieldExit []))
    (RegionEnd YieldExit []).
Definition s_fetch member:=s_both (id_fetch member) (id_active member) id_more.
Definition s_next_load (pair:nat*nat):=let p:=s_pair pair in [
  s_step (id_next_index p) (id_global p) id_next_start;
  IfInstruction (id_fetch (fst pair)) [id_next_value p] [f32_type]
    (RegionDo (LoadInstruction id_branch id_input [id_next_index p]) (RegionEnd YieldExit [id_branch]))
    (RegionEnd YieldExit [id_carried p])].
Definition s_word_next_load (pair:nat*nat):=let w:=s_wpair pair in [
  s_add (id_wnext_index w) (id_wglobal w) id_next_wstart;
  IfInstruction (id_fetch (fst pair)) [id_wnext_value w] [f32_type] (s_word_branch (id_wnext_index w))
    (RegionEnd YieldExit [id_wcarried w])].
(** The masked element of scan position [j]: byte [j mod 4] of the row's mask word [j / 4], converted,
    times the staged input word. *)
Definition s_element:=s_masked [
  ScalarInstruction id_jq (index_binary DivU) [id_j;id_four];ScalarInstruction id_jr (index_binary RemU) [id_j;id_four];
  s_add id_mc id_own_mbase id_jq;LoadInstruction id_wf id_mtile [id_mc];
  FloatingInstruction id_word (FloatBitcast false Binary32) [id_wf];
  ScalarInstruction id_shift_index (index_binary Mul) [id_jr;id_eight];ScalarInstruction id_shift index_to_word [id_shift_index];
  ScalarInstruction id_shifted (word_binary ShiftRightU) [id_word;id_shift];ScalarInstruction id_byte (word_binary And) [id_shifted;id_byte_mask];
  FloatingInstruction id_weight (shape_weight shape) [id_byte];FloatingInstruction id_product (shape_product shape) [id_x;id_weight]].
Definition s_value:=if shape_masked shape then id_product else id_x.
Definition s_scan_body:=
  s_block ([s_add id_cell id_own_base id_j;LoadInstruction id_x id_tile [id_cell]]++s_element++[s_operation id_sum id_acc s_value;
    StoreInstruction id_tile (if shape_exclusive shape then id_acc else id_sum) [id_cell]]) (RegionEnd YieldExit [id_sum]).
Definition s_scan:=ForInstruction id_zero id_scan_bound id_one id_j [id_acc] [id_carry] [id_next] [f32_type] s_scan_body.
Definition s_copy_out member:=
  IfInstruction (id_active member) [] []
    (s_block (flat_map (fun chunk=>let p:=s_pair (member,chunk) in [
      s_step (id_out_index chunk) (id_global p) id_start;LoadInstruction (id_out_value chunk) id_tile [id_tile_cell p];
      StoreInstruction id_output (id_out_value chunk) [id_out_index chunk]]) s_chunks) (RegionEnd YieldExit []))
    (RegionEnd YieldExit []).
Definition s_carried_ids:=map (fun pair=>id_carried (s_pair pair)) s_pairs++s_masked (map (fun pair=>id_wcarried (s_wpair pair)) s_wpairs).
Definition s_next_values:=map (fun pair=>id_next_value (s_pair pair)) s_pairs++
  s_masked (map (fun pair=>id_wnext_value (s_wpair pair)) s_wpairs).
Definition s_tile_types:=f32_type::map (fun _=>f32_type) s_pairs++s_masked (map (fun _=>f32_type) s_wpairs).
Definition s_phase_copy:=map s_copy_in s_members.
Definition s_phase_scan:=[s_add id_next_start id_start id_width;s_below id_more id_next_start id_columns]++
  s_masked [ScalarInstruction id_next_wstart (index_binary DivU) [id_next_start;id_four]]++
  map s_fetch s_members++flat_map s_next_load s_pairs++s_masked (flat_map s_word_next_load s_wpairs)++[s_scan].
Definition s_phase_out:=map s_copy_out s_members.
Definition s_tile_body:=
  s_block (s_phase_copy++[s_barrier site_copy]++s_phase_scan++[s_barrier site_scan]++s_phase_out++[s_barrier site_out])
    (RegionEnd YieldExit (id_next::s_next_values)).
Definition s_tile_loop:=
  ForInstruction id_zero id_columns id_width id_start (id_carry::s_carried_ids)
    (id_initial::map (fun pair=>id_first_value (s_pair pair)) s_pairs++s_masked (map (fun pair=>id_wfirst (s_wpair pair)) s_wpairs))
    (id_last::map (fun pair=>id_result (s_pair pair)) s_pairs++s_masked (map (fun pair=>id_wresult (s_wpair pair)) s_wpairs))
    s_tile_types s_tile_body.
Definition s_staged_body:=s_block (s_prefix++[s_tile_loop]) (RegionEnd ReturnExit []).
End Structured.
