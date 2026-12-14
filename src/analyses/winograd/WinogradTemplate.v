(** * The accepted decoded Winograd F(2x2, 3x3) source (#466).

    The source of bench/problems/kernelbench_conv_transpose_common/winograd.py in the output-fold
    shape of [warp_fold_syntax]:

    root constants;
    for r < rows { the row block (batch, channel, base, weight base, output base);
      for p < OH*OW { the column prefix block (tile coordinates, inside flags and offsets of the
          4x4 patch);
        m[16] = for ic < IC iter_args(acc[16] = +0) { the body block (patch and weight loads,
          input and weight transforms, 16 FMAs); yield };
        the tail block (output transform, selection by tile position, output index);
        output[out_index] = y } }

    Every block is one of the constant positional programs of WinogradPrograms.v (or
    [wg_row_program] below), checked by erased equality; the identities of the inputs are proposed
    from the body's own operands, then the links between the blocks and every root constant are
    checked. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes StaticTypes StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import WinogradConv.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate.
From Kcert.Analyses.winograd Require Import WinogradBlock WinogradPrograms.
Import ListNotations.
Open Scope nat_scope.

(** The row block: inputs 0 r, 1 out_channels, 2 batch_stride, 3 taps, 4 out_length. *)
Definition wg_row_program : list wb_instr := [
  WbScalar (tc_index_op DivU) [WbIn 0;WbIn 1];
  WbScalar (tc_index_op RemU) [WbIn 0;WbIn 1];
  WbScalar (tc_index_op Mul) [WbRes 0;WbIn 2];
  WbScalar (tc_index_op Mul) [WbRes 1;WbIn 3];
  WbScalar (tc_index_op Mul) [WbIn 0;WbIn 4]].
Definition wg_row_program_inputs := 5.

(** ** Proposal: the identity of input [k] is the first operand that names it. *)
Definition wb_actual_operands (a:structured_instruction) := match a with
  | ScalarInstruction _ _ ops | FloatingInstruction _ _ ops=>ops
  | LoadInstruction _ v ops=>v::ops | _=>[] end.
Definition wb_formal_operands i := match i with
  | WbScalar _ os | WbFloat _ os=>os
  | WbLoad v o=>WbIn v::[o] end.
Definition wb_pairs prog (body:list structured_instruction) : list (nat*nat) :=
  flat_map (fun '(i,a)=>flat_map (fun '(o,id)=>match o with WbIn k=>[(k,id)] | WbRes _=>[] end)
    (combine (wb_formal_operands i) (wb_actual_operands a))) (combine prog body).
Definition wb_propose_inputs prog n body :=
  map (fun k=>match find (fun '(k',_)=>Nat.eqb k' k) (wb_pairs prog body) with Some (_,id)=>id | None=>0 end) (seq 0 n).
Definition wb_results (body:list structured_instruction) := map tc_result body.

(** A block check: the body is the printed program over the proposed inputs and its own results. *)
Definition wb_blockb prog n (inputs:list nat) (body:list structured_instruction) :=
  Nat.eqb (List.length inputs) n && wb_wellformed n prog && Nat.eqb (List.length body) (List.length prog) &&
  tc_instructions_equalb (map tc_erase body) (wb_instructions inputs (wb_results body) prog).

Record wg_ids := {wgi_row:list nat; wgi_prefix:list nat; wgi_body:list nat; wgi_tail:list nat}.
Definition wg_propose syntax : wg_ids :=
  {|wgi_row:=wb_propose_inputs wg_row_program wg_row_program_inputs (wf_row_prefix syntax);
    wgi_prefix:=wb_propose_inputs wg_prefix_program wg_prefix_program_inputs (wf_column_prefix syntax);
    wgi_body:=wb_propose_inputs wg_body_program wg_body_program_inputs (wf_body syntax);
    wgi_tail:=wb_propose_inputs wg_tail_program wg_tail_program_inputs (wf_tail syntax)|}.

(** Named inputs. *)
Definition wg_row_input ids k := nth k (wgi_row ids) 0.
Definition wg_prefix_input ids k := nth k (wgi_prefix ids) 0.
Definition wg_body_input ids k := nth k (wgi_body ids) 0.
Definition wg_tail_input ids k := nth k (wgi_tail ids) 0.
Definition wg_input_view ids := wg_body_input ids 7.
Definition wg_weight_view ids := wg_body_input ids 8.

(** ** The shape the source declares *)
Definition wg_root_index root id := match tc_root_constant root id Index with Some v=>if (0<=?v)%Z then Some (Z.to_nat v) else None | None=>None end.
Definition wg_source_shape syntax ids : option wg_shape :=
  let root:=wf_root syntax in
  match wg_root_index root (wg_row_input ids 1),wg_root_index root (wf_count syntax),
    wg_root_index root (wg_prefix_input ids 9),wg_root_index root (wg_prefix_input ids 14),
    wg_root_index root (wg_prefix_input ids 6),wg_root_index root (wg_prefix_input ids 11) with
  | Some oc,Some ic,Some h,Some w,Some ph,Some pw=>
      Some {|wg_oc:=oc;wg_ic:=ic;wg_height:=h;wg_width:=w;wg_pad_h:=ph;wg_pad_w:=pw|}
  | _,_,_,_,_,_=>None end.

(** ** The check *)
Fixpoint wg_root_float (root:list structured_instruction) id raw : bool := match root with
  | []=>false
  | FloatingInstruction result (FloatConstant Binary32 r) []::rest=>(Nat.eqb result id && Z.eqb r raw) || wg_root_float rest id raw
  | _::rest=>wg_root_float rest id raw end.
Definition wg_shift pad extent := if Nat.eqb pad 0 then 0 else extent-pad.
Definition wg_constantb root id (value:nat) := tc_constant_is root id Index (Z.of_nat value).
(** The executable form: [tc_fast_z] instead of the unary [Z.of_nat] (#466: plane-sized constants). *)
Definition wg_fast_constantb root id (value:nat) := tc_constant_is root id Index (tc_fast_z value).
Lemma wg_fast_constantb_spec : forall root id value,wg_fast_constantb root id value=wg_constantb root id value.
Proof. intros;unfold wg_fast_constantb,wg_constantb;rewrite tc_fast_z_spec;reflexivity. Qed.

Definition wg_links syntax ids :=
  let row:=wb_results (wf_row_prefix syntax) in let prefix:=wb_results (wf_column_prefix syntax) in
  let body:=wb_results (wf_body syntax) in let tail:=wb_results (wf_tail syntax) in
  Nat.eqb (wg_row_input ids 0) (wf_row syntax) &&
  Nat.eqb (wg_prefix_input ids 0) (wf_column syntax) &&
  Nat.eqb (wg_body_input ids 0) (wf_induction syntax) &&
  Nat.eqb (wg_body_input ids 2) (nth 2 row 0) && Nat.eqb (wg_body_input ids 4) (nth 3 row 0) &&
  tc_nat_listb (firstn 16 (skipn 18 (wgi_body ids))) (wf_arguments syntax) &&
  tc_nat_listb (firstn 16 (skipn 34 (wgi_body ids))) (map (fun k=>nth k prefix 0) wg_prefix_inside_positions) &&
  tc_nat_listb (firstn 16 (skipn 50 (wgi_body ids))) (map (fun k=>nth k prefix 0) wg_prefix_offset_positions) &&
  tc_nat_listb (wf_yields syntax) (map (fun k=>nth k body 0) wg_body_yield_positions) &&
  tc_nat_listb (firstn 16 (wgi_tail ids)) (wf_results syntax) &&
  Nat.eqb (wg_tail_input ids 16) (nth wg_prefix_oh_position prefix 0) &&
  Nat.eqb (wg_tail_input ids 17) (nth wg_prefix_ow_position prefix 0) &&
  Nat.eqb (wg_tail_input ids 20) (nth 4 row 0) && Nat.eqb (wg_tail_input ids 21) (wf_column syntax) &&
  Nat.eqb (wf_value syntax) (nth wg_tail_value_position tail 0) &&
  Nat.eqb (wf_index syntax) (nth wg_tail_index_position tail 0).

Definition wg_constants syntax ids s :=
  let root:=wf_root syntax in
  let H:=wg_height s in let W:=wg_width s in let OC:=wg_oc s in let IC:=wg_ic s in
  wg_fast_constantb root (wg_row_input ids 1) OC && wg_fast_constantb root (wg_row_input ids 2) (IC*wg_plane s) &&
  wg_fast_constantb root (wg_row_input ids 3) 9 && wg_fast_constantb root (wg_row_input ids 4) (wg_out_plane s) &&
  wg_fast_constantb root (wg_prefix_input ids 1) (wg_out_w s) &&
  wg_fast_constantb root (wg_prefix_input ids 2) 0 && wg_fast_constantb root (wg_prefix_input ids 3) 1 &&
  wg_fast_constantb root (wg_prefix_input ids 4) 2 && wg_fast_constantb root (wg_prefix_input ids 5) 3 &&
  wg_fast_constantb root (wg_prefix_input ids 6) (wg_pad_h s) && wg_fast_constantb root (wg_prefix_input ids 7) (H+wg_pad_h s-1) &&
  wg_fast_constantb root (wg_prefix_input ids 8) (wg_shift (wg_pad_h s) H) && wg_fast_constantb root (wg_prefix_input ids 9) H &&
  wg_fast_constantb root (wg_prefix_input ids 10) W &&
  wg_fast_constantb root (wg_prefix_input ids 11) (wg_pad_w s) && wg_fast_constantb root (wg_prefix_input ids 12) (W+wg_pad_w s-1) &&
  wg_fast_constantb root (wg_prefix_input ids 13) (wg_shift (wg_pad_w s) W) && wg_fast_constantb root (wg_prefix_input ids 14) W &&
  wg_fast_constantb root (wg_body_input ids 1) (wg_plane s) && wg_fast_constantb root (wg_body_input ids 3) (OC*9) &&
  wg_root_float root (wg_body_input ids 5) 0 && wg_root_float root (wg_body_input ids 6) 1056964608 &&
  wg_fast_constantb root (wg_body_input ids 9) 0 && wg_fast_constantb root (wg_body_input ids 10) 1 &&
  wg_fast_constantb root (wg_body_input ids 11) 2 && wg_fast_constantb root (wg_body_input ids 12) 3 &&
  wg_fast_constantb root (wg_body_input ids 13) 4 && wg_fast_constantb root (wg_body_input ids 14) 5 &&
  wg_fast_constantb root (wg_body_input ids 15) 6 && wg_fast_constantb root (wg_body_input ids 16) 7 &&
  wg_fast_constantb root (wg_body_input ids 17) 8 &&
  wg_fast_constantb root (wg_tail_input ids 18) 2 && wg_fast_constantb root (wg_tail_input ids 19) 0 &&
  wg_fast_constantb root (wf_count syntax) IC && wg_fast_constantb root (wf_columns syntax) (wg_out_plane s) &&
  wg_fast_constantb root (wf_zero syntax) 0 && wg_fast_constantb root (wf_one syntax) 1 &&
  forallb (fun init=>wg_root_float root init 0) (wf_initial syntax).

Definition wg_source_checkb syntax ids s :=
  wb_blockb wg_row_program wg_row_program_inputs (wgi_row ids) (wf_row_prefix syntax) &&
  wb_blockb wg_prefix_program wg_prefix_program_inputs (wgi_prefix ids) (wf_column_prefix syntax) &&
  wb_blockb wg_body_program wg_body_program_inputs (wgi_body ids) (wf_body syntax) &&
  wb_blockb wg_tail_program wg_tail_program_inputs (wgi_tail ids) (wf_tail syntax) &&
  wg_links syntax ids &&
  Nat.eqb (List.length (wf_arguments syntax)) 16 && Nat.eqb (List.length (wf_results syntax)) 16 &&
  Nat.eqb (List.length (wf_initial syntax)) 16 &&
  Nat.eqb (List.length (wf_types syntax)) 16 && forallb (fun t=>runtime_type_eqb t (FloatingType Binary32)) (wf_types syntax) &&
  wg_constants syntax ids s && wg_shape_validb s && tc_root_constantsb (wf_root syntax).
