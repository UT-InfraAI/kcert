(** * Facts of a checked Winograd source (#466). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes StaticTypes StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import WinogradConv.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.winograd Require Import WinogradBlock WinogradPrograms WinogradTemplate.
Import ListNotations.
Open Scope nat_scope.

(** A checked block. *)
Definition wb_block_facts prog n (inputs:list nat) (body:list structured_instruction) :=
  List.length inputs=n /\ wb_wellformed n prog=true /\ List.length (wb_results body)=List.length prog /\
  map tc_erase body=wb_instructions inputs (wb_results body) prog.
Lemma wb_blockb_sound : forall prog n inputs body,wb_blockb prog n inputs body=true -> wb_block_facts prog n inputs body.
Proof.
  intros prog n inputs body B;unfold wb_blockb in B.
  repeat rewrite Bool.andb_true_iff in B;destruct B as [[[L W] Len] E].
  apply Nat.eqb_eq in L;apply Nat.eqb_eq in Len;apply tc_instructions_equalb_spec in E.
  split;[exact L|split;[exact W|split;[unfold wb_results;rewrite length_map;exact Len|exact E]]].
Qed.

Record wg_source_facts syntax ids s : Prop := {
  wsf_row:wb_block_facts wg_row_program wg_row_program_inputs (wgi_row ids) (wf_row_prefix syntax);
  wsf_prefix:wb_block_facts wg_prefix_program wg_prefix_program_inputs (wgi_prefix ids) (wf_column_prefix syntax);
  wsf_body:wb_block_facts wg_body_program wg_body_program_inputs (wgi_body ids) (wf_body syntax);
  wsf_tail:wb_block_facts wg_tail_program wg_tail_program_inputs (wgi_tail ids) (wf_tail syntax);
  wsf_links:wg_links syntax ids=true;
  wsf_arguments:List.length (wf_arguments syntax)=16;
  wsf_results:List.length (wf_results syntax)=16;
  wsf_initial:List.length (wf_initial syntax)=16;
  wsf_types:wf_types syntax=repeat (FloatingType Binary32) 16;
  wsf_constants:wg_constants syntax ids s=true;
  wsf_shape:wg_shape_validb s=true;
  wsf_root:tc_root_constantsb (wf_root syntax)=true}.

Lemma wg_types_repeat : forall types,List.length types=16 ->
  forallb (fun t=>runtime_type_eqb t (FloatingType Binary32)) types=true -> types=repeat (FloatingType Binary32) 16.
Proof.
  intros types L F.
  assert (G:forall l,forallb (fun t=>runtime_type_eqb t (FloatingType Binary32)) l=true -> l=repeat (FloatingType Binary32) (List.length l)).
  { induction l as [|t l IH];intros B;[reflexivity|cbn in B|-*;apply Bool.andb_true_iff in B as [T B]].
    apply runtime_type_eqb_spec in T;cbn [repeat List.length];rewrite T;f_equal;exact (IH B). }
  rewrite (G types F),L;reflexivity.
Qed.

Theorem wg_source_checkb_sound : forall syntax ids s,wg_source_checkb syntax ids s=true -> wg_source_facts syntax ids s.
Proof.
  intros syntax ids s Check;unfold wg_source_checkb in Check.
  repeat rewrite Bool.andb_true_iff in Check.
  destruct Check as [[[[[[[[[[[[Row Prefix] Body] Tail] Links] Args] Results] Initial] TypesL] Types] Constants] Shape] Root].
  apply Nat.eqb_eq in Args,Results,Initial,TypesL.
  constructor;try assumption;try (apply wb_blockb_sound;assumption).
  apply wg_types_repeat;assumption.
Qed.

Lemma tc_nat_listb_sound : forall a b,tc_nat_listb a b=true -> a=b.
Proof. intros a b E;unfold tc_nat_listb in E;destruct (list_eq_dec Nat.eq_dec a b);[exact e|discriminate]. Qed.

Record wg_link_facts syntax ids : Prop := {
  wl_row0:wg_row_input ids 0=wf_row syntax;
  wl_prefix0:wg_prefix_input ids 0=wf_column syntax;
  wl_body0:wg_body_input ids 0=wf_induction syntax;
  wl_body2:wg_body_input ids 2=nth 2 (wb_results (wf_row_prefix syntax)) 0;
  wl_body4:wg_body_input ids 4=nth 3 (wb_results (wf_row_prefix syntax)) 0;
  wl_accs:firstn 16 (skipn 18 (wgi_body ids))=wf_arguments syntax;
  wl_ins:firstn 16 (skipn 34 (wgi_body ids))=map (fun k=>nth k (wb_results (wf_column_prefix syntax)) 0) wg_prefix_inside_positions;
  wl_offs:firstn 16 (skipn 50 (wgi_body ids))=map (fun k=>nth k (wb_results (wf_column_prefix syntax)) 0) wg_prefix_offset_positions;
  wl_yields:wf_yields syntax=map (fun k=>nth k (wb_results (wf_body syntax)) 0) wg_body_yield_positions;
  wl_ms:firstn 16 (wgi_tail ids)=wf_results syntax;
  wl_oh:wg_tail_input ids 16=nth wg_prefix_oh_position (wb_results (wf_column_prefix syntax)) 0;
  wl_ow:wg_tail_input ids 17=nth wg_prefix_ow_position (wb_results (wf_column_prefix syntax)) 0;
  wl_obase:wg_tail_input ids 20=nth 4 (wb_results (wf_row_prefix syntax)) 0;
  wl_pos:wg_tail_input ids 21=wf_column syntax;
  wl_value:wf_value syntax=nth wg_tail_value_position (wb_results (wf_tail syntax)) 0;
  wl_index:wf_index syntax=nth wg_tail_index_position (wb_results (wf_tail syntax)) 0}.

Theorem wg_links_sound : forall syntax ids,wg_links syntax ids=true -> wg_link_facts syntax ids.
Proof.
  intros syntax ids L;unfold wg_links in L;repeat rewrite Bool.andb_true_iff in L.
  destruct L as [[[[[[[[[[[[[[[A B] C] D] E] F] G] H] I] J] K] M] N] O] P] Q].
  constructor;
    try (apply Nat.eqb_eq;assumption);try (apply tc_nat_listb_sound;assumption).
Qed.

Record wg_constant_facts syntax ids s : Prop := {
  wc0:wg_constantb (wf_root syntax) (wg_row_input ids 1) (wg_oc s)=true;
  wc1:wg_constantb (wf_root syntax) (wg_row_input ids 2) ((wg_ic s)*wg_plane s)=true;
  wc2:wg_constantb (wf_root syntax) (wg_row_input ids 3) 9=true;
  wc3:wg_constantb (wf_root syntax) (wg_row_input ids 4) (wg_out_plane s)=true;
  wc4:wg_constantb (wf_root syntax) (wg_prefix_input ids 1) (wg_out_w s)=true;
  wc5:wg_constantb (wf_root syntax) (wg_prefix_input ids 2) 0=true;
  wc6:wg_constantb (wf_root syntax) (wg_prefix_input ids 3) 1=true;
  wc7:wg_constantb (wf_root syntax) (wg_prefix_input ids 4) 2=true;
  wc8:wg_constantb (wf_root syntax) (wg_prefix_input ids 5) 3=true;
  wc9:wg_constantb (wf_root syntax) (wg_prefix_input ids 6) (wg_pad_h s)=true;
  wc10:wg_constantb (wf_root syntax) (wg_prefix_input ids 7) ((wg_height s)+wg_pad_h s-1)=true;
  wc11:wg_constantb (wf_root syntax) (wg_prefix_input ids 8) (wg_shift (wg_pad_h s) (wg_height s))=true;
  wc12:wg_constantb (wf_root syntax) (wg_prefix_input ids 9) (wg_height s)=true;
  wc13:wg_constantb (wf_root syntax) (wg_prefix_input ids 10) (wg_width s)=true;
  wc14:wg_constantb (wf_root syntax) (wg_prefix_input ids 11) (wg_pad_w s)=true;
  wc15:wg_constantb (wf_root syntax) (wg_prefix_input ids 12) ((wg_width s)+wg_pad_w s-1)=true;
  wc16:wg_constantb (wf_root syntax) (wg_prefix_input ids 13) (wg_shift (wg_pad_w s) (wg_width s))=true;
  wc17:wg_constantb (wf_root syntax) (wg_prefix_input ids 14) (wg_width s)=true;
  wc18:wg_constantb (wf_root syntax) (wg_body_input ids 1) (wg_plane s)=true;
  wc19:wg_constantb (wf_root syntax) (wg_body_input ids 3) ((wg_oc s)*9)=true;
  wc20:wg_root_float (wf_root syntax) (wg_body_input ids 5) 0=true;
  wc21:wg_root_float (wf_root syntax) (wg_body_input ids 6) 1056964608=true;
  wc22:wg_constantb (wf_root syntax) (wg_body_input ids 9) 0=true;
  wc23:wg_constantb (wf_root syntax) (wg_body_input ids 10) 1=true;
  wc24:wg_constantb (wf_root syntax) (wg_body_input ids 11) 2=true;
  wc25:wg_constantb (wf_root syntax) (wg_body_input ids 12) 3=true;
  wc26:wg_constantb (wf_root syntax) (wg_body_input ids 13) 4=true;
  wc27:wg_constantb (wf_root syntax) (wg_body_input ids 14) 5=true;
  wc28:wg_constantb (wf_root syntax) (wg_body_input ids 15) 6=true;
  wc29:wg_constantb (wf_root syntax) (wg_body_input ids 16) 7=true;
  wc30:wg_constantb (wf_root syntax) (wg_body_input ids 17) 8=true;
  wc31:wg_constantb (wf_root syntax) (wg_tail_input ids 18) 2=true;
  wc32:wg_constantb (wf_root syntax) (wg_tail_input ids 19) 0=true;
  wc33:wg_constantb (wf_root syntax) (wf_count syntax) (wg_ic s)=true;
  wc34:wg_constantb (wf_root syntax) (wf_columns syntax) (wg_out_plane s)=true;
  wc35:wg_constantb (wf_root syntax) (wf_zero syntax) 0=true;
  wc36:wg_constantb (wf_root syntax) (wf_one syntax) 1=true;
  wc37:forallb (fun init=>wg_root_float (wf_root syntax) init 0) (wf_initial syntax)=true}.
Theorem wg_constants_sound : forall syntax ids s,wg_constants syntax ids s=true -> wg_constant_facts syntax ids s.
Proof.
  intros syntax ids s C;unfold wg_constants in C;rewrite !wg_fast_constantb_spec in C;repeat rewrite Bool.andb_true_iff in C.
  destruct C as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[wc0 wc1] wc2] wc3] wc4] wc5] wc6] wc7] wc8] wc9] wc10] wc11] wc12] wc13] wc14] wc15] wc16] wc17] wc18] wc19] wc20] wc21] wc22] wc23] wc24] wc25] wc26] wc27] wc28] wc29] wc30] wc31] wc32] wc33] wc34] wc35] wc36] wc37].
  constructor;assumption.
Qed.
