(** Native ordered FP32 implicit-GEMM convolution printer with arbitrary
    checked affine [ScalarEpilogue] tails (#1551 Phase 2 / M3).

    Reuses [oc_print_function_with_stores], [gt_stores_with_publication], and
    [scalar_epilogue_floating_text]. Hoists row- and channel-invariant index
    computations and loads (e.g., [bias[ch]], [bn_scale[ch]], [bn_shift[ch]])
    into [row_setup] safely inside [scf.if %kgt_sr<i>_ok]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding StructuredIR NormalizedDeclarations FloatingBits NormalizedSoftwareApprox.
From Kcert.Spec.machine Require Import OrderedTileGemm OrderedTileConv.
From Kcert.Analyses Require Import base.NativeArgumentSeparation cache.ReadonlyCacheChecks
  integer.SubgroupNativeOrigin.
From Kcert.Analyses.int4 Require Import NormalizedInt4Validation.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.ordered_conv Require Import ConvSourceTemplate ConvRecipe ConvTailTemplate.
Import ListNotations.
Open Scope string_scope.
Local Infix "+++" := List.app (at level 60, right associativity).

From Kcert.Analyses.plans Require Import OrderedTileGemmPlan OrderedTileConvPlan.
Record oct_print_plan := {
  octp_conv : oc_print_plan;
  octp_epilogue : list structured_instruction;
  octp_root : list structured_instruction;
  octp_base : nat;
  octp_dot : nat;
  octp_row : nat;
  octp_column : nat;
  octp_channel : nat;
  octp_result : nat;
  octp_views : list (nat * Z)
}.

Definition oct_inb (id : nat) (ids : list nat) : bool :=
  existsb (Nat.eqb id) ids.

Fixpoint oct_lookup_z (id : nat) (table : list (nat * Z)) : option Z :=
  match table with
  | [] => None
  | (k, v) :: rest => if Nat.eqb id k then Some v else oct_lookup_z id rest
  end.

Fixpoint oct_view_extents (function : normalized_function) (views : list (nat * nat))
    : option (list (nat * Z)) :=
  match views with
  | [] => Some []
  | (vid, pos) :: rest =>
      match gt_parameter_extent function pos, oct_view_extents function rest with
      | Some ext, Some tail => Some ((vid, ext) :: tail)
      | _, _ => None
      end
  end.

(** Exclusive upper-bound propagation for affine epilogue indices.
    For every index SSA id [k] in the epilogue, [bounds k = Some u] means every
    active output evaluates [k] in [0 .. u - 1]. *)
Local Definition oct_id_upper (root : list structured_instruction) (bounds : list (nat * Z)) (id : nat)
    : option Z :=
  match oct_lookup_z id bounds with
  | Some u => Some u
  | None =>
      match ep_root_index_constant root id with
      | Some c => Some (c + 1)%Z
      | None => None
      end
  end.

Local Fixpoint oct_check_load_bounds (root : list structured_instruction)
    (base col : nat) (rows_cap op oc : Z) (extents : list (nat * Z))
    (out_ids : list nat) (bounds : list (nat * Z))
    (epilogue : list structured_instruction) : bool :=
  match epilogue with
  | [] => true
  | instr :: rest =>
      if ep_is_output_indexb base col instr then
        match instr with
        | ScalarInstruction id _ _ =>
            oct_check_load_bounds root base col rows_cap op oc extents
              (id :: out_ids) ((id, (rows_cap * op)%Z) :: bounds) rest
        | _ => false
        end
      else
        match instr with
        | ScalarInstruction id op_desc [a; b] =>
            let ub :=
              match scalar_instruction op_desc with
              | Binary Add =>
                  match oct_id_upper root bounds a, oct_id_upper root bounds b with
                  | Some ua, Some ub_ => Some (ua + ub_ - 1)%Z
                  | _, _ => None
                  end
              | Binary Mul =>
                  match oct_id_upper root bounds a, oct_id_upper root bounds b with
                  | Some ua, Some ub_ => Some ((ua - 1) * (ub_ - 1) + 1)%Z
                  | _, _ => None
                  end
              | Binary DivU =>
                  match ep_root_index_constant root b with
                  | Some d =>
                      if (0 <? d)%Z then
                        if oct_inb a out_ids && Z.eqb d op then Some rows_cap
                        else
                          match oct_id_upper root bounds a with
                          | Some ua => Some ((ua - 1) / d + 1)%Z
                          | None => None
                          end
                      else None
                  | None => None
                  end
              | Binary RemU =>
                  match ep_root_index_constant root b with
                  | Some d =>
                      if (0 <? d)%Z then
                        match oct_id_upper root bounds a with
                        | Some ua => Some (Z.min ua d)
                        | None => Some d
                        end
                      else None
                  | None => None
                  end
              | _ => None
              end in
            match ub with
            | Some u =>
                if (0 <=? u)%Z && (u <? 4611686018427387904)%Z then
                  oct_check_load_bounds root base col rows_cap op oc extents
                    out_ids ((id, u) :: bounds) rest
                else false
            | None => false
            end
        | LoadInstruction _ view [idx] =>
            match oct_lookup_z view extents, oct_id_upper root bounds idx with
            | Some ext, Some u =>
                if (1 <=? ext)%Z && (u <=? ext)%Z && (ext <? gt_limit)%Z then
                  oct_check_load_bounds root base col rows_cap op oc extents
                    out_ids bounds rest
                else false
            | _, _ => false
            end
        | FloatingInstruction _ _ _ =>
            oct_check_load_bounds root base col rows_cap op oc extents
              out_ids bounds rest
        | _ => false
        end
  end.

Definition oct_extents_checkedb (cs : oc_shape) (syntax : warp_fold_syntax) (ids : cs_ids)
    (rows_cap : Z) (extents : list (nat * Z)) (epilogue : list structured_instruction) : bool :=
  let op := tc_fast_z (oc_out_plane cs) in
  let oc := tc_fast_z (oc_out_channels cs) in
  let init_bounds :=
    [(wf_row syntax, rows_cap);
     (wf_column syntax, op);
     (tid_channel (csi_base ids), oc)] in
  oct_check_load_bounds (wf_root syntax) (ct_base ids) (wf_column syntax)
    rows_cap op oc extents [] init_bounds epilogue.

(** ** Classification of epilogue instructions into aliases, row-hoisted ops, and per-output ops *)

Record oct_classification := {
  octc_out_aliases : list nat;
  octc_row_aliases : list nat;
  octc_col_aliases : list nat;
  octc_ch_aliases : list nat;
  octc_hoisted : list nat;
  octc_row_inv : list nat
}.

Local Definition oct_is_row_inv_operand (root : list structured_instruction) (row_inv : list nat) (id : nat) : bool :=
  oct_inb id row_inv || ep_index_constb root id || ep_literalb root id.

Local Fixpoint oct_classify_loop (root : list structured_instruction) (base col : nat) (op oc : Z)
    (st : oct_classification) (epilogue : list structured_instruction) : oct_classification :=
  match epilogue with
  | [] => st
  | instr :: rest =>
      let st' :=
        if ep_is_output_indexb base col instr then
          match instr with
          | ScalarInstruction id _ _ =>
              {| octc_out_aliases := id :: octc_out_aliases st;
                 octc_row_aliases := octc_row_aliases st;
                 octc_col_aliases := octc_col_aliases st;
                 octc_ch_aliases := octc_ch_aliases st;
                 octc_hoisted := octc_hoisted st;
                 octc_row_inv := octc_row_inv st |}
          | _ => st
          end
        else
          match instr with
          | ScalarInstruction id op_desc [a; b] =>
              match scalar_instruction op_desc, ep_root_index_constant root b with
              | Binary DivU, Some d =>
                  if oct_inb a (octc_out_aliases st) && Z.eqb d op then
                    {| octc_out_aliases := octc_out_aliases st;
                       octc_row_aliases := id :: octc_row_aliases st;
                       octc_col_aliases := octc_col_aliases st;
                       octc_ch_aliases := octc_ch_aliases st;
                       octc_hoisted := octc_hoisted st;
                       octc_row_inv := id :: octc_row_inv st |}
                  else if forallb (oct_is_row_inv_operand root (octc_row_inv st)) [a; b] then
                    {| octc_out_aliases := octc_out_aliases st;
                       octc_row_aliases := octc_row_aliases st;
                       octc_col_aliases := octc_col_aliases st;
                       octc_ch_aliases := octc_ch_aliases st;
                       octc_hoisted := id :: octc_hoisted st;
                       octc_row_inv := id :: octc_row_inv st |}
                  else st
              | Binary RemU, Some d =>
                  if oct_inb a (octc_out_aliases st) && Z.eqb d op then
                    {| octc_out_aliases := octc_out_aliases st;
                       octc_row_aliases := octc_row_aliases st;
                       octc_col_aliases := id :: octc_col_aliases st;
                       octc_ch_aliases := octc_ch_aliases st;
                       octc_hoisted := octc_hoisted st;
                       octc_row_inv := octc_row_inv st |}
                  else if oct_inb a (octc_row_aliases st) && Z.eqb d oc then
                    {| octc_out_aliases := octc_out_aliases st;
                       octc_row_aliases := octc_row_aliases st;
                       octc_col_aliases := octc_col_aliases st;
                       octc_ch_aliases := id :: octc_ch_aliases st;
                       octc_hoisted := octc_hoisted st;
                       octc_row_inv := id :: octc_row_inv st |}
                  else if forallb (oct_is_row_inv_operand root (octc_row_inv st)) [a; b] then
                    {| octc_out_aliases := octc_out_aliases st;
                       octc_row_aliases := octc_row_aliases st;
                       octc_col_aliases := octc_col_aliases st;
                       octc_ch_aliases := octc_ch_aliases st;
                       octc_hoisted := id :: octc_hoisted st;
                       octc_row_inv := id :: octc_row_inv st |}
                  else st
              | _, _ =>
                  if forallb (oct_is_row_inv_operand root (octc_row_inv st)) [a; b] then
                    {| octc_out_aliases := octc_out_aliases st;
                       octc_row_aliases := octc_row_aliases st;
                       octc_col_aliases := octc_col_aliases st;
                       octc_ch_aliases := octc_ch_aliases st;
                       octc_hoisted := id :: octc_hoisted st;
                       octc_row_inv := id :: octc_row_inv st |}
                  else st
              end
          | LoadInstruction id _ [idx] =>
              if oct_is_row_inv_operand root (octc_row_inv st) idx then
                {| octc_out_aliases := octc_out_aliases st;
                   octc_row_aliases := octc_row_aliases st;
                   octc_col_aliases := octc_col_aliases st;
                   octc_ch_aliases := octc_ch_aliases st;
                   octc_hoisted := id :: octc_hoisted st;
                   octc_row_inv := id :: octc_row_inv st |}
              else st
          | FloatingInstruction id _ operands =>
              if forallb (oct_is_row_inv_operand root (octc_row_inv st)) operands then
                {| octc_out_aliases := octc_out_aliases st;
                   octc_row_aliases := octc_row_aliases st;
                   octc_col_aliases := octc_col_aliases st;
                   octc_ch_aliases := octc_ch_aliases st;
                   octc_hoisted := id :: octc_hoisted st;
                   octc_row_inv := id :: octc_row_inv st |}
              else st
          | _ => st
          end in
      oct_classify_loop root base col op oc st' rest
  end.

Definition oct_classify (plan : oct_print_plan) : oct_classification :=
  let cs := ocp_conv (octp_conv plan) in
  let init :=
    {| octc_out_aliases := [];
       octc_row_aliases := [octp_row plan];
       octc_col_aliases := [octp_column plan];
       octc_ch_aliases := [octp_channel plan];
       octc_hoisted := [];
       octc_row_inv := [octp_row plan; octp_channel plan] |} in
  oct_classify_loop (octp_root plan) (octp_base plan) (octp_column plan)
    (tc_fast_z (oc_out_plane cs)) (tc_fast_z (oc_out_channels cs))
    init (octp_epilogue plan).

(** ** Printing helpers *)

