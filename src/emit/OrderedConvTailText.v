(** * Epilogue printability check and plan selector for ordered conv tail. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeTypes RuntimeBinding StaticTypes StructuredIR NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations FloatingBits FloatingCompute FloatingOps FloatingConversions FloatingMode NormalizedSoftwareApprox.
From Kcert.Spec.machine Require Import OrderedTileGemm OrderedTileConv.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldNative WarpFoldLaunch.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_conv Require Import ConvSourceTemplate ConvRecipe ConvTailTemplate.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.plans Require Export OrderedConvTailPlan.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan OrderedTileConvPlan.
From Kcert.Emit Require Import FloatingLiteral NormalizedPrinter OrderedTileText Tf32RowConvText.
Import ListNotations.
Open Scope string_scope.
Local Infix "+++" := (@app string) (right associativity, at level 60).

Local Definition oct_fl_name (id : nat) : string := "%kct_fl" ++ gt_dec id.
Local Definition oct_ic_name (id : nat) : string := "%kct_ic" ++ gt_dec id.
Local Definition oct_ch_name (i : nat) : string := "%kct_ch_" ++ gt_dec i.
Local Definition oct_hoisted_name (i id : nat) : string :=
  "%kct_h_" ++ gt_dec i ++ "_" ++ gt_dec id.
Local Definition oct_local_name (i j id : nat) : string :=
  "%kct_p_" ++ gt_dec i ++ "_" ++ gt_dec j ++ "_" ++ gt_dec id.

Local Definition oct_view_type (plan : oct_print_plan) (view : nat) : option string :=
  match oct_lookup_z view (octp_views plan) with
  | Some ext => Some ("memref<" ++ normalized_decimal ext ++ "xf32>")
  | None => None
  end.

Local Definition oct_scalar_mnemonic (op : scalar_operation) : option string :=
  match scalar_instruction op with
  | Binary Add => Some "arith.addi "
  | Binary Mul => Some "arith.muli "
  | Binary DivU => Some "arith.divui "
  | Binary RemU => Some "arith.remui "
  | _ => None
  end.

Local Definition oct_print_instr (plan : oct_print_plan) (name : nat -> string)
    (instr : structured_instruction) : option gt_text :=
  match instr with
  | ScalarInstruction id op [a; b] =>
      match oct_scalar_mnemonic op with
      | Some mnem => Some (gt_line (name id ++ " = " ++ mnem ++ name a ++ ", " ++ name b ++ " : index"))
      | None => None
      end
  | LoadInstruction id view [idx] =>
      match oct_view_type plan view with
      | Some ty =>
          Some (gt_line (name id ++ " = memref.load " ++ normalized_ssa view ++ "[" ++ name idx ++ "] : " ++ ty))
      | None => None
      end
  | FloatingInstruction id op operands =>
      match scalar_epilogue_floating_text name id op operands with
      | Some text => Some [text]
      | None => None
      end
  | _ => None
  end.

Local Definition oct_instr_operands (instr : structured_instruction) : list nat :=
  match instr with
  | ScalarInstruction _ _ ops => ops
  | LoadInstruction _ _ idxs => idxs
  | FloatingInstruction _ _ ops => ops
  | _ => []
  end.

Local Definition oct_used_float_literals (plan : oct_print_plan) : list nat :=
  nodup Nat.eq_dec
    (filter (ep_literalb (octp_root plan))
      (flat_map oct_instr_operands (octp_epilogue plan))).

Local Definition oct_used_index_constants (plan : oct_print_plan) : list nat :=
  nodup Nat.eq_dec
    (filter (ep_index_constb (octp_root plan))
      (flat_map oct_instr_operands (octp_epilogue plan))).

Local Definition oct_print_float_literals (plan : oct_print_plan) : option gt_text :=
  match normalized_options
    (map (fun id =>
      match ep_root_literal (octp_root plan) id with
      | Some word =>
          match floating_literal_text Binary32 word with
          | Some text => Some (gt_line (oct_fl_name id ++ " = arith.constant " ++ text ++ " : f32"))
          | None => None
          end
      | None => None
      end) (oct_used_float_literals plan)) with
  | Some lines => Some (gt_join lines)
  | None => None
  end.

Local Definition oct_print_index_constants (plan : oct_print_plan) : option gt_text :=
  match normalized_options
    (map (fun id =>
      match ep_root_index_constant (octp_root plan) id with
      | Some z => Some (gt_line (oct_ic_name id ++ " = arith.constant " ++ normalized_decimal z ++ " : index"))
      | None => None
      end) (oct_used_index_constants plan)) with
  | Some lines => Some (gt_join lines)
  | None => None
  end.

Local Definition oct_row_name (plan : oct_print_plan) (cls : oct_classification)
    (i : nat) (row_ssa : string) (id : nat) : string :=
  if oct_inb id (octc_row_aliases cls) then row_ssa
  else if oct_inb id (octc_ch_aliases cls) then oct_ch_name i
  else if ep_literalb (octp_root plan) id then oct_fl_name id
  else if ep_index_constb (octp_root plan) id then oct_ic_name id
  else oct_hoisted_name i id.

Local Definition oct_pub_name (plan : oct_print_plan) (cls : oct_classification)
    (i j : nat) (acc_ssa index_ssa : string) (id : nat) : string :=
  let row_ssa := gt_name ("sr" ++ gt_dec i) ++ "_r" in
  let col_ssa := gt_name ("sc" ++ gt_dec i ++ "_" ++ gt_dec j) ++ "_c" in
  if Nat.eqb id (octp_dot plan) then acc_ssa
  else if oct_inb id (octc_out_aliases cls) then index_ssa
  else if oct_inb id (octc_row_aliases cls) then row_ssa
  else if oct_inb id (octc_col_aliases cls) then col_ssa
  else if oct_inb id (octc_ch_aliases cls) then oct_ch_name i
  else if oct_inb id (octc_hoisted cls) then oct_hoisted_name i id
  else if ep_literalb (octp_root plan) id then oct_fl_name id
  else if ep_index_constb (octp_root plan) id then oct_ic_name id
  else oct_local_name i j id.

Local Definition oct_instr_result_id (instr : structured_instruction) : option nat :=
  match instr with
  | ScalarInstruction id _ _ => Some id
  | LoadInstruction id _ _ => Some id
  | FloatingInstruction id _ _ => Some id
  | _ => None
  end.

Local Definition oct_is_alias_id (cls : oct_classification) (id : nat) : bool :=
  oct_inb id (octc_out_aliases cls) || oct_inb id (octc_row_aliases cls) ||
  oct_inb id (octc_col_aliases cls) || oct_inb id (octc_ch_aliases cls).

Local Definition oct_hoisted_instrs (cls : oct_classification) (epilogue : list structured_instruction)
    : list structured_instruction :=
  filter (fun instr =>
    match oct_instr_result_id instr with
    | Some id => oct_inb id (octc_hoisted cls)
    | None => false
    end) epilogue.

Local Definition oct_pub_instrs (cls : oct_classification) (epilogue : list structured_instruction)
    : list structured_instruction :=
  filter (fun instr =>
    match oct_instr_result_id instr with
    | Some id => negb (oct_inb id (octc_hoisted cls)) && negb (oct_is_alias_id cls id)
    | None => false
    end) epilogue.

Local Definition oct_row_setup_opt (plan : oct_print_plan) (cls : oct_classification)
    (i : nat) (row_ssa : string) : option gt_text :=
  let ch_line := gt_line (oct_ch_name i ++ " = arith.remui " ++ row_ssa ++ ", %kct_oc : index") in
  let name := oct_row_name plan cls i row_ssa in
  match normalized_options (map (oct_print_instr plan name) (oct_hoisted_instrs cls (octp_epilogue plan))) with
  | Some blocks => Some (ch_line +++ gt_join blocks)
  | None => None
  end.

Local Definition oct_publish_opt (plan : oct_print_plan) (cls : oct_classification)
    (i j : nat) (acc_ssa index_ssa : string) : option gt_text :=
  let gemm := ocp_gemm (octp_conv plan) in
  let name := oct_pub_name plan cls i j acc_ssa index_ssa in
  match normalized_options (map (oct_print_instr plan name) (oct_pub_instrs cls (octp_epilogue plan))) with
  | Some blocks =>
      Some (gt_join blocks +++
        gt_line ("memref.store " ++ name (octp_result plan) ++ ", " ++
          gt_vc gemm ++ "[" ++ index_ssa ++ "] : " ++ gt_c_type gemm))
  | None => None
  end.

Local Definition oct_can_printb (plan : oct_print_plan) : bool :=
  let cls := oct_classify plan in
  match oct_print_float_literals plan,
        oct_print_index_constants plan,
        oct_row_setup_opt plan cls 0%nat "%r",
        oct_publish_opt plan cls 0%nat 0%nat "%a" "%ix" with
  | Some _, Some _, Some _, Some _ => true
  | _, _, _, _ => false
  end.

Definition oct_native_plan_of origin (bits : Z) (integers : list Z) (flags : list bool)
    sites (function : normalized_function) : option oct_print_plan :=
  match origin with
  | Some original =>
      if Z.eqb bits 64 then
        match ct_check_recipe function, gt_requested_tile integers with
        | Some recipe, Some (tile, blocks) =>
            let c := ctr_conv recipe in
            if ct_origin_matchesb original recipe && nth (csr_output_position c) flags false then
              let parameters := decoded_function_parameters (csr_decoded c) in
              match oc_plan_for_geometry (subgroup_origin_workgroup_bytes original)
                      (csr_shape c) (csr_syntax c) parameters
                      (csr_input_position c) (csr_weight_position c)
                      (csr_output_position c) (csr_rows_position c)
                      tile blocks sites function,
                    oct_view_extents function (ctr_views recipe) with
              | Some cplan, Some extents =>
                  let rows_cap := tc_fast_z (gt_rows_cap (gtp_shape (ocp_gemm cplan))) in
                  if oct_extents_checkedb (csr_shape c) (csr_syntax c) (csr_ids c)
                       rows_cap extents (ctr_epilogue recipe) then
                    let plan :=
                      {| octp_conv := cplan;
                         octp_epilogue := ctr_epilogue recipe;
                         octp_root := wf_root (csr_syntax c);
                         octp_base := ct_base (csr_ids c);
                         octp_dot := ct_dot (csr_syntax c);
                         octp_row := wf_row (csr_syntax c);
                         octp_column := wf_column (csr_syntax c);
                         octp_channel := tid_channel (csi_base (csr_ids c));
                         octp_result := wf_value (csr_syntax c);
                         octp_views := extents |} in
                    if oct_can_printb plan then Some plan else None
                  else None
              | _, _ => None
              end
            else None
        | _, _ => None
        end
      else None
  | None => None
  end.

Theorem oct_native_plan_requires_recipe : forall origin bits integers flags sites function plan,
  oct_native_plan_of origin bits integers flags sites function = Some plan ->
  exists original recipe tile blocks,
    origin = Some original /\ bits = 64%Z /\ ct_check_recipe function = Some recipe /\
    gt_requested_tile integers = Some (tile, blocks) /\
    ct_origin_matchesb original recipe = true /\
    nth (csr_output_position (ctr_conv recipe)) flags false = true /\
    let c := ctr_conv recipe in
    oc_plan_for_geometry (subgroup_origin_workgroup_bytes original)
      (csr_shape c) (csr_syntax c) (decoded_function_parameters (csr_decoded c))
      (csr_input_position c) (csr_weight_position c)
      (csr_output_position c) (csr_rows_position c)
      tile blocks sites function = Some (octp_conv plan) /\
    octp_epilogue plan = ctr_epilogue recipe /\
    octp_root plan = wf_root (csr_syntax c) /\
    octp_base plan = ct_base (csr_ids c) /\
    octp_dot plan = ct_dot (csr_syntax c) /\
    octp_row plan = wf_row (csr_syntax c) /\
    octp_column plan = wf_column (csr_syntax c) /\
    octp_channel plan = tid_channel (csi_base (csr_ids c)) /\
    octp_result plan = wf_value (csr_syntax c) /\
    oct_view_extents function (ctr_views recipe) = Some (octp_views plan) /\
    oct_extents_checkedb (csr_shape c) (csr_syntax c) (csr_ids c)
      (tc_fast_z (gt_rows_cap (gtp_shape (ocp_gemm (octp_conv plan)))))
      (octp_views plan) (ctr_epilogue recipe) = true /\
    oct_can_printb plan = true.
Proof.
  intros origin bits integers flags sites function plan Selected.
  unfold oct_native_plan_of in Selected.
  destruct origin as [original|]; [|discriminate].
  destruct (Z.eqb_spec bits 64) as [Bits|]; [|discriminate].
  destruct (ct_check_recipe function) as [recipe|] eqn:Recipe; [|discriminate].
  destruct (gt_requested_tile integers) as [[tile blocks]|] eqn:Req; [|discriminate].
  destruct (ct_origin_matchesb original recipe && nth (csr_output_position (ctr_conv recipe)) flags false)
    eqn:Gate; [|discriminate].
  apply Bool.andb_true_iff in Gate as [Matches Flag].
  destruct (oc_plan_for_geometry _ _ _ _ _ _ _ _ _ _ _ _) as [cplan|] eqn:Geom; [|discriminate].
  destruct (oct_view_extents function (ctr_views recipe)) as [extents|] eqn:Exts; [|discriminate].
  destruct (oct_extents_checkedb _ _ _ _ _ _) eqn:ExtChk; [|discriminate].
  match type of Selected with (if oct_can_printb ?p then _ else _) = _ =>
    destruct (oct_can_printb p) eqn:CanP; [|discriminate] end.
  injection Selected as <-.
  exists original, recipe, tile, blocks; cbn; repeat split; try assumption; reflexivity.
Qed.

Definition oct_selected_module origin bits integers flags sites source : option oct_print_plan :=
  match gt_module_function source with
  | Some function => oct_native_plan_of origin bits integers flags sites function
  | None => None
  end.
