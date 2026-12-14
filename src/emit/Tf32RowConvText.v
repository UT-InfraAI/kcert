(** * Non-synchronizing scalar epilogue text helpers for row-run TF32 convolution. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingCompute FloatingOps FloatingConversions FloatingMode FloatingSoftware FloatingHardware StructuredIR NormalizedSoftware NormalizedSoftwareApprox NormalizedSoftwareLog NormalizedSoftwareErf.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.plans Require Import Tf32ConvPlan Tf32PhaseConvPlan Tf32RowConvPlan.
From Kcert.Emit Require Import FloatingLiteral NormalizedPrinter Tf32ConvPlan Tf32PhaseConvText.
From Kcert.Emit Require Export SoftwareEpiloguePrinter.
Import ListNotations.
Open Scope string_scope.

Definition tr_line text := "      " ++ text ++ normalized_newline.

Definition tre_view_type plan view :=
  match find (fun entry=>Nat.eqb (fst entry) view) (trep_views plan) with
  | Some (_,extent)=>Some ("memref<" ++ normalized_decimal extent ++ "xf32>")
  | None=>None end.

Definition tre_hardware_exp_text (cname tname result input:string) :=
  match floating_literal_text Binary32 fp32_hw_log2e with
  | None=>None | Some literal=>Some (
  "      "++cname++" = ""arith.constant""() <{value = "++literal++
    " : f32}> : () -> (f32)"++normalized_newline++
  "      "++tname++" = ""arith.mulf""("++input++", "++
    cname++") : (f32, f32) -> (f32)"++normalized_newline++
  "      "++result++" = llvm.inline_asm ""ex2.approx.f32 $0, $1;"", ""=f,f"" "++
    tname++" : (f32) -> f32"++normalized_newline) end.
Definition tre_hardware_div_text (rname result numerator divisor:string) :=
  "      "++rname++" = llvm.inline_asm ""rcp.approx.f32 $0, $1;"", ""=f,f"" "++
    divisor++" : (f32) -> f32"++normalized_newline++
  "      "++result++" = ""arith.mulf""("++numerator++", "++
    rname++") : (f32, f32) -> (f32)"++normalized_newline.
Theorem tre_hardware_text_normalized : forall input numerator divisor result,
  tre_hardware_exp_text (normalized_hardware_exp_constant result) (normalized_hardware_exp_product result)
    (normalized_ssa result) (normalized_ssa input)=normalized_print_fp32_hardware_exp input result /\
  tre_hardware_div_text (normalized_hardware_div_reciprocal result) (normalized_ssa result) (normalized_ssa numerator)
    (normalized_ssa divisor)=normalized_print_fp32_hardware_div numerator divisor result.
Proof. intros;split;reflexivity. Qed.
Theorem tre_hardware_exp_text_defined : forall cname tname result input,
  exists text,tre_hardware_exp_text cname tname result input=Some text.
Proof. intros;unfold tre_hardware_exp_text;vm_compute;eexists;reflexivity. Qed.


Theorem tre_software_text_defined : forall algorithm result input,exists text,tre_software_text algorithm result input=Some text.
Proof. intros [] result input;vm_compute;eexists;reflexivity. Qed.

Definition scalar_epilogue_floating_text (name:nat->string) id operation operands : option string :=
  match operation,operands with
  | (FloatBinary Binary32 NearestEven operation),[a;b]=>
    Some (tr_line (name id ++ " = " ++ tqe_binary_text operation ++ name a ++ ", " ++ name b ++ " : f32"))
  | (FloatFMA Binary32 NearestEven),[a;b;c]=>
    Some (tr_line (name id ++ " = math.fma " ++ name a ++ ", " ++ name b ++ ", " ++ name c ++ " : f32"))
  | (FloatCompare Binary32 predicate),[a;b]=>
    Some (tr_line (name id ++ " = arith.cmpf " ++ tqe_predicate_text predicate ++ ", " ++ name a ++ ", " ++ name b ++ " : f32"))
  | (FloatSelect Binary32),[k;a;b]=>
    Some (tr_line (name id ++ " = arith.select " ++ name k ++ ", " ++ name a ++ ", " ++ name b ++ " : f32"))
  | (FloatSoftwareUnary algorithm),[a]=>tre_software_text algorithm (name id) (name a)
  | (FloatHardwareUnary HardwareFP32ExpV1),[a]=>
    tre_hardware_exp_text (name id ++ "_hwl") (name id ++ "_hwt") (name id) (name a)
  | (FloatHardwareUnary (HardwareFP32HopperUnary instruction)),[a]=>
    Some (normalized_hopper_unary_text instruction (name id) (name a))
  | (FloatHardwareBinary HardwareFP32DivV1),[a;b]=>
    Some (tre_hardware_div_text (name id ++ "_hwr") (name id) (name a) (name b))
  | _,_=>None end.

Section Store.
Variable kname:string->string.
Variable plan:tre_print_plan.
Variables tag value row pos gi ok:string.
Let outputs:=tqe_output_indices (trep_epilogue plan).
Definition tre_value_name id := kname (tag ++ "e" ++ tc_nat id).
Definition tre_channel_name := kname (tag ++ "ech").
Definition tre_safe_name kind := kname (tag ++ "s" ++ kind).
Definition tre_safe_lines :=
  tr_line (tre_safe_name "z" ++ " = arith.constant 0 : index") ++
  tr_line (tre_safe_name "pos" ++ " = arith.select " ++ ok ++ ", " ++ pos ++ ", " ++ tre_safe_name "z" ++ " : index") ++
  tr_line (tre_safe_name "row" ++ " = arith.select " ++ ok ++ ", " ++ row ++ ", " ++ tre_safe_name "z" ++ " : index") ++
  tr_line (tre_safe_name "gi" ++ " = arith.select " ++ ok ++ ", " ++ gi ++ ", " ++ tre_safe_name "z" ++ " : index").
Definition tre_name id :=
  if Nat.eqb id (trep_dot plan) then value
  else if Nat.eqb id (trep_column plan) then tre_safe_name "pos"
  else if Nat.eqb id (trep_row plan) then tre_safe_name "row"
  else if Nat.eqb id (trep_channel plan) then tre_channel_name
  else if tc_wf_inb id outputs then tre_safe_name "gi"
  else tre_value_name id.
Definition tre_print_instruction (instruction:structured_instruction) : option string :=
  let name:=tre_name in
  match instruction with
  | FloatingInstruction id operation operands=>scalar_epilogue_floating_text name id operation operands
  | LoadInstruction id view [position]=>match tre_view_type plan view with
    | Some ty=>Some (tr_line (name id ++ " = memref.load " ++ normalized_ssa view ++ "[" ++ name position ++ "] : " ++ ty))
    | None=>None end
  | ScalarInstruction _ _ _=>Some ""
  | _=>None end.
Definition tre_literals := nodup Nat.eq_dec (filter (ep_literalb (trep_root plan))
  (flat_map (fun instruction=>match instruction with FloatingInstruction _ _ operands=>operands | _=>[] end)
    (trep_epilogue plan))).
Definition tre_literal_lines : option string :=
  match normalized_options (map (fun id=>match ep_root_literal (trep_root plan) id with
    | Some word=>match floating_literal_text Binary32 word with
      | Some text=>Some (tr_line (tre_value_name id ++ " = arith.constant " ++ text ++ " : f32"))
      | None=>None end
    | None=>None end) tre_literals) with
  | Some lines=>Some (String.concat "" lines)
  | None=>None end.
Definition tre_prepare_text : option string :=
  match tre_literal_lines,normalized_options (map tre_print_instruction (trep_epilogue plan)) with
  | Some literals,Some lines=>
    Some (tre_safe_lines ++ tr_line (tre_channel_name ++ "_oc = arith.constant " ++ tc_nat (tg_out_channels (tgp_shape (trep_conv plan))) ++
        " : index") ++
      tr_line (tre_channel_name ++ " = arith.remui " ++ tre_safe_name "row" ++ ", " ++ tre_channel_name ++ "_oc : index") ++
      literals ++ String.concat "" lines)
  | _,_=>None end.
End Store.
