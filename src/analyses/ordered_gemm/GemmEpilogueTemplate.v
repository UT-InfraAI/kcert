(** The accepted ordered FP32 GEMM source with a general scalar epilogue.

    The source is the ordered GEMM of GemmSourceTemplate.v with a strict FMA
    or multiply/add body, no mask, and a straight-line tail between the fold
    and the single store:

      dot = for k < kact iter_args(acc = +0.0) { ... };
      E;                               (the epilogue)
      cidx = cbase + c; C[cidx] = value

    Each instruction of [E] is one of
    - a strict Binary32 [arith.addf], [subf], [mulf] or [divf] (nearest even),
      [math.fma], [arith.cmpf], [arith.select], or a declared software unary word;
    - a load of a caller view at the column [c], the row [r], or an output
      index [cbase + c] computed earlier in [E];
    - such an output index [o = cbase + c].
    Floating operands are [dot], earlier floating results of [E], or Binary32
    root literals; a select's condition is an earlier comparison. The stored
    [value] is the result of the last instruction of [E], a floating word.
    Loaded views are FP32 caller views separate from [C]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes RuntimeBinding StaticTypes StructuredIR
  NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations
  FloatingBits FloatingCompute FloatingValue FloatingOps FloatingConversions FloatingMode.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin SubgroupCallerViews SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmRecipe.
Import ListNotations.
Open Scope nat_scope.

(** ** The epilogue instructions *)

(** A Binary32 root literal. *)
Fixpoint ge_root_literal (root:list structured_instruction) id : option Z := match root with
  | []=>None
  | FloatingInstruction result (FloatConstant Binary32 word) []::rest=>
    if Nat.eqb result id then Some word else ge_root_literal rest id
  | _::rest=>ge_root_literal rest id end.
Definition ge_literalb root id := match ge_root_literal root id with Some _=>true | None=>false end.

(** The strict Binary32 floating operations of an epilogue and their operand
    counts; a comparison yields a condition, a select consumes one. *)
Inductive ge_kind := GeArith (arity:nat) | GeCompare | GeSelect.
Definition ge_float_kind op : option ge_kind := match op with
  | FloatBinary Binary32 NearestEven _=>Some (GeArith 2)
  | FloatFMA Binary32 NearestEven=>Some (GeArith 3)
  | FloatCompare Binary32 _=>Some GeCompare
  | FloatSoftwareUnary _=>Some (GeArith 1)
  | FloatSelect Binary32=>Some GeSelect
  | _=>None end.

(** The values available to an instruction: floating words and conditions. *)
Record ge_scope := {ges_floats:list nat;ges_conditions:list nat;ges_indices:list nat}.
Definition ge_floatb root scope id := tc_wf_inb id (ges_floats scope) || ge_literalb root id.

Definition ge_operandsb root scope kind operands := match kind,operands with
  | GeArith 1,[a]=>ge_floatb root scope a
  | GeArith 2,[a;b]=>ge_floatb root scope a && ge_floatb root scope b
  | GeArith 3,[a;b;c]=>ge_floatb root scope a && ge_floatb root scope b && ge_floatb root scope c
  | GeCompare,[a;b]=>ge_floatb root scope a && ge_floatb root scope b
  | GeSelect,[k;a;b]=>tc_wf_inb k (ges_conditions scope) && ge_floatb root scope a && ge_floatb root scope b
  | _,_=>false end.
Definition ge_bind kind id scope := match kind with
  | GeCompare=>{|ges_floats:=ges_floats scope;ges_conditions:=id::ges_conditions scope;ges_indices:=ges_indices scope|}
  | _=>{|ges_floats:=id::ges_floats scope;ges_conditions:=ges_conditions scope;ges_indices:=ges_indices scope|} end.

(** The output index [cbase + c] of the template. *)
Definition ge_output_index syntax ids id :=
  ScalarInstruction id (tc_index_op Add) [gid_cbase ids;wf_column syntax].

(** A loaded word's index: the column, the row, or an output index. *)
Definition ge_load_indexb syntax scope index :=
  Nat.eqb index (wf_column syntax) || Nat.eqb index (wf_row syntax) || tc_wf_inb index (ges_indices scope).

(** The epilogue check: every instruction is supported and reads only
    available values. It returns the final scope. *)
Fixpoint ge_tail_scope root syntax ids scope (tail:list structured_instruction) : option ge_scope :=
  match tail with
  | []=>Some scope
  | FloatingInstruction id op operands::rest=>match ge_float_kind op with
    | Some kind=>if ge_operandsb root scope kind operands then ge_tail_scope root syntax ids (ge_bind kind id scope) rest
      else None
    | None=>None end
  | LoadInstruction id view [index]::rest=>
    if ge_load_indexb syntax scope index then
      ge_tail_scope root syntax ids {|ges_floats:=id::ges_floats scope;ges_conditions:=ges_conditions scope;
        ges_indices:=ges_indices scope|} rest
    else None
  | (ScalarInstruction id _ _ as instruction)::rest=>
    if tc_instructions_equalb [tc_erase instruction] [ge_output_index syntax ids id] then
      ge_tail_scope root syntax ids {|ges_floats:=ges_floats scope;ges_conditions:=ges_conditions scope;
        ges_indices:=id::ges_indices scope|} rest
    else None
  | _=>None end.

(** The views the epilogue loads, and the results it defines. *)
Definition ge_tail_views (tail:list structured_instruction) :=
  flat_map (fun instruction=>match instruction with LoadInstruction _ view _=>[view] | _=>[] end) tail.
Definition ge_tail_results (tail:list structured_instruction) := map tc_result tail.
(** The stored word: the last epilogue result, a floating word. *)
Definition ge_tail_value (tail:list structured_instruction) := match rev tail with
  | FloatingInstruction id op _::_=>match ge_float_kind op with Some GeCompare=>None | Some _=>Some id | None=>None end
  | LoadInstruction id _ _::_=>Some id
  | _=>None end.

(** The epilogue: the tail without its final output index. *)
Definition ge_epilogue syntax ids : option (list structured_instruction) :=
  match rev (wf_tail syntax) with
  | last::rest=>if tc_instructions_equalb [tc_erase last] [ge_output_index syntax ids (gid_cidx ids)]
    then Some (rev rest) else None
  | []=>None end.

(** ** The source check *)

(** Only the exact FP32 bodies: [fma] and strict multiply/add. *)
Definition ge_exact_arithb arith := match arith with GtFma | GtMulAdd=>true | _=>false end.

(** The projection: the same source with the epilogue removed, storing the
    fold result. The ordered GEMM template check of the projection supplies
    the facts of every part the epilogue leaves unchanged. *)
Definition ge_projection syntax ids : warp_fold_syntax :=
  {|wf_root:=wf_root syntax;wf_zero:=wf_zero syntax;wf_one:=wf_one syntax;wf_rows:=wf_rows syntax;wf_row:=wf_row syntax;
    wf_row_prefix:=wf_row_prefix syntax;wf_columns:=wf_columns syntax;wf_column:=wf_column syntax;
    wf_column_prefix:=wf_column_prefix syntax;wf_count:=wf_count syntax;wf_induction:=wf_induction syntax;
    wf_arguments:=wf_arguments syntax;wf_initial:=wf_initial syntax;wf_results:=wf_results syntax;
    wf_types:=wf_types syntax;wf_body:=wf_body syntax;wf_yields:=wf_yields syntax;
    wf_tail:=[ge_output_index syntax ids (gid_cidx ids)];
    wf_view:=wf_view syntax;wf_value:=nth 0 (wf_results syntax) 0;wf_index:=wf_index syntax|}.

Definition ge_source_checkb f arith syntax ids d (epilogue:list structured_instruction) :=
  let root:=wf_root syntax in
  let dot:=nth 0 (wf_results syntax) 0 in
  ge_exact_arithb arith &&
  gm_source_checkb f arith (ge_projection syntax ids) ids d &&
  (match epilogue with []=>false | _=>true end) &&
  (match ge_tail_scope root syntax ids {|ges_floats:=[dot];ges_conditions:=[];ges_indices:=[]|} epilogue with
   | Some _=>true | None=>false end) &&
  (match ge_tail_value epilogue with Some value=>Nat.eqb value (wf_value syntax) | None=>false end) &&
  forallb (fun id=>negb (ge_literalb root id)) [wf_row syntax;wf_column syntax;dot] &&
  tc_distinctb (gm_checked_ids f arith (ge_projection syntax ids) ids++ge_tail_results epilogue).

(** The checked epilogue recipe: the GEMM recipe, its epilogue and the
    positions of the views the epilogue loads. *)
Record ge_recipe := {ger_gemm:gm_recipe;ger_epilogue:list structured_instruction;ger_views:list (nat*nat)}.

(** The parameter positions of the loaded views. *)
Fixpoint ge_view_positions (parameters:list (nat*runtime_type)) (views:list nat) : option (list (nat*nat)) :=
  match views with
  | []=>Some []
  | view::rest=>match wf_parameter_position parameters view,ge_view_positions parameters rest with
    | Some position,Some others=>Some ((view,position)::others)
    | _,_=>None end end.
(** Every loaded view is an FP32 caller view apart from the output. *)
Definition ge_views_checkb (parameters:list (nat*runtime_type)) output views :=
  forallb (subgroup_caller_fp32_viewb parameters) views &&
  subgroup_parameter_read_views_checkb parameters output views.

(** Source-level check, shared by the pass and the native recipe. *)
Definition ge_source_recipe (parameters:list (nat*runtime_type)) (body:structured_region)
  : option (warp_fold_syntax*gm_ids*gt_arithmetic*gm_dims*gm_positions*list structured_instruction*list (nat*nat)) :=
  match wf_describe body with
  | Some syntax=>let ids:=gm_propose syntax in let arith:=gm_arith_of syntax in
    match gm_source_dims (gm_form_of syntax) syntax ids,ge_epilogue syntax ids with
    | Some d,Some epilogue=>if ge_source_checkb (gm_form_of syntax) arith syntax ids d epilogue then
      let views:=ge_tail_views epilogue in
      match wf_parameter_position parameters (gid_a ids),wf_parameter_position parameters (gid_b ids),
        wf_parameter_position parameters (wf_view syntax),wf_parameter_position parameters (wf_rows syntax),
        wf_parameter_position parameters (wf_count syntax),ge_view_positions parameters views with
      | Some a,Some b,Some c,Some rows,Some count,Some positions=>
        match nth_error parameters a,nth_error parameters b,nth_error parameters c,nth_error parameters rows,
          nth_error parameters count with
        | Some (_,FloatingMemrefType Binary32 _),Some (_,FloatingMemrefType Binary32 _),
          Some (_,FloatingMemrefType Binary32 _),Some (_,ScalarType Index),Some (_,ScalarType Index)=>
          if gm_views_checkb parameters syntax ids c && ge_views_checkb parameters c views then
            Some (syntax,ids,arith,d,{|gpos_a:=a;gpos_b:=b;gpos_c:=c;gpos_rows:=rows;gpos_count:=count|},epilogue,positions)
          else None
        | _,_,_,_,_=>None end
      | _,_,_,_,_,_=>None end
      else None
    | _,_=>None end
  | None=>None end.

(** The native recipe of a mapped stage, as [gm_check_recipe]. *)
Definition ge_check_recipe (function:normalized_function) : option ge_recipe :=
  match wf_parse_mapped function with
  | Some mapped=>if wf_mapped_headersb mapped then
    match wf_reference_function function mapped with
    | Some reference=>match decode_normalized_function Index64 reference with
      | Some decoded=>match ge_source_recipe (decoded_function_parameters decoded)
          (decoded_body (decoded_function_region decoded)) with
        | Some (syntax,ids,arith,d,positions,epilogue,views)=>
          Some {|ger_gemm:={|gmr_mapped:=mapped;gmr_reference:=reference;gmr_decoded:=decoded;gmr_syntax:=syntax;
              gmr_ids:=ids;gmr_arith:=arith;gmr_dims:=d;gmr_positions:=positions|};
            ger_epilogue:=epilogue;ger_views:=views|}
        | None=>None end
      | None=>None end
    | None=>None end else None
  | None=>None end.

(** The pass checks the serial source itself. *)
Definition ge_check_source {S:Type} (parameters:list (nat*runtime_type)) (_schema:S) (body:structured_region) :=
  ge_source_recipe parameters body.
