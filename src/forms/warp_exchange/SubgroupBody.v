(** * The decoded body of the subgroup warp program
    [wsb_body] writes the body directly from the serial source syntax.
    [wsb_checkb] decodes the typing module and compares: a checked program runs
    [wsb_body], so the proofs never look at the program builder. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeTypes StaticTypes StructuredIR NormalizedPrimitive NormalizedStructured
  NormalizedDeclarations WarpProgram.
From Kcert.Spec.ir Require PipelineProgram.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext NormalizedInvocation.
From Kcert.Analyses Require Import execution.RegionComparison execution.StructuredEquality rewrite.NormalizedSourceRewrite integer.NormalizedI32Subgroup
  integer.SubgroupSourceExecution integer.I32SubgroupEpilogue integer.SubgroupNativeRecipe integer.SubgroupNativeOrigin
  phases.ScalarSteps warpexchange.CodeTransport.
From Kcert.Forms.warp_exchange Require Import SubgroupProgram.
Import ListNotations.
Open Scope nat_scope.

Definition wsb_i32 := ScalarType (Integer W32).
Definition wsb_word opcode := {|scalar_instruction:=Binary opcode;scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W32;scalar_properties:=[]|}.
Definition wsb_word_zero := {|scalar_instruction:=Constant 0%Z;scalar_operands:=[];scalar_result:=Integer W32;scalar_properties:=[]|}.
Definition wsb_index_equal := {|scalar_instruction:=Compare ScalarOps.Eq;scalar_operands:=[Index;Index];scalar_result:=Integer W1;scalar_properties:=[]|}.
Definition wsb_query kind := {|identity_kind:=kind;identity_axis:=AxisX;identity_result:=Index;identity_operands:=[];identity_properties:=[]|}.
Definition wsb_block := fold_right RegionDo.

Section Body.
Variable base:nat.
Variable syntax:subgroup_source_syntax.
Definition wsb_c32 := base+0.
Definition wsb_c4 := base+1.
Definition wsb_zero := base+2.
Definition wsb_bid := base+3.
Definition wsb_tid := base+4.
Definition wsb_warp := base+5.
Definition wsb_lane := base+6.
Definition wsb_blockbase := base+7.
Definition wsb_output := base+8.
Definition wsb_active := base+9.
Definition wsb_inbounds := base+10.
Definition wsb_partial := base+11.
Definition wsb_folded := base+12.
Definition wsb_writer := base+13.
Definition wsb_go := base+14.
Definition wsb_peer k := base+(15+k).
Definition wsb_sum k := match k with O=>wsb_partial | S earlier=>base+(20+earlier) end.

Definition wsb_setup := [
  ScalarInstruction wsb_c32 (index_constant 32) [];ScalarInstruction wsb_c4 (index_constant 4) [];
  ScalarInstruction wsb_zero wsb_word_zero [];
  GpuIdentityInstruction wsb_bid (wsb_query GpuBlockId) [];GpuIdentityInstruction wsb_tid (wsb_query GpuThreadId) [];
  ScalarInstruction wsb_warp (index_binary DivU) [wsb_tid;wsb_c32];ScalarInstruction wsb_lane (index_binary RemU) [wsb_tid;wsb_c32];
  ScalarInstruction wsb_blockbase (index_binary Mul) [wsb_bid;wsb_c4];ScalarInstruction wsb_output (index_binary Add) [wsb_blockbase;wsb_warp];
  ScalarInstruction wsb_active (index_binary Mul) [source_groups syntax;source_columns syntax];
  ScalarInstruction wsb_inbounds index_below [wsb_output;wsb_active];
  ScalarInstruction (source_group syntax) (index_binary DivU) [wsb_output;source_columns syntax];
  ScalarInstruction (source_column syntax) (index_binary RemU) [wsb_output;source_columns syntax]].
Definition wsb_head := source_root_prefix syntax++wsb_setup++source_row_prefix syntax++source_column_prefix syntax.
Definition wsb_for := ForInstruction wsb_lane (source_count syntax) wsb_c32 (source_induction syntax) [source_carry syntax] [wsb_zero]
  [wsb_folded] [wsb_i32] (source_word_region syntax).
Definition wsb_fold := IfInstruction wsb_inbounds [wsb_partial] [wsb_i32] (RegionDo wsb_for (RegionEnd YieldExit [wsb_folded]))
  (RegionEnd YieldExit [wsb_zero]).
Definition wsb_exchange k := ScalarInstruction (wsb_peer k) (wsb_word Or) [wsb_sum k;wsb_sum k].
Definition wsb_add k := ScalarInstruction (wsb_sum (S k)) (wsb_word Add) [wsb_sum k;wsb_peer k].
Definition wsb_store := RegionDo (ScalarInstruction (source_sum syntax) (wsb_word Add) [wsb_sum 5;source_initial syntax])
  (subgroup_epilogue_region (source_epilogue syntax)).
Definition wsb_tail := [ScalarInstruction wsb_writer wsb_index_equal [wsb_lane;source_zero syntax];
  ScalarInstruction wsb_go flag_both [wsb_inbounds;wsb_writer];IfInstruction wsb_go [] [] wsb_store (RegionEnd YieldExit [])].
Definition wsb_rounds := flat_map (fun k=>[wsb_exchange k;wsb_add k]) (seq 0 5).
Definition wsb_body := fold_right RegionDo (RegionEnd ReturnExit []) (wsb_head++[wsb_fold]++wsb_rounds++wsb_tail).
Definition wsb_redux := ScalarInstruction (wsb_sum 5) (wsb_word Or) [wsb_partial;wsb_partial].
Definition wsb_redux_body := fold_right RegionDo (RegionEnd ReturnExit []) (wsb_head++[wsb_fold;wsb_redux]++wsb_tail).

(** ** Straight-line code *)
Fixpoint wsb_flat region := match region with
  | RegionDo instruction next=>match wsb_flat next with Some (code,ids)=>Some (instruction::code,ids) | None=>None end
  | RegionEnd YieldExit ids=>Some ([],ids) | RegionEnd ReturnExit _=>None end.
(** Index sums and products of known indices. They succeed for every thread, also where the source has no such output. *)
Fixpoint wsb_chainb known code := match code with
  | []=>true
  | ScalarInstruction id operation [a;b]::rest=>
    (scalar_operation_eqb operation (index_binary Add) || scalar_operation_eqb operation (index_binary Mul)) &&
    ct_memb a known && ct_memb b known && wsb_chainb (id::known) rest
  | _=>false end.
Definition wsb_index_constants := flat_map (fun instruction=>match instruction with
  | ScalarInstruction id {|scalar_instruction:=Constant _;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|} []=>[id] | _=>[] end)
  (source_root_prefix syntax).
Definition wsb_own := map (fun k=>base+k) (seq 0 25).
Definition wsb_outer := flat_map ct_defines (source_root_prefix syntax++source_row_prefix syntax++source_column_prefix syntax).
Definition wsb_epilogue_ids := source_sum syntax::flat_map ct_defines (subgroup_epilogue_prefix (source_epilogue syntax)).
Definition wsb_word_code := match wsb_flat (source_word_region syntax) with Some (code,[next])=>Some (code,next) | _=>None end.
End Body.

(** ** The check *)
Definition wsb_parameters recipe := decoded_function_parameters (subgroup_recipe_decoded recipe).
Definition wsb_kernelb base plan recipe kernel := structured_region_equalb (decoded_body (decoded_function_region kernel)) (wsb_body base (subgroup_recipe_source recipe)) &&
  list_equalb subgroup_origin_parameter_eqb (decoded_function_parameters kernel) (wsb_parameters recipe) &&
  match decoded_function_attributions kernel with []=>true | _=>false end &&
  match property_known_block (decoded_function_properties kernel),property_known_grid (decoded_function_properties kernel) with
  | Some block,Some grid=>Z.eqb (dim_x block) 128 && Z.eqb (dim_y block) 1 && Z.eqb (dim_z block) 1 &&
    Z.eqb (dim_x grid) (subgroup_output_count plan/4) && Z.eqb (dim_y grid) 1 && Z.eqb (dim_z grid) 1
  | _,_=>false end.
Definition wsb_syntaxb base recipe := let syntax:=subgroup_recipe_source recipe in
  let parameters:=map fst (wsb_parameters recipe) in let epilogue:=subgroup_epilogue_prefix (source_epilogue syntax) in
  match wsb_word_code syntax with
  | Some (code,next)=>
    let views:=filter (fun id=>negb (Nat.eqb id (epi_output (source_epilogue syntax)))) parameters in
    PipelineProgram.nodup_natb (parameters++wsb_outer syntax++source_group syntax::source_column syntax::wsb_own base++wsb_epilogue_ids syntax) &&
    PipelineProgram.nodup_natb (source_induction syntax::source_carry syntax::flat_map ct_defines code) &&
    forallb (fun id=>negb (ct_memb id (parameters++wsb_outer syntax++source_group syntax::source_column syntax::wsb_own base)))
      (source_induction syntax::source_carry syntax::flat_map ct_defines code) &&
    wsb_chainb (source_group syntax::source_column syntax::wsb_index_constants syntax) (source_row_prefix syntax++source_column_prefix syntax) &&
    match ct_flow views [source_carry syntax] code with Some later=>ct_memb next later | None=>false end &&
    match ct_flow views [] (source_root_prefix syntax),ct_flow views [] epilogue with Some _,Some _=>true | _,_=>false end
  | None=>false end.
Definition wsb_checkb function plan typed := match subgroup_check_native_recipe function plan,decode_normalized_module Index64 typed with
  | Some recipe,Some module=>let base:=normalized_rewrite_fresh_base function in
    wsb_syntaxb base recipe && forallb (fun item=>match item with
      | DecodedGpuItem gpu=>forallb (wsb_kernelb base plan recipe) (decoded_gpu_functions gpu) | _=>true end) (decoded_module_items module)
  | _,_=>false end.

Definition wsb_redux_kernelb base plan recipe kernel := structured_region_equalb (decoded_body (decoded_function_region kernel)) (wsb_redux_body base (subgroup_recipe_source recipe)) &&
  list_equalb subgroup_origin_parameter_eqb (decoded_function_parameters kernel) (wsb_parameters recipe) &&
  match decoded_function_attributions kernel with []=>true | _=>false end &&
  match property_known_block (decoded_function_properties kernel),property_known_grid (decoded_function_properties kernel) with
  | Some block,Some grid=>Z.eqb (dim_x block) 128 && Z.eqb (dim_y block) 1 && Z.eqb (dim_z block) 1 &&
    Z.eqb (dim_x grid) (subgroup_output_count plan/4) && Z.eqb (dim_y grid) 1 && Z.eqb (dim_z grid) 1
  | _,_=>false end.
Definition wsb_redux_checkb function plan typed := match subgroup_check_native_recipe function plan,decode_normalized_module Index64 typed with
  | Some recipe,Some module=>let base:=normalized_rewrite_fresh_base function in
    wsb_syntaxb base recipe && forallb (fun item=>match item with
      | DecodedGpuItem gpu=>forallb (wsb_redux_kernelb base plan recipe) (decoded_gpu_functions gpu) | _=>true end) (decoded_module_items module)
  | _,_=>false end.
