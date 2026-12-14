(** * The warp program of [loop.warp_fold_tree]
    The code of the deleted hand printer emit/WarpFoldPrinter.v, with the
    exchanges at the top level. A warp whose output is out of range exchanges the seeds and stores nothing. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations
  NormalizedTernaryDot WarpProgram.
From Kcert.Analyses Require Import integer.NormalizedI32Subgroup rewrite.NormalizedSourceRewrite.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldFold WarpFoldPlan WarpFoldNormalized.
From Kcert.Spec.machine Require Import I32Subgroup.
From Kcert.Analyses.integer Require Import SubgroupNativePlan.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Forms.warp_exchange Require Import SubgroupProgram WarpBuild.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Open Scope nat_scope.

Fixpoint wfb_stages fresh deltas current root : list wb_step := match deltas with
  | []=>[]
  | delta::rest=>let bits:=fresh in let answer:=fresh+1 in let other:=fresh+2 in
    let value:=match rest with []=>root | _=>fresh+3 end in
    WbItem (wb_bitcast current wb_f32 bits wp_i32)::WbExchange {|wpx_result:=answer;wpx_word:=bits;wpx_delta:=delta|}::
    WbItem (wb_bitcast answer wp_i32 other wb_f32)::WbItem (wb_float "arith.addf" value current other)::wfb_stages (fresh+4) rest value root end.
Fixpoint wfb_captures fresh lane syntax (captures:list (nat*Z)) : option (list wp_item) := match captures with
  | []=>Some []
  | (name,scale)::rest=>match wf_root_index_value (wf_root syntax) name,wfb_captures (fresh+3) lane syntax rest with
    | Some base,Some others=>Some (wb_index_constant fresh scale::wsg_index "arith.muli" (fresh+1) lane fresh::
      wb_index_constant (fresh+2) base::wsg_index "arith.addi" name (fresh+2) (fresh+1)::others)
    | _,_=>None end end.

Definition wfb_program source function (native:wf_native_plan) : option warp_program :=
  let recipe:=wfn_recipe native in let mapped:=wfr_mapped recipe in let syntax:=wfr_syntax recipe in let plan:=wfr_plan recipe in
  let families:=wfp_families plan in let captures:=wfp_captures plan in
  let root:=filter (fun operation=>match primitive_results operation with [(id,_)]=>negb (wf_inb id (map fst captures)) | _=>true end) (wfm_root mapped) in
  let body:=firstn (wfp_shared plan) (wfm_fold_body mapped)++firstn (wfp_size plan) (skipn (wfp_shared plan) (wfm_fold_body mapped)) in
  let after:=wfm_after mapped in let epilogue:=skipn (wf_tree_size families) after in
  let pick ids:=map (fun family=>nth (wf_lanes*family) ids 0) (seq 0 families) in
  let base:=normalized_rewrite_fresh_base function in let head:=wb_head_names base in
  let limit:=base+8 in let inbounds:=base+9 in let writer:=base+10 in let go:=base+11 in
  let inner family:=base+12+2*family in let partial family:=base+13+2*family in
  let stages family:=base+12+2*families+20*family in let capture:=base+12+22*families in
  let f32 ids:=map (fun id=>(id,wb_f32)) ids in let index id:=(id,NormalizedIndex) in
  let loop:=WpInstruction (NormalizedForInstruction
    {|primitive_name:="scf.for";primitive_operands:=[index (wf_zero syntax);index (wf_count syntax);index (wf_one syntax)]++f32 (pick (wf_initial syntax));
      primitive_results:=f32 (map inner (seq 0 families));primitive_attributes:=primitive_attributes (wfm_fold mapped);
      primitive_region_count:=1;primitive_static_site:=0%N|}
    (NormalizedRegion {|normalized_block_count:=1;normalized_block_arguments:=index (wf_induction syntax)::f32 (pick (wf_arguments syntax));normalized_region_attributes:=[]|}
      (fold_right wp_item_do (NormalizedEnd (wp_primitive "scf.yield" (f32 (pick (wf_yields syntax))) [] [] 0)) (map wb_do body)))) in
  match wfb_captures capture (wbh_lane head) syntax captures with
  | Some captured=>Some (wb_program source (map WbItem (map wb_do root++wb_head_items head 32 (wfn_warps native) (wbh_output head)++
      [wsg_index "arith.muli" limit (wf_rows syntax) (wf_columns syntax);wsg_compare ULt inbounds (wbh_output head) limit;
       wsg_index "arith.divui" (wf_row syntax) (wbh_output head) (wf_columns syntax);
       wsg_index "arith.remui" (wf_column syntax) (wbh_output head) (wf_columns syntax)]++
      map wb_do (wfm_row_prefix mapped)++map wb_do (wfm_column_prefix mapped)++captured++
      [wb_if inbounds (f32 (map partial (seq 0 families))) [loop] (f32 (map inner (seq 0 families))) [] (f32 (pick (wf_initial syntax)))])++
      flat_map (fun family=>wfb_stages (stages family) subgroup_offsets (partial family) (nth family (wfp_roots plan) 0)) (seq 0 families)++
      map WbItem [wsg_compare ScalarOps.Eq writer (wbh_lane head) (wf_zero syntax);wsg_binary "arith.andi" wsg_i1 go inbounds writer;
        wb_if go [] (map wb_do epilogue) [] [] []]))
  | None=>None end.
