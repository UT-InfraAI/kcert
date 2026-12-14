(** Build normalized common scopes; owned preparation checks the exact runtime result. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Analyses Require Import rewrite.NormalizedBodyEdit.
From Kcert.Forms.fuse_readonly_members Require Import FusedNormalizedRewrite.
From Kcert.Analyses Require Import coarsen.CoarsenedNormalizedRewrite fusion.FusedPhaseProgram readonly.ReadonlyScopePlan.
From Kcert.Analyses Require Import vector.VectorScalarRenaming.
From Kcert.Forms.fuse_readonly_flat_members Require Import FlatFusionJoint.

Import ListNotations.
Record flat_normalized_member:={
 fn_alias:normalized_primitive;fn_captured:list(nat*normalized_type);fn_instructions:list normalized_primitive;
 fn_outputs:list(nat*normalized_type);fn_end:normalized_primitive
}.
Fixpoint flat_normalized_chain body:option(list normalized_primitive*normalized_primitive):=match body with
 |NormalizedEnd operation=>Some([],operation)
 |NormalizedDo(NormalizedPrimitiveInstruction operation)following=>match flat_normalized_chain following with
 |Some(instructions,last)=>Some(operation::instructions,last)|None=>None end
 |_=>None end.
Definition flat_normalized_member_decode source:=match source with
 |NormalizedIfInstruction _ (NormalizedRegion _
 (NormalizedDo(NormalizedIfInstruction alias(NormalizedRegion _ (NormalizedEnd captures))_)following))_=>
 match flat_normalized_chain following with
 |Some(instructions,last)=>Some{|fn_alias:=alias;fn_captured:=primitive_operands captures;fn_instructions:=instructions;
 fn_outputs:=primitive_operands last;fn_end:=last|}|None=>None end
 |_=>None end.
Definition flat_normalized_rename_values(rename:nat->nat)(values:list(nat*normalized_type)):=map(fun '(id,ty)=>(rename id,ty))values.
Fixpoint flat_normalized_interleave(first second:list normalized_primitive):=match first,second with
 |[],_=>second|_,[]=>first|head::tail,other::rest=>head::other::flat_normalized_interleave tail rest end.
Definition flat_normalized_fields source operands results:=
 {|primitive_name:=primitive_name source;primitive_operands:=operands;primitive_results:=results;
 primitive_attributes:=primitive_attributes source;primitive_region_count:=primitive_region_count source;primitive_static_site:=primitive_static_site source|}.
Definition flat_normalized_zip_body left right body:=match body with
 |NormalizedDo first(NormalizedDo second(NormalizedEnd _))=>
 match flat_normalized_member_decode first,flat_normalized_member_decode second with
 |Some first,Some second=>
 let arguments:=flat_normalized_rename_values left(primitive_results(fn_alias first))++flat_normalized_rename_values right(primitive_results(fn_alias second))in
 let operands:=fn_captured first++fn_captured second in
 let aliases:=flat_normalized_fields(fn_alias first)(primitive_operands(fn_alias first))arguments in
 let alias:=NormalizedIfInstruction aliases
 (coarsened_normalized_region(fusion_normalized_yield operands))(coarsened_normalized_region(fusion_normalized_yield operands))in
 let instructions:=flat_normalized_interleave
 (map(vector_rename_primitive left)(fn_instructions first))(map(vector_rename_primitive right)(fn_instructions second))in
 let outputs:=flat_normalized_rename_values left(fn_outputs first)++flat_normalized_rename_values right(fn_outputs second)in
 Some(NormalizedDo alias(fold_right(fun operation next=>NormalizedDo(NormalizedPrimitiveInstruction operation)next)
 (fusion_normalized_yield outputs)instructions))
 |_,_=>None end|_=>None end.
Definition flat_normalized_loop_edit left right body:=match body with
 |NormalizedDo(NormalizedForInstruction operation(NormalizedRegion header original))following=>
 match flat_normalized_zip_body left right original with
 |Some next=>Some(NormalizedDo(NormalizedForInstruction operation(NormalizedRegion header next))following)|None=>None end
 |_=>None end.
Definition flat_fusion_normalized_source bound phase(plan:checked_flat_fusion_joint bound phase)source:=
 match fusion_normalized_source source with
 |Some fused=>let scope:=ffj_scope _ _ plan in
 let local_bound:=readonly_scope_pair_bound(rsp_first _ _ scope)(rsp_second _ _ scope)in
 let fresh:=flat_fusion_scope_fresh bound phase in
 let left:=Kcert.Analyses.vector.VectorScalarRenaming.vector_lane_rename local_bound fresh 0(readonly_scope_local_ids(rsp_first _ _ scope))in
 let right:=Kcert.Analyses.vector.VectorScalarRenaming.vector_lane_rename local_bound fresh 1(readonly_scope_local_ids(rsp_second _ _ scope))in
 normalized_edit_source(fun _=>flat_normalized_loop_edit left right)
 [1;0;(3+2*List.length(fusion_phase_control_pairs bound phase));0;0]%nat fused
 |None=>None end.
