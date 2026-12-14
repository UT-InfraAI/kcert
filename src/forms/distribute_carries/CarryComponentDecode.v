(** Locate readonly single-carry components in the actual SCF body.
    Every slice is rechecked against the whole body and its actual yield. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import RuntimeBinding StructuredIR.
From Kcert.Analyses.readonly Require Import ReadonlyRegion.
From Kcert.Forms.distribute_carries Require Import CarryComponentExecution.
Import ListNotations.

Fixpoint carry_region_spine body:list structured_instruction*region_exit*list nat:=match body with
 |RegionEnd kind ids=>([],kind,ids)
 |RegionDo instruction following=>let '(instructions,kind,ids):=carry_region_spine following in
   (instruction::instructions,kind,ids)end.
Definition single_carry_boundary instruction:=match instruction with
 |ForInstruction _ _ _ _[_][_][result][ty]_=>Some(result,ty)
 |IfInstruction _[result][ty]_ _=>Some(result,ty)
 |_=>None end.
Fixpoint take_carry_component instructions:option(list structured_instruction*list structured_instruction*nat*runtime_type):=
 match instructions with
 |[]=>None
 |instruction::following=>match single_carry_boundary instruction with
   |Some(result,ty)=>Some([instruction],following,result,ty)
   |None=>if readonly_primitiveb instruction then match take_carry_component following with
     |Some(component,after,result,ty)=>Some(instruction::component,after,result,ty)|None=>None end
     else None end end.
Fixpoint locate_carry_component lane instructions:
 option(list structured_instruction*list structured_instruction*list structured_instruction*nat*runtime_type):=
 match take_carry_component instructions with
 |None=>None
 |Some(component,after,result,ty)=>match lane with
   |0=>Some([],component,after,result,ty)
   |S rest=>match locate_carry_component rest after with
     |Some(before,selected,following,selected_result,selected_type)=>
       Some(component++before,selected,following,selected_result,selected_type)
     |None=>None end end end.
Record source_carry_component body lane:={
 source_carry_before:list structured_instruction;
 source_carry_instructions:list structured_instruction;
 source_carry_after:list structured_instruction;
 source_carry_outputs:list nat;
 source_carry_result:nat;
 source_carry_type:runtime_type;
 source_carry_certificate:checked_carry_component body lane source_carry_before source_carry_instructions
   source_carry_after source_carry_outputs source_carry_result
}.
Definition decode_source_carry_component body lane:option(source_carry_component body lane).
Proof.
 destruct(carry_region_spine body)as[[instructions kind]outputs].
 destruct kind;[|exact None].
 destruct(locate_carry_component lane instructions)as[[[[[before component]after]result]ty]|];[|exact None].
 destruct(certify_carry_component body lane before component after outputs result)as[Checked|];[|exact None].
 exact(Some{|source_carry_before:=before;source_carry_instructions:=component;source_carry_after:=after;
   source_carry_outputs:=outputs;source_carry_result:=result;source_carry_type:=ty;source_carry_certificate:=Checked|}).
Defined.
