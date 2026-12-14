(** Derive a carry-column descriptor from the actual decoded source. Parsing
    proposes data; complete source syntax, types, effects, and tail layout are
    rechecked by the constructor. No source symbol or benchmark name is used. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StructuredIR StaticTypes.
From Kcert.Analyses.readonly Require Import ReadonlyRegion.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Forms.distribute_carries Require Import CarryComponentDecode.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource.
Import ListNotations.

Fixpoint describe_static_carry_tail fuel ty instructions:
 option(list(list structured_instruction)*list nat*list structured_instruction):=match fuel with
 |O=>None
 |S remaining=>match take_carry_component instructions with
   |None=>Some([],[],instructions)
   |Some(component,following,result,actual)=>if runtime_type_eqb actual ty then
     match describe_static_carry_tail remaining ty following with
     |Some(components,results,reduction)=>Some(component::components,result::results,reduction)
     |None=>None end else None end end.
Record carry_column_proposal:={
 proposed_carry_column:carry_column_program;
 proposed_carry_tail_components:list(list structured_instruction);
 proposed_carry_tail_results:list nat
}.
Definition prepend_carry_column_prefix instruction program:carry_column_program:={|
 carry_column_prefix:=instruction::carry_column_prefix program;
 carry_column_lower:=carry_column_lower program;carry_column_upper:=carry_column_upper program;
 carry_column_stride:=carry_column_stride program;carry_column_induction:=carry_column_induction program;
 carry_column_arguments:=carry_column_arguments program;carry_column_initial:=carry_column_initial program;
 carry_column_results:=carry_column_results program;carry_column_types:=carry_column_types program;
 carry_column_loop_body:=carry_column_loop_body program;carry_column_tail:=carry_column_tail program;
 carry_column_reduction:=carry_column_reduction program;carry_column_seed:=carry_column_seed program|}.
Fixpoint describe_carry_column count ty source:option carry_column_proposal:=match source with
 |RegionEnd _ _=>None
 |RegionDo(ForInstruction lower upper stride induction arguments initial results types body)following=>
   if Nat.eqb(List.length arguments)count then match initial,carry_region_spine following with
   |seed::_,(instructions,kind,outputs)=>match describe_static_carry_tail count ty instructions with
     |Some(components,tail_results,reduction)=>Some{|
       proposed_carry_column:={|carry_column_prefix:=[];carry_column_lower:=lower;carry_column_upper:=upper;
       carry_column_stride:=stride;carry_column_induction:=induction;carry_column_arguments:=arguments;
       carry_column_initial:=initial;carry_column_results:=results;carry_column_types:=types;carry_column_loop_body:=body;
       carry_column_tail:=concat components;carry_column_reduction:=fold_right RegionDo(RegionEnd kind outputs)reduction;
       carry_column_seed:=seed|};
       proposed_carry_tail_components:=components;proposed_carry_tail_results:=tail_results|}
     |None=>None end
   |_,_=>None end else None
 |RegionDo instruction following=>if readonly_primitiveb instruction then match describe_carry_column count ty following with
   |Some proposed=>Some{|proposed_carry_column:=prepend_carry_column_prefix instruction(proposed_carry_column proposed);
     proposed_carry_tail_components:=proposed_carry_tail_components proposed;
     proposed_carry_tail_results:=proposed_carry_tail_results proposed|}
   |None=>None end else None end.

Record checked_decoded_carry_column source count ty:={
 decoded_carry_column_proposal:carry_column_proposal;
 decoded_carry_column_checked:checked_carry_column_source source count ty(proposed_carry_column decoded_carry_column_proposal);
 decoded_carry_tail_layout:carry_column_tail(proposed_carry_column decoded_carry_column_proposal)=
   concat(proposed_carry_tail_components decoded_carry_column_proposal);
 decoded_carry_tail_result_count:List.length(proposed_carry_tail_results decoded_carry_column_proposal)=
   List.length(proposed_carry_tail_components decoded_carry_column_proposal);
 decoded_carry_tail_short:(List.length(proposed_carry_tail_results decoded_carry_column_proposal)<count)%nat
}.
Definition certify_decoded_carry_column source count ty:option(checked_decoded_carry_column source count ty).
Proof.
 destruct(describe_carry_column count ty source)as[proposed|];[|exact None].
 destruct(certify_carry_column_source source count ty(proposed_carry_column proposed))as[Source|];[|exact None].
 destruct(list_eq_dec structured_instruction_eq_dec(carry_column_tail(proposed_carry_column proposed))
   (concat(proposed_carry_tail_components proposed)))as[Layout|Different];[|exact None].
 destruct(Nat.eq_dec(List.length(proposed_carry_tail_results proposed))(List.length(proposed_carry_tail_components proposed)))as[Length|Different];[|exact None].
 destruct(Nat.ltb(List.length(proposed_carry_tail_results proposed))count)eqn:Short;[|exact None].
 apply Nat.ltb_lt in Short.
 exact(Some{|decoded_carry_column_proposal:=proposed;decoded_carry_column_checked:=Source;
   decoded_carry_tail_layout:=Layout;decoded_carry_tail_result_count:=Length;decoded_carry_tail_short:=Short|}).
Defined.
