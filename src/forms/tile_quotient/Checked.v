(** Finite checks derive quotient factoring from the actual tiled program. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import contextual.ContextualAdmission rewrite.LocalReplacement execution.StructuredEquality tiling.TileQuotientLocal tiling.TileQuotientScoped.
From Kcert.Forms.loop_tile_ordered Require Import Decoded Eligibility Checked.
From Kcert.Analyses Require Import execution.BoundedStraightRegion.
Import ListNotations.
Open Scope Z_scope.
Fixpoint tile_quotient_drop count body:option structured_region:=match count,body with
 |O,_=>Some body|S count,RegionDo _ following=>tile_quotient_drop count following|_,_=>None end.
Definition tile_quotient_recover instruction:option(nat*structured_instruction):=match instruction with
 |ForInstruction lower _ _ wrapper _ initial results types body=>
 if Nat.leb 10 wrapper then match tile_quotient_drop 7 body with
 |Some(RegionDo _(RegionDo(ForInstruction _ upper step induction arguments _ _ _ body)_))=>
 Some((wrapper-10)%nat,ForInstruction lower upper step induction arguments initial results types body)
 |_=>None end else None
 |_=>None end.
Definition factored_tile_runtime_instruction base divisor width stride instruction:=match instruction with
 |ForInstruction lower upper step induction arguments initial results types body=>
 let n:=List.length arguments in
 Some(quotient_scoped_instruction base divisor width stride lower upper step induction arguments initial results
 (seq(base+16)%nat n)(seq(base+16+n)%nat n)(seq(base+16+2*n)%nat n)
 (seq(base+16+3*n)%nat n)(seq(base+16+4*n)%nat n)types body)
 |_=>None end.
Section Local.
Context(iw:index_width)(scope:thread_execution_context->Prop)(facts:admission_facts).
Definition certify_tile_quotient_local(width:nat)(stride:Z)(divisor:nat)
 (checker:forall facts instruction,option(contextual_instruction_admission iw scope facts instruction))source candidate:
 option(checked_local_replacement iw scope facts source candidate).
Proof.
 destruct(tile_quotient_recover source)as[[base raw]|]eqn:Recovered;[|exact None].
 destruct raw as[result operation operands|result view indices|view value indices|result view dimension|result source_view ty|
 result source_view offsets sizes steps ty|result operation operands|operation operands|condition ids types yes no|
 lower upper step induction arguments initial results types body|result operation operands|name].
 1-9:exact None.
 2-3:exact None.
 destruct(ordered_tile_source_cap iw facts base width stride(ForInstruction lower upper step induction arguments initial results types body))as[cap|]eqn:Cap;[|exact None].
 destruct(ordered_tile_runtime_instruction base(Z.of_nat width)stride(ForInstruction lower upper step induction arguments initial results types body))as[old|]eqn:Old;[|exact None].
 destruct(structured_instruction_eq_dec old source)as[OldEqual|OldDifferent];[|exact None];subst old.
 destruct(factored_tile_runtime_instruction base divisor(Z.of_nat width)stride(ForInstruction lower upper step induction arguments initial results types body))as[next|]eqn:Next;[|exact None].
 destruct(structured_instruction_eq_dec next candidate)as[NextEqual|NextDifferent];[|exact None];subst next.
 destruct(tile_quotient_flat_regionb body)eqn:Flat;[|exact None].
 destruct(bounded_straight_value_regionb base body)eqn:Straight;[|exact None].
 destruct(tile_index_fact facts divisor)as[[lo hi]|]eqn:DivisorFact;[|exact None].
 destruct(Z.eq_dec lo(Z.of_nat width*stride))as[Lo|LoDifferent];[|exact None];subst lo.
 destruct(Z.eq_dec hi(Z.of_nat width*stride+1))as[Hi|HiDifferent];[|exact None];subst hi.
 destruct(certify_ordered_tile_candidate iw scope facts checker candidate)as[admitted|];[|exact None].
 refine(Some{|replacement_admission:=admitted|}).
 intros cfg context base_memory env memory source_fuel target_fuel local final Scope Context Models Extension Budget Source.
 destruct(contextual_instruction_total _ _ _ _ admitted cfg context base_memory env memory target_fuel Scope Context Models Extension Budget)
 as[target_local[target_memory[Target Rest]]].
 destruct(ordered_tile_source_cap_static _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cap)
 as[Width[Stride[CapBound[SpanBound[Ids[Fresh Body]]]]]].
 destruct(ordered_tile_source_cap_models _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cap Models)
 as[lane[rows[values[Lower[Upper[Step[Lane[Rows[Initial Values]]]]]]]]].
 destruct(tile_index_fact_models _ _ _ _ _ _ _ _ _ DivisorFact Models)as[bits[DivisorBinding[Valid Range]]].
 assert(Equal:bits=Z.of_nat width*stride)by lia;subst bits.
 unfold ordered_tile_runtime_instruction in Old;injection Old as OldEquality;subst source.
 unfold factored_tile_runtime_instruction in Next;injection Next as NextEquality;subst candidate.
 destruct(tile_quotient_scoped_joint_completion iw cfg context base divisor base source_fuel target_fuel width stride lane rows cap
 lower upper step induction arguments initial results(seq(base+16)%nat(length arguments))(seq(base+16+length arguments)%nat(length arguments))
 (seq(base+16+2*length arguments)%nat(length arguments))(seq(base+16+3*length arguments)%nat(length arguments))
 (seq(base+16+4*length arguments)%nat(length arguments))types body env values memory local final target_local target_memory
 Context Straight Flat Ids Width Stride Lane Rows CapBound SpanBound Lower Upper Step DivisorBinding Initial Source Target)as[SameLocal SameMemory].
 subst target_local target_memory;exact Target.
Defined.
End Local.
