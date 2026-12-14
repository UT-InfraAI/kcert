(** Read published partials into the original final carry identities. These
    are actual load instructions. The publication phase must establish the
    exact source partial stored at each shared-memory index. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding RuntimeMemory StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Domains.halfdot Require Import LaneCaptureInference.
From Kcert.Analyses.execution Require Import StructuredBindingFrame.
From Kcert.Domains.halfdot Require Import LeaderReadSequence.
From Kcert.Analyses.memory Require Import RankOneAccess.
From Kcert.Analyses.halfdot Require Import GuardedHalfDotTailExecution.
From Kcert.Analyses.tiling Require Import OrderedTileControlPrefix.
From Kcert.Analyses.execution Require Import IterationFootprints.
Import ListNotations.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Fixpoint independent_partial_read_program view fresh index ids:=match ids with
 |[]=>[]
 |id::following=>[capture_index_constant(fresh+index)%nat(Z.of_nat index);LoadInstruction id view[(fresh+index)%nat]]++
   independent_partial_read_program view fresh(S index)following end.

Theorem actual_independent_partial_reads:forall ids values view fresh index iw cfg owner memory first after binding,
 List.length ids=List.length values->
 (Z.of_nat(index+List.length ids)<scalar_modulus iw Index)%Z->
 first view=Some binding->
 (forall lane value,nth_error values lane=Some value->
   eval_runtime_memref_load iw cfg owner memory binding[Bits Index(Z.of_nat(index+lane))]=Returned value)->
 actual_read_compute_sequence iw cfg owner memory(independent_partial_read_program view fresh index ids)first after->
 lookup_bindings after ids=Returned values.
Proof.
 induction ids as[|id following IH];intros[|value values]view fresh index iw cfg owner memory first after binding
 Length Range View Published Sequence;cbn[length]in Length;try discriminate.
 - inversion Sequence;subst;reflexivity.
 - cbn[independent_partial_read_program]in Sequence.
   inversion Sequence;subst.
   match goal with
   | Args:lookup_scalars first[]=Returned ?args|-_=>cbn[lookup_scalars]in Args;injection Args as <-
   end.
   assert(Constant:eval_scalar iw
     {|scalar_instruction:=Constant(Z.of_nat index);scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}[]=
     Returned(Bits Index(Z.of_nat index))).
   { apply tile_index_constant_eval;unfold value_well_formed;split;[lia|].
     rewrite Nat2Z.inj_add in Range;lia. }
   match goal with
   | Eval:eval_scalar iw _[]=Returned ?scalar_value,
     Bound:bind_fresh first(fresh+index)%nat(ScalarBinding ?scalar_value)=Returned _|-_=>
     rewrite Constant in Eval;injection Eval as <-
   end.
   match goal with
   | Bound:bind_fresh first(fresh+index)%nat(ScalarBinding(Bits Index(Z.of_nat index)))=Returned ?local|-_=>
     pose proof(bind_fresh_lookup _ _ _ _ Bound)as IndexBinding;
     assert(HeldView:local view=Some binding)by(exact(bind_fresh_preserves_existing _ _ _ _ Bound view binding View))
   end.
   match goal with
   | Tail:actual_read_compute_sequence _ _ _ _(LoadInstruction _ _ _::_)_ _|-_=>inversion Tail;subst
   end.
   match goal with
   | Found:lookup_runtime_view ?env view=Returned ?source,Held:?env view=Some binding|-_=>
     unfold lookup_runtime_view in Found;rewrite Held in Found;destruct binding;cbn[bind_execution]in Found;try discriminate;
     injection Found as <-
   end.
   all:match goal with
   | Args:lookup_scalars ?env[?index_id]=Returned ?args,IndexBinding:?env ?index_id=Some(ScalarBinding(Bits Index _))|-_=>
     cbn[lookup_scalars]in Args;rewrite IndexBinding in Args;cbn[bind_execution]in Args;injection Args as <-
   end.
   all:pose proof(Published 0%nat value eq_refl)as Exact;rewrite Nat.add_0_r in Exact.
   all:match goal with
   | Loaded:eval_runtime_memref_load _ _ _ _ _ _=Returned ?actual|-_=>rewrite Exact in Loaded;injection Loaded as <-
   end.
   all:match goal with
   | Rest:actual_read_compute_sequence ?width ?config ?access ?state
       (independent_partial_read_program ?view_id ?fresh_id(S ?start_index)?rest_ids)?local ?last,
     Bound:bind_fresh ?before ?result_id ?held=Returned ?local,
     Held:?before ?view_id=Some ?view_binding
     |-lookup_bindings ?last(?result_id::?rest_ids)=Returned(?held::?rest_values)=>
     assert(LocalView:local view_id=Some view_binding)
       by(exact(bind_fresh_preserves_existing _ _ _ _ Bound view_id view_binding Held));
     assert(Remaining:lookup_bindings last rest_ids=Returned rest_values)
       by(eapply(IH rest_values view_id fresh_id(S start_index)width config access state local last view_binding);
         [lia|replace(S start_index+List.length rest_ids)%nat with(start_index+S(List.length rest_ids))%nat by lia;exact Range|
          exact LocalView|intros lane next Lookup;replace(S start_index+lane)%nat with(start_index+S lane)%nat by lia;
            exact(Published(S lane)next Lookup)|exact Rest]);
     assert(Head:last result_id=Some held)
       by(eapply actual_read_compute_preserves_existing;[exact Rest|eapply bind_fresh_lookup;exact Bound]);
     cbn[lookup_bindings];rewrite Head,Remaining;reflexivity
   end.
Qed.

End OutputProfile.
