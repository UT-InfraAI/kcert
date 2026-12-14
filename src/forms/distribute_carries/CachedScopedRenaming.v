(** Cache proposed SSA images before checking injection. The accepted property
    is the existing sparse injection criterion; the proof below constructs its
    original boolean certificate without recomputing each image per pair. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import StructuredIR.
From Kcert.Analyses.base Require Import BoundedEnvironment.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming.
From Kcert.Analyses.memory Require Import ScopedReadonlyTransport.
From Kcert.Forms.distribute_carries Require Import PrefixedCarryComponent CarryComponentExecution.
From Kcert.Analyses.readonly Require Import ReadonlyRegion ReadonlyFixedViews.
From Kcert.Analyses.execution Require Import StructuredBodyCorrespondence.
Import ListNotations.
Definition cached_scoped_injectiveb support rename:=
 let pairs:=map(fun id=>(id,rename id))support in
 forallb(fun first=>forallb(fun second=>negb(Nat.eqb(snd first)(snd second))||Nat.eqb(fst first)(fst second))pairs)pairs.
Theorem cached_scoped_injectiveb_sound:forall support rename,
 cached_scoped_injectiveb support rename=true->scoped_renaming_injective(fun id=>In id support)rename.
Proof.
 intros support rename Checked first second First Second Equal.
 unfold cached_scoped_injectiveb in Checked.
 apply forallb_forall with(x:=(first,rename first))in Checked;
   [|apply in_map_iff;exists first;split;[reflexivity|exact First]].
 apply forallb_forall with(x:=(second,rename second))in Checked;
   [|apply in_map_iff;exists second;split;[reflexivity|exact Second]].
 cbn[fst snd]in Checked;rewrite Equal,Nat.eqb_refl in Checked;cbn in Checked;apply Nat.eqb_eq;exact Checked.
Qed.
Theorem scoped_injectiveb_complete:forall support rename,
 scoped_renaming_injective(fun id=>In id support)rename->scoped_injectiveb support rename=true.
Proof.
 intros support rename Injective;unfold scoped_injectiveb.
 apply forallb_forall;intros first First;apply forallb_forall;intros second Second.
 destruct(Nat.eqb(rename first)(rename second))eqn:Same;[|reflexivity].
 apply Nat.eqb_eq in Same;apply(Injective first second First Second)in Same;subst second;rewrite Nat.eqb_refl;reflexivity.
Qed.
Definition certify_cached_scoped_readonly_transport bound views support rename source worker:
 option(checked_scoped_readonly_transport bound views support rename source worker).
Proof.
 destruct(bounded_structured_regionb bound source)eqn:Bound;[|exact None].
 destruct(fixed_views_regionb views source)eqn:Views;[|exact None].
 destruct(certify_scoped_structured_region support rename source worker)as[Syntax|];[|exact None].
 destruct(cached_scoped_injectiveb support rename)eqn:Injection;[|exact None].
 exact(Some{|scoped_readonly_source_bound:=Bound;scoped_readonly_fixed_views:=Views;scoped_readonly_syntax:=Syntax;
   scoped_readonly_injection:=scoped_injectiveb_complete support rename(cached_scoped_injectiveb_sound support rename Injection)|}).
Defined.
Definition certify_cached_prefixed_carry_component bound views support rename source lane program:
 option(checked_prefixed_carry_component bound views support rename source lane program).
Proof.
 destruct(certify_carry_component source lane(carry_step_before program)
   (carry_step_source_address program++carry_step_source_rest program)(carry_step_after program)
   (carry_step_outputs program)(carry_step_source_result program))as[Site|];[|exact None].
 destruct(forallb readonly_instructionb(carry_step_source_address program))eqn:SourceAddress;[|exact None].
 destruct(forallb readonly_instructionb(carry_step_worker_address program))eqn:WorkerAddress;[|exact None].
 destruct(certify_cached_scoped_readonly_transport bound views support rename(carry_step_source_fragment program)
   (carry_step_worker_fragment program))as[Transport|];[|exact None].
 exact(Some{|prefixed_carry_source:=Site;prefixed_carry_source_address_readonly:=SourceAddress;
   prefixed_carry_worker_address_readonly:=WorkerAddress;prefixed_carry_transport:=Transport|}).
Defined.
