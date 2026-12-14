(** Binary keys accelerate finite SSA lookup and support membership. Every
    returned certificate has the original sparse-renaming type. The numerical
    program and all source syntax checks are unchanged. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith.
From Kcert.Spec.ir Require Import StructuredIR.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.execution Require Import StructuredEquality ScopedStructuredRenaming.
From Kcert.Analyses.base Require Import ScopedRenamingInference.
From Kcert.Analyses.memory Require Import ScopedReadonlyTransport.
From Kcert.Analyses.readonly Require Import ReadonlyFixedViews.
From Kcert.Analyses.execution Require Import StructuredBodyCorrespondence.
From Kcert.Forms.distribute_carries Require Import CachedScopedRenaming PrefixedCarryComponent CarryComponentExecution.
From Kcert.Analyses.readonly Require Import ReadonlyRegion.
Import ListNotations.
Fixpoint binary_name_map(pairs:list(N*nat))key fallback:=match pairs with
 |[]=>fallback|(source,target)::following=>if N.eqb key source then target else binary_name_map following key fallback end.
Definition binary_name_pairs(pairs:list(nat*nat)):=map(fun pair=>(N.of_nat(fst pair),snd pair))pairs.
Definition binary_scoped_rename source worker:=
 let pairs:=binary_name_pairs(proposed_scoped_name_pairs source worker)in
 fun id=>binary_name_map pairs(N.of_nat id)id.
Definition binary_scoped_support source:=map N.to_nat(nodup N.eq_dec(map N.of_nat(structured_name_order source))).
Lemma binary_nat_equality_exact:forall first second,
 N.eqb(N.of_nat first)(N.of_nat second)=Nat.eqb first second.
Proof.
 intros first second;destruct(Nat.eqb first second)eqn:Same.
 - apply Nat.eqb_eq in Same;subst second;apply N.eqb_refl.
 - apply N.eqb_neq;intro Equal;apply Nat.eqb_neq in Same;apply Same;apply Nat2N.inj;exact Equal.
Qed.
Theorem binary_name_map_exact:forall pairs id,
 binary_name_map(binary_name_pairs pairs)(N.of_nat id)id=inferred_name_map pairs id.
Proof.
 induction pairs as[|[source target]following IH];intros id;cbn[binary_name_pairs map binary_name_map inferred_name_map fst snd];[reflexivity|].
 rewrite binary_nat_equality_exact;destruct(Nat.eqb source id)eqn:Same.
 - apply Nat.eqb_eq in Same;subst source;rewrite Nat.eqb_refl;reflexivity.
 - apply Nat.eqb_neq in Same;assert(Nat.eqb id source=false)by(apply Nat.eqb_neq;congruence).
   rewrite H;apply IH.
Qed.
Theorem binary_scoped_rename_exact:forall source worker id,
 binary_scoped_rename source worker id=inferred_scoped_rename source worker id.
Proof. intros;apply binary_name_map_exact. Qed.
Record binary_keys_certificate support keys:Prop:={binary_keys_exact:keys=map N.of_nat support}.
Definition binary_scoped_support_ids keys ids:=forallb(fun id=>existsb(N.eqb(N.of_nat id))keys)ids.
Lemma binary_scoped_support_ids_sound:forall support keys,
 binary_keys_certificate support keys->forall ids,binary_scoped_support_ids keys ids=true->Forall(fun id=>In id support)ids.
Proof.
 intros support keys[Keys]ids Checked;subst keys.
 apply Forall_forall;intros id Inside;apply forallb_forall with(x:=id)in Checked;[|exact Inside].
 apply existsb_exists in Checked as[key[Member Same]].
 apply in_map_iff in Member as[actual[Mapped Present]];subst key.
 apply N.eqb_eq in Same;apply Nat2N.inj in Same;subst actual;exact Present.
Qed.
Definition certify_binary_scoped_primitive support keys(keys_correct:binary_keys_certificate support keys)rename instruction renamed:
 option(scoped_primitive_ids(fun id=>In id support)instruction /\ vector_rename_instruction rename instruction=Some renamed).
Proof.
 destruct(elementwise_instruction_ids instruction)as[ids|]eqn:Ids;[|exact None].
 destruct(binary_scoped_support_ids keys ids)eqn:Included;[|exact None].
 destruct(vector_rename_instruction rename instruction)as[mapped|]eqn:Mapped;[|exact None].
 destruct(structured_instruction_eq_dec mapped renamed)as[Same|Different];[subst mapped|exact None].
 exact(Some(conj(ex_intro _ ids(conj Ids(binary_scoped_support_ids_sound support keys keys_correct _ Included)))eq_refl)).
Defined.
Fixpoint certify_binary_scoped_structured_region support keys(keys_correct:binary_keys_certificate support keys)rename body renamed {struct body}:
 option(scoped_structured_region(fun id=>In id support)rename body renamed).
Proof.
 destruct body as[kind ids|instruction following],renamed as[kind' ids'|instruction' following'];[|exact None|exact None|].
 - destruct(exit_eqb kind kind')eqn:Kind;[|exact None].
   assert(Same:kind=kind')by(destruct kind,kind';cbn[exit_eqb]in Kind;congruence);subst kind'.
   destruct(list_eq_dec Nat.eq_dec(map rename ids)ids')as[Names|Different];[subst ids'|exact None].
   destruct(binary_scoped_support_ids keys ids)eqn:Included;[|exact None].
   exact(Some(conj eq_refl(conj eq_refl(binary_scoped_support_ids_sound support keys keys_correct _ Included)))).
 - destruct(certify_binary_scoped_structured_region support keys keys_correct rename following following')as[Tail|];[|exact None].
   assert(Head:option(scoped_structured_instruction(fun id=>In id support)rename
     (scoped_structured_region(fun id=>In id support)rename)instruction instruction')).
   { destruct instruction as[result operation operands|result view indices|view value indices|
      result view dimension|result source ty|result source offsets sizes steps ty|
      result operation operands|operation operands|condition results types yes no|
      lower upper step induction arguments initial results types nested|result operation operands|name].
     all:try (exact(certify_binary_scoped_primitive support keys keys_correct rename _ instruction')).
     - destruct instruction';[exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None| |exact None|exact None|exact None].
       destruct(structured_instruction_eq_dec
         (IfInstruction condition0 results0 types0 yes0 no0)
         (IfInstruction(rename condition)(map rename results)types yes0 no0))as[Names|Different];[|exact None].
       inversion Names;subst.
       destruct(binary_scoped_support_ids keys(condition::results))eqn:Included;[|exact None].
       destruct(certify_binary_scoped_structured_region support keys keys_correct rename yes yes0)as[Yes|];[|exact None].
       destruct(certify_binary_scoped_structured_region support keys keys_correct rename no no0)as[No|];[|exact None].
       exact(Some(conj eq_refl(conj(binary_scoped_support_ids_sound support keys keys_correct _ Included)(conj Yes No)))).
     - destruct instruction';[exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None| |exact None|exact None].
       destruct(structured_instruction_eq_dec
         (ForInstruction lower0 upper0 step0 induction0 arguments0 initial0 results0 types0 body)
         (ForInstruction(rename lower)(rename upper)(rename step)(rename induction)
           (map rename arguments)(map rename initial)(map rename results)types body))as[Names|Different];[|exact None].
       inversion Names;subst.
       destruct(binary_scoped_support_ids keys(lower::upper::step::induction::arguments++initial++results))eqn:Included;[|exact None].
       destruct(certify_binary_scoped_structured_region support keys keys_correct rename nested body)as[Body|];[|exact None].
       exact(Some(conj eq_refl(conj(binary_scoped_support_ids_sound support keys keys_correct _ Included)Body))). }
   destruct Head as[Head|];[exact(Some(conj Head Tail))|exact None].
Defined.
Definition certify_binary_scoped_readonly_transport bound views support rename source worker:
 option(checked_scoped_readonly_transport bound views support rename source worker).
Proof.
 destruct(bounded_structured_regionb bound source)eqn:Bound;[|exact None].
 destruct(fixed_views_regionb views source)eqn:Views;[|exact None].
 destruct(certify_binary_scoped_structured_region support(map N.of_nat support){|binary_keys_exact:=eq_refl|}rename source worker)as[Syntax|];[|exact None].
 destruct(cached_scoped_injectiveb support rename)eqn:Injection;[|exact None].
 exact(Some{|scoped_readonly_source_bound:=Bound;scoped_readonly_fixed_views:=Views;scoped_readonly_syntax:=Syntax;
   scoped_readonly_injection:=scoped_injectiveb_complete support rename(cached_scoped_injectiveb_sound support rename Injection)|}).
Defined.
Definition certify_binary_prefixed_carry_component bound views support rename source lane program:
 option(checked_prefixed_carry_component bound views support rename source lane program).
Proof.
 destruct(certify_carry_component source lane(carry_step_before program)
   (carry_step_source_address program++carry_step_source_rest program)(carry_step_after program)
   (carry_step_outputs program)(carry_step_source_result program))as[Site|];[|exact None].
 destruct(forallb readonly_instructionb(carry_step_source_address program))eqn:SourceAddress;[|exact None].
 destruct(forallb readonly_instructionb(carry_step_worker_address program))eqn:WorkerAddress;[|exact None].
 destruct(certify_binary_scoped_readonly_transport bound views support rename(carry_step_source_fragment program)
   (carry_step_worker_fragment program))as[Transport|];[|exact None].
 exact(Some{|prefixed_carry_source:=Site;prefixed_carry_source_address_readonly:=SourceAddress;
   prefixed_carry_worker_address_readonly:=WorkerAddress;prefixed_carry_transport:=Transport|}).
Defined.
