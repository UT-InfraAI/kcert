(** Constructive pairing of actual owned workgroup instances. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory StaticScratch StaticAttributions LaunchContext CompactParticipants Interleaving.
From Kcert.Analyses Require Import correspondence.OwnedScratchConstruction coalesce.CoalescedLaunch coalesce.CoalescedAllocationLayout coalesce.CoalescedAttributionLayout.
From Kcert.Analyses Require Import coalesce.CoalescedOwnedKeys.
Import ListNotations.
Open Scope Z_scope.
Definition coalesced_parent_key groups source:=match scratch_owner_id(instance_reservation source)with
 |BlockScratch block=>Some(instance_declaration source,WorkgroupDomain(Z.to_N(Z.of_N block/groups)))
 |ThreadScratch _ _=>None end.
Definition coalesced_pair_instance groups parents source:=
 match coalesced_parent_key groups source with
 |Some key=>match lookup_instance parents key with
 |Some parent=>Some{|pair_source:=source;pair_parent:=parent;
 pair_slot:=match scratch_owner_id(instance_reservation source)with
 |BlockScratch block=>Z.of_N block mod groups|ThreadScratch _ _=>0 end|}
 |None=>None end|None=>None end.
Fixpoint coalesced_collect_pairs groups parents sources:=match sources with
 |[]=>Some[]|source::rest=>match coalesced_pair_instance groups parents source,coalesced_collect_pairs groups parents rest with
 |Some pairing,Some pairs=>Some(pairing::pairs)|_,_=>None end end.
Theorem coalesced_pair_instance_sound:forall groups parents source pairing,
 0<groups->coalesced_pair_instance groups parents source=Some pairing->
 pair_source pairing=source /\In(pair_parent pairing)parents /\
 coalesced_instance_relation groups source(pair_parent pairing)(pair_slot pairing).
Proof.
 intros groups parents source pairing Groups Checked;unfold coalesced_pair_instance,coalesced_parent_key in Checked.
 destruct(scratch_owner_id(instance_reservation source))as[block|block thread]eqn:Owner;[|discriminate].
 destruct(lookup_instance parents(instance_declaration source,WorkgroupDomain(Z.to_N(Z.of_N block/groups))))as[parent|]eqn:Lookup;[|discriminate].
 inversion Checked;subst pairing;cbn[pair_source pair_parent pair_slot].
 destruct(lookup_instance_in _ _ _ Lookup)as[Member Key].
 unfold instance_key in Key;injection Key as Declaration Domain.
 destruct(scratch_owner_id(instance_reservation parent))as[parent_block|parent_block parent_thread]eqn:Parent;
 cbn[scratch_domain]in Domain;[|discriminate].
 injection Domain as Block;subst parent_block.
 split;[reflexivity|];split;[exact Member|];split;[congruence|];split;[apply Z.mod_pos_bound;exact Groups|].
 exists block,(Z.to_N(Z.of_N block/groups));split;[exact Owner|];split;[exact Parent|].
 rewrite Z2N.id by(apply Z.div_pos;lia).
 pose proof(Z.div_mod(Z.of_N block)groups ltac:(lia));nia.
Qed.
Theorem coalesced_collect_pairs_complete:forall groups parents sources,
 (forall source,In source sources->exists pairing,coalesced_pair_instance groups parents source=Some pairing)->
 exists pairs,coalesced_collect_pairs groups parents sources=Some pairs.
Proof.
 intros groups parents sources;induction sources as[|source rest IH];intros Total;[exists[];reflexivity|].
 destruct(Total source(or_introl eq_refl))as[pairing Pair].
 destruct(IH ltac:(intros;apply Total;now right))as[pairs Pairs].
 exists(pairing::pairs);cbn[coalesced_collect_pairs];rewrite Pair,Pairs;reflexivity.
Qed.
Theorem coalesced_collect_pairs_sources:forall groups parents sources pairs,
 coalesced_collect_pairs groups parents sources=Some pairs->map pair_source pairs=sources.
Proof.
 intros groups parents sources;induction sources as[|source rest IH];intros pairs Checked;cbn[coalesced_collect_pairs]in Checked.
 - inversion Checked;reflexivity.
 - destruct(coalesced_pair_instance groups parents source)as[pairing|]eqn:Pair;[|discriminate].
   destruct(coalesced_collect_pairs groups parents rest)as[tail|]eqn:Tail;[|discriminate].
   inversion Checked;subst pairs;cbn[map].
   unfold coalesced_pair_instance in Pair;destruct(coalesced_parent_key groups source);[|discriminate].
   destruct(lookup_instance parents p);[|discriminate];inversion Pair;subst pairing;cbn[pair_source];f_equal;apply IH;reflexivity.
Qed.
Theorem coalesced_collect_pairs_valid:forall groups parents sources pairs,
 0<groups->coalesced_collect_pairs groups parents sources=Some pairs->
 Forall(coalesced_pair_valid groups sources parents)pairs.
Proof.
 intros groups parents sources;induction sources as[|source rest IH];intros pairs Groups Checked;cbn[coalesced_collect_pairs]in Checked.
 - inversion Checked;constructor.
 - destruct(coalesced_pair_instance groups parents source)as[pairing|]eqn:Pair;[|discriminate].
   destruct(coalesced_collect_pairs groups parents rest)as[tail|]eqn:Tail;[|discriminate].
   inversion Checked;subst pairs;constructor.
   + destruct(coalesced_pair_instance_sound _ _ _ _ Groups Pair)as[Source[Parent Relation]].
     split;[rewrite Source;now left|];split;[exact Parent|rewrite Source;exact Relation].
   + pose proof(IH _ Groups eq_refl)as Valid;rewrite Forall_forall in Valid|-*.
     intros item Member;destruct(Valid item Member)as[Source Rest];split;[now right|exact Rest].
Qed.
Lemma coalesced_attribution_member:forall groups before after declaration,
 Forall2(fun a b=>coalesced_attribution_proposal groups a=Some b)before after->
 In declaration before->exists changed,In changed after /\coalesced_attribution_proposal groups declaration=Some changed.
Proof.
 intros groups before after declaration Related;induction Related;intros Member;[contradiction|].
 destruct Member as[Equal|Tail].
 - subst declaration;exists y;split;[now left|exact H].
 - destruct(IHRelated Tail)as[changed[Present Proposed]];exists changed;split;[now right|exact Proposed].
Qed.
Theorem coalesced_parent_block_present:forall limits groups shape block,
 checked_coalesced_launch limits groups shape->In block(owned_workgroup_blocks shape)->
 In(Z.to_N(Z.of_N block/groups))(owned_workgroup_blocks(coalesced_launch groups shape)).
Proof.
 intros limits groups shape block Checked Member;apply owned_workgroup_block_range in Member.
 apply owned_workgroup_block_range.
 destruct(coalesced_launch_facts _ _ _ Checked)as[_[_[Groups Rest]]].
 pose proof(coalesced_grid_volume _ _ _ Checked)as Volume.
 rewrite Z2N.id by(apply Z.div_pos;lia).
 split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia].
Qed.

Theorem coalesced_owned_pair_total:forall before after groups declarations changed
 (old_plan:owned_workgroup_plan before declarations)(new_plan:owned_workgroup_plan after changed)caller,
 checked_coalesced_launch(settings_limits before)groups(settings_shape before)->
 settings_shape after=coalesced_launch groups(settings_shape before)->
 Forall2(fun a b=>coalesced_attribution_proposal groups a=Some b)declarations changed->
 forall source,In source(owned_workgroup_instances(settings_memory before)(settings_shape before)declarations caller)->
 exists pairing,coalesced_pair_instance groups
 (owned_workgroup_instances(settings_memory after)(settings_shape after)changed caller)source=Some pairing.
Proof.
 intros before after groups declarations changed old_plan new_plan caller Checked Shape Declarations source Member.
 pose proof(owned_workgroup_coverage_checked _ _ old_plan caller)as OldCoverage.
 apply check_attribution_coverage_spec in OldCoverage as[[Unique[Keys Valid]][Coverage Present]].
 rewrite Forall_forall in Valid,Present.
 destruct(Valid source Member)as[declaration[Lookup Good]].
 destruct(lookup_attribution_in _ _ _ Lookup)as[DeclMember DeclID].
 destruct(coalesced_attribution_member _ _ _ _ Declarations DeclMember)as[declaration_new[NewMember Proposed]].
 destruct(coalesced_attribution_layout_facts _ _ _ Proposed)as[extent[NewID[OldKind[NewKind Rest]]]].
 destruct(owned_workgroup_instances_domain _ _ _ _ _ Member)as[block Domain].
 destruct(scratch_owner_id(instance_reservation source))as[old_block|old_block old_thread]eqn:Owner;
 cbn[scratch_domain]in Domain;[|discriminate].
 injection Domain as SameBlock;subst block.
 destruct(Present source Member)as[owner[OwnerMember Visible]].
 rewrite Owner in Visible;cbn[scratch_domain domain_visible]in Visible.
 assert(BlockMember:In old_block(owned_workgroup_blocks(settings_shape before))).
 { rewrite Visible;eapply owned_full_owner_block_range;[exact(owned_plan_launch _ _ old_plan)|exact OwnerMember]. }
 pose proof(coalesced_parent_block_present _ _ _ _ Checked BlockMember)as ParentMember.
 rewrite <-Shape in ParentMember.
 destruct(owned_block_has_full_owner _ _ _(owned_plan_launch _ _ new_plan)ParentMember)as[new_owner[NewOwnerMember NewBlock]].
 destruct(owned_workgroup_declared_layout _ _ new_plan caller new_owner declaration_new NewOwnerMember NewMember)
 as[parent[ParentLookup ParentFacts]].
 assert(Key:attribution_key declaration_new new_owner=
 (instance_declaration source,WorkgroupDomain(Z.to_N(Z.of_N old_block/groups)))).
 { unfold attribution_key,attribution_domain;rewrite NewKind,NewID,DeclID,NewBlock;reflexivity. }
 rewrite Key in ParentLookup.
 unfold coalesced_pair_instance,coalesced_parent_key;rewrite Owner,ParentLookup.
 eexists;reflexivity.
Qed.
Theorem coalesced_owned_pairs_exist:forall before after groups declarations changed
 (old_plan:owned_workgroup_plan before declarations)(new_plan:owned_workgroup_plan after changed)caller,
 checked_coalesced_launch(settings_limits before)groups(settings_shape before)->
 settings_shape after=coalesced_launch groups(settings_shape before)->
 Forall2(fun a b=>coalesced_attribution_proposal groups a=Some b)declarations changed->
 exists pairs,coalesced_collect_pairs groups
 (owned_workgroup_instances(settings_memory after)(settings_shape after)changed caller)
 (owned_workgroup_instances(settings_memory before)(settings_shape before)declarations caller)=Some pairs.
Proof.
 intros before after groups declarations changed old_plan new_plan caller Checked Shape Declarations.
 apply coalesced_collect_pairs_complete;intros source Member.
 exact(coalesced_owned_pair_total before after groups declarations changed old_plan new_plan caller Checked Shape Declarations source Member).
Qed.
