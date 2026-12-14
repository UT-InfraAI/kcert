(** * Finite owned entry checks for the shared Boolean block protocol.
    Each accepted record contains parameter fact derivation, the actual owned
    declaration pair, its dense layouts, and finite lane-identity freshness. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue StaticTypes RuntimeBinding StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref StaticAttributions Interleaving.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.ArgumentAdmission admission.OwnedAttributionAdmission execution.StructuredEquality base.ContractInitialization rewrite.ScalarReplayFacts.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
Import ListNotations.
Definition boolean_owned_layoutb declaration extent format:=
 match attribution_kind_id declaration,attribution_format declaration,format,attribution_extents declaration,attribution_strides declaration with
 |WorkgroupAttribution,None,None,[size],[stride] =>storage_eqb(attribution_element declaration)Store32 &&
  (attribution_offset declaration=?0)&&(size=?extent)&&(stride=?1)
 |WorkgroupAttribution,Some actual,Some expected,[size],[stride] =>floating_format_eqb actual expected &&storage_eqb(attribution_element declaration)Store32 &&
  (attribution_offset declaration=?0)&&(size=?extent)&&(stride=?1)
 |_,_,_,_,_=>false end.
Theorem boolean_owned_layoutb_sound :forall declaration extent format,
 boolean_owned_layoutb declaration extent format=true ->
 attribution_kind_id declaration=WorkgroupAttribution /\attribution_format declaration=format /\attribution_element declaration=Store32 /\
 attribution_offset declaration=0 /\attribution_extents declaration=[extent] /\attribution_strides declaration=[1].
Proof.
 intros[identity kind element actual offset sizes strides]extent format Checked.
 destruct kind;[|discriminate];destruct actual as[actual|];destruct format as[format|];
 destruct sizes as[|size[|extra sizes]];destruct strides as[|stride[|extra_stride strides]];
 cbn[boolean_owned_layoutb attribution_kind_id attribution_format attribution_element attribution_offset attribution_extents attribution_strides]in Checked|-*;try discriminate.
 - repeat rewrite andb_true_iff in Checked;destruct Checked as[[[[Format Element]Offset]Size]Stride].
   apply floating_format_eqb_spec in Format;apply storage_eqb_spec in Element;apply Z.eqb_eq in Offset,Size,Stride;subst;repeat split;reflexivity.
 - repeat rewrite andb_true_iff in Checked;destruct Checked as[[[Element Offset]Size]Stride].
   apply storage_eqb_spec in Element;apply Z.eqb_eq in Offset,Size,Stride;subst;repeat split;reflexivity.
Qed.
Definition boolean_owned_tid_freshb(parameters:list(nat*runtime_type))declarations tid:=
 negb(existsb(Nat.eqb tid)(map fst parameters++map attribution_identity declarations)).
Theorem boolean_owned_tid_freshb_sound :forall parameters declarations tid,
 boolean_owned_tid_freshb parameters declarations tid=true ->~In tid(map fst parameters) /\~In tid(map attribution_identity declarations).
Proof.
 intros parameters declarations tid Checked;unfold boolean_owned_tid_freshb in Checked;apply negb_true_iff in Checked.
 assert(Fresh:~In tid(map fst parameters++map attribution_identity declarations)).
 { intro Member;assert(existsb(Nat.eqb tid)(map fst parameters++map attribution_identity declarations)=true).
   { apply existsb_exists;exists tid;split;[exact Member|apply Nat.eqb_refl]. }congruence. }
 split;intro Member;apply Fresh;apply in_or_app;auto.
Qed.
Record checked_owned_boolean_entry settings declarations parameters schema initial_facts syntax extent := {
 owned_boolean_parameter_facts:admission_facts;
 owned_boolean_parameters_derived:derive_parameter_facts(launch_index_width(settings_limits settings))(settings_memory settings)schema 0 parameters=Some owned_boolean_parameter_facts;
 owned_boolean_parameters_unique:NoDup(map fst parameters);
 owned_boolean_parameters_identity:forallb(fun parameter=>identity_argument_type(snd parameter))parameters=true;
 owned_boolean_attributions_derived:derive_owned_attribution_facts(settings_memory settings)declarations owned_boolean_parameter_facts=Some initial_facts;
 owned_boolean_partial_declaration:static_attribution;
 owned_boolean_flag_declaration:static_attribution;
 owned_boolean_partial_member:In owned_boolean_partial_declaration declarations;
 owned_boolean_flag_member:In owned_boolean_flag_declaration declarations;
 owned_boolean_partial_identity:attribution_identity owned_boolean_partial_declaration=protocol_partial_view_id syntax;
 owned_boolean_flag_identity:attribution_identity owned_boolean_flag_declaration=protocol_flag_view_id syntax;
 owned_boolean_partial_layout:boolean_owned_layoutb owned_boolean_partial_declaration extent(Some Binary32)=true;
 owned_boolean_flag_layout:boolean_owned_layoutb owned_boolean_flag_declaration extent None=true;
 owned_boolean_tid_fresh:boolean_owned_tid_freshb parameters declarations(protocol_tid_id syntax)=true;
 owned_boolean_view_ids_distinct:protocol_partial_view_id syntax<>protocol_flag_view_id syntax;
 owned_boolean_word_alignment:config_alignment(settings_memory settings)Store32=4;
 owned_boolean_block_y:dim_y(launch_block(settings_shape settings))=1;
 owned_boolean_block_z:dim_z(launch_block(settings_shape settings))=1;
 owned_boolean_block_extent:extent=dim_x(launch_block(settings_shape settings));
}.
Definition certify_owned_boolean_entry settings declarations parameters schema initial_facts syntax extent:
 option(checked_owned_boolean_entry settings declarations parameters schema initial_facts syntax extent).
Proof.
 destruct(derive_parameter_facts(launch_index_width(settings_limits settings))(settings_memory settings)schema 0 parameters)as[facts|]eqn:Parameters;[|exact None].
 destruct(replay_id_uniqueb(map fst parameters))eqn:Unique;[|exact None].
 apply replay_id_uniqueb_spec in Unique.
 destruct(forallb(fun parameter=>identity_argument_type(snd parameter))parameters)eqn:Identity;[|exact None].
 destruct(derive_owned_attribution_facts(settings_memory settings)declarations facts)as[next|]eqn:Attributions;[|exact None].
 destruct(admission_facts_eq_dec next initial_facts)as[Same|Different];[subst next|exact None].
 destruct(find(fun declaration=>Nat.eqb(protocol_partial_view_id syntax)(attribution_identity declaration))declarations)as[partial|]eqn:Partial;[|exact None].
 destruct(find(fun declaration=>Nat.eqb(protocol_flag_view_id syntax)(attribution_identity declaration))declarations)as[flag|]eqn:Flag;[|exact None].
 destruct(boolean_owned_layoutb partial extent(Some Binary32))eqn:PartialLayout;[|exact None].
 destruct(boolean_owned_layoutb flag extent None)eqn:FlagLayout;[|exact None].
 destruct(boolean_owned_tid_freshb parameters declarations(protocol_tid_id syntax))eqn:Fresh;[|exact None].
 destruct(Nat.eq_dec(protocol_partial_view_id syntax)(protocol_flag_view_id syntax))as[Same|Distinct];[exact None|].
 destruct(Z.eq_dec(config_alignment(settings_memory settings)Store32)4)as[Alignment|Different];[|exact None].
 destruct(Z.eq_dec(dim_y(launch_block(settings_shape settings)))1)as[Y|Different];[|exact None].
 destruct(Z.eq_dec(dim_z(launch_block(settings_shape settings)))1)as[Z|Different];[|exact None].
 destruct(Z.eq_dec extent(dim_x(launch_block(settings_shape settings))))as[Extent|Different];[|exact None].
 pose proof(find_some _ _ Partial)as PartialFound;pose proof(proj1 PartialFound)as PartialMember;pose proof(proj2 PartialFound)as PartialId;apply Nat.eqb_eq in PartialId.
 pose proof(find_some _ _ Flag)as FlagFound;pose proof(proj1 FlagFound)as FlagMember;pose proof(proj2 FlagFound)as FlagId;apply Nat.eqb_eq in FlagId.
 exact(Some{|owned_boolean_parameter_facts:=facts;owned_boolean_parameters_derived:=Parameters;owned_boolean_parameters_unique:=Unique;owned_boolean_parameters_identity:=Identity;owned_boolean_attributions_derived:=Attributions;
 owned_boolean_partial_declaration:=partial;owned_boolean_flag_declaration:=flag;owned_boolean_partial_member:=PartialMember;owned_boolean_flag_member:=FlagMember;
 owned_boolean_partial_identity:=eq_sym PartialId;owned_boolean_flag_identity:=eq_sym FlagId;owned_boolean_partial_layout:=PartialLayout;owned_boolean_flag_layout:=FlagLayout;
 owned_boolean_tid_fresh:=Fresh;owned_boolean_view_ids_distinct:=Distinct;owned_boolean_word_alignment:=Alignment;owned_boolean_block_y:=Y;owned_boolean_block_z:=Z;owned_boolean_block_extent:=Extent|}).
Defined.
