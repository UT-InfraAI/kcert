(** The compiler constructs post-release certificates through finite checks. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar StructuredIR SequenceAdmission.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding.
From Kcert.Analyses Require Import contextual.ContextualAdmission execution.StructuredEquality execution.StructuredFootprints admission.PrimitivePrefixAdmissionControl readonly.ReadonlyGlobalPrefixContext.
From Kcert.Analyses Require Import publication.PublishedAdmissionUpgrade contextual.ContextualValuePrefix correspondence.OwnedPostDispatch.
From Kcert.Analyses Require Import execution.PostBranchControl.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax.
Import ListNotations.
Definition canonical_post_upgraded_facts facts roles:=published_owned_entry_facts facts(canonical_partial_id roles)(canonical_flag_id roles)(canonical_extent roles).
Definition canonical_dispatch_idle iw shape facts region(checked:checked_void_postrelease iw shape facts region):=
 RegionDo(IfInstruction(postrelease_condition _ _ _ _ checked)[][](postrelease_no _ _ _ _ checked)(postrelease_no _ _ _ _ checked))(postrelease_following _ _ _ _ checked).
Record checked_canonical_post iw shape facts roles parameters source_prefix region := {
 canonical_dispatch:checked_void_postrelease iw shape(canonical_post_upgraded_facts facts roles)region;
 canonical_guard_syntax:postrelease_prefix _ _ _ _ canonical_dispatch=canonical_guard_prefix roles;
 canonical_condition_syntax:postrelease_condition _ _ _ _ canonical_dispatch=canonical_condition_id roles;
 canonical_guard_residual:checked_readonly_primitive_prefix iw(launch_context_scope shape)(canonical_post_upgraded_facts facts roles)(postrelease_prefix _ _ _ _ canonical_dispatch);
 canonical_guard_final_facts:readonly_primitive_final_facts _ _ _ _ canonical_guard_residual=
 contextual_prefix_facts _ _ _ _(postrelease_prefix_certificate _ _ _ _ canonical_dispatch);
 canonical_block_y:dim_y(launch_block shape)=1%Z;
 canonical_block_z:dim_z(launch_block shape)=1%Z;
 canonical_block_extent:canonical_extent roles=dim_x(launch_block shape);
 canonical_zero_fact:admission_lookup facts(canonical_zero_id roles)=Some(AdmissionIndex 0 1);
 canonical_zero_not_partial:canonical_zero_id roles<>canonical_partial_id roles;
 canonical_zero_not_flag:canonical_zero_id roles<>canonical_flag_id roles;
 canonical_partial_not_flag:canonical_partial_id roles<>canonical_flag_id roles;
 canonical_partial_fact:admission_lookup facts(canonical_partial_id roles)=Some(AdmissionFloatingView Binary32(canonical_extent roles)false true);
 canonical_flag_fact:admission_lookup facts(canonical_flag_id roles)=Some(AdmissionView Store32(canonical_extent roles)false true);
 canonical_source_direct:direct_parameter_loadsb parameters source_prefix=true;
 canonical_source_scope:canonical_input_scopeb roles source_prefix=true;
 canonical_memory_roles:forallb(canonical_post_roleb roles)(structured_instructions region)=true;
 canonical_idle_no_memory:no_memory_regionb(canonical_dispatch_idle _ _ _ _ canonical_dispatch)=true;
}.
Definition certify_canonical_post iw shape facts roles parameters source_prefix region:
 option(checked_canonical_post iw shape facts roles parameters source_prefix region).
Proof.
 destruct(certify_owned_void_postrelease iw shape facts(canonical_partial_id roles)(canonical_flag_id roles)(canonical_extent roles)region)as[dispatch|];[|exact None].
 destruct(list_eq_dec structured_instruction_eq_dec(postrelease_prefix _ _ _ _ dispatch)(canonical_guard_prefix roles))as[Syntax|Different];[|exact None].
 destruct(Nat.eq_dec(postrelease_condition _ _ _ _ dispatch)(canonical_condition_id roles))as[Condition|Different];[|exact None].
 destruct(certify_readonly_primitive_prefix iw(launch_context_scope shape)(certify_contextual_value_instruction iw shape)
 (canonical_post_upgraded_facts facts roles)(postrelease_prefix _ _ _ _ dispatch))as[residual|];[|exact None].
 destruct(admission_facts_eq_dec(readonly_primitive_final_facts _ _ _ _ residual)
 (contextual_prefix_facts _ _ _ _(postrelease_prefix_certificate _ _ _ _ dispatch)))as[Final|Different];[|exact None].
 destruct(Z.eq_dec(dim_y(launch_block shape))1)as[Y|Different];[|exact None].
 destruct(Z.eq_dec(dim_z(launch_block shape))1)as[Z|Different];[|exact None].
 destruct(Z.eq_dec(canonical_extent roles)(dim_x(launch_block shape)))as[Extent|Different];[|exact None].
 destruct(admission_lookup facts(canonical_zero_id roles))as[zero|]eqn:Zero;[|exact None].
 destruct(admission_fact_eq_dec zero(AdmissionIndex 0 1))as[ZeroFact|Different];[subst zero|exact None].
 destruct(Nat.eq_dec(canonical_zero_id roles)(canonical_partial_id roles))as[Same|ZeroPartial];[exact None|].
 destruct(Nat.eq_dec(canonical_zero_id roles)(canonical_flag_id roles))as[Same|ZeroFlag];[exact None|].
 destruct(Nat.eq_dec(canonical_partial_id roles)(canonical_flag_id roles))as[Same|Distinct];[exact None|].
 destruct(admission_lookup facts(canonical_partial_id roles))as[partial|]eqn:Partial;[|exact None].
 destruct(admission_fact_eq_dec partial(AdmissionFloatingView Binary32(canonical_extent roles)false true))as[PartialFact|Different];[subst partial|exact None].
 destruct(admission_lookup facts(canonical_flag_id roles))as[flag|]eqn:Flag;[|exact None].
 destruct(admission_fact_eq_dec flag(AdmissionView Store32(canonical_extent roles)false true))as[FlagFact|Different];[subst flag|exact None].
 destruct(direct_parameter_loadsb parameters source_prefix)eqn:Direct;[|exact None].
 destruct(canonical_input_scopeb roles source_prefix)eqn:Scope;[|exact None].
 destruct(forallb(canonical_post_roleb roles)(structured_instructions region))eqn:Roles;[|exact None].
 destruct(no_memory_regionb(canonical_dispatch_idle _ _ _ _ dispatch))eqn:Idle;[|exact None].
 exact(Some{|canonical_dispatch:=dispatch;canonical_guard_syntax:=Syntax;canonical_condition_syntax:=Condition;
 canonical_guard_residual:=residual;canonical_guard_final_facts:=Final;canonical_block_y:=Y;canonical_block_z:=Z;canonical_block_extent:=Extent;
 canonical_zero_fact:=Zero;canonical_zero_not_partial:=ZeroPartial;canonical_zero_not_flag:=ZeroFlag;
 canonical_partial_not_flag:=Distinct;canonical_partial_fact:=Partial;canonical_flag_fact:=Flag;
 canonical_source_direct:=Direct;canonical_source_scope:=Scope;canonical_memory_roles:=Roles;canonical_idle_no_memory:=Idle|}).
Defined.
