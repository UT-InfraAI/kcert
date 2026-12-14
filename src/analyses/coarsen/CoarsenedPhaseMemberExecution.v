(** Complete actual generated member calls from the original participant segment.
    Finite phase checks supply the syntax premises. No kernel execution oracle
    is added by this construction. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment base.BoundedBindingDomain prefix.PurePrefix prefix.PurePrefixCompletion execution.ScopedRegionApplication coalesce.CoalescedSetup coarsen.CoarsenedThreadSetup coarsen.CoarsenedMemberCall coarsen.CoarsenedPairCall coarsen.CoarsenedPhaseProgram scheduling.WorkgroupMemoryContext affine.LaunchDimensionConstants coarsen.CoarsenedLaunch coarsen.CoarsenedPrefixTransport execution.StructuredBodyCorrespondence scheduling.ParticipantCoarseningCounts correspondence.SourceContinuationRefocus execution.RegionExitTransport prefix.PrefixExecution coalesce.CoalescedIdentityTransport.
Import ListNotations.
Open Scope Z_scope.

Lemma coarsened_member_setup_pure:forall factor member base,
 forallb pure_prefix_instruction(coarsened_thread_setup factor member base)=true.
Proof. reflexivity. Qed.

Theorem coarsened_phase_member_setup:forall limits factor original physical member bound parent,
 checked_coarsened_launch limits factor original->
 context_launch physical=coarsened_launch factor original->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt->
 0<=member<factor->environment_absent_above(bound+1)%nat parent->
 lookup_scalar parent bound=Returned(Bits(Integer W1)1)->
 exists local,
 eval_pure_prefix(launch_index_width limits)(PhysicalContext limits physical)
 (coarsened_thread_setup factor member(bound+1)%nat++
 [ScalarInstruction(bound+6)%nat(launch_index_constant 0)[]])parent=Returned local/\
 environments_agree_below bound parent local/\
 local(bound+5)%nat=Some(ScalarBinding(Bits Index(coarsened_virtual_thread factor(dim_x(context_thread_coordinates physical))member)))/\
 local(bound+6)%nat=Some(ScalarBinding(Bits Index 0))/\
 lookup_scalar local bound=Returned(Bits(Integer W1)1)/\
 environment_absent_above(bound+7)%nat local.
Proof.
 intros limits factor original physical member bound parent Checked Shape Context Member Absent Truth.
 destruct(coarsened_thread_setup_complete limits factor original physical member(bound+1)%nat parent
 Checked Shape Context Member Absent)as[setup[Setup[Virtual[Agree Fresh]]]].
 replace(bound+1+4)%nat with(bound+5)%nat in Virtual by lia.
 replace(bound+1+5)%nat with(bound+6)%nat in Fresh by lia.
 destruct(coalesced_bind_available setup(bound+6)%nat(ScalarBinding(Bits Index 0))(Fresh (bound+6)%nat ltac:(lia)))as[local Zero].
 assert(ZeroValid:value_well_formed(launch_index_width limits)(Bits Index 0)).
 { unfold value_well_formed;pose proof(scalar_modulus_positive(launch_index_width limits)Index);lia. }
 exists local;split.
 - rewrite pure_prefix_append,Setup;cbn[bind_execution eval_pure_prefix].
   rewrite(pure_launch_index_constant_exact _ _ _ _ _ Context ZeroValid),Zero;reflexivity.
 - split.
   + intros id Below;rewrite(bind_fresh_frame _ _ _ _ _ Zero)by lia;apply Agree;lia.
   + split.
     * rewrite(bind_fresh_frame _ _ _ _ _ Zero)by lia;exact Virtual.
     * split;[eapply bind_fresh_lookup;exact Zero|];split.
       -- unfold lookup_scalar in Truth|-*.
          rewrite(bind_fresh_frame _ _ _ _ _ Zero)by lia.
          rewrite<-(Agree bound ltac:(lia));exact Truth.
       -- intros id Above;rewrite(bind_fresh_frame _ _ _ _ _ Zero)by lia;apply Fresh;lia.
Qed.

Theorem coarsened_phase_member_complete:forall source_fuel bound limits factor original physical member prefix body cfg
 source_parent candidate_parent memory final,
 checked_coarsened_launch limits factor original->context_launch physical=coarsened_launch factor original->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt->
 0<=member<factor->environment_absent_above(bound+1)%nat candidate_parent->
 environments_agree_below bound source_parent candidate_parent->
 lookup_scalar candidate_parent bound=Returned(Bits(Integer W1)1)->
 forallb(coarsened_prefix_instruction_checkb bound)prefix=true->bounded_structured_regionb bound body=true->
 memory_nonprivate_domains memory->
 eval_region_in_context source_fuel(launch_index_width limits)cfg
 (PhysicalContext limits(coarsened_virtual_context factor original physical member))
 YieldExit[](fold_right RegionDo body prefix)source_parent memory=Returned([],final)->
 exists fuel,eval_instruction_in_context(launch_index_width limits)cfg(PhysicalContext limits physical)fuel
 (eval_region_in_context fuel(launch_index_width limits)cfg(PhysicalContext limits physical))
 (coarsened_phase_member factor original bound member prefix body)candidate_parent memory=Returned(candidate_parent,final)/\
 memory_nonprivate_domains final.
Proof.
 intros source_fuel bound limits factor original physical member prefix body cfg source_parent candidate_parent memory final
 Checked Shape Context Member Absent Agree Truth Prefix Body Domains Source.
 destruct(coarsened_phase_member_setup _ _ _ _ _ _ _ Checked Shape Context Member Absent Truth)
 as[local[Setup[SetupAgree[Virtual[Zero[LocalTruth Fresh]]]]]].
 assert(SourceAgree:environments_agree_below bound source_parent local).
 { intros id Below;rewrite<-(SetupAgree id Below);apply Agree;exact Below. }
 destruct(coarsened_member_call_complete source_fuel bound limits factor original physical member(bound+5)%nat(bound+6)%nat bound
 prefix body cfg source_parent local memory final Checked Shape Context Member ltac:(lia)ltac:(lia)SourceAgree Prefix Body Domains Virtual Zero LocalTruth Source)
 as[call_fuel[Call FinalDomains]].
 pose proof(actual_instruction_complete_more_fuel call_fuel(S call_fuel)_ cfg _ _ local memory local final ltac:(lia)Call)as Larger.
 assert(Tail:eval_region_in_context(S(S call_fuel))(launch_index_width limits)cfg(PhysicalContext limits physical)
 YieldExit[](RegionDo(coarsened_member_call original(bound+5)%nat(bound+6)%nat bound prefix body)(RegionEnd YieldExit[]))
 local memory=Returned([],final)).
 { change(bind_execution(check_execution_context(launch_index_width limits)(PhysicalContext limits physical))(fun _=>
   bind_execution(eval_instruction_in_context(launch_index_width limits)cfg(PhysicalContext limits physical)(S call_fuel)
   (eval_region_in_context(S call_fuel)(launch_index_width limits)cfg(PhysicalContext limits physical))
   (coarsened_member_call original(bound+5)%nat(bound+6)%nat bound prefix body)local memory)
   (fun '(after,state)=>eval_region_in_context(S call_fuel)(launch_index_width limits)cfg(PhysicalContext limits physical)
   YieldExit[](RegionEnd YieldExit[])after state))=Returned([],final)).
   rewrite Context;cbn[bind_execution];rewrite Larger;cbn[bind_execution].
   eapply scoped_yield_known_bindings;[exact Context|reflexivity|reflexivity]. }
 pose proof(pure_prefix_region_complete
 (coarsened_thread_setup factor member(bound+1)%nat++[ScalarInstruction(bound+6)%nat(launch_index_constant 0)[]])
 (S(S call_fuel))_ cfg _ YieldExit[] _ candidate_parent local memory[]final Context
 ltac:(rewrite forallb_app;rewrite coarsened_member_setup_pure;reflexivity)Setup Tail)as Complete.
 exists(length(coarsened_thread_setup factor member(bound+1)%nat++[ScalarInstruction(bound+6)%nat(launch_index_constant 0)[]])+S(S call_fuel))%nat.
 split;[|exact FinalDomains].
 unfold coarsened_phase_member,eval_instruction_in_context;rewrite Context;cbn[bind_execution];rewrite Truth;cbn[bind_execution].
 unfold bind_instruction_results,eval_runtime_if,eval_typed_if;rewrite scoped_true_scalar_check;cbn[Z.eqb bind_execution].
 rewrite Complete;reflexivity.
Qed.

Theorem coarsened_phase_post_member_complete:forall setup_prefix before_prefix setup_fuel remaining post_fuel bound limits factor original physical member
 post cfg source_root source_setup source_after candidate_parent initial pre_final published final,
 checked_coarsened_launch limits factor original->context_launch physical=coarsened_launch factor original->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt->0<=member<factor->
 environment_absent_above(bound+1)%nat candidate_parent->
 environments_agree_below bound source_root candidate_parent->
 lookup_scalar candidate_parent bound=Returned(Bits(Integer W1)1)->
 forallb(coarsened_prefix_instruction_checkb bound)setup_prefix=true->bounded_structured_regionb bound post=true->
 continuation_independent_of_prefixb before_prefix post=true->memory_nonprivate_domains published->
 eval_pure_prefix(launch_index_width limits)(PhysicalContext limits(coarsened_virtual_context factor original physical member))setup_prefix source_root=Returned source_setup->
 eval_instruction_prefix setup_fuel(launch_index_width limits)cfg(PhysicalContext limits(coarsened_virtual_context factor original physical member))
 before_prefix source_setup initial=Returned(remaining,(source_after,pre_final))->
 eval_region_in_context post_fuel(launch_index_width limits)cfg(PhysicalContext limits(coarsened_virtual_context factor original physical member))
 ReturnExit[]post source_after published=Returned([],final)->
 exists fuel,eval_instruction_in_context(launch_index_width limits)cfg(PhysicalContext limits physical)fuel
 (eval_region_in_context fuel(launch_index_width limits)cfg(PhysicalContext limits physical))
 (coarsened_phase_member factor original bound member setup_prefix(region_with_exit YieldExit post))
 candidate_parent published=Returned(candidate_parent,final)/\memory_nonprivate_domains final.
Proof.
 intros setup_prefix before_prefix setup_fuel remaining post_fuel bound limits factor original physical member post cfg
 source_root source_setup source_after candidate_parent initial pre_final published final
 Checked Shape Context Member Absent Agree Truth SetupChecked PostChecked Independent Domains Setup Before Post.
 pose proof(proj2(check_physical_execution_context_sound _ _ _ Context))as Physical.
 pose proof(coalesced_valid_context_checked _ _(coarsened_virtual_context_valid _ _ _ _ _ Checked Shape Physical Member))as VirtualContext.
 pose proof(source_continuation_refocus_complete before_prefix setup_fuel remaining post_fuel _ cfg _ ReturnExit[]post
 source_setup source_after initial pre_final published[]final Independent Before Post)as Refocused.
 pose proof(region_exit_transport_complete post_fuel _ cfg _ ReturnExit YieldExit[]post source_setup published[]final Refocused)as Retagged.
 pose proof(pure_prefix_region_complete setup_prefix post_fuel _ cfg _ YieldExit[](region_with_exit YieldExit post)
 source_root source_setup published[]final VirtualContext(coarsened_source_prefix_pure _ _ SetupChecked)Setup Retagged)as Complete.
 eapply coarsened_phase_member_complete;
 [exact Checked|exact Shape|exact Context|exact Member|exact Absent|exact Agree|exact Truth|exact SetupChecked|
 rewrite region_exit_transport_bounded;exact PostChecked|exact Domains|exact Complete].
Qed.
