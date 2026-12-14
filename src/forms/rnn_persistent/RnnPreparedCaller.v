(** Caller identity, storage and participant facts of a successful grid launch.
    The reservations here are the ones in the device outcome. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding AddressBinding Memref MemoryEquivalence AccessEvents FiniteMemory
  KernelArguments LaunchContext Interleaving Barrier StaticAttributions StaticScratch AttributedInvocation NormalizedInvocation Invocation GridRelease.
From Kcert.Spec.target Require Import GridBarrier Baseline Launch.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Spec.problem Require Import BaselineSource GridSourceRefinement.
From Kcert.Analyses.memory Require Import GlobalMemoryContext.
From Kcert.Analyses.grid Require Import GridInit GridStructure.
From Kcert.Analyses.correspondence Require Import OwnedOriginalEntryAgreement.
Import ListNotations.
Open Scope Z_scope.

Lemma rnn_listed_caller_present : forall entries id,
 existsb (fun e=>Nat.eqb id (entry_identity e)) entries=true ->
 exists a,listed_memory entries id=Some a.
Proof.
 induction entries as [|entry rest IH];intros id Listed;[discriminate|].
 cbn[existsb] in Listed;unfold listed_memory;cbn[lookup_allocation].
 destruct (Nat.eqb id (entry_identity entry));[eexists;reflexivity|exact (IH _ Listed)].
Qed.

Lemma rnn_listed_caller_extended : forall entries extra id a,
 listed_memory entries id=Some a -> listed_memory (entries++extra) id=Some a.
Proof.
 induction entries as [|entry rest IH];intros extra id a Hit;[discriminate|].
 unfold listed_memory in *;cbn[app lookup_allocation] in *.
 destruct (Nat.eqb id (entry_identity entry));[exact Hit|eapply IH;exact Hit].
Qed.

Lemma rnn_prepared_grid_origin : forall target source selector input kernel participants init,
 prepare_grid_invocation target source selector input=Returned (kernel,participants,init) ->
 exists decoded arguments,
 decode_normalized_module (source_contract_index target) source=Some decoded /\ select_decoded_kernel decoded selector=Some kernel /\
 caller_globalsb (input_caller input)=true /\
 check_scratch_extension (source_contract_memory target) (input_caller input) (invocation_reservations (input_instances input))=true /\
 check_attribution_coverage (source_contract_index target) (source_contract_memory target) (decoded_function_attributions kernel)
   (input_instances input) (invocation_owners (input_contexts input))=true /\
 attach_arguments (decoded_function_parameters kernel) (input_values input)=Returned arguments /\
 attributed_participants (input_contexts input) arguments (decoded_function_attributions kernel) (input_instances input)=Returned participants /\
 init=listed_memory (invocation_entries (input_caller input) (input_instances input)).
Proof.
 intros target source selector input kernel participants init Prep.
 unfold prepare_grid_invocation in Prep. fold (source_contract_index target) in Prep.
 destruct (decode_normalized_module _ source) as [decoded|] eqn:Decode;[|discriminate].
 destruct (select_decoded_kernel decoded selector) as [k|] eqn:Select;[|discriminate].
 destruct (_ && _) eqn:Checked in Prep;[|discriminate].
 destruct (attach_arguments _ _) as [args| | | |] eqn:Attach;cbn[bind_execution] in Prep;try discriminate.
 destruct (check_arguments _ _ _ _) eqn:Args in Prep;[|discriminate].
 destruct (attributed_participants _ _ _ _) as [ps| | | |] eqn:Participants;cbn[bind_execution] in Prep;try discriminate.
 injection Prep as <- <- <-. repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as [[[[[_ _] Globals] _] Scratch] Coverage].
 exists decoded,args;repeat split;assumption||reflexivity.
Qed.

Theorem rnn_grid_caller_origins : forall target source selector input kernel participants init,
 prepare_grid_invocation target source selector input=Returned (kernel,participants,init) ->
 forall id,existsb (fun entry=>Nat.eqb id (entry_identity entry)) (input_caller input)=true ->
 listed_memory (input_caller input) id=init id /\ exists a,init id=Some a /\ allocation_domain a=GlobalDomain.
Proof.
 intros target source selector input kernel participants init Prep id Caller.
 destruct (rnn_prepared_grid_origin _ _ _ _ _ _ _ Prep) as [modu[arguments[_[_[Global[_[_[_[_ ->]]]]]]]]].
 destruct (rnn_listed_caller_present _ _ Caller) as [a Found].
 pose proof (rnn_listed_caller_extended (input_caller input) (map scratch_entry (invocation_reservations (input_instances input))) id a Found) as Ext.
 unfold invocation_entries,extended_entries;rewrite Ext;split;[exact Found|].
 exists a;split;[reflexivity|]. eapply caller_memory_global_domains;[exact Global|exact Found].
Qed.

Lemma rnn_successful_word_alignment : forall iw cfg memory event word,
 config_alignment cfg Store32=4 -> event_width event=Store32 -> event_offset event=4*word ->
 event_valid iw cfg memory event -> event_base event mod 4=0.
Proof.
 intros iw cfg memory event word Align Width Offset [a[_[_[Base[_[Access _]]]]]].
 destruct Access as [_[_[_[_[_[_ Aligned]]]]]]. rewrite Base,Width,Offset,Align in *.
 rewrite Z.add_mod, Z.mul_mod in Aligned by lia. rewrite Z.mod_same in Aligned by lia.
 rewrite Z.mul_0_l,Z.mod_0_l,Z.add_0_r,Z.mod_mod in Aligned by lia. exact Aligned.
Qed.

Theorem rnn_initialized_launch_ready : forall settings capabilities body participants memory initial,
 initialize_grid settings capabilities body participants memory=Returned initial ->
 launch_ready settings capabilities participants.
Proof.
 intros settings caps body ps memory initial H. unfold initialize_grid in H.
 destruct (_ && _) eqn:Schema in H;[|discriminate].
 fold (participant_seeds body ps) in H. unfold initialize_interleaving in H.
 destruct (check_launch _ _) as [[]| | | |] eqn:Launch;cbn[bind_execution] in H;try discriminate.
 destruct (check_pool _ _) as [[]| | | |] eqn:Pool;cbn[bind_execution] in H;try discriminate.
 rewrite seeds_owners in H. destruct (owners_distinctb _) eqn:Distinct;cbn[bind_execution machine_threads] in H;try discriminate.
 rewrite seeds_owners in H. destruct (full_blocksb _ _) eqn:Full;[|discriminate].
 constructor;try assumption.
 - repeat rewrite Bool.andb_true_iff in Schema;tauto.
 - apply Forall_forall;intros p Member. 
   apply (check_pool_member_context settings _ (start_thread {| seed_context:=participant_context p;
    seed_body:=body;seed_environment:=participant_environment p |}) Pool).
   apply in_map. unfold participant_seeds. apply in_map_iff. exists p;auto.
Qed.

Theorem rnn_returned_grid_ready : forall settings capabilities body participants init schedule final,
 execute_grid settings capabilities body participants init schedule=Returned final ->
 launch_ready settings capabilities participants.
Proof.
 intros settings caps body ps init schedule final H;unfold execute_grid in H.
 destruct (initialize_grid _ _ _ _ _) eqn:Start;cbn[bind_execution] in H;try discriminate.
 eapply rnn_initialized_launch_ready;exact Start.
Qed.

Theorem rnn_prepared_word_separation : forall target source selector input kernel participants init,
 prepare_grid_invocation target source selector input=Returned (kernel,participants,init) ->
 forall i j a b x y, i<>j -> init i=Some a -> init j=Some b ->
 allocation_live a=true -> allocation_live b=true -> allocation_domain a=allocation_domain b ->
 0<=4*x -> 4*x+4<=allocation_size a -> 0<=4*y -> 4*y+4<=allocation_size b ->
 allocation_base a+4*x+4<=allocation_base b+4*y \/ allocation_base b+4*y+4<=allocation_base a+4*x.
Proof.
 intros target source selector input kernel participants init Prep i j a b x y Ne A B La Lb Domain X Xend Y Yend.
 destruct (rnn_prepared_grid_origin _ _ _ _ _ _ _ Prep) as [modu[args[_[_[_[Scratch[_[_[_ Init]]]]]]]]].
 destruct (check_finite_memory_sound _ _ Scratch) as [_[_[_ Apart]]].
 subst init;destruct (Apart _ _ _ _ Ne A B La Lb Domain);lia.
Qed.

Theorem rnn_prepared_scratch_binding : forall target source selector input kernel participants init,
 prepare_grid_invocation target source selector input=Returned (kernel,participants,init) ->
 forall p attribution, In p participants -> In attribution (decoded_function_attributions kernel) ->
 let owner:=physical_access_context (participant_context p) in
 exists instance, let reservation:=instance_reservation instance in
 lookup_instance (input_instances input) (attribution_key attribution owner)=Some instance /\
 participant_environment p (attribution_identity attribution)=Some (attribution_binding attribution reservation) /\
 init (scratch_identity reservation)=Some (scratch_allocation reservation) /\
 scratch_domain (scratch_owner_id reservation)=attribution_domain attribution owner /\
 scratch_byte_size reservation=attribution_bytes attribution /\
 ~In (scratch_identity reservation) (map entry_identity (input_caller input)).
Proof.
 intros target source selector input kernel ps init Prep p attr Member Decl owner.
 destruct (rnn_prepared_grid_origin _ _ _ _ _ _ _ Prep) as [modu[args[_[_[_[Scratch[Coverage[_[Participants Init]]]]]]]]].
 destruct (attributed_participant_layouts _ _ _ _ _ _ _ owner _ _ Coverage Participants Member eq_refl Decl)
   as [instance[Lookup[Binding[Valid Domain]]]].
 destruct (lookup_instance_in _ _ _ Lookup) as [Found _].
 assert (Reserved:In (instance_reservation instance) (invocation_reservations (input_instances input))) by (apply in_map;exact Found).
 destruct Valid as [_[_[_[Size _]]]]. exists instance;cbn zeta.
 split;[exact Lookup|]. split;[exact Binding|]. split;[subst init;eapply checked_scratch_lookup;eassumption|].
 split;[exact Domain|]. split;[exact Size|]. eapply checked_scratch_fresh;eassumption.
Qed.
