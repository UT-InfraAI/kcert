(** The private proof memory for an actual RNN launch provides dense, aligned
    workgroup views for the reservations chosen by that launch. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingBits RuntimeBinding ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext MemoryEquivalence KernelArguments FiniteMemory
 Interleaving Barrier StaticAttributions StaticScratch AttributedInvocation NormalizedInvocation Invocation.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Spec.problem Require Import GridSourceRefinement.
From Kcert.Analyses.phases Require Import ViewAccess WordMemory.
From Kcert.Forms.rnn_persistent Require Import RnnScratchRebase RnnPreparedCaller RnnSlotAccess.
Import ListNotations.
Open Scope Z_scope.

Definition rnn_shared_attribution k extent :=
 {|attribution_identity:=k;attribution_kind_id:=WorkgroupAttribution;attribution_element:=Store32;
   attribution_format:=Some Binary32;attribution_offset:=0;attribution_extents:=[extent];attribution_strides:=[1]|}.

Theorem rnn_prepared_rebased_scratch : forall target source selector input kernel ps init aligned,
 prepare_grid_invocation target source selector input=Returned (kernel,ps,init) ->
 rnn_rebased_memory init aligned -> rnn_natural_alignment (source_contract_memory target) ->
 forall p k extent,In p ps -> In (rnn_shared_attribution k extent) (decoded_function_attributions kernel) ->
 4*extent<scalar_half (source_contract_index target) Index ->
 let owner:=physical_access_context (participant_context p) in let attr:=rnn_shared_attribution k extent in
 exists instance,let res:=instance_reservation instance in let d:=attribution_descriptor attr res in
 lookup_instance (input_instances input) (attribution_key attr owner)=Some instance /\
 participant_environment p k=Some (FloatingMemrefBinding Binary32 d) /\ scratch_byte_size res=4*extent /\
 (forall mode,view_at (source_contract_index target) (source_contract_memory target) owner mode aligned d extent
   (WorkgroupDomain (context_block owner)) (rnn_word_floor (scratch_abstract_base res))).
Proof.
 intros target source selector input kernel ps init aligned Prep Rel Align p k extent InP Decl Half owner attr.
 destruct (rnn_prepared_grid_origin _ _ _ _ _ _ _ Prep) as [modu[args[_[_[_[Scratch[Coverage[_[Participants Init]]]]]]]]].
 destruct (attributed_participant_layouts _ _ _ _ _ _ _ owner p attr Coverage Participants InP eq_refl Decl)
   as [ins[L[Binding[Valid Domain]]]].
 destruct Valid as [_[_[_[Size[_ Descriptor]]]]].
 destruct (lookup_instance_in _ _ _ L) as [Found _].
 assert (Reserved:In (instance_reservation ins) (invocation_reservations (input_instances input))) by (apply in_map;exact Found).
 pose proof (checked_scratch_lookup _ _ _ _ Scratch Reserved) as Original.
 fold (invocation_entries (input_caller input) (input_instances input)) in Original;rewrite <-Init in Original.
 set (res:=instance_reservation ins) in *. set (d:=attribution_descriptor attr res) in *.
 assert (Size':scratch_byte_size res=4*extent).
 { rewrite Size;change (4*(extent*1)=4*extent);ring. }
 exists ins;cbn zeta;split;[exact L|]. split;[exact Binding|]. split;[exact Size'|].
 intros mode. exists (rnn_aligned_allocation (scratch_allocation res)).
 change (scratch_domain (scratch_owner_id res)=WorkgroupDomain (context_block owner)) in Domain.
 assert (Sub:admit_descriptor (source_contract_index target) (source_contract_memory target) init d=Returned tt).
 { unfold admit_descriptor in *;change (view_allocation d) with (scratch_identity res) in *.
   rewrite Original. unfold listed_memory in Descriptor;cbn[lookup_allocation scratch_entry entry_identity entry_allocation] in Descriptor.
   rewrite Nat.eqb_refl in Descriptor;exact Descriptor. }
 assert (Here:aligned (view_allocation d)=Some (rnn_aligned_allocation (scratch_allocation res))).
 { rewrite Rel;change (view_allocation d) with (scratch_identity res);rewrite Original;reflexivity. }
 assert (Allocation:rnn_aligned_allocation (scratch_allocation res)=
   {|allocation_domain:=WorkgroupDomain (context_block owner);allocation_base:=rnn_word_floor (scratch_abstract_base res);
     allocation_size:=scratch_byte_size res;allocation_live:=true;allocation_readable:=true;allocation_writable:=true;
     allocation_cells:=fun _=>None|}).
 { unfold rnn_aligned_allocation,scratch_allocation;cbn[allocation_domain allocation_base allocation_size allocation_live
   allocation_writable allocation_cells allocation_readable];rewrite Domain;reflexivity. }
 split;[|rewrite Allocation;auto]. constructor.
 - repeat split;reflexivity.
 - eapply rnn_rebased_descriptor;eassumption.
 - exact Here.
 - rewrite Allocation;reflexivity.
 - rewrite Allocation;unfold domain_visible;reflexivity.
 - rewrite Allocation;destruct mode;reflexivity.
 - apply Align.
 - rewrite Allocation;apply rnn_floor_aligned.
 - exact Half.
Qed.

Theorem rnn_prepared_rebased_word_separation : forall target source selector input kernel participants init,
 prepare_grid_invocation target source selector input=Returned (kernel,participants,init) ->
 forall i j a b x y, i<>j -> init i=Some a -> init j=Some b ->
 allocation_live a=true -> allocation_live b=true -> allocation_domain a=allocation_domain b ->
 0<=4*x -> 4*x+4<=allocation_size a -> 0<=4*y -> 4*y+4<=allocation_size b ->
 let left:=allocation_base (rnn_aligned_allocation a) in
 let right:=allocation_base (rnn_aligned_allocation b) in
 left+4*x+4<=right+4*y \/ right+4*y+4<=left+4*x.
Proof.
 intros target source selector input kernel ps init Prep i j a b x y Ne A B La Lb Domain X Xe Y Ye.
 pose proof (rnn_prepared_word_separation _ _ _ _ _ _ _ Prep _ _ _ _ _ _ Ne A B La Lb Domain X Xe Y Ye) as H.
 cbn zeta;unfold rnn_aligned_allocation;rewrite <-Domain;destruct (allocation_domain a);
 cbn [allocation_base];try exact H.
 destruct H as [H|H].
 - left;pose proof (rnn_floor_disjoint (allocation_base a) (allocation_base b) (x+1-y) ltac:(lia));lia.
 - right;pose proof (rnn_floor_disjoint (allocation_base b) (allocation_base a) (y+1-x) ltac:(lia));lia.
Qed.

From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnEnv RnnFootPairs.

Theorem rnn_prepared_environment_fresh : forall target source selector input kernel ps init,
 prepare_grid_invocation target source selector input=Returned (kernel,ps,init) ->
 map fst (decoded_function_parameters kernel)=global_ids ->
 map attribution_identity (decoded_function_attributions kernel)=shared_ids ->
 forall p,In p ps -> launch_fresh (participant_environment p).
Proof.
 intros target source selector input kernel ps init Prep Globals Shared p Member k Fresh.
 destruct (rnn_prepared_grid_origin _ _ _ _ _ _ _ Prep) as [modu[args[_[_[_[_[_[Attach[Prepared _]]]]]]]]].
 pose proof (attributed_participants_bindings _ _ _ _ _ Prepared) as Bindings.
 rewrite Forall_forall in Bindings;specialize (Bindings p Member).
 assert (Outside:~In k (map attribution_identity (decoded_function_attributions kernel))).
 { rewrite Shared;change (~(120=k \/ 121=k \/ 122=k \/ False))%nat;lia. }
 rewrite (bind_attributions_frame _ _ _ _ _ _ Bindings Outside);apply lookup_argument_absent.
 destruct (attach_arguments_exact _ _ _ Attach) as [Signature _].
 rewrite <-Signature in Globals;unfold argument_signature in Globals;rewrite map_map in Globals.
 change (argument_ids args=global_ids) in Globals;rewrite Globals.
 change (~(0=k \/ 1=k \/ 2=k \/ 3=k \/ 4=k \/ 5=k \/ 6=k \/ 7=k \/ False))%nat;lia.
Qed.

Lemma rnn_rebased_caller_lookup : forall target source selector input kernel ps init aligned id a,
 prepare_grid_invocation target source selector input=Returned (kernel,ps,init) ->
 rnn_rebased_memory init aligned -> listed_memory (input_caller input) id=Some a ->
 aligned id=Some a /\ allocation_domain a=GlobalDomain.
Proof.
 intros target source selector input kernel ps init aligned id a Prep Rel Found.
 destruct (lookup_allocation_entry _ _ _ Found) as [entry[Member[Identity _]]].
 assert (Listed:existsb (fun entry=>Nat.eqb id (entry_identity entry)) (input_caller input)=true).
 { apply existsb_exists;exists entry;split;[exact Member|apply Nat.eqb_eq;congruence]. }
 destruct (rnn_grid_caller_origins _ _ _ _ _ _ _ Prep _ Listed) as [Same[b[At Dom]]].
 rewrite Found in Same;rewrite <-Same in At;injection At as <-.
 split;[|exact Dom]. rewrite Rel,<-Same;cbn[option_map];unfold rnn_aligned_allocation;rewrite Dom;reflexivity.
Qed.

Lemma rnn_prepared_global_view : forall target source selector input kernel ps init aligned iw cfg owner other mode view extent a,
 prepare_grid_invocation target source selector input=Returned (kernel,ps,init) ->
 rnn_rebased_memory init aligned ->
 view_ready iw cfg owner mode (listed_memory (input_caller input)) view extent a ->
 view_at iw cfg other mode aligned view extent GlobalDomain (allocation_base a).
Proof.
 intros target source selector input kernel ps init aligned iw cfg owner other mode view extent a Prep Rel
   [Flat Admit Found Live Visible Perm Align Base Range].
 destruct (rnn_rebased_caller_lookup _ _ _ _ _ _ _ _ _ _ Prep Rel Found) as [At Dom].
 exists a;split;[|auto]. constructor;try assumption.
 - unfold admit_descriptor in *;rewrite At;rewrite Found in Admit;exact Admit.
 - rewrite Dom;exact I.
Qed.

Definition rnn_prepared_view (values:list runtime_binding) instances (ext:nat->Z) (block:Z) (k:nat) :=
 let invalid:={|view_allocation:=0%nat;view_element:=Store32;view_space:=GlobalSpace;
                view_offset:=0;view_extents:=[];view_strides:=[]|} in
 if (k<?8)%nat then
   match nth_error values k with Some (FloatingMemrefBinding Binary32 view)=>view | _=>invalid end
 else match lookup_instance instances (k,WorkgroupDomain (Z.to_N block)) with
      | Some instance=>attribution_descriptor (rnn_shared_attribution k (ext k)) (instance_reservation instance)
      | None=>invalid end.

Definition rnn_prepared_base (aligned:byte_memory) (view:memref_descriptor) :=
 match aligned (view_allocation view) with Some a=>allocation_base a | None=>0 end.
Definition rnn_prepared_domain (aligned:byte_memory) (view:memref_descriptor) :=
 match aligned (view_allocation view) with Some a=>allocation_domain a | None=>GlobalDomain end.

Theorem rnn_prepared_shared_view : forall target source selector input kernel ps init aligned ext,
 prepare_grid_invocation target source selector input=Returned (kernel,ps,init) ->
 rnn_rebased_memory init aligned -> rnn_natural_alignment (source_contract_memory target) ->
 forall p k block,In p ps -> (8<=k)%nat ->
 context_block (physical_access_context (participant_context p))=Z.to_N block ->
 In (rnn_shared_attribution k (ext k)) (decoded_function_attributions kernel) ->
 4*ext k<scalar_half (source_contract_index target) Index ->
 let view:=rnn_prepared_view (input_values input) (input_instances input) ext block k in
 participant_environment p k=Some (FloatingMemrefBinding Binary32 view) /\
 rnn_prepared_domain aligned view=WorkgroupDomain (Z.to_N block) /\
 (forall mode,view_at (source_contract_index target) (source_contract_memory target)
 (physical_access_context (participant_context p)) mode aligned view (ext k)
 (rnn_prepared_domain aligned view) (rnn_prepared_base aligned view)).
Proof.
 intros target source selector input kernel ps init aligned ext Prep Rel Align p k block Member K Block Decl Half.
 destruct (rnn_prepared_rebased_scratch _ _ _ _ _ _ _ _ Prep Rel Align _ _ _ Member Decl Half)
  as [ins[Lookup[Env[Size Ready]]]].
 change (lookup_instance (input_instances input) (k,WorkgroupDomain (context_block (physical_access_context (participant_context p))))=Some ins) in Lookup.
 rewrite Block in Lookup,Ready. unfold rnn_prepared_view;rewrite (proj2 (Nat.ltb_ge _ _) K),Lookup.
 split;[exact Env|].
 destruct (Ready ReadAccess) as [a[R[D B]]].
 pose proof (ready_found _ _ _ _ _ _ _ _ R) as At.
 unfold rnn_prepared_domain,rnn_prepared_base;rewrite At,D,B;auto.
Qed.

Lemma rnn_argument_lookup_at : forall parameters values args,
 attach_arguments parameters values=Returned args -> map fst parameters=global_ids ->
 forall k v,nth_error values k=Some v -> argument_environment args k=Some v.
Proof.
 intros params values args Attach IDs k v V.
 destruct (attach_arguments_exact _ _ _ Attach) as [Sig Vals].
 rewrite <-Sig in IDs;unfold argument_signature in IDs;rewrite map_map in IDs.
 change (argument_ids args=global_ids) in IDs.
 rewrite <-Vals,nth_error_map in V. destruct (nth_error args k) as [arg|] eqn:A;[|discriminate].
 injection V as <-. assert (Nth:nth_error (argument_ids args) k=Some (argument_identity arg))
 by (unfold argument_ids;rewrite nth_error_map,A;reflexivity).
 rewrite IDs in Nth. assert (K:argument_identity arg=k).
 { change (nth_error (seq 0 8) k=Some (argument_identity arg)) in Nth.
   assert ((k<8)%nat) by (rewrite <- (length_seq 8 0);apply nth_error_Some;rewrite Nth;discriminate).
   rewrite (nth_error_nth' (seq 0 8) 0%nat) in Nth by (rewrite length_seq;assumption). rewrite seq_nth in Nth by assumption. injection Nth as Eq;lia. }
 rewrite <-K;apply lookup_argument_member;[rewrite IDs;change (NoDup (seq 0 8));apply seq_NoDup|eapply nth_error_In;eassumption].
Qed.

Theorem rnn_prepared_global_binding : forall target source selector input kernel ps init ext,
 prepare_grid_invocation target source selector input=Returned (kernel,ps,init) ->
 map fst (decoded_function_parameters kernel)=global_ids ->
 forall p k block view,In p ps -> (k<8)%nat ->
 nth_error (input_values input) k=Some (FloatingMemrefBinding Binary32 view) ->
 participant_environment p k=Some (FloatingMemrefBinding Binary32 view) /\
 rnn_prepared_view (input_values input) (input_instances input) ext block k=view.
Proof.
 intros target source selector input kernel ps init ext Prep IDs p k block view Member K Val.
 destruct (rnn_prepared_grid_origin _ _ _ _ _ _ _ Prep) as [modu[args[_[_[_[_[_[Attach[Prepared _]]]]]]]]].
 pose proof (attributed_participants_bindings _ _ _ _ _ Prepared) as Bindings.
 rewrite Forall_forall in Bindings;specialize (Bindings p Member).
 split;[eapply bind_attributions_keeps_existing;[exact Bindings|eapply rnn_argument_lookup_at;eassumption]|].
 unfold rnn_prepared_view;rewrite (proj2 (Nat.ltb_lt _ _) K),Val;reflexivity.
Qed.

Lemma rnn_unique_member_key : forall (A B:Type) (key:A->B) xs,
 NoDup (map key xs) -> forall x y,In x xs -> In y xs -> key x=key y -> x=y.
Proof.
 intros A B key xs;induction xs as [|h rest IH];intros N x y X Y E;[contradiction|].
 inversion N as [|i tail Absent Tail];subst.
 destruct X as [<-|X],Y as [<-|Y];try reflexivity.
 - exfalso;apply Absent;rewrite E;apply in_map;exact Y.
 - exfalso;apply Absent;rewrite <-E;apply in_map;exact X.
 - eapply IH;eassumption.
Qed.

Theorem rnn_prepared_distinct_scratch : forall target source selector input kernel ps init,
 prepare_grid_invocation target source selector input=Returned (kernel,ps,init) ->
 forall key1 key2 i1 i2,
 lookup_instance (input_instances input) key1=Some i1 ->
 lookup_instance (input_instances input) key2=Some i2 -> key1<>key2 ->
 scratch_identity (instance_reservation i1)<>scratch_identity (instance_reservation i2).
Proof.
 intros target source selector input kernel ps init Prep key1 key2 i1 i2 L1 L2 Different Eq.
 destruct (rnn_prepared_grid_origin _ _ _ _ _ _ _ Prep) as [modu[args[_[_[_[Scratch _]]]]]].
 destruct (check_finite_memory_sound _ _ Scratch) as [ND _].
 unfold extended_entries in ND;rewrite map_app in ND;pose proof (NoDup_app_remove_l _ _ ND) as Unique.
 unfold invocation_reservations in Unique;rewrite !map_map in Unique.
 destruct (lookup_instance_in _ _ _ L1) as [In1 K1];destruct (lookup_instance_in _ _ _ L2) as [In2 K2].
 assert (i1=i2) by (eapply rnn_unique_member_key;[exact Unique|exact In1|exact In2|exact Eq]).
 congruence.
Qed.

Lemma rnn_rebase_live_domain_size : forall a,
 allocation_live (rnn_aligned_allocation a)=allocation_live a /\
 allocation_domain (rnn_aligned_allocation a)=allocation_domain a /\
 allocation_size (rnn_aligned_allocation a)=allocation_size a.
Proof. intros [domain base size live read write cells];destruct domain;repeat split;reflexivity. Qed.

Theorem rnn_prepared_views_apart : forall target source selector input kernel ps init aligned,
 prepare_grid_invocation target source selector input=Returned (kernel,ps,init) -> rnn_rebased_memory init aligned ->
 forall view1 view2 ext1 ext2 dom base1 base2 x y,
 rnn_view_placement aligned view1 ext1 dom base1 ->
 rnn_view_placement aligned view2 ext2 dom base2 ->
 view_allocation view1<>view_allocation view2 -> 0<=x<ext1 -> 0<=y<ext2 ->
 base1+4*x+4<=base2+4*y \/ base2+4*y+4<=base1+4*x.
Proof.
 intros target source selector input kernel ps init aligned Prep Rel
  v1 v2 e1 e2 dom b1 b2 x y [a1[A1[D1[B1[_[Live1 Size1]]]]]] [a2[A2[D2[B2[_[Live2 Size2]]]]]] Different X Y.
 specialize (Size1 _ X);specialize (Size2 _ Y).
 rewrite Rel in A1,A2.
 destruct (init (view_allocation v1)) as [orig1|] eqn:F1;[|discriminate].
 destruct (init (view_allocation v2)) as [orig2|] eqn:F2;[|discriminate].
 injection A1 as <-;injection A2 as <-.
 destruct (rnn_rebase_live_domain_size orig1) as [L1[Dom1 S1]].
 destruct (rnn_rebase_live_domain_size orig2) as [L2[Dom2 S2]].
 rewrite <-B1,<-B2;eapply rnn_prepared_rebased_word_separation;[exact Prep|exact Different|exact F1|exact F2|congruence|congruence|congruence|lia|lia|lia|lia].
Qed.

Theorem rnn_prepared_scratch_not_caller : forall target source selector input kernel ps init,
 prepare_grid_invocation target source selector input=Returned (kernel,ps,init) ->
 forall key instance id a,lookup_instance (input_instances input) key=Some instance ->
 listed_memory (input_caller input) id=Some a -> scratch_identity (instance_reservation instance)<>id.
Proof.
 intros target source selector input kernel ps init Prep key ins id a Lookup Found <-.
 destruct (rnn_prepared_grid_origin _ _ _ _ _ _ _ Prep) as [modu[args[_[_[_[Scratch _]]]]]].
 destruct (lookup_instance_in _ _ _ Lookup) as [Member _].
 destruct (lookup_allocation_entry _ _ _ Found) as [entry[E[Identity _]]].
 eapply (checked_scratch_fresh _ _ _ _ Scratch);[apply in_map;exact Member|].
 rewrite <-Identity;apply in_map;exact E.
Qed.

Theorem rnn_actual_scratch_key : forall target source selector input kernel ps init aligned ext,
 prepare_grid_invocation target source selector input=Returned (kernel,ps,init) ->
 rnn_rebased_memory init aligned -> rnn_natural_alignment (source_contract_memory target) ->
 forall p k block,In p ps -> (8<=k)%nat ->
 context_block (physical_access_context (participant_context p))=Z.to_N block ->
 In (rnn_shared_attribution k (ext k)) (decoded_function_attributions kernel) ->
 4*ext k<scalar_half (source_contract_index target) Index ->
 exists instance,lookup_instance (input_instances input) (k,WorkgroupDomain (Z.to_N block))=Some instance /\
 view_allocation (rnn_prepared_view (input_values input) (input_instances input) ext block k)=
 scratch_identity (instance_reservation instance).
Proof.
 intros target source selector input kernel ps init aligned ext Prep Rel Align p k block Member K Block Decl Half.
 destruct (rnn_prepared_rebased_scratch _ _ _ _ _ _ _ _ Prep Rel Align _ _ _ Member Decl Half)
  as [ins[Lookup _]].
 change (lookup_instance (input_instances input) (k,WorkgroupDomain (context_block (physical_access_context (participant_context p))))=Some ins) in Lookup.
 rewrite Block in Lookup;exists ins;split;[exact Lookup|].
 unfold rnn_prepared_view;rewrite (proj2 (Nat.ltb_ge _ _) K),Lookup;reflexivity.
Qed.
