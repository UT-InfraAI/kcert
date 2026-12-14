(** * One iteration of a same-index fused loop.
    Iteration [k] of the fused body runs the producer's renamed body, the
    store of the intermediate when it is kept, and the consumer's renamed body
    with its load of the intermediate replaced by the producer's value. Given
    the producer's iteration [k], the consumer's iteration [k] (after the whole
    producer) and the fused iteration [k], the allocation invariant is kept. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR StaticStructured RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence LaunchContext.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame ScopedStructuredRenaming.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.memory Require Import RankOneAccess.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexTransport SameIndexLoop.
Import ListNotations.

Definition store_region view value index (instructions:list structured_instruction) :=
 fold_right RegionDo (RegionDo (StoreInstruction view value [index]) (RegionEnd YieldExit [])) instructions.
Definition flat_region prefix lower upper step induction body :=
 fold_right RegionDo (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) (RegionEnd ReturnExit [])) prefix.
Definition keep_store (keep:bool) view value index :=
 if keep then [StoreInstruction view value [index]] else [].

(** The allocation invariant after [k] iterations of the producer ([mA]),
    the consumer ([mB], started from [MB0]) and the fused loop ([mF]). *)
Definition fusion_invariant (keep:bool) aT aU (M0 MB0 mA mB mF:byte_memory) : Prop :=
 (forall id,id<>aT -> allocation_agree mA M0 id) /\ (forall id,id<>aU -> allocation_agree mB MB0 id) /\
 (forall id,id<>aT -> id<>aU -> allocation_agree mF M0 id) /\ allocation_agree mF mB aU /\
 (keep=true -> allocation_agree mF mA aT).

(** Every load of [instructions] reads a view bound in [env] outside [aT] and [aU]. *)
Definition loads_outside (instructions:list structured_instruction) (env:runtime_environment) aT aU : Prop :=
 forall view,In view (fusion_load_views instructions) -> exists binding layout,env view=Some binding /\
   runtime_view_layout binding=Some layout /\ view_allocation layout<>aT /\ view_allocation layout<>aU.

Lemma loads_outside_agree : forall instructions env local aT aU M0 m n,
 existing_bindings_preserved env local -> loads_outside instructions env aT aU ->
 (forall id,id<>aT -> id<>aU -> allocation_agree m M0 id) -> (forall id,id<>aT -> id<>aU -> allocation_agree n M0 id) ->
 loads_agree instructions local m n.
Proof.
 intros instructions env local aT aU M0 m n Preserved Outside Left Right view Member.
 destruct(Outside view Member)as[binding[layout[Bound[Layout[NotT NotU]]]]].
 exists binding,layout;split;[apply Preserved;exact Bound|split;[exact Layout|]].
 eapply allocation_agree_trans;[apply Left;assumption|apply allocation_agree_sym;apply Right;assumption].
Qed.


(** Loads outside the intermediate and the output, or (when [allowed]) of the body's own output view at its own index. *)
Definition loads_outside_self (allowed:bool) (instructions:list structured_instruction) (env:runtime_environment) aT aU self index
  : Prop :=
 forall result view indices,In (LoadInstruction result view indices) instructions -> exists binding layout,env view=Some binding /\
   runtime_view_layout binding=Some layout /\
   ((view_allocation layout<>aT /\ view_allocation layout<>aU) \/ (allowed=true /\ view=self /\ indices=[index])).
Lemma loads_outside_self_app : forall allowed first second env aT aU self index,
 loads_outside_self allowed (first++second) env aT aU self index ->
 loads_outside_self allowed first env aT aU self index /\ loads_outside_self allowed second env aT aU self index.
Proof.
 intros allowed first second env aT aU self index H;split;intros result view indices Member;apply(H result view indices);
 apply in_or_app;[left|right];exact Member.
Qed.
Lemma loads_outside_self_agree : forall iw allowed instructions env local aT aU M0 m n self index args sbinding slayout,
 existing_bindings_preserved env local -> loads_outside_self allowed instructions env aT aU self index ->
 (forall id,id<>aT -> id<>aU -> allocation_agree m M0 id) -> (forall id,id<>aT -> id<>aU -> allocation_agree n M0 id) ->
 (allowed=true -> env self=Some sbinding /\ runtime_view_layout sbinding=Some slayout /\
   lookup_scalars local [index]=Returned args /\ index_view_agree iw slayout args m n) ->
 loads_agree_self iw instructions local m n self index args.
Proof.
 intros iw allowed instructions env local aT aU M0 m n self index args sbinding slayout Preserved Outside Left Right Self
   result view indices Member.
 destruct(Outside result view indices Member)as[binding[layout[Bound[Layout[[NotT NotU]|[Allowed[View Indices]]]]]]].
 - exists binding,layout;split;[apply Preserved;exact Bound|];split;[exact Layout|left].
   eapply allocation_agree_trans;[apply Left;assumption|apply allocation_agree_sym;apply Right;assumption].
 - destruct(Self Allowed)as[SBound[SLayout[Lookup Index]]];subst view.
   rewrite SBound in Bound;injection Bound as <-;rewrite SLayout in Layout;injection Layout as <-.
   exists sbinding,slayout;split;[apply Preserved;exact SBound|];split;[exact SLayout|right].
   split;[reflexivity|];split;[exact Indices|];split;[exact Lookup|exact Index].
Qed.
Lemma index_view_agree_eq_right : forall iw view args m n p,
 index_view_agree iw view args m n -> p (view_allocation view)=n (view_allocation view) -> index_view_agree iw view args m p.
Proof. intros iw view args m n p[a[b[Ea[Eb[H C]]]]]E;exists a,b;rewrite E;auto. Qed.


Lemma loads_outside_self_preserved : forall allowed instructions env local aT aU self index,
 existing_bindings_preserved env local -> loads_outside_self allowed instructions env aT aU self index ->
 loads_outside_self allowed instructions local aT aU self index.
Proof.
 intros allowed instructions env local aT aU self index Preserved Outside result view indices Member.
 destruct(Outside result view indices Member)as[binding[layout[Bound Rest]]];exists binding,layout;split;
 [apply Preserved;exact Bound|exact Rest].
Qed.

Section Iteration.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Context : check_execution_context iw context=Returned tt.
Variables (keep:bool) (sigma rho:nat->nat).
Variables (topA topB:list nat) (bodyA preB postB FA FP FQ:list structured_instruction).
Variables (TA vA iA xB TB UB uB iB:nat).
Definition fusion_supportA := iA::topA++fusion_result_ids bodyA.
Definition fusion_supportB := iB::topB++fusion_result_ids preB++fusion_result_ids postB.
Hypothesis PrimitiveA : forallb fusion_primitiveb bodyA=true.
Hypothesis PrimitivePre : forallb fusion_primitiveb preB=true.
Hypothesis PrimitivePost : forallb fusion_primitiveb postB=true.
Hypothesis RenamedA : renamed_primitives (fun id=>In id fusion_supportA) sigma bodyA FA.
Hypothesis RenamedPre : renamed_primitives (fun id=>In id fusion_supportB) rho preB FP.
Hypothesis RenamedPost : renamed_primitives (fun id=>In id (xB::fusion_supportB)) rho postB FQ.
Hypothesis InjectiveA : scoped_renaming_injective (fun id=>In id fusion_supportA) sigma.
Hypothesis InjectiveB : scoped_renaming_injective (fun id=>In id (xB::fusion_supportB)) rho.
Hypothesis LoadFresh : ~In xB fusion_supportB.
Hypothesis StoredA : In TA topA.
Hypothesis ValueA : In vA fusion_supportA.
Hypothesis IntermediateB : In TB topB.
Hypothesis OutputB : In UB topB.
Hypothesis OutputValue : In uB (xB::fusion_supportB).
Hypothesis LinkIndex : rho iB=sigma iA.
Hypothesis LinkValue : rho xB=sigma vA.

Let regionA := store_region TA vA iA bodyA.
Let regionB := store_region UB uB iB (preB++[LoadInstruction xB TB [iB]]++postB).
Let regionF := store_region (rho UB) (rho uB) (sigma iA) (FA++keep_store keep (sigma TA) (sigma vA) (sigma iA)++FP++FQ).

Lemma bind_fresh_lookup_scalar_index : forall env id iv local,
 bind_fresh env id (ScalarBinding (make_bits iw Index iv))=Returned local ->
 forall later,existing_bindings_preserved local later -> lookup_scalars later [id]=Returned [make_bits iw Index iv].
Proof.
 intros env id iv local Bind later Preserved;destruct(bind_fresh_shape _ _ _ _ Bind)as[_[Here _]].
 cbn[lookup_scalars];rewrite(Preserved _ _ Here);reflexivity.
Qed.

Theorem fused_iteration : forall EA EB EF iv fuelA fuelB fuelF M0 MB0 mA mA' mB mB' mF mF' bT dT bU dU,
 (forall id,In id topA -> EA id<>None /\ EA id=EF (sigma id)) ->
 (forall id,In id topB -> EB id<>None /\ EB id=EF (rho id)) ->
 EA TA=Some bT -> EB TB=Some bT -> runtime_view_layout bT=Some dT ->
 EB UB=Some bU -> runtime_view_layout bU=Some dU -> view_allocation dT<>view_allocation dU ->
 loads_outside bodyA EA (view_allocation dT) (view_allocation dU) ->
 loads_outside (preB++postB) EB (view_allocation dT) (view_allocation dU) ->
 (forall id,id<>view_allocation dT -> allocation_agree MB0 M0 id) ->
 fusion_invariant keep (view_allocation dT) (view_allocation dU) M0 MB0 mA mB mF ->
 flat_loop_body iw (eval_region_in_context fuelA iw cfg context) EA iA regionA iv [] mA=Returned ([],mA') ->
 flat_loop_body iw (eval_region_in_context fuelB iw cfg context) EB iB regionB iv [] mB=Returned ([],mB') ->
 flat_loop_body iw (eval_region_in_context fuelF iw cfg context) EF (sigma iA) regionF iv [] mF=Returned ([],mF') ->
 index_cells_agree iw dT [make_bits iw Index iv] mA' mB ->
 fusion_invariant keep (view_allocation dT) (view_allocation dU) M0 MB0 mA' mB' mF' /\
 (exists stored,eval_runtime_memref_store iw cfg (execution_access_context context) mA bT [make_bits iw Index iv] stored=Returned mA').
Proof.
 intros EA EB EF iv fuelA fuelB fuelF M0 MB0 mA mA' mB mB' mF mF' bT dT bU dU
   TopA TopB BoundTA BoundTB LayoutT BoundUB LayoutU DistinctTU LoadsA LoadsB Global
   [InvA[InvB[InvF1[InvF2 InvF3]]]] RunA RunB RunF Cells.
 set(aT:=view_allocation dT)in *;set(aU:=view_allocation dU)in *.
 (* the producer's iteration *)
 destruct(flat_loop_body_returned _ _ _ _ _ _ _ _ RunA)as[EAi[BindA BodyA]].
 destruct(store_tail_returned _ _ _ _ _ _ _ _ _ _ _ _ Context BodyA)
   as[rA[EA1[mA1[bT'[val[argsA[PrefA[ViewA[ValA[IdxA StoreA]]]]]]]]]].
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimitiveA PrefA)as MemA;subst mA1.
 destruct(bind_fresh_shape _ _ _ _ BindA)as[FreeA[HereA OtherA]].
 pose proof(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA)as PresA.
 assert(EA1T:EA1 TA=Some bT).
 { apply PresA;rewrite OtherA;[exact BoundTA|intro E;subst;rewrite BoundTA in FreeA;discriminate]. }
 rewrite(lookup_runtime_view_layout _ _ _ _ EA1T LayoutT)in ViewA;injection ViewA as <-.
 rewrite(bind_fresh_lookup_scalar_index _ _ _ _ BindA _ PresA)in IdxA;injection IdxA as <-.
 pose proof(lookup_binding_some _ _ _ ValA)as EA1v.
 (* the fused iteration *)
 destruct(flat_loop_body_returned _ _ _ _ _ _ _ _ RunF)as[EFi[BindF BodyF]].
 destruct(store_tail_returned _ _ _ _ _ _ _ _ _ _ _ _ Context BodyF)
   as[rF[EF4[mF4[bU'[u[argsF[PrefF[ViewF[ValF[IdxF StoreF]]]]]]]]]].
 destruct(prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PrefF)as[r1[EF1[mF1[PFA PRest]]]].
 destruct(prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PRest)as[r2[EF2[mF2[PK PRest2]]]].
 destruct(prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PRest2)as[r3[EF3[mF3[PFP PFQ]]]].
 destruct(bind_fresh_shape _ _ _ _ BindF)as[FreeF[HereF OtherF]].
 pose proof(renamed_primitives_primitive _ _ _ _ RenamedA)as PrimFA;rewrite PrimitiveA in PrimFA;symmetry in PrimFA.
 pose proof(renamed_primitives_primitive _ _ _ _ RenamedPre)as PrimFP;rewrite PrimitivePre in PrimFP;symmetry in PrimFP.
 pose proof(renamed_primitives_primitive _ _ _ _ RenamedPost)as PrimFQ;rewrite PrimitivePost in PrimFQ;symmetry in PrimFQ.
 (* the producer's relation at the start of the iteration *)
 assert(StartA:scoped_renamed_environment(fun id=>In id fusion_supportA)sigma EAi EFi).
 { intros id Member.
   destruct(in_dec Nat.eq_dec id(fusion_result_ids bodyA))as[Result|NotResult].
   - rewrite(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimitiveA PrefA Result).
     symmetry;eapply(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimFA PFA).
     rewrite(renamed_primitives_results _ _ _ _ RenamedA);apply in_map;exact Result.
   - destruct(Nat.eq_dec id iA)as[->|NotIndex];[rewrite HereA,HereF;reflexivity|].
     assert(Top:In id topA).
     { destruct Member as[E|Member];[congruence|];apply in_app_or in Member as[Top|Res];[exact Top|contradiction]. }
     destruct(TopA id Top)as[Present Same].
     rewrite OtherA by exact NotIndex;rewrite OtherF;[exact Same|].
     intro E;apply NotIndex;apply InjectiveA;[exact Member|left;reflexivity|exact E]. }
 destruct(primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ mA mF _ _ _ _ _ _ Context PrimitiveA RenamedA InjectiveA StartA
   ltac:(eapply loads_outside_agree;[|exact LoadsA|exact (fun id A B=>InvA id A)|exact InvF1];
     intros id value Bound;rewrite OtherA;[exact Bound|intro E;subst;rewrite Bound in FreeA;discriminate])
   PrefA PFA)as[_[MemF1 RelA]].
 subst mF1.
 pose proof(prefix_preserves _ _ _ _ _ _ _ _ _ _ PFA)as PresF1.
 assert(ValF1:EF1(sigma vA)=Some val) by (rewrite<-(RelA vA ValueA);exact EA1v).
 (* the kept or dropped store of the intermediate *)
 assert(Kept:EF2=EF1 /\ (forall id,id<>aT -> mF2 id=mF id) /\ (keep=true -> allocation_agree mA' mF2 aT)).
 { destruct keep;cbn[keep_store]in PK.
   - cbn[eval_instruction_prefix]in PK;rewrite Context in PK;cbn[bind_execution]in PK;destruct r1 as[|r1];[discriminate|].
     unfold eval_instruction_in_context in PK;rewrite Context in PK;cbn[bind_execution]in PK.
     rewrite(scoped_lookup_view _ _ _ _ _ RelA ltac:(right;apply in_or_app;left;exact StoredA))in PK.
     rewrite(scoped_lookup_binding _ _ _ _ _ RelA ValueA)in PK.
     change[sigma iA]with(map sigma[iA])in PK.
     rewrite(scoped_lookup_scalars _ _ _ _ _ RelA ltac:(constructor;[left;reflexivity|constructor]))in PK.
     rewrite(lookup_runtime_view_layout _ _ _ _ EA1T LayoutT),ValA,(bind_fresh_lookup_scalar_index _ _ _ _ BindA _ PresA)in PK.
     cbn[bind_execution]in PK.
     destruct(runtime_store_agree _ _ _ mA mF _ _ _ _ _ LayoutT(allocation_agree_sym _ _ _ (InvF3 eq_refl))StoreA)
       as[other[Other Agree]].
     rewrite Other in PK;cbn in PK;injection PK as _ <- <-.
     split;[reflexivity|];split;[|intros _;exact Agree].
     intros id Different;eapply runtime_store_other;[exact LayoutT|exact Other|exact Different].
   - cbn in PK;injection PK as _ <- <-;split;[reflexivity|];split;[reflexivity|discriminate]. }
 destruct Kept as[EF21[FrameK KeepT]];subst EF2.
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimFP PFP)as MemF3;subst mF3.
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimFQ PFQ)as MemF4;subst mF4.
 (* the consumer's iteration *)
 destruct(flat_loop_body_returned _ _ _ _ _ _ _ _ RunB)as[EBi[BindB BodyB]].
 destruct(store_tail_returned _ _ _ _ _ _ _ _ _ _ _ _ Context BodyB)
   as[rB[EB3[mB3[bU''[u'[argsB[PrefB[ViewB[ValB[IdxB StoreB]]]]]]]]]].
 assert(PrimB:forallb fusion_primitiveb(preB++[LoadInstruction xB TB[iB]]++postB)=true).
 { rewrite !forallb_app,PrimitivePre,PrimitivePost;reflexivity. }
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimB PrefB)as MemB3;subst mB3.
 destruct(prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PrefB)as[s1[EB1[mB1[PPre PRestB]]]].
 destruct(prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PRestB)as[s2[EB2[mB2[PLoad PPost]]]].
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimitivePre PPre)as MemB1;subst mB1.
 destruct(bind_fresh_shape _ _ _ _ BindB)as[FreeB[HereB OtherB]].
 assert(PreservedB:existing_bindings_preserved EB EBi).
 { intros id value Bound;rewrite OtherB;[exact Bound|intro E;subst;rewrite Bound in FreeB;discriminate]. }
 assert(PreservedF:existing_bindings_preserved EF EF1).
 { intros id value Bound;apply PresF1;rewrite OtherF;[exact Bound|intro E;subst;rewrite Bound in FreeF;discriminate]. }
 assert(StartB:scoped_renamed_environment(fun id=>In id fusion_supportB)rho EBi EF1).
 { intros id Member.
   destruct(in_dec Nat.eq_dec id(fusion_result_ids preB++fusion_result_ids postB))as[Result|NotResult].
   - rewrite(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimB PrefB)
       by(unfold fusion_result_ids;rewrite !flat_map_app;apply in_app_or in Result as[R|R];apply in_or_app;[left;exact R|right;
          apply in_or_app;right;exact R]).
     assert(PrimFPQ:forallb fusion_primitiveb(FP++FQ)=true) by(rewrite forallb_app,PrimFP,PrimFQ;reflexivity).
     symmetry;eapply(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimFPQ PRest2).
     unfold fusion_result_ids;rewrite flat_map_app;fold(fusion_result_ids FP);fold(fusion_result_ids FQ).
     rewrite(renamed_primitives_results _ _ _ _ RenamedPre),(renamed_primitives_results _ _ _ _ RenamedPost),<-map_app.
     apply in_map;exact Result.
   - destruct(Nat.eq_dec id iB)as[->|NotIndex].
     + rewrite HereB,LinkIndex;apply PresF1 in HereF;rewrite HereF;reflexivity.
     + assert(Top:In id topB).
       { destruct Member as[E|Member];[congruence|];apply in_app_or in Member as[Top|Res];[exact Top|contradiction]. }
       destruct(TopB id Top)as[Present Same].
       rewrite OtherB by exact NotIndex;rewrite Same.
       destruct(EF(rho id))as[value|]eqn:Bound.
       * rewrite(PreservedF _ _ Bound);reflexivity.
       * exfalso;apply Present;rewrite Same;first[exact Bound|reflexivity]. }
 assert(InvF2':forall id,id<>aT -> id<>aU -> allocation_agree mF2 M0 id).
 { intros id A B;eapply allocation_agree_trans;[apply allocation_agree_eq;apply FrameK;exact A|apply InvF1;assumption]. }
 assert(LoadsPre:loads_agree preB EBi mB mF2).
 { eapply loads_outside_agree;[exact PreservedB| |
     intros id A B;eapply allocation_agree_trans;[apply InvB;exact B|apply Global;exact A]|exact InvF2'].
   intros view Member;apply LoadsB;unfold fusion_load_views in *;rewrite flat_map_app;apply in_or_app;left;exact Member. }
 assert(SubB:forall id,In id fusion_supportB -> In id(xB::fusion_supportB)) by(intros;right;assumption).
 destruct(primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ mB mF2 _ _ _ _ _ _ Context PrimitivePre RenamedPre
   (scoped_renaming_injective_subset _ _ _ SubB InjectiveB)StartB LoadsPre PPre PFP)
   as[_[_ RelB1]].
 (* the load of the intermediate returns the producer's value *)
 cbn[eval_instruction_prefix]in PLoad;rewrite Context in PLoad;cbn[bind_execution]in PLoad;destruct s1 as[|s1];[discriminate|].
 unfold eval_instruction_in_context in PLoad;rewrite Context in PLoad;cbn[bind_execution]in PLoad.
 pose proof(prefix_preserves _ _ _ _ _ _ _ _ _ _ PPre)as PresB1.
 assert(EB1T:EB1 TB=Some bT) by(apply PresB1,PreservedB;exact BoundTB).
 rewrite(lookup_runtime_view_layout _ _ _ _ EB1T LayoutT),(bind_fresh_lookup_scalar_index _ _ _ _ BindB _ PresB1)in PLoad.
 cbn[bind_execution]in PLoad.
 destruct(eval_runtime_memref_load iw cfg(execution_access_context context)mB bT[make_bits iw Index iv])
   as[loaded|r| |r|r]eqn:Load;cbn[bind_execution]in PLoad;try discriminate.
 pose proof(runtime_store_load_roundtrip _ _ _ _ _ _ _ _ _ _ _ LayoutT StoreA Cells Load)as Loaded;subst loaded.
 destruct(bind_fresh EB1 xB val)as[EBx|r| |r|r]eqn:BindX;cbn[bind_execution]in PLoad;try discriminate.
 cbn in PLoad;injection PLoad as _ <- <-.
 destruct(bind_fresh_shape _ _ _ _ BindX)as[_[HereX OtherX]].
 assert(RelB2:scoped_renamed_environment(fun id=>In id(xB::fusion_supportB))rho EBx EF3).
 { intros id[<-|Member].
   - rewrite HereX,LinkValue;symmetry;apply(prefix_preserves _ _ _ _ _ _ _ _ _ _ PFP);exact ValF1.
   - rewrite OtherX;[exact(RelB1 id Member)|intro E;subst;contradiction]. }
 assert(LoadsPost:loads_agree postB EBx mB mF2).
 { eapply loads_outside_agree;[| |
     intros id A B;eapply allocation_agree_trans;[apply InvB;exact B|apply Global;exact A]|exact InvF2'].
   - intros id value Bound;rewrite OtherX;[apply PresB1,PreservedB;exact Bound|].
     intro E;subst;apply PreservedB,PresB1 in Bound;destruct(bind_fresh_shape _ _ _ _ BindX)as[Free _];
     rewrite Bound in Free;discriminate.
   - intros view Member;apply LoadsB;unfold fusion_load_views in *;rewrite flat_map_app;apply in_or_app;right;exact Member. }
 destruct(primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ mB mF2 _ _ _ _ _ _ Context PrimitivePost RenamedPost InjectiveB RelB2
   LoadsPost PPost PFQ)as[_[_ RelB3]].
 (* the output stores *)
 pose proof(prefix_preserves _ _ _ _ _ _ _ _ _ _ PPost)as PresB3.
 assert(EB3U:EB3 UB=Some bU).
 { apply PresB3;rewrite OtherX;[apply PresB1,PreservedB;exact BoundUB|].
   intro E;subst;apply PreservedB,PresB1 in BoundUB;destruct(bind_fresh_shape _ _ _ _ BindX)as[Free _];
   rewrite BoundUB in Free;discriminate. }
 rewrite(lookup_runtime_view_layout _ _ _ _ EB3U LayoutU)in ViewB;injection ViewB as <-.
 assert(PresBx:existing_bindings_preserved EBi EB3).
 { intros id value Bound;apply PresB3;rewrite OtherX;[apply PresB1;exact Bound|].
   intro E;subst;apply PresB1 in Bound;destruct(bind_fresh_shape _ _ _ _ BindX)as[Free _];rewrite Bound in Free;discriminate. }
 rewrite(bind_fresh_lookup_scalar_index _ _ _ _ BindB _ PresBx)in IdxB;injection IdxB as <-.
 rewrite(scoped_lookup_view _ _ _ _ _ RelB3 ltac:(right;right;apply in_or_app;left;exact OutputB))in ViewF.
 rewrite(lookup_runtime_view_layout _ _ _ _ EB3U LayoutU)in ViewF;injection ViewF as <-.
 rewrite(scoped_lookup_binding _ _ _ _ _ RelB3 OutputValue),ValB in ValF;injection ValF as <-.
 rewrite<-LinkIndex in IdxF;change[rho iB]with(map rho[iB])in IdxF.
 rewrite(scoped_lookup_scalars _ _ _ _ _ RelB3 ltac:(constructor;[right;left;reflexivity|constructor]))in IdxF.
 rewrite(bind_fresh_lookup_scalar_index _ _ _ _ BindB _ PresBx)in IdxF;injection IdxF as <-.
 assert(AgreeU:allocation_agree mB mF2 aU).
 { eapply allocation_agree_trans;[apply allocation_agree_sym;exact InvF2|].
   apply allocation_agree_eq;symmetry;apply FrameK;intro E;apply DistinctTU;symmetry;exact E. }
 destruct(runtime_store_agree _ _ _ _ _ _ _ _ _ _ LayoutU AgreeU StoreB)as[other[Other AgreeU']].
 rewrite StoreF in Other;injection Other as <-.
 split;[|exists val;exact StoreA].
 split;[|split;[|split;[|split]]].
 - intros id Different;eapply allocation_agree_trans;
   [apply allocation_agree_eq;exact(runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutT StoreA Different)|apply InvA;exact Different].
 - intros id Different;eapply allocation_agree_trans;
   [apply allocation_agree_eq;exact(runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutU StoreB Different)|apply InvB;exact Different].
 - intros id NotT NotU;eapply allocation_agree_trans;
   [apply allocation_agree_eq;exact(runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutU StoreF NotU)|apply InvF2';assumption].
 - apply allocation_agree_sym;exact AgreeU'.
 - intros Keep;eapply allocation_agree_trans;
   [apply allocation_agree_eq;exact(runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutU StoreF DistinctTU)|].
   apply allocation_agree_sym;apply KeepT;exact Keep.
Qed.

Theorem fused_iteration_core : forall EA EB EF iv fuelA fuelB fuelF M0 MB0 mA mA' mB mB' mF mF' bT dT bU dU,
 (forall id,In id topA -> EA id<>None /\ EA id=EF (sigma id)) ->
 (forall id,In id topB -> EB id<>None /\ EB id=EF (rho id)) ->
 EA TA=Some bT -> EB TB=Some bT -> runtime_view_layout bT=Some dT ->
 EB UB=Some bU -> runtime_view_layout bU=Some dU ->
 loads_outside bodyA EA (view_allocation dT) (view_allocation dU) ->
 loads_outside (preB++postB) EB (view_allocation dT) (view_allocation dU) ->
 (forall id,id<>view_allocation dT -> allocation_agree MB0 M0 id) ->
 (forall id,id<>view_allocation dT -> allocation_agree mA M0 id) ->
 (forall id,id<>view_allocation dT -> id<>view_allocation dU -> allocation_agree mB MB0 id) ->
 (forall id,id<>view_allocation dT -> id<>view_allocation dU -> allocation_agree mF M0 id) ->
 (keep=true -> allocation_agree mF mA (view_allocation dT)) ->
 flat_loop_body iw (eval_region_in_context fuelA iw cfg context) EA iA regionA iv [] mA=Returned ([],mA') ->
 flat_loop_body iw (eval_region_in_context fuelB iw cfg context) EB iB regionB iv [] mB=Returned ([],mB') ->
 flat_loop_body iw (eval_region_in_context fuelF iw cfg context) EF (sigma iA) regionF iv [] mF=Returned ([],mF') ->
 index_cells_agree iw dT [make_bits iw Index iv] mA' mB ->
 exists stored u mF2,
   eval_runtime_memref_store iw cfg (execution_access_context context) mA bT [make_bits iw Index iv] stored=Returned mA' /\
   eval_runtime_memref_store iw cfg (execution_access_context context) mB bU [make_bits iw Index iv] u=Returned mB' /\
   eval_runtime_memref_store iw cfg (execution_access_context context) mF2 bU [make_bits iw Index iv] u=Returned mF' /\
   (forall id,id<>view_allocation dT -> mF2 id=mF id) /\ (keep=true -> allocation_agree mA' mF2 (view_allocation dT)) /\
   (keep=false -> mF2=mF).
Proof.
 intros EA EB EF iv fuelA fuelB fuelF M0 MB0 mA mA' mB mB' mF mF' bT dT bU dU
   TopA TopB BoundTA BoundTB LayoutT BoundUB LayoutU LoadsA LoadsB Global
   InvA InvB InvF1 InvF3 RunA RunB RunF Cells.
 set(aT:=view_allocation dT)in *;set(aU:=view_allocation dU)in *.
 (* the producer's iteration *)
 destruct(flat_loop_body_returned _ _ _ _ _ _ _ _ RunA)as[EAi[BindA BodyA]].
 destruct(store_tail_returned _ _ _ _ _ _ _ _ _ _ _ _ Context BodyA)
   as[rA[EA1[mA1[bT'[val[argsA[PrefA[ViewA[ValA[IdxA StoreA]]]]]]]]]].
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimitiveA PrefA)as MemA;subst mA1.
 destruct(bind_fresh_shape _ _ _ _ BindA)as[FreeA[HereA OtherA]].
 pose proof(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA)as PresA.
 assert(EA1T:EA1 TA=Some bT).
 { apply PresA;rewrite OtherA;[exact BoundTA|intro E;subst;rewrite BoundTA in FreeA;discriminate]. }
 rewrite(lookup_runtime_view_layout _ _ _ _ EA1T LayoutT)in ViewA;injection ViewA as <-.
 rewrite(bind_fresh_lookup_scalar_index _ _ _ _ BindA _ PresA)in IdxA;injection IdxA as <-.
 pose proof(lookup_binding_some _ _ _ ValA)as EA1v.
 (* the fused iteration *)
 destruct(flat_loop_body_returned _ _ _ _ _ _ _ _ RunF)as[EFi[BindF BodyF]].
 destruct(store_tail_returned _ _ _ _ _ _ _ _ _ _ _ _ Context BodyF)
   as[rF[EF4[mF4[bU'[u[argsF[PrefF[ViewF[ValF[IdxF StoreF]]]]]]]]]].
 destruct(prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PrefF)as[r1[EF1[mF1[PFA PRest]]]].
 destruct(prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PRest)as[r2[EF2[mF2[PK PRest2]]]].
 destruct(prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PRest2)as[r3[EF3[mF3[PFP PFQ]]]].
 destruct(bind_fresh_shape _ _ _ _ BindF)as[FreeF[HereF OtherF]].
 pose proof(renamed_primitives_primitive _ _ _ _ RenamedA)as PrimFA;rewrite PrimitiveA in PrimFA;symmetry in PrimFA.
 pose proof(renamed_primitives_primitive _ _ _ _ RenamedPre)as PrimFP;rewrite PrimitivePre in PrimFP;symmetry in PrimFP.
 pose proof(renamed_primitives_primitive _ _ _ _ RenamedPost)as PrimFQ;rewrite PrimitivePost in PrimFQ;symmetry in PrimFQ.
 (* the producer's relation at the start of the iteration *)
 assert(StartA:scoped_renamed_environment(fun id=>In id fusion_supportA)sigma EAi EFi).
 { intros id Member.
   destruct(in_dec Nat.eq_dec id(fusion_result_ids bodyA))as[Result|NotResult].
   - rewrite(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimitiveA PrefA Result).
     symmetry;eapply(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimFA PFA).
     rewrite(renamed_primitives_results _ _ _ _ RenamedA);apply in_map;exact Result.
   - destruct(Nat.eq_dec id iA)as[->|NotIndex];[rewrite HereA,HereF;reflexivity|].
     assert(Top:In id topA).
     { destruct Member as[E|Member];[congruence|];apply in_app_or in Member as[Top|Res];[exact Top|contradiction]. }
     destruct(TopA id Top)as[Present Same].
     rewrite OtherA by exact NotIndex;rewrite OtherF;[exact Same|].
     intro E;apply NotIndex;apply InjectiveA;[exact Member|left;reflexivity|exact E]. }
 destruct(primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ mA mF _ _ _ _ _ _ Context PrimitiveA RenamedA InjectiveA StartA
   ltac:(eapply loads_outside_agree;[|exact LoadsA|exact (fun id A B=>InvA id A)|exact InvF1];
     intros id value Bound;rewrite OtherA;[exact Bound|intro E;subst;rewrite Bound in FreeA;discriminate])
   PrefA PFA)as[_[MemF1 RelA]].
 subst mF1.
 pose proof(prefix_preserves _ _ _ _ _ _ _ _ _ _ PFA)as PresF1.
 assert(ValF1:EF1(sigma vA)=Some val) by (rewrite<-(RelA vA ValueA);exact EA1v).
 (* the kept or dropped store of the intermediate *)
 assert(Kept:EF2=EF1 /\ (forall id,id<>aT -> mF2 id=mF id) /\ (keep=true -> allocation_agree mA' mF2 aT) /\ (keep=false -> mF2=mF)).
 { destruct keep;cbn[keep_store]in PK.
   - cbn[eval_instruction_prefix]in PK;rewrite Context in PK;cbn[bind_execution]in PK;destruct r1 as[|r1];[discriminate|].
     unfold eval_instruction_in_context in PK;rewrite Context in PK;cbn[bind_execution]in PK.
     rewrite(scoped_lookup_view _ _ _ _ _ RelA ltac:(right;apply in_or_app;left;exact StoredA))in PK.
     rewrite(scoped_lookup_binding _ _ _ _ _ RelA ValueA)in PK.
     change[sigma iA]with(map sigma[iA])in PK.
     rewrite(scoped_lookup_scalars _ _ _ _ _ RelA ltac:(constructor;[left;reflexivity|constructor]))in PK.
     rewrite(lookup_runtime_view_layout _ _ _ _ EA1T LayoutT),ValA,(bind_fresh_lookup_scalar_index _ _ _ _ BindA _ PresA)in PK.
     cbn[bind_execution]in PK.
     destruct(runtime_store_agree _ _ _ mA mF _ _ _ _ _ LayoutT(allocation_agree_sym _ _ _ (InvF3 eq_refl))StoreA)
       as[other[Other Agree]].
     rewrite Other in PK;cbn in PK;injection PK as _ <- <-.
     split;[reflexivity|];split;[|split;[intros _;exact Agree|discriminate]].
     intros id Different;eapply runtime_store_other;[exact LayoutT|exact Other|exact Different].
   - cbn in PK;injection PK as _ <- <-;split;[reflexivity|];split;[reflexivity|split;[discriminate|reflexivity]]. }
 destruct Kept as[EF21[FrameK[KeepT DropT]]];subst EF2.
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimFP PFP)as MemF3;subst mF3.
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimFQ PFQ)as MemF4;subst mF4.
 (* the consumer's iteration *)
 destruct(flat_loop_body_returned _ _ _ _ _ _ _ _ RunB)as[EBi[BindB BodyB]].
 destruct(store_tail_returned _ _ _ _ _ _ _ _ _ _ _ _ Context BodyB)
   as[rB[EB3[mB3[bU''[u'[argsB[PrefB[ViewB[ValB[IdxB StoreB]]]]]]]]]].
 assert(PrimB:forallb fusion_primitiveb(preB++[LoadInstruction xB TB[iB]]++postB)=true).
 { rewrite !forallb_app,PrimitivePre,PrimitivePost;reflexivity. }
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimB PrefB)as MemB3;subst mB3.
 destruct(prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PrefB)as[s1[EB1[mB1[PPre PRestB]]]].
 destruct(prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PRestB)as[s2[EB2[mB2[PLoad PPost]]]].
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimitivePre PPre)as MemB1;subst mB1.
 destruct(bind_fresh_shape _ _ _ _ BindB)as[FreeB[HereB OtherB]].
 assert(PreservedB:existing_bindings_preserved EB EBi).
 { intros id value Bound;rewrite OtherB;[exact Bound|intro E;subst;rewrite Bound in FreeB;discriminate]. }
 assert(PreservedF:existing_bindings_preserved EF EF1).
 { intros id value Bound;apply PresF1;rewrite OtherF;[exact Bound|intro E;subst;rewrite Bound in FreeF;discriminate]. }
 assert(StartB:scoped_renamed_environment(fun id=>In id fusion_supportB)rho EBi EF1).
 { intros id Member.
   destruct(in_dec Nat.eq_dec id(fusion_result_ids preB++fusion_result_ids postB))as[Result|NotResult].
   - rewrite(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimB PrefB)
       by(unfold fusion_result_ids;rewrite !flat_map_app;apply in_app_or in Result as[R|R];apply in_or_app;[left;exact R|right;
          apply in_or_app;right;exact R]).
     assert(PrimFPQ:forallb fusion_primitiveb(FP++FQ)=true) by(rewrite forallb_app,PrimFP,PrimFQ;reflexivity).
     symmetry;eapply(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimFPQ PRest2).
     unfold fusion_result_ids;rewrite flat_map_app;fold(fusion_result_ids FP);fold(fusion_result_ids FQ).
     rewrite(renamed_primitives_results _ _ _ _ RenamedPre),(renamed_primitives_results _ _ _ _ RenamedPost),<-map_app.
     apply in_map;exact Result.
   - destruct(Nat.eq_dec id iB)as[->|NotIndex].
     + rewrite HereB,LinkIndex;apply PresF1 in HereF;rewrite HereF;reflexivity.
     + assert(Top:In id topB).
       { destruct Member as[E|Member];[congruence|];apply in_app_or in Member as[Top|Res];[exact Top|contradiction]. }
       destruct(TopB id Top)as[Present Same].
       rewrite OtherB by exact NotIndex;rewrite Same.
       destruct(EF(rho id))as[value|]eqn:Bound.
       * rewrite(PreservedF _ _ Bound);reflexivity.
       * exfalso;apply Present;rewrite Same;first[exact Bound|reflexivity]. }
 assert(InvF2':forall id,id<>aT -> id<>aU -> allocation_agree mF2 M0 id).
 { intros id A B;eapply allocation_agree_trans;[apply allocation_agree_eq;apply FrameK;exact A|apply InvF1;assumption]. }
 assert(LoadsPre:loads_agree preB EBi mB mF2).
 { eapply loads_outside_agree;[exact PreservedB| |
     intros id A B;eapply allocation_agree_trans;[exact(InvB id A B)|apply Global;exact A]|exact InvF2'].
   intros view Member;apply LoadsB;unfold fusion_load_views in *;rewrite flat_map_app;apply in_or_app;left;exact Member. }
 assert(SubB:forall id,In id fusion_supportB -> In id(xB::fusion_supportB)) by(intros;right;assumption).
 destruct(primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ mB mF2 _ _ _ _ _ _ Context PrimitivePre RenamedPre
   (scoped_renaming_injective_subset _ _ _ SubB InjectiveB)StartB LoadsPre PPre PFP)
   as[_[_ RelB1]].
 (* the load of the intermediate returns the producer's value *)
 cbn[eval_instruction_prefix]in PLoad;rewrite Context in PLoad;cbn[bind_execution]in PLoad;destruct s1 as[|s1];[discriminate|].
 unfold eval_instruction_in_context in PLoad;rewrite Context in PLoad;cbn[bind_execution]in PLoad.
 pose proof(prefix_preserves _ _ _ _ _ _ _ _ _ _ PPre)as PresB1.
 assert(EB1T:EB1 TB=Some bT) by(apply PresB1,PreservedB;exact BoundTB).
 rewrite(lookup_runtime_view_layout _ _ _ _ EB1T LayoutT),(bind_fresh_lookup_scalar_index _ _ _ _ BindB _ PresB1)in PLoad.
 cbn[bind_execution]in PLoad.
 destruct(eval_runtime_memref_load iw cfg(execution_access_context context)mB bT[make_bits iw Index iv])
   as[loaded|r| |r|r]eqn:Load;cbn[bind_execution]in PLoad;try discriminate.
 pose proof(runtime_store_load_roundtrip _ _ _ _ _ _ _ _ _ _ _ LayoutT StoreA Cells Load)as Loaded;subst loaded.
 destruct(bind_fresh EB1 xB val)as[EBx|r| |r|r]eqn:BindX;cbn[bind_execution]in PLoad;try discriminate.
 cbn in PLoad;injection PLoad as _ <- <-.
 destruct(bind_fresh_shape _ _ _ _ BindX)as[_[HereX OtherX]].
 assert(RelB2:scoped_renamed_environment(fun id=>In id(xB::fusion_supportB))rho EBx EF3).
 { intros id[<-|Member].
   - rewrite HereX,LinkValue;symmetry;apply(prefix_preserves _ _ _ _ _ _ _ _ _ _ PFP);exact ValF1.
   - rewrite OtherX;[exact(RelB1 id Member)|intro E;subst;contradiction]. }
 assert(LoadsPost:loads_agree postB EBx mB mF2).
 { eapply loads_outside_agree;[| |
     intros id A B;eapply allocation_agree_trans;[exact(InvB id A B)|apply Global;exact A]|exact InvF2'].
   - intros id value Bound;rewrite OtherX;[apply PresB1,PreservedB;exact Bound|].
     intro E;subst;apply PreservedB,PresB1 in Bound;destruct(bind_fresh_shape _ _ _ _ BindX)as[Free _];
     rewrite Bound in Free;discriminate.
   - intros view Member;apply LoadsB;unfold fusion_load_views in *;rewrite flat_map_app;apply in_or_app;right;exact Member. }
 destruct(primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ mB mF2 _ _ _ _ _ _ Context PrimitivePost RenamedPost InjectiveB RelB2
   LoadsPost PPost PFQ)as[_[_ RelB3]].
 (* the output stores *)
 pose proof(prefix_preserves _ _ _ _ _ _ _ _ _ _ PPost)as PresB3.
 assert(EB3U:EB3 UB=Some bU).
 { apply PresB3;rewrite OtherX;[apply PresB1,PreservedB;exact BoundUB|].
   intro E;subst;apply PreservedB,PresB1 in BoundUB;destruct(bind_fresh_shape _ _ _ _ BindX)as[Free _];
   rewrite BoundUB in Free;discriminate. }
 rewrite(lookup_runtime_view_layout _ _ _ _ EB3U LayoutU)in ViewB;injection ViewB as <-.
 assert(PresBx:existing_bindings_preserved EBi EB3).
 { intros id value Bound;apply PresB3;rewrite OtherX;[apply PresB1;exact Bound|].
   intro E;subst;apply PresB1 in Bound;destruct(bind_fresh_shape _ _ _ _ BindX)as[Free _];rewrite Bound in Free;discriminate. }
 rewrite(bind_fresh_lookup_scalar_index _ _ _ _ BindB _ PresBx)in IdxB;injection IdxB as <-.
 rewrite(scoped_lookup_view _ _ _ _ _ RelB3 ltac:(right;right;apply in_or_app;left;exact OutputB))in ViewF.
 rewrite(lookup_runtime_view_layout _ _ _ _ EB3U LayoutU)in ViewF;injection ViewF as <-.
 rewrite(scoped_lookup_binding _ _ _ _ _ RelB3 OutputValue),ValB in ValF;injection ValF as <-.
 rewrite<-LinkIndex in IdxF;change[rho iB]with(map rho[iB])in IdxF.
 rewrite(scoped_lookup_scalars _ _ _ _ _ RelB3 ltac:(constructor;[right;left;reflexivity|constructor]))in IdxF.
 rewrite(bind_fresh_lookup_scalar_index _ _ _ _ BindB _ PresBx)in IdxF;injection IdxF as <-.
 exists val,u',mF2;split;[exact StoreA|];split;[exact StoreB|];split;[exact StoreF|].
 split;[exact FrameK|];split;[exact KeepT|exact DropT].
Qed.


Theorem fused_iteration_self : forall selfA selfB EA EB EF iv fuelA fuelB fuelF M0 MB0 mA mA' mB mB' mF mF' bT dT bU dU,
 (forall id,In id topA -> EA id<>None /\ EA id=EF (sigma id)) ->
 (forall id,In id topB -> EB id<>None /\ EB id=EF (rho id)) ->
 EA TA=Some bT -> EB TB=Some bT -> runtime_view_layout bT=Some dT ->
 EB UB=Some bU -> runtime_view_layout bU=Some dU ->
 loads_outside_self selfA bodyA EA (view_allocation dT) (view_allocation dU) TA iA ->
 loads_outside_self selfB (preB++postB) EB (view_allocation dT) (view_allocation dU) UB iB ->
 (selfA=true -> index_view_agree iw dT [make_bits iw Index iv] mA mF) ->
 (selfB=true -> index_view_agree iw dU [make_bits iw Index iv] mB mF) ->
 (selfB=true -> keep=true -> view_allocation dT<>view_allocation dU) ->
 (forall id,id<>view_allocation dT -> allocation_agree MB0 M0 id) ->
 (forall id,id<>view_allocation dT -> allocation_agree mA M0 id) ->
 (forall id,id<>view_allocation dT -> id<>view_allocation dU -> allocation_agree mB MB0 id) ->
 (forall id,id<>view_allocation dT -> id<>view_allocation dU -> allocation_agree mF M0 id) ->
 (keep=true -> allocation_agree mF mA (view_allocation dT)) ->
 flat_loop_body iw (eval_region_in_context fuelA iw cfg context) EA iA regionA iv [] mA=Returned ([],mA') ->
 flat_loop_body iw (eval_region_in_context fuelB iw cfg context) EB iB regionB iv [] mB=Returned ([],mB') ->
 flat_loop_body iw (eval_region_in_context fuelF iw cfg context) EF (sigma iA) regionF iv [] mF=Returned ([],mF') ->
 index_cells_agree iw dT [make_bits iw Index iv] mA' mB ->
 exists stored u mF2,
   eval_runtime_memref_store iw cfg (execution_access_context context) mA bT [make_bits iw Index iv] stored=Returned mA' /\
   eval_runtime_memref_store iw cfg (execution_access_context context) mB bU [make_bits iw Index iv] u=Returned mB' /\
   eval_runtime_memref_store iw cfg (execution_access_context context) mF2 bU [make_bits iw Index iv] u=Returned mF' /\
   (forall id,id<>view_allocation dT -> mF2 id=mF id) /\ (keep=true -> allocation_agree mA' mF2 (view_allocation dT)) /\
   (keep=false -> mF2=mF).
Proof.
 intros selfA selfB EA EB EF iv fuelA fuelB fuelF M0 MB0 mA mA' mB mB' mF mF' bT dT bU dU
   TopA TopB BoundTA BoundTB LayoutT BoundUB LayoutU LoadsA LoadsB SelfA SelfB SelfDistinct Global
   InvA InvB InvF1 InvF3 RunA RunB RunF Cells.
 set(aT:=view_allocation dT)in *;set(aU:=view_allocation dU)in *.
 (* the producer's iteration *)
 destruct(flat_loop_body_returned _ _ _ _ _ _ _ _ RunA)as[EAi[BindA BodyA]].
 destruct(store_tail_returned _ _ _ _ _ _ _ _ _ _ _ _ Context BodyA)
   as[rA[EA1[mA1[bT'[val[argsA[PrefA[ViewA[ValA[IdxA StoreA]]]]]]]]]].
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimitiveA PrefA)as MemA;subst mA1.
 destruct(bind_fresh_shape _ _ _ _ BindA)as[FreeA[HereA OtherA]].
 pose proof(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA)as PresA.
 assert(EA1T:EA1 TA=Some bT).
 { apply PresA;rewrite OtherA;[exact BoundTA|intro E;subst;rewrite BoundTA in FreeA;discriminate]. }
 rewrite(lookup_runtime_view_layout _ _ _ _ EA1T LayoutT)in ViewA;injection ViewA as <-.
 rewrite(bind_fresh_lookup_scalar_index _ _ _ _ BindA _ PresA)in IdxA;injection IdxA as <-.
 pose proof(lookup_binding_some _ _ _ ValA)as EA1v.
 (* the fused iteration *)
 destruct(flat_loop_body_returned _ _ _ _ _ _ _ _ RunF)as[EFi[BindF BodyF]].
 destruct(store_tail_returned _ _ _ _ _ _ _ _ _ _ _ _ Context BodyF)
   as[rF[EF4[mF4[bU'[u[argsF[PrefF[ViewF[ValF[IdxF StoreF]]]]]]]]]].
 destruct(prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PrefF)as[r1[EF1[mF1[PFA PRest]]]].
 destruct(prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PRest)as[r2[EF2[mF2[PK PRest2]]]].
 destruct(prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PRest2)as[r3[EF3[mF3[PFP PFQ]]]].
 destruct(bind_fresh_shape _ _ _ _ BindF)as[FreeF[HereF OtherF]].
 pose proof(renamed_primitives_primitive _ _ _ _ RenamedA)as PrimFA;rewrite PrimitiveA in PrimFA;symmetry in PrimFA.
 pose proof(renamed_primitives_primitive _ _ _ _ RenamedPre)as PrimFP;rewrite PrimitivePre in PrimFP;symmetry in PrimFP.
 pose proof(renamed_primitives_primitive _ _ _ _ RenamedPost)as PrimFQ;rewrite PrimitivePost in PrimFQ;symmetry in PrimFQ.
 (* the producer's relation at the start of the iteration *)
 assert(StartA:scoped_renamed_environment(fun id=>In id fusion_supportA)sigma EAi EFi).
 { intros id Member.
   destruct(in_dec Nat.eq_dec id(fusion_result_ids bodyA))as[Result|NotResult].
   - rewrite(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimitiveA PrefA Result).
     symmetry;eapply(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimFA PFA).
     rewrite(renamed_primitives_results _ _ _ _ RenamedA);apply in_map;exact Result.
   - destruct(Nat.eq_dec id iA)as[->|NotIndex];[rewrite HereA,HereF;reflexivity|].
     assert(Top:In id topA).
     { destruct Member as[E|Member];[congruence|];apply in_app_or in Member as[Top|Res];[exact Top|contradiction]. }
     destruct(TopA id Top)as[Present Same].
     rewrite OtherA by exact NotIndex;rewrite OtherF;[exact Same|].
     intro E;apply NotIndex;apply InjectiveA;[exact Member|left;reflexivity|exact E]. }
 assert(PresAi:existing_bindings_preserved EA EAi).
 { intros id value Bound;rewrite OtherA;[exact Bound|intro E;subst;rewrite Bound in FreeA;discriminate]. }
 destruct(primitive_prefix_transport_self _ _ _ _ _ _ _ _ _ _ _ mA mF _ _ _ _ _ _ TA iA[make_bits iw Index iv]
   Context PrimitiveA RenamedA InjectiveA StartA
   (loads_outside_self_agree _ _ _ _ _ _ _ _ _ _ _ _ _ bT dT PresAi LoadsA(fun id A B=>InvA id A)InvF1
     (fun Allowed=>conj BoundTA(conj LayoutT(conj(bind_fresh_lookup_scalar_index _ _ _ _ BindA _(fun _ _ E=>E))(SelfA Allowed)))))
   PrefA PFA)as[_[MemF1 RelA]].
 subst mF1.
 pose proof(prefix_preserves _ _ _ _ _ _ _ _ _ _ PFA)as PresF1.
 assert(ValF1:EF1(sigma vA)=Some val) by (rewrite<-(RelA vA ValueA);exact EA1v).
 (* the kept or dropped store of the intermediate *)
 assert(Kept:EF2=EF1 /\ (forall id,id<>aT -> mF2 id=mF id) /\ (keep=true -> allocation_agree mA' mF2 aT) /\ (keep=false -> mF2=mF)).
 { destruct keep;cbn[keep_store]in PK.
   - cbn[eval_instruction_prefix]in PK;rewrite Context in PK;cbn[bind_execution]in PK;destruct r1 as[|r1];[discriminate|].
     unfold eval_instruction_in_context in PK;rewrite Context in PK;cbn[bind_execution]in PK.
     rewrite(scoped_lookup_view _ _ _ _ _ RelA ltac:(right;apply in_or_app;left;exact StoredA))in PK.
     rewrite(scoped_lookup_binding _ _ _ _ _ RelA ValueA)in PK.
     change[sigma iA]with(map sigma[iA])in PK.
     rewrite(scoped_lookup_scalars _ _ _ _ _ RelA ltac:(constructor;[left;reflexivity|constructor]))in PK.
     rewrite(lookup_runtime_view_layout _ _ _ _ EA1T LayoutT),ValA,(bind_fresh_lookup_scalar_index _ _ _ _ BindA _ PresA)in PK.
     cbn[bind_execution]in PK.
     destruct(runtime_store_agree _ _ _ mA mF _ _ _ _ _ LayoutT(allocation_agree_sym _ _ _ (InvF3 eq_refl))StoreA)
       as[other[Other Agree]].
     rewrite Other in PK;cbn in PK;injection PK as _ <- <-.
     split;[reflexivity|];split;[|split;[intros _;exact Agree|discriminate]].
     intros id Different;eapply runtime_store_other;[exact LayoutT|exact Other|exact Different].
   - cbn in PK;injection PK as _ <- <-;split;[reflexivity|];split;[reflexivity|split;[discriminate|reflexivity]]. }
 destruct Kept as[EF21[FrameK[KeepT DropT]]];subst EF2.
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimFP PFP)as MemF3;subst mF3.
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimFQ PFQ)as MemF4;subst mF4.
 (* the consumer's iteration *)
 destruct(flat_loop_body_returned _ _ _ _ _ _ _ _ RunB)as[EBi[BindB BodyB]].
 destruct(store_tail_returned _ _ _ _ _ _ _ _ _ _ _ _ Context BodyB)
   as[rB[EB3[mB3[bU''[u'[argsB[PrefB[ViewB[ValB[IdxB StoreB]]]]]]]]]].
 assert(PrimB:forallb fusion_primitiveb(preB++[LoadInstruction xB TB[iB]]++postB)=true).
 { rewrite !forallb_app,PrimitivePre,PrimitivePost;reflexivity. }
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimB PrefB)as MemB3;subst mB3.
 destruct(prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PrefB)as[s1[EB1[mB1[PPre PRestB]]]].
 destruct(prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PRestB)as[s2[EB2[mB2[PLoad PPost]]]].
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimitivePre PPre)as MemB1;subst mB1.
 destruct(bind_fresh_shape _ _ _ _ BindB)as[FreeB[HereB OtherB]].
 assert(PreservedB:existing_bindings_preserved EB EBi).
 { intros id value Bound;rewrite OtherB;[exact Bound|intro E;subst;rewrite Bound in FreeB;discriminate]. }
 assert(PreservedF:existing_bindings_preserved EF EF1).
 { intros id value Bound;apply PresF1;rewrite OtherF;[exact Bound|intro E;subst;rewrite Bound in FreeF;discriminate]. }
 assert(StartB:scoped_renamed_environment(fun id=>In id fusion_supportB)rho EBi EF1).
 { intros id Member.
   destruct(in_dec Nat.eq_dec id(fusion_result_ids preB++fusion_result_ids postB))as[Result|NotResult].
   - rewrite(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimB PrefB)
       by(unfold fusion_result_ids;rewrite !flat_map_app;apply in_app_or in Result as[R|R];apply in_or_app;[left;exact R|right;
          apply in_or_app;right;exact R]).
     assert(PrimFPQ:forallb fusion_primitiveb(FP++FQ)=true) by(rewrite forallb_app,PrimFP,PrimFQ;reflexivity).
     symmetry;eapply(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimFPQ PRest2).
     unfold fusion_result_ids;rewrite flat_map_app;fold(fusion_result_ids FP);fold(fusion_result_ids FQ).
     rewrite(renamed_primitives_results _ _ _ _ RenamedPre),(renamed_primitives_results _ _ _ _ RenamedPost),<-map_app.
     apply in_map;exact Result.
   - destruct(Nat.eq_dec id iB)as[->|NotIndex].
     + rewrite HereB,LinkIndex;apply PresF1 in HereF;rewrite HereF;reflexivity.
     + assert(Top:In id topB).
       { destruct Member as[E|Member];[congruence|];apply in_app_or in Member as[Top|Res];[exact Top|contradiction]. }
       destruct(TopB id Top)as[Present Same].
       rewrite OtherB by exact NotIndex;rewrite Same.
       destruct(EF(rho id))as[value|]eqn:Bound.
       * rewrite(PreservedF _ _ Bound);reflexivity.
       * exfalso;apply Present;rewrite Same;first[exact Bound|reflexivity]. }
 assert(InvF2':forall id,id<>aT -> id<>aU -> allocation_agree mF2 M0 id).
 { intros id A B;eapply allocation_agree_trans;[apply allocation_agree_eq;apply FrameK;exact A|apply InvF1;assumption]. }
 destruct(loads_outside_self_app _ _ _ _ _ _ _ _ LoadsB)as[LoadsPreB LoadsPostB].
 assert(SelfB2:selfB=true -> index_view_agree iw dU[make_bits iw Index iv]mB mF2).
 { intros Allowed;destruct keep eqn:Keep.
   - eapply index_view_agree_eq_right;[exact(SelfB Allowed)|apply FrameK;intro E;exact(SelfDistinct Allowed eq_refl(eq_sym E))].
   - rewrite(DropT eq_refl);exact(SelfB Allowed). }
 assert(LoadsPre:loads_agree_self iw preB EBi mB mF2 UB iB[make_bits iw Index iv]).
 { eapply(loads_outside_self_agree _ _ _ _ _ _ _ _ _ _ _ _ _ bU dU PreservedB LoadsPreB);
     [intros id A B;eapply allocation_agree_trans;[exact(InvB id A B)|apply Global;exact A]|exact InvF2'|].
   intros Allowed;split;[exact BoundUB|];split;[exact LayoutU|];split;[|exact(SelfB2 Allowed)].
   exact(bind_fresh_lookup_scalar_index _ _ _ _ BindB _(fun _ _ E=>E)). }
 assert(SubB:forall id,In id fusion_supportB -> In id(xB::fusion_supportB)) by(intros;right;assumption).
 destruct(primitive_prefix_transport_self _ _ _ _ _ _ _ _ _ _ _ mB mF2 _ _ _ _ _ _ _ _ _ Context PrimitivePre RenamedPre
   (scoped_renaming_injective_subset _ _ _ SubB InjectiveB)StartB LoadsPre PPre PFP)
   as[_[_ RelB1]].
 (* the load of the intermediate returns the producer's value *)
 cbn[eval_instruction_prefix]in PLoad;rewrite Context in PLoad;cbn[bind_execution]in PLoad;destruct s1 as[|s1];[discriminate|].
 unfold eval_instruction_in_context in PLoad;rewrite Context in PLoad;cbn[bind_execution]in PLoad.
 pose proof(prefix_preserves _ _ _ _ _ _ _ _ _ _ PPre)as PresB1.
 assert(EB1T:EB1 TB=Some bT) by(apply PresB1,PreservedB;exact BoundTB).
 rewrite(lookup_runtime_view_layout _ _ _ _ EB1T LayoutT),(bind_fresh_lookup_scalar_index _ _ _ _ BindB _ PresB1)in PLoad.
 cbn[bind_execution]in PLoad.
 destruct(eval_runtime_memref_load iw cfg(execution_access_context context)mB bT[make_bits iw Index iv])
   as[loaded|r| |r|r]eqn:Load;cbn[bind_execution]in PLoad;try discriminate.
 pose proof(runtime_store_load_roundtrip _ _ _ _ _ _ _ _ _ _ _ LayoutT StoreA Cells Load)as Loaded;subst loaded.
 destruct(bind_fresh EB1 xB val)as[EBx|r| |r|r]eqn:BindX;cbn[bind_execution]in PLoad;try discriminate.
 cbn in PLoad;injection PLoad as _ <- <-.
 destruct(bind_fresh_shape _ _ _ _ BindX)as[_[HereX OtherX]].
 assert(RelB2:scoped_renamed_environment(fun id=>In id(xB::fusion_supportB))rho EBx EF3).
 { intros id[<-|Member].
   - rewrite HereX,LinkValue;symmetry;apply(prefix_preserves _ _ _ _ _ _ _ _ _ _ PFP);exact ValF1.
   - rewrite OtherX;[exact(RelB1 id Member)|intro E;subst;contradiction]. }
 assert(PresX:existing_bindings_preserved EB EBx).
 { intros id value Bound;rewrite OtherX;[apply PresB1,PreservedB;exact Bound|].
   intro E;subst;apply PreservedB,PresB1 in Bound;destruct(bind_fresh_shape _ _ _ _ BindX)as[Free _];
   rewrite Bound in Free;discriminate. }
 assert(LoadsPost:loads_agree_self iw postB EBx mB mF2 UB iB[make_bits iw Index iv]).
 { eapply(loads_outside_self_agree _ _ _ _ _ _ _ _ _ _ _ _ _ bU dU PresX LoadsPostB);
     [intros id A B;eapply allocation_agree_trans;[exact(InvB id A B)|apply Global;exact A]|exact InvF2'|].
   intros Allowed;split;[exact BoundUB|];split;[exact LayoutU|];split;[|exact(SelfB2 Allowed)].
   eapply lookup_scalars_preserved;[|exact(bind_fresh_lookup_scalar_index _ _ _ _ BindB _(fun _ _ E=>E))].
   intros id value Bound;rewrite OtherX;[apply PresB1;exact Bound|].
   intro E;subst;apply PresB1 in Bound;destruct(bind_fresh_shape _ _ _ _ BindX)as[Free _];rewrite Bound in Free;discriminate. }
 destruct(primitive_prefix_transport_self _ _ _ _ _ _ _ _ _ _ _ mB mF2 _ _ _ _ _ _ _ _ _ Context PrimitivePost RenamedPost InjectiveB RelB2
   LoadsPost PPost PFQ)as[_[_ RelB3]].
 (* the output stores *)
 pose proof(prefix_preserves _ _ _ _ _ _ _ _ _ _ PPost)as PresB3.
 assert(EB3U:EB3 UB=Some bU).
 { apply PresB3;rewrite OtherX;[apply PresB1,PreservedB;exact BoundUB|].
   intro E;subst;apply PreservedB,PresB1 in BoundUB;destruct(bind_fresh_shape _ _ _ _ BindX)as[Free _];
   rewrite BoundUB in Free;discriminate. }
 rewrite(lookup_runtime_view_layout _ _ _ _ EB3U LayoutU)in ViewB;injection ViewB as <-.
 assert(PresBx:existing_bindings_preserved EBi EB3).
 { intros id value Bound;apply PresB3;rewrite OtherX;[apply PresB1;exact Bound|].
   intro E;subst;apply PresB1 in Bound;destruct(bind_fresh_shape _ _ _ _ BindX)as[Free _];rewrite Bound in Free;discriminate. }
 rewrite(bind_fresh_lookup_scalar_index _ _ _ _ BindB _ PresBx)in IdxB;injection IdxB as <-.
 rewrite(scoped_lookup_view _ _ _ _ _ RelB3 ltac:(right;right;apply in_or_app;left;exact OutputB))in ViewF.
 rewrite(lookup_runtime_view_layout _ _ _ _ EB3U LayoutU)in ViewF;injection ViewF as <-.
 rewrite(scoped_lookup_binding _ _ _ _ _ RelB3 OutputValue),ValB in ValF;injection ValF as <-.
 rewrite<-LinkIndex in IdxF;change[rho iB]with(map rho[iB])in IdxF.
 rewrite(scoped_lookup_scalars _ _ _ _ _ RelB3 ltac:(constructor;[right;left;reflexivity|constructor]))in IdxF.
 rewrite(bind_fresh_lookup_scalar_index _ _ _ _ BindB _ PresBx)in IdxF;injection IdxF as <-.
 exists val,u',mF2;split;[exact StoreA|];split;[exact StoreB|];split;[exact StoreF|].
 split;[exact FrameK|];split;[exact KeepT|exact DropT].
Qed.

Lemma producer_iteration_store : forall EA iv fuelA mA mA' bT dT,
 EA TA=Some bT -> runtime_view_layout bT=Some dT ->
 flat_loop_body iw (eval_region_in_context fuelA iw cfg context) EA iA regionA iv [] mA=Returned ([],mA') ->
 exists stored,eval_runtime_memref_store iw cfg (execution_access_context context) mA bT [make_bits iw Index iv] stored=Returned mA'.
Proof.
 intros EA iv fuelA mA mA' bT dT BoundTA LayoutT RunA.
 destruct(flat_loop_body_returned _ _ _ _ _ _ _ _ RunA)as[EAi[BindA BodyA]].
 destruct(store_tail_returned _ _ _ _ _ _ _ _ _ _ _ _ Context BodyA)
   as[rA[EA1[mA1[bT'[val[argsA[PrefA[ViewA[ValA[IdxA StoreA]]]]]]]]]].
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimitiveA PrefA)as MemA;subst mA1.
 destruct(bind_fresh_shape _ _ _ _ BindA)as[FreeA[HereA OtherA]].
 pose proof(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA)as PresA.
 assert(EA1T:EA1 TA=Some bT).
 { apply PresA;rewrite OtherA;[exact BoundTA|intro E;subst;rewrite BoundTA in FreeA;discriminate]. }
 rewrite(lookup_runtime_view_layout _ _ _ _ EA1T LayoutT)in ViewA;injection ViewA as <-.
 rewrite(bind_fresh_lookup_scalar_index _ _ _ _ BindA _ PresA)in IdxA;injection IdxA as <-.
 exists val;exact StoreA.
Qed.

Lemma consumer_iteration_store : forall EB iv fuelB mB mB' bU dU,
 EB UB=Some bU -> runtime_view_layout bU=Some dU ->
 flat_loop_body iw (eval_region_in_context fuelB iw cfg context) EB iB regionB iv [] mB=Returned ([],mB') ->
 exists u,eval_runtime_memref_store iw cfg (execution_access_context context) mB bU [make_bits iw Index iv] u=Returned mB'.
Proof.
 intros EB iv fuelB mB mB' bU dU BoundUB LayoutU RunB.
 destruct(flat_loop_body_returned _ _ _ _ _ _ _ _ RunB)as[EBi[BindB BodyB]].
 destruct(store_tail_returned _ _ _ _ _ _ _ _ _ _ _ _ Context BodyB)
   as[rB[EB3[mB3[bU'[u[argsB[PrefB[ViewB[ValB[IdxB StoreB]]]]]]]]]].
 assert(PrimB:forallb fusion_primitiveb(preB++[LoadInstruction xB TB[iB]]++postB)=true).
 { rewrite !forallb_app,PrimitivePre,PrimitivePost;reflexivity. }
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimB PrefB)as MemB;subst mB3.
 destruct(bind_fresh_shape _ _ _ _ BindB)as[FreeB[HereB OtherB]].
 pose proof(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB)as PresB.
 assert(EB3U:EB3 UB=Some bU).
 { apply PresB;rewrite OtherB;[exact BoundUB|intro E;subst;rewrite BoundUB in FreeB;discriminate]. }
 rewrite(lookup_runtime_view_layout _ _ _ _ EB3U LayoutU)in ViewB;injection ViewB as <-.
 rewrite(bind_fresh_lookup_scalar_index _ _ _ _ BindB _ PresB)in IdxB;injection IdxB as <-.
 exists u;exact StoreB.
Qed.

Variables (prefixA prefixB PA PB:list structured_instruction) (paramsA paramsB:list nat) (loA hiA stA loB hiB stB:nat).
Hypothesis TopAShape : topA=paramsA++fusion_result_ids prefixA.
Hypothesis TopBShape : topB=paramsB++fusion_result_ids prefixB.
Hypothesis PrimPrefixA : forallb fusion_primitiveb prefixA=true.
Hypothesis PrimPrefixB : forallb fusion_primitiveb prefixB=true.
Hypothesis LoadFreeA : fusion_load_views prefixA=[].
Hypothesis LoadFreeB : fusion_load_views prefixB=[].
Hypothesis RenamedPrefixA : renamed_primitives (fun id=>In id topA) sigma prefixA PA.
Hypothesis RenamedPrefixB : renamed_primitives (fun id=>In id topB) rho prefixB PB.
Hypothesis LowerA : In loA topA.
Hypothesis UpperA : In hiA topA.
Hypothesis StepA : In stA topA.

Definition bound_link (EA0 EB0:runtime_environment) first second : Prop :=
 (In first paramsA /\ In second paramsB /\ EA0 first=EB0 second) \/
 (exists operation,In (ScalarInstruction first operation []) prefixA /\ In (ScalarInstruction second operation []) prefixB).

Lemma bound_link_value : forall EA0 EB0 EA EB fuelA fuelB mA mB rA rB mA' mB' first second,
 (forall id,In id paramsA -> EA0 id<>None) -> bound_link EA0 EB0 first second ->
 eval_instruction_prefix fuelA iw cfg context prefixA EA0 mA=Returned (rA,(EA,mA')) ->
 eval_instruction_prefix fuelB iw cfg context prefixB EB0 mB=Returned (rB,(EB,mB')) ->
 EA first=EB second.
Proof.
 intros EA0 EB0 EA EB fuelA fuelB mA mB rA rB mA' mB' first second Params Link PrefA PrefB.
 destruct Link as[[InA[InB Same]]|[operation[InA InB]]].
 - destruct(EA0 first)as[value|]eqn:Bound;[|exfalso;exact(Params first InA Bound)].
   rewrite(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA _ _ Bound).
   rewrite(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB _ _ (eq_sym Same));reflexivity.
 - destruct(prefix_constant_value _ _ _ _ _ _ _ _ _ _ _ _ PrefA InA)as[value[Value Here]].
   destruct(prefix_constant_value _ _ _ _ _ _ _ _ _ _ _ _ PrefB InB)as[value'[Value' Here']].
   rewrite Value in Value';injection Value' as <-;rewrite Here,Here';reflexivity.
Qed.

Lemma loads_outside_preserved : forall instructions env local aT aU,
 existing_bindings_preserved env local -> loads_outside instructions env aT aU -> loads_outside instructions local aT aU.
Proof.
 intros instructions env local aT aU Preserved Outside view Member.
 destruct(Outside view Member)as[binding[layout[Bound Rest]]];exists binding,layout;split;[apply Preserved;exact Bound|exact Rest].
Qed.

Theorem fused_region : forall EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF bT dT bU dU,
 (forall id,In id paramsA -> EA0 id<>None /\ EA0 id=EF0 (sigma id)) ->
 (forall id,In id paramsB -> EB0 id<>None /\ EB0 id=EF0 (rho id)) ->
 bound_link EA0 EB0 loA loB -> bound_link EA0 EB0 hiA hiB -> bound_link EA0 EB0 stA stB ->
 EA0 TA=Some bT -> EB0 TB=Some bT -> runtime_view_layout bT=Some dT -> view_offset dT=0 -> view_strides dT=[1] ->
 EB0 UB=Some bU -> runtime_view_layout bU=Some dU -> view_allocation dT<>view_allocation dU ->
 loads_outside bodyA EA0 (view_allocation dT) (view_allocation dU) ->
 loads_outside (preB++postB) EB0 (view_allocation dT) (view_allocation dU) ->
 byte_memory_equiv MB0 finalA ->
 eval_region_in_context fuelA iw cfg context ReturnExit []
   (flat_region prefixA loA hiA stA iA (store_region TA vA iA bodyA)) EA0 M0=Returned (valuesA,finalA) ->
 eval_region_in_context fuelB iw cfg context ReturnExit []
   (flat_region prefixB loB hiB stB iB (store_region UB uB iB (preB++[LoadInstruction xB TB [iB]]++postB))) EB0 MB0
   =Returned (valuesB,finalB) ->
 eval_region_in_context fuelF iw cfg context ReturnExit []
   (flat_region (PA++PB) (sigma loA) (sigma hiA) (sigma stA) (sigma iA)
     (store_region (rho UB) (rho uB) (sigma iA) (FA++keep_store keep (sigma TA) (sigma vA) (sigma iA)++FP++FQ))) EF0 M0
   =Returned (valuesF,finalF) ->
 byte_memory_equiv_outside (view_allocation dT) finalB finalF /\ (keep=true -> byte_memory_equiv finalB finalF).
Proof.
 intros EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF bT dT bU dU
   ParamsA ParamsB LinkLo LinkHi LinkSt BoundTA BoundTB LayoutT OffsetT StridesT BoundUB LayoutU DistinctTU
   LoadsA LoadsB EquivB RunA RunB RunF.
 set(aT:=view_allocation dT)in *;set(aU:=view_allocation dU)in *.
 destruct(flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RunA)
   as[rA[EA[mA0[loV[hiV[stV[PrefA[LoA[HiA[StA LoopA]]]]]]]]]].
 destruct(flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RunB)
   as[rB[EB[mB0[loB'[hiB'[stB'[PrefB[LoB[HiB[StB LoopB]]]]]]]]]].
 destruct(flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RunF)
   as[rF[EF[mF0[loF[hiF[stF[PrefF[LoF[HiF[StF LoopF]]]]]]]]]].
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPrefixA PrefA)as MemA0;subst mA0.
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPrefixB PrefB)as MemB0;subst mB0.
 pose proof(renamed_primitives_primitive _ _ _ _ RenamedPrefixA)as PrimPA;rewrite PrimPrefixA in PrimPA;symmetry in PrimPA.
 pose proof(renamed_primitives_primitive _ _ _ _ RenamedPrefixB)as PrimPB;rewrite PrimPrefixB in PrimPB;symmetry in PrimPB.
 assert(PrimPAB:forallb fusion_primitiveb(PA++PB)=true) by(rewrite forallb_app,PrimPA,PrimPB;reflexivity).
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPAB PrefF)as MemF0;subst mF0.
 destruct(prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PrefF)as[r1[EFa[mFa[PPA PPB]]]].
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPA PPA)as MemFa;subst mFa.
 assert(TopSubA:forall id,In id topA -> In id fusion_supportA).
 { intros id Member;right;apply in_or_app;left;exact Member. }
 assert(TopSubB:forall id,In id topB -> In id(xB::fusion_supportB)).
 { intros id Member;right;right;apply in_or_app;left;exact Member. }
 (* the prefixes *)
 assert(StartA:scoped_renamed_environment(fun id=>In id topA)sigma EA0 EF0).
 { intros id Member.
   destruct(in_dec Nat.eq_dec id(fusion_result_ids prefixA))as[Result|NotResult].
   - rewrite(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimPrefixA PrefA Result).
     symmetry;eapply(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimPA PPA).
     rewrite(renamed_primitives_results _ _ _ _ RenamedPrefixA);apply in_map;exact Result.
   - rewrite TopAShape in Member;apply in_app_or in Member as[Param|Res];[|contradiction].
     exact(proj2(ParamsA id Param)). }
 destruct(primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ M0 M0 _ _ _ _ _ _ Context PrimPrefixA RenamedPrefixA
   (scoped_renaming_injective_subset _ _ _ TopSubA InjectiveA)StartA
   ltac:(intros view Member;rewrite LoadFreeA in Member;contradiction)PrefA PPA)as[_[_ RelA1]].
 pose proof(prefix_preserves _ _ _ _ _ _ _ _ _ _ PPB)as PresFb.
 assert(StartB:scoped_renamed_environment(fun id=>In id topB)rho EB0 EFa).
 { intros id Member.
   destruct(in_dec Nat.eq_dec id(fusion_result_ids prefixB))as[Result|NotResult].
   - rewrite(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimPrefixB PrefB Result).
     symmetry;eapply(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimPB PPB).
     rewrite(renamed_primitives_results _ _ _ _ RenamedPrefixB);apply in_map;exact Result.
   - rewrite TopBShape in Member;apply in_app_or in Member as[Param|Res];[|contradiction].
     destruct(ParamsB id Param)as[Present Same].
     destruct(EB0 id)as[value|]eqn:Bound;[|contradiction].
     rewrite(prefix_preserves _ _ _ _ _ _ _ _ _ _ PPA _ _ (eq_sym Same));reflexivity. }
 destruct(primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ MB0 M0 _ _ _ _ _ _ Context PrimPrefixB RenamedPrefixB
   (scoped_renaming_injective_subset _ _ _ TopSubB InjectiveB)StartB
   ltac:(intros view Member;rewrite LoadFreeB in Member;contradiction)PrefB PPB)as[_[_ RelB1]].
 assert(TopA:forall id,In id topA -> EA id<>None /\ EA id=EF (sigma id)).
 { intros id Member;assert(Present:EA id<>None).
   { pose proof Member as Member';rewrite TopAShape in Member';apply in_app_or in Member' as[Param|Res].
     - destruct(EA0 id)as[value|]eqn:Bound;[|exfalso;exact(proj1(ParamsA id Param)Bound)].
       rewrite(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA _ _ Bound);discriminate.
     - exact(primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ PrimPrefixA PrefA Res). }
   split;[exact Present|];rewrite(RelA1 id Member).
   destruct(EFa(sigma id))as[value|]eqn:Bound;[|rewrite<-(RelA1 id Member)in Bound;contradiction].
   rewrite(PresFb _ _ Bound);reflexivity. }
 assert(TopB:forall id,In id topB -> EB id<>None /\ EB id=EF (rho id)).
 { intros id Member;split;[|exact(RelB1 id Member)].
   rewrite TopBShape in Member;apply in_app_or in Member as[Param|Res].
   - destruct(EB0 id)as[value|]eqn:Bound;[|exfalso;exact(proj1(ParamsB id Param)Bound)].
     rewrite(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB _ _ Bound);discriminate.
   - exact(primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ PrimPrefixB PrefB Res). }
 (* the loop bounds *)
 assert(ParamsA':forall id,In id paramsA -> EA0 id<>None) by(intros id Member;exact(proj1(ParamsA id Member))).
 assert(SameLookupF:forall id,In id topA -> lookup_scalar EF(sigma id)=lookup_scalar EA id).
 { intros id Member;unfold lookup_scalar;rewrite(proj2(TopA id Member));reflexivity. }
 rewrite(SameLookupF _ LowerA),LoA in LoF;injection LoF as <-.
 rewrite(SameLookupF _ UpperA),HiA in HiF;injection HiF as <-.
 rewrite(SameLookupF _ StepA),StA in StF;injection StF as <-.
 assert(SameLookupB:forall a b,bound_link EA0 EB0 a b -> lookup_scalar EB b=lookup_scalar EA a).
 { intros a b Link;unfold lookup_scalar;rewrite(bound_link_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ ParamsA' Link PrefA PrefB);reflexivity. }
 rewrite(SameLookupB _ _ LinkLo),LoA in LoB;injection LoB as <-.
 rewrite(SameLookupB _ _ LinkHi),HiA in HiB;injection HiB as <-.
 rewrite(SameLookupB _ _ LinkSt),StA in StB;injection StB as <-.
 destruct(eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopA)as[StepPositive[StartRange RunLoopA]].
 destruct(eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopB)as[_[_ RunLoopB]].
 destruct(eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopF)as[_[_ RunLoopF]].
 set(start:=loop_value iw loV)in *;set(upper:=loop_value iw hiV)in *;set(step:=loop_value iw stV)in *.
 destruct(run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopA)as[_[n[sA[FirstA[LastA LA]]]]].
 destruct(run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopB)as[_[nB[sB[FirstB[LastB LB]]]]].
 destruct(run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopF)as[_[nF[sF[FirstF[LastF LF]]]]].
 pose proof(loop_run_count _ _ _ _ _ _ _ _ _ _ LA LB)as CountB;subst nB.
 pose proof(loop_run_count _ _ _ _ _ _ _ _ _ _ LA LF)as CountF;subst nF.
 assert(Range:forall k,(k<n)%nat -> signed_index_range iw (start+Z.of_nat k*step)).
 { intros[|k]Bound;[replace(start+Z.of_nat 0*step)with start by lia;exact StartRange|].
   exact(loop_run_next _ _ _ _ _ _ _ LA k ltac:(lia)). }
 assert(EAT:EA TA=Some bT) by(apply(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA);exact BoundTA).
 assert(EBT:EB TB=Some bT) by(apply(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB);exact BoundTB).
 assert(EBU:EB UB=Some bU) by(apply(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB);exact BoundUB).
 (* the producer alone *)
 assert(StoresA:forall k,(k<n)%nat -> exists stored,
   eval_runtime_memref_store iw cfg(execution_access_context context)(sA k)bT[make_bits iw Index(start+Z.of_nat k*step)]stored
   =Returned(sA(S k))).
 { intros k Bound;destruct(loop_run_steps _ _ _ _ _ _ _ LA k Bound)as[_ Step].
   eapply producer_iteration_store;[exact EAT|exact LayoutT|exact Step]. }
 assert(OffsetA:forall k,(k<n)%nat -> resolve_memref_access iw dT[make_bits iw Index(start+Z.of_nat k*step)]=
   Returned(Z.of_nat(storage_bytes(view_element dT))*normalize_bits iw Index(start+Z.of_nat k*step))).
 { intros k Bound;destruct(StoresA k Bound)as[stored Store].
   destruct(runtime_store_effect _ _ _ _ _ _ _ _ _ LayoutT Store)as[offset[_[_[_[Offset _]]]]].
   rewrite Offset;f_equal;exact(successful_direct_iteration_offset _ _ _ _ OffsetT StridesT Offset). }
 assert(FrameA:forall k,(k<n)%nat -> forall id,id<>aT -> sA(S k)id=sA k id).
 { intros k Bound id Different;destruct(StoresA k Bound)as[stored Store].
   exact(runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutT Store Different). }
 assert(PresentA:forall k,(k<n)%nat -> sA(S k)aT<>None).
 { intros k Bound;destruct(StoresA k Bound)as[stored Store].
   destruct(runtime_store_effect _ _ _ _ _ _ _ _ _ LayoutT Store)as[o[a[ty[bits[R[M[V[T[W Final]]]]]]]]].
   rewrite Final;unfold aT;rewrite replace_allocation_same;discriminate. }
 assert(CellsA:forall j m,(j<n)%nat -> (S j<=m<=n)%nat ->
   index_cells_agree iw dT[make_bits iw Index(start+Z.of_nat j*step)](sA(S j))(sA m)).
 { intros j m Bound Range';induction m as[|m IH];[lia|].
   destruct(Nat.eq_dec(S m)(S j))as[Same|Different].
   - rewrite Same;apply index_cells_agree_allocation;[exact(PresentA j Bound)|apply allocation_agree_refl].
   - eapply index_cells_agree_trans;[apply IH;lia|].
     destruct(StoresA m ltac:(lia))as[stored Store].
     eapply runtime_store_disjoint_cells;[exact LayoutT|exact Store|exact(OffsetA j Bound)|exact(OffsetA m ltac:(lia))|].
     assert(Distinct:normalize_bits iw Index(start+Z.of_nat j*step)<>normalize_bits iw Index(start+Z.of_nat m*step)).
     { intro E;apply normalize_index_injective in E;[nia|apply Range;exact Bound|apply Range;lia]. }
     pose proof(storage_bytes_positive(view_element dT))as Positive.
     destruct(Z.lt_total(normalize_bits iw Index(start+Z.of_nat j*step))(normalize_bits iw Index(start+Z.of_nat m*step)))
       as[Less|[Equal|More]];[right;nia|contradiction|left;nia]. }
 assert(OutsideA:forall k,(k<=n)%nat -> forall id,id<>aT -> allocation_agree(sA k)M0 id).
 { induction k as[|k IH];intros Bound id Different;[rewrite FirstA;apply allocation_agree_refl|].
   eapply allocation_agree_trans;[apply allocation_agree_eq;apply FrameA;[lia|exact Different]|apply IH;[lia|exact Different]]. }
 assert(Global:forall id,id<>aT -> allocation_agree MB0 M0 id).
 { intros id Different;eapply allocation_agree_trans;[exact(EquivB id)|rewrite<-LastA;apply OutsideA;[lia|exact Different]]. }
 (* the three loops in lockstep *)
 assert(Invariant:forall k,(k<=n)%nat -> fusion_invariant keep aT aU M0 MB0(sA k)(sB k)(sF k)).
 { induction k as[|k IH];intros Bound.
   - rewrite FirstA,FirstB,FirstF;split;[intros;apply allocation_agree_refl|];split;[intros;apply allocation_agree_refl|].
     split;[intros;apply allocation_agree_refl|];split;[|intros;apply allocation_agree_refl].
     apply allocation_agree_sym;apply Global;intro E;apply DistinctTU;symmetry;exact E.
   - destruct(loop_run_steps _ _ _ _ _ _ _ LA k ltac:(lia))as[_ StepA'].
     destruct(loop_run_steps _ _ _ _ _ _ _ LB k ltac:(lia))as[_ StepB'].
     destruct(loop_run_steps _ _ _ _ _ _ _ LF k ltac:(lia))as[_ StepF'].
     pose proof(IH ltac:(lia))as Current.
     assert(Cells:index_cells_agree iw dT[make_bits iw Index(start+Z.of_nat k*step)](sA(S k))(sB k)).
     { eapply index_cells_agree_trans;[apply(CellsA k n);lia|].
       assert(PresentN:sA n aT<>None).
       { destruct(CellsA k n ltac:(lia)ltac:(lia)(Z.of_nat(storage_bytes(view_element dT))*
           normalize_bits iw Index(start+Z.of_nat k*step))(OffsetA k ltac:(lia)))as[_[b[_[Here _]]]].
         unfold aT;rewrite Here;discriminate. }
       eapply index_cells_agree_trans;[apply index_cells_agree_allocation;[exact PresentN|]|].
       + rewrite LastA;apply allocation_agree_sym;exact(EquivB aT).
       + apply index_cells_agree_allocation.
         * intro Missing;change(view_allocation dT)with aT in Missing;pose proof(EquivB aT)as E;unfold allocation_agree in E.
           rewrite Missing,<-LastA in E;destruct(sA n aT)eqn:Here;[exact E|exact(PresentN eq_refl)].
         * destruct Current as[_[InvB _]];apply allocation_agree_sym;apply InvB;exact DistinctTU. }
     exact(proj1(fused_iteration EA EB EF _ _ _ _ M0 MB0 _ _ _ _ _ _ bT dT bU dU TopA TopB EAT EBT LayoutT EBU LayoutU
       DistinctTU(loads_outside_preserved _ _ _ _ _(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA)LoadsA)
       (loads_outside_preserved _ _ _ _ _(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB)LoadsB)Global Current StepA' StepB' StepF' Cells)). }
 destruct(Invariant n(le_n n))as[_[InvB[InvF1[InvF2 InvF3]]]].
 rewrite LastB,LastF in *;split.
 - intros id Different;destruct(Nat.eq_dec id aU)as[->|NotU].
   + apply allocation_agree_sym;exact InvF2.
   + eapply allocation_agree_trans;[apply InvB;exact NotU|].
     eapply allocation_agree_trans;[apply Global;exact Different|apply allocation_agree_sym;apply InvF1;assumption].
 - intros Keep id;destruct(Nat.eq_dec id aT)as[->|NotT].
   + eapply allocation_agree_trans;[apply InvB;exact DistinctTU|].
     eapply allocation_agree_trans;[exact(EquivB aT)|rewrite<-LastA;apply allocation_agree_sym;exact(InvF3 Keep)].
   + destruct(Nat.eq_dec id aU)as[->|NotU].
     * apply allocation_agree_sym;exact InvF2.
     * eapply allocation_agree_trans;[apply InvB;exact NotU|].
       eapply allocation_agree_trans;[apply Global;exact NotT|apply allocation_agree_sym;apply InvF1;assumption].
Qed.
Theorem fused_region_inplace : forall EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF bT dT,
 keep=false -> UB=TB ->
 (forall id,In id paramsA -> EA0 id<>None /\ EA0 id=EF0 (sigma id)) ->
 (forall id,In id paramsB -> EB0 id<>None /\ EB0 id=EF0 (rho id)) ->
 bound_link EA0 EB0 loA loB -> bound_link EA0 EB0 hiA hiB -> bound_link EA0 EB0 stA stB ->
 EA0 TA=Some bT -> EB0 TB=Some bT -> runtime_view_layout bT=Some dT -> view_offset dT=0 -> view_strides dT=[1] ->
 loads_outside bodyA EA0 (view_allocation dT) (view_allocation dT) ->
 loads_outside (preB++postB) EB0 (view_allocation dT) (view_allocation dT) ->
 byte_memory_equiv MB0 finalA ->
 eval_region_in_context fuelA iw cfg context ReturnExit []
   (flat_region prefixA loA hiA stA iA (store_region TA vA iA bodyA)) EA0 M0=Returned (valuesA,finalA) ->
 eval_region_in_context fuelB iw cfg context ReturnExit []
   (flat_region prefixB loB hiB stB iB (store_region UB uB iB (preB++[LoadInstruction xB TB [iB]]++postB))) EB0 MB0
   =Returned (valuesB,finalB) ->
 eval_region_in_context fuelF iw cfg context ReturnExit []
   (flat_region (PA++PB) (sigma loA) (sigma hiA) (sigma stA) (sigma iA)
     (store_region (rho UB) (rho uB) (sigma iA) (FA++keep_store keep (sigma TA) (sigma vA) (sigma iA)++FP++FQ))) EF0 M0
   =Returned (valuesF,finalF) ->
 byte_memory_equiv finalB finalF.
Proof.
 intros EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF bT dT
   Dropped Inplace ParamsA ParamsB LinkLo LinkHi LinkSt BoundTA BoundTB LayoutT OffsetT StridesT
   LoadsA LoadsB EquivB RunA RunB RunF.
 set(aT:=view_allocation dT)in *.
 destruct(flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RunA)
   as[rA[EA[mA0[loV[hiV[stV[PrefA[LoA[HiA[StA LoopA]]]]]]]]]].
 destruct(flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RunB)
   as[rB[EB[mB0[loB'[hiB'[stB'[PrefB[LoB[HiB[StB LoopB]]]]]]]]]].
 destruct(flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RunF)
   as[rF[EF[mF0[loF[hiF[stF[PrefF[LoF[HiF[StF LoopF]]]]]]]]]].
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPrefixA PrefA)as MemA0;subst mA0.
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPrefixB PrefB)as MemB0;subst mB0.
 pose proof(renamed_primitives_primitive _ _ _ _ RenamedPrefixA)as PrimPA;rewrite PrimPrefixA in PrimPA;symmetry in PrimPA.
 pose proof(renamed_primitives_primitive _ _ _ _ RenamedPrefixB)as PrimPB;rewrite PrimPrefixB in PrimPB;symmetry in PrimPB.
 assert(PrimPAB:forallb fusion_primitiveb(PA++PB)=true) by(rewrite forallb_app,PrimPA,PrimPB;reflexivity).
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPAB PrefF)as MemF0;subst mF0.
 destruct(prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PrefF)as[r1[EFa[mFa[PPA PPB]]]].
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPA PPA)as MemFa;subst mFa.
 assert(TopSubA:forall id,In id topA -> In id fusion_supportA).
 { intros id Member;right;apply in_or_app;left;exact Member. }
 assert(TopSubB:forall id,In id topB -> In id(xB::fusion_supportB)).
 { intros id Member;right;right;apply in_or_app;left;exact Member. }
 (* the prefixes *)
 assert(StartA:scoped_renamed_environment(fun id=>In id topA)sigma EA0 EF0).
 { intros id Member.
   destruct(in_dec Nat.eq_dec id(fusion_result_ids prefixA))as[Result|NotResult].
   - rewrite(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimPrefixA PrefA Result).
     symmetry;eapply(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimPA PPA).
     rewrite(renamed_primitives_results _ _ _ _ RenamedPrefixA);apply in_map;exact Result.
   - rewrite TopAShape in Member;apply in_app_or in Member as[Param|Res];[|contradiction].
     exact(proj2(ParamsA id Param)). }
 destruct(primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ M0 M0 _ _ _ _ _ _ Context PrimPrefixA RenamedPrefixA
   (scoped_renaming_injective_subset _ _ _ TopSubA InjectiveA)StartA
   ltac:(intros view Member;rewrite LoadFreeA in Member;contradiction)PrefA PPA)as[_[_ RelA1]].
 pose proof(prefix_preserves _ _ _ _ _ _ _ _ _ _ PPB)as PresFb.
 assert(StartB:scoped_renamed_environment(fun id=>In id topB)rho EB0 EFa).
 { intros id Member.
   destruct(in_dec Nat.eq_dec id(fusion_result_ids prefixB))as[Result|NotResult].
   - rewrite(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimPrefixB PrefB Result).
     symmetry;eapply(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimPB PPB).
     rewrite(renamed_primitives_results _ _ _ _ RenamedPrefixB);apply in_map;exact Result.
   - rewrite TopBShape in Member;apply in_app_or in Member as[Param|Res];[|contradiction].
     destruct(ParamsB id Param)as[Present Same].
     destruct(EB0 id)as[value|]eqn:Bound;[|contradiction].
     rewrite(prefix_preserves _ _ _ _ _ _ _ _ _ _ PPA _ _ (eq_sym Same));reflexivity. }
 destruct(primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ MB0 M0 _ _ _ _ _ _ Context PrimPrefixB RenamedPrefixB
   (scoped_renaming_injective_subset _ _ _ TopSubB InjectiveB)StartB
   ltac:(intros view Member;rewrite LoadFreeB in Member;contradiction)PrefB PPB)as[_[_ RelB1]].
 assert(TopA:forall id,In id topA -> EA id<>None /\ EA id=EF (sigma id)).
 { intros id Member;assert(Present:EA id<>None).
   { pose proof Member as Member';rewrite TopAShape in Member';apply in_app_or in Member' as[Param|Res].
     - destruct(EA0 id)as[value|]eqn:Bound;[|exfalso;exact(proj1(ParamsA id Param)Bound)].
       rewrite(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA _ _ Bound);discriminate.
     - exact(primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ PrimPrefixA PrefA Res). }
   split;[exact Present|];rewrite(RelA1 id Member).
   destruct(EFa(sigma id))as[value|]eqn:Bound;[|rewrite<-(RelA1 id Member)in Bound;contradiction].
   rewrite(PresFb _ _ Bound);reflexivity. }
 assert(TopB:forall id,In id topB -> EB id<>None /\ EB id=EF (rho id)).
 { intros id Member;split;[|exact(RelB1 id Member)].
   rewrite TopBShape in Member;apply in_app_or in Member as[Param|Res].
   - destruct(EB0 id)as[value|]eqn:Bound;[|exfalso;exact(proj1(ParamsB id Param)Bound)].
     rewrite(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB _ _ Bound);discriminate.
   - exact(primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ PrimPrefixB PrefB Res). }
 (* the loop bounds *)
 assert(ParamsA':forall id,In id paramsA -> EA0 id<>None) by(intros id Member;exact(proj1(ParamsA id Member))).
 assert(SameLookupF:forall id,In id topA -> lookup_scalar EF(sigma id)=lookup_scalar EA id).
 { intros id Member;unfold lookup_scalar;rewrite(proj2(TopA id Member));reflexivity. }
 rewrite(SameLookupF _ LowerA),LoA in LoF;injection LoF as <-.
 rewrite(SameLookupF _ UpperA),HiA in HiF;injection HiF as <-.
 rewrite(SameLookupF _ StepA),StA in StF;injection StF as <-.
 assert(SameLookupB:forall a b,bound_link EA0 EB0 a b -> lookup_scalar EB b=lookup_scalar EA a).
 { intros a b Link;unfold lookup_scalar;rewrite(bound_link_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ ParamsA' Link PrefA PrefB);reflexivity. }
 rewrite(SameLookupB _ _ LinkLo),LoA in LoB;injection LoB as <-.
 rewrite(SameLookupB _ _ LinkHi),HiA in HiB;injection HiB as <-.
 rewrite(SameLookupB _ _ LinkSt),StA in StB;injection StB as <-.
 destruct(eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopA)as[StepPositive[StartRange RunLoopA]].
 destruct(eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopB)as[_[_ RunLoopB]].
 destruct(eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopF)as[_[_ RunLoopF]].
 set(start:=loop_value iw loV)in *;set(upper:=loop_value iw hiV)in *;set(step:=loop_value iw stV)in *.
 destruct(run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopA)as[_[n[sA[FirstA[LastA LA]]]]].
 destruct(run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopB)as[_[nB[sB[FirstB[LastB LB]]]]].
 destruct(run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopF)as[_[nF[sF[FirstF[LastF LF]]]]].
 pose proof(loop_run_count _ _ _ _ _ _ _ _ _ _ LA LB)as CountB;subst nB.
 pose proof(loop_run_count _ _ _ _ _ _ _ _ _ _ LA LF)as CountF;subst nF.
 assert(Range:forall k,(k<n)%nat -> signed_index_range iw (start+Z.of_nat k*step)).
 { intros[|k]Bound;[replace(start+Z.of_nat 0*step)with start by lia;exact StartRange|].
   exact(loop_run_next _ _ _ _ _ _ _ LA k ltac:(lia)). }
 assert(EAT:EA TA=Some bT) by(apply(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA);exact BoundTA).
 assert(EBT:EB TB=Some bT) by(apply(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB);exact BoundTB).
 assert(EBU:EB UB=Some bT) by(rewrite Inplace;exact EBT).
 (* the producer alone *)
 assert(StoresA:forall k,(k<n)%nat -> exists stored,
   eval_runtime_memref_store iw cfg(execution_access_context context)(sA k)bT[make_bits iw Index(start+Z.of_nat k*step)]stored
   =Returned(sA(S k))).
 { intros k Bound;destruct(loop_run_steps _ _ _ _ _ _ _ LA k Bound)as[_ Step].
   eapply producer_iteration_store;[exact EAT|exact LayoutT|exact Step]. }
 assert(OffsetA:forall k,(k<n)%nat -> resolve_memref_access iw dT[make_bits iw Index(start+Z.of_nat k*step)]=
   Returned(Z.of_nat(storage_bytes(view_element dT))*normalize_bits iw Index(start+Z.of_nat k*step))).
 { intros k Bound;destruct(StoresA k Bound)as[stored Store].
   destruct(runtime_store_effect _ _ _ _ _ _ _ _ _ LayoutT Store)as[offset[_[_[_[Offset _]]]]].
   rewrite Offset;f_equal;exact(successful_direct_iteration_offset _ _ _ _ OffsetT StridesT Offset). }
 assert(FrameA:forall k,(k<n)%nat -> forall id,id<>aT -> sA(S k)id=sA k id).
 { intros k Bound id Different;destruct(StoresA k Bound)as[stored Store].
   exact(runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutT Store Different). }
 assert(PresentA:forall k,(k<n)%nat -> sA(S k)aT<>None).
 { intros k Bound;destruct(StoresA k Bound)as[stored Store].
   destruct(runtime_store_effect _ _ _ _ _ _ _ _ _ LayoutT Store)as[o[a[ty[bits[R[M[V[T[W Final]]]]]]]]].
   rewrite Final;unfold aT;rewrite replace_allocation_same;discriminate. }
 assert(CellsA:forall j m,(j<n)%nat -> (S j<=m<=n)%nat ->
   index_cells_agree iw dT[make_bits iw Index(start+Z.of_nat j*step)](sA(S j))(sA m)).
 { intros j m Bound Range';induction m as[|m IH];[lia|].
   destruct(Nat.eq_dec(S m)(S j))as[Same|Different].
   - rewrite Same;apply index_cells_agree_allocation;[exact(PresentA j Bound)|apply allocation_agree_refl].
   - eapply index_cells_agree_trans;[apply IH;lia|].
     destruct(StoresA m ltac:(lia))as[stored Store].
     eapply runtime_store_disjoint_cells;[exact LayoutT|exact Store|exact(OffsetA j Bound)|exact(OffsetA m ltac:(lia))|].
     assert(Distinct:normalize_bits iw Index(start+Z.of_nat j*step)<>normalize_bits iw Index(start+Z.of_nat m*step)).
     { intro E;apply normalize_index_injective in E;[nia|apply Range;exact Bound|apply Range;lia]. }
     pose proof(storage_bytes_positive(view_element dT))as Positive.
     destruct(Z.lt_total(normalize_bits iw Index(start+Z.of_nat j*step))(normalize_bits iw Index(start+Z.of_nat m*step)))
       as[Less|[Equal|More]];[right;nia|contradiction|left;nia]. }
 assert(OutsideA:forall k,(k<=n)%nat -> forall id,id<>aT -> allocation_agree(sA k)M0 id).
 { induction k as[|k IH];intros Bound id Different;[rewrite FirstA;apply allocation_agree_refl|].
   eapply allocation_agree_trans;[apply allocation_agree_eq;apply FrameA;[lia|exact Different]|apply IH;[lia|exact Different]]. }
 assert(Global:forall id,id<>aT -> allocation_agree MB0 M0 id).
 { intros id Different;eapply allocation_agree_trans;[exact(EquivB id)|rewrite<-LastA;apply OutsideA;[lia|exact Different]]. }
 (* the consumer alone, and the producer's and the consumer's writes to T *)
 assert(StoresB:forall k,(k<n)%nat -> exists u,
   eval_runtime_memref_store iw cfg(execution_access_context context)(sB k)bT[make_bits iw Index(start+Z.of_nat k*step)]u
   =Returned(sB(S k))).
 { intros k Bound;destruct(loop_run_steps _ _ _ _ _ _ _ LB k Bound)as[_ Step].
   eapply consumer_iteration_store;[exact EBU|exact LayoutT|exact Step]. }
 assert(FrameB:forall k,(k<n)%nat -> forall id,id<>aT -> sB(S k)id=sB k id).
 { intros k Bound id Different;destruct(StoresB k Bound)as[u Store].
   exact(runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutT Store Different). }
 set(offset:=fun k=>Z.of_nat(storage_bytes(view_element dT))*normalize_bits iw Index(start+Z.of_nat k*step)).
 set(cells:=fun k address=>offset k<=address<offset k+Z.of_nat(storage_bytes(view_element dT))).
 assert(Disjoint:forall j k,(j<n)%nat -> (k<n)%nat -> j<>k ->
   offset k+Z.of_nat(storage_bytes(view_element dT))<=offset j \/ offset j+Z.of_nat(storage_bytes(view_element dT))<=offset k).
 { intros j k Bj Bk Different;unfold offset.
   assert(Distinct:normalize_bits iw Index(start+Z.of_nat j*step)<>normalize_bits iw Index(start+Z.of_nat k*step)).
   { intro E;apply normalize_index_injective in E;[nia|apply Range;exact Bj|apply Range;exact Bk]. }
   pose proof(storage_bytes_positive(view_element dT))as Positive.
   destruct(Z.lt_total(normalize_bits iw Index(start+Z.of_nat j*step))(normalize_bits iw Index(start+Z.of_nat k*step)))
     as[Less|[Equal|More]];[right;nia|contradiction|left;nia]. }
 assert(PresentN:forall k,(k<n)%nat -> sA n aT<>None).
 { intros k Bound;destruct(CellsA k n Bound ltac:(lia)(offset k)(OffsetA k Bound))as[_[b[_[Here _]]]].
   unfold aT;rewrite Here;discriminate. }
 assert(AgreeN:allocation_agree(sA n)MB0 aT) by(rewrite LastA;apply allocation_agree_sym;exact(EquivB aT)).
 assert(PresentB0:forall k,(k<n)%nat -> MB0 aT<>None).
 { intros k Bound Missing;pose proof AgreeN as E;unfold allocation_agree in E;rewrite Missing in E.
   destruct(sA n aT)eqn:Here;[contradiction|exact(PresentN k Bound eq_refl)]. }
 assert(CellsB:forall k j,(k<n)%nat -> (j<=k)%nat ->
   index_cells_agree iw dT[make_bits iw Index(start+Z.of_nat k*step)](sB O)(sB j)).
 { intros k j Bk Bj;induction j as[|j IH].
   - apply index_cells_agree_allocation;[rewrite FirstB;exact(PresentB0 k Bk)|apply allocation_agree_refl].
   - eapply index_cells_agree_trans;[apply IH;lia|];destruct(StoresB j ltac:(lia))as[u Store].
     eapply runtime_store_disjoint_cells;[exact LayoutT|exact Store|exact(OffsetA k Bk)|exact(OffsetA j ltac:(lia))|].
     exact(Disjoint k j Bk ltac:(lia)ltac:(lia)). }
 assert(ExceptA:forall k,(k<=n)%nat -> allocation_agree_except(sA k)M0 aT(fun address=>exists j,(j<k)%nat /\ cells j address)).
 { induction k as[|k IH];intros Bound.
   - rewrite FirstA;apply allocation_agree_except_of_agree,allocation_agree_refl.
   - destruct(StoresA k ltac:(lia))as[stored Store].
     pose proof(runtime_store_one_except _ _ _ _ _ _ _ _ _ _ _ LayoutT Store(OffsetA k ltac:(lia))_(IH ltac:(lia)))as E.
     eapply allocation_agree_except_weaken;[|exact E].
     intros address[[j[Bj Cj]]|Ck];[exists j;split;[lia|exact Cj]|exists k;split;[lia|exact Ck]]. }
 (* the consumer's and the fused loop in lockstep *)
 assert(Invariant:forall k,(k<=n)%nat ->
   (forall id,id<>aT -> allocation_agree(sB k)MB0 id) /\ (forall id,id<>aT -> allocation_agree(sF k)M0 id) /\
   allocation_agree_except(sF k)(sB k)aT(fun address=>exists j,(k<=j<n)%nat /\ cells j address)).
 { induction k as[|k IH];intros Bound.
   - rewrite FirstB,FirstF;split;[intros;apply allocation_agree_refl|];split;[intros;apply allocation_agree_refl|].
     apply allocation_agree_except_sym.
     pose proof(allocation_agree_except_trans _ _ _ _ _ _
       (allocation_agree_except_of_agree _ _ _(fun _=>False)(allocation_agree_sym _ _ _ AgreeN))(ExceptA n(le_n n)))as E.
     eapply allocation_agree_except_weaken;[|exact E].
     intros address[[]|[j[Bj Cj]]];exists j;split;[lia|exact Cj].
   - destruct(IH ltac:(lia))as[InvB[InvF1 InvT]].
     destruct(loop_run_steps _ _ _ _ _ _ _ LA k ltac:(lia))as[_ StepA'].
     destruct(loop_run_steps _ _ _ _ _ _ _ LB k ltac:(lia))as[_ StepB'].
     destruct(loop_run_steps _ _ _ _ _ _ _ LF k ltac:(lia))as[_ StepF'].
     assert(Cells:index_cells_agree iw dT[make_bits iw Index(start+Z.of_nat k*step)](sA(S k))(sB k)).
     { eapply index_cells_agree_trans;[apply(CellsA k n);lia|].
       eapply index_cells_agree_trans;[apply index_cells_agree_allocation;[exact(PresentN k ltac:(lia))|exact AgreeN]|].
       rewrite<-FirstB;apply CellsB;lia. }
     destruct(fused_iteration_core EA EB EF _ _ _ _ M0 MB0 _ _ _ _ _ _ bT dT bT dT TopA TopB EAT EBT LayoutT EBU LayoutT
       (loads_outside_preserved _ _ _ _ _(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA)LoadsA)
       (loads_outside_preserved _ _ _ _ _(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB)LoadsB)Global
       (OutsideA k ltac:(lia))(fun id A _=>InvB id A)(fun id A _=>InvF1 id A)
       (fun Keep=>ltac:(rewrite Dropped in Keep;discriminate))StepA' StepB' StepF' Cells)
       as[stored[u[mF2[StoreA'[StoreB'[StoreF'[FrameK[_ DropT]]]]]]]].
     rewrite(DropT Dropped)in StoreF'.
     split;[|split].
     + intros id Different;eapply allocation_agree_trans;
         [apply allocation_agree_eq;exact(FrameB k ltac:(lia)id Different)|exact(InvB id Different)].
     + intros id Different;eapply allocation_agree_trans;
         [apply allocation_agree_eq;exact(runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutT StoreF' Different)|exact(InvF1 id Different)].
     + pose proof(runtime_store_same_except _ _ _ _ _ _ _ _ _ _ _ _ LayoutT StoreF' StoreB'(OffsetA k ltac:(lia))_ InvT)as E.
       eapply allocation_agree_except_weaken;[|exact E].
       intros address[[j[Bj Cj]]Out].
       destruct(Nat.eq_dec j k)as[->|Different];[contradiction|exists j;split;[lia|exact Cj]]. }
 destruct(Invariant n(le_n n))as[InvB[InvF1 InvT]].
 rewrite LastB,LastF in *.
 apply equiv_allocation_agree;intros id;destruct(Nat.eq_dec id aT)as[->|NotT].
 - apply allocation_agree_sym;eapply allocation_agree_of_except;[|exact InvT];intros address[j[Bj _]];lia.
 - eapply allocation_agree_trans;[apply InvB;exact NotT|].
   eapply allocation_agree_trans;[apply Global;exact NotT|apply allocation_agree_sym;apply InvF1;exact NotT].
Qed.
Theorem fused_region_inplace_self : forall EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF bT dT,
 keep=false -> UB=TB ->
 (forall id,In id paramsA -> EA0 id<>None /\ EA0 id=EF0 (sigma id)) ->
 (forall id,In id paramsB -> EB0 id<>None /\ EB0 id=EF0 (rho id)) ->
 bound_link EA0 EB0 loA loB -> bound_link EA0 EB0 hiA hiB -> bound_link EA0 EB0 stA stB ->
 EA0 TA=Some bT -> EB0 TB=Some bT -> runtime_view_layout bT=Some dT -> view_offset dT=0 -> view_strides dT=[1] ->
 loads_outside_self true bodyA EA0 (view_allocation dT) (view_allocation dT) TA iA ->
 loads_outside_self false (preB++postB) EB0 (view_allocation dT) (view_allocation dT) UB iB ->
 byte_memory_equiv MB0 finalA ->
 eval_region_in_context fuelA iw cfg context ReturnExit []
   (flat_region prefixA loA hiA stA iA (store_region TA vA iA bodyA)) EA0 M0=Returned (valuesA,finalA) ->
 eval_region_in_context fuelB iw cfg context ReturnExit []
   (flat_region prefixB loB hiB stB iB (store_region UB uB iB (preB++[LoadInstruction xB TB [iB]]++postB))) EB0 MB0
   =Returned (valuesB,finalB) ->
 eval_region_in_context fuelF iw cfg context ReturnExit []
   (flat_region (PA++PB) (sigma loA) (sigma hiA) (sigma stA) (sigma iA)
     (store_region (rho UB) (rho uB) (sigma iA) (FA++keep_store keep (sigma TA) (sigma vA) (sigma iA)++FP++FQ))) EF0 M0
   =Returned (valuesF,finalF) ->
 byte_memory_equiv finalB finalF.
Proof.
 intros EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF bT dT
   Dropped Inplace ParamsA ParamsB LinkLo LinkHi LinkSt BoundTA BoundTB LayoutT OffsetT StridesT
   LoadsA LoadsB EquivB RunA RunB RunF.
 set(aT:=view_allocation dT)in *.
 destruct(flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RunA)
   as[rA[EA[mA0[loV[hiV[stV[PrefA[LoA[HiA[StA LoopA]]]]]]]]]].
 destruct(flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RunB)
   as[rB[EB[mB0[loB'[hiB'[stB'[PrefB[LoB[HiB[StB LoopB]]]]]]]]]].
 destruct(flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RunF)
   as[rF[EF[mF0[loF[hiF[stF[PrefF[LoF[HiF[StF LoopF]]]]]]]]]].
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPrefixA PrefA)as MemA0;subst mA0.
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPrefixB PrefB)as MemB0;subst mB0.
 pose proof(renamed_primitives_primitive _ _ _ _ RenamedPrefixA)as PrimPA;rewrite PrimPrefixA in PrimPA;symmetry in PrimPA.
 pose proof(renamed_primitives_primitive _ _ _ _ RenamedPrefixB)as PrimPB;rewrite PrimPrefixB in PrimPB;symmetry in PrimPB.
 assert(PrimPAB:forallb fusion_primitiveb(PA++PB)=true) by(rewrite forallb_app,PrimPA,PrimPB;reflexivity).
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPAB PrefF)as MemF0;subst mF0.
 destruct(prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PrefF)as[r1[EFa[mFa[PPA PPB]]]].
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPA PPA)as MemFa;subst mFa.
 assert(TopSubA:forall id,In id topA -> In id fusion_supportA).
 { intros id Member;right;apply in_or_app;left;exact Member. }
 assert(TopSubB:forall id,In id topB -> In id(xB::fusion_supportB)).
 { intros id Member;right;right;apply in_or_app;left;exact Member. }
 (* the prefixes *)
 assert(StartA:scoped_renamed_environment(fun id=>In id topA)sigma EA0 EF0).
 { intros id Member.
   destruct(in_dec Nat.eq_dec id(fusion_result_ids prefixA))as[Result|NotResult].
   - rewrite(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimPrefixA PrefA Result).
     symmetry;eapply(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimPA PPA).
     rewrite(renamed_primitives_results _ _ _ _ RenamedPrefixA);apply in_map;exact Result.
   - rewrite TopAShape in Member;apply in_app_or in Member as[Param|Res];[|contradiction].
     exact(proj2(ParamsA id Param)). }
 destruct(primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ M0 M0 _ _ _ _ _ _ Context PrimPrefixA RenamedPrefixA
   (scoped_renaming_injective_subset _ _ _ TopSubA InjectiveA)StartA
   ltac:(intros view Member;rewrite LoadFreeA in Member;contradiction)PrefA PPA)as[_[_ RelA1]].
 pose proof(prefix_preserves _ _ _ _ _ _ _ _ _ _ PPB)as PresFb.
 assert(StartB:scoped_renamed_environment(fun id=>In id topB)rho EB0 EFa).
 { intros id Member.
   destruct(in_dec Nat.eq_dec id(fusion_result_ids prefixB))as[Result|NotResult].
   - rewrite(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimPrefixB PrefB Result).
     symmetry;eapply(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimPB PPB).
     rewrite(renamed_primitives_results _ _ _ _ RenamedPrefixB);apply in_map;exact Result.
   - rewrite TopBShape in Member;apply in_app_or in Member as[Param|Res];[|contradiction].
     destruct(ParamsB id Param)as[Present Same].
     destruct(EB0 id)as[value|]eqn:Bound;[|contradiction].
     rewrite(prefix_preserves _ _ _ _ _ _ _ _ _ _ PPA _ _ (eq_sym Same));reflexivity. }
 destruct(primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ MB0 M0 _ _ _ _ _ _ Context PrimPrefixB RenamedPrefixB
   (scoped_renaming_injective_subset _ _ _ TopSubB InjectiveB)StartB
   ltac:(intros view Member;rewrite LoadFreeB in Member;contradiction)PrefB PPB)as[_[_ RelB1]].
 assert(TopA:forall id,In id topA -> EA id<>None /\ EA id=EF (sigma id)).
 { intros id Member;assert(Present:EA id<>None).
   { pose proof Member as Member';rewrite TopAShape in Member';apply in_app_or in Member' as[Param|Res].
     - destruct(EA0 id)as[value|]eqn:Bound;[|exfalso;exact(proj1(ParamsA id Param)Bound)].
       rewrite(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA _ _ Bound);discriminate.
     - exact(primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ PrimPrefixA PrefA Res). }
   split;[exact Present|];rewrite(RelA1 id Member).
   destruct(EFa(sigma id))as[value|]eqn:Bound;[|rewrite<-(RelA1 id Member)in Bound;contradiction].
   rewrite(PresFb _ _ Bound);reflexivity. }
 assert(TopB:forall id,In id topB -> EB id<>None /\ EB id=EF (rho id)).
 { intros id Member;split;[|exact(RelB1 id Member)].
   rewrite TopBShape in Member;apply in_app_or in Member as[Param|Res].
   - destruct(EB0 id)as[value|]eqn:Bound;[|exfalso;exact(proj1(ParamsB id Param)Bound)].
     rewrite(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB _ _ Bound);discriminate.
   - exact(primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ PrimPrefixB PrefB Res). }
 (* the loop bounds *)
 assert(ParamsA':forall id,In id paramsA -> EA0 id<>None) by(intros id Member;exact(proj1(ParamsA id Member))).
 assert(SameLookupF:forall id,In id topA -> lookup_scalar EF(sigma id)=lookup_scalar EA id).
 { intros id Member;unfold lookup_scalar;rewrite(proj2(TopA id Member));reflexivity. }
 rewrite(SameLookupF _ LowerA),LoA in LoF;injection LoF as <-.
 rewrite(SameLookupF _ UpperA),HiA in HiF;injection HiF as <-.
 rewrite(SameLookupF _ StepA),StA in StF;injection StF as <-.
 assert(SameLookupB:forall a b,bound_link EA0 EB0 a b -> lookup_scalar EB b=lookup_scalar EA a).
 { intros a b Link;unfold lookup_scalar;rewrite(bound_link_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ ParamsA' Link PrefA PrefB);reflexivity. }
 rewrite(SameLookupB _ _ LinkLo),LoA in LoB;injection LoB as <-.
 rewrite(SameLookupB _ _ LinkHi),HiA in HiB;injection HiB as <-.
 rewrite(SameLookupB _ _ LinkSt),StA in StB;injection StB as <-.
 destruct(eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopA)as[StepPositive[StartRange RunLoopA]].
 destruct(eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopB)as[_[_ RunLoopB]].
 destruct(eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopF)as[_[_ RunLoopF]].
 set(start:=loop_value iw loV)in *;set(upper:=loop_value iw hiV)in *;set(step:=loop_value iw stV)in *.
 destruct(run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopA)as[_[n[sA[FirstA[LastA LA]]]]].
 destruct(run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopB)as[_[nB[sB[FirstB[LastB LB]]]]].
 destruct(run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopF)as[_[nF[sF[FirstF[LastF LF]]]]].
 pose proof(loop_run_count _ _ _ _ _ _ _ _ _ _ LA LB)as CountB;subst nB.
 pose proof(loop_run_count _ _ _ _ _ _ _ _ _ _ LA LF)as CountF;subst nF.
 assert(Range:forall k,(k<n)%nat -> signed_index_range iw (start+Z.of_nat k*step)).
 { intros[|k]Bound;[replace(start+Z.of_nat 0*step)with start by lia;exact StartRange|].
   exact(loop_run_next _ _ _ _ _ _ _ LA k ltac:(lia)). }
 assert(EAT:EA TA=Some bT) by(apply(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA);exact BoundTA).
 assert(EBT:EB TB=Some bT) by(apply(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB);exact BoundTB).
 assert(EBU:EB UB=Some bT) by(rewrite Inplace;exact EBT).
 (* the producer alone *)
 assert(StoresA:forall k,(k<n)%nat -> exists stored,
   eval_runtime_memref_store iw cfg(execution_access_context context)(sA k)bT[make_bits iw Index(start+Z.of_nat k*step)]stored
   =Returned(sA(S k))).
 { intros k Bound;destruct(loop_run_steps _ _ _ _ _ _ _ LA k Bound)as[_ Step].
   eapply producer_iteration_store;[exact EAT|exact LayoutT|exact Step]. }
 assert(OffsetA:forall k,(k<n)%nat -> resolve_memref_access iw dT[make_bits iw Index(start+Z.of_nat k*step)]=
   Returned(Z.of_nat(storage_bytes(view_element dT))*normalize_bits iw Index(start+Z.of_nat k*step))).
 { intros k Bound;destruct(StoresA k Bound)as[stored Store].
   destruct(runtime_store_effect _ _ _ _ _ _ _ _ _ LayoutT Store)as[offset[_[_[_[Offset _]]]]].
   rewrite Offset;f_equal;exact(successful_direct_iteration_offset _ _ _ _ OffsetT StridesT Offset). }
 assert(FrameA:forall k,(k<n)%nat -> forall id,id<>aT -> sA(S k)id=sA k id).
 { intros k Bound id Different;destruct(StoresA k Bound)as[stored Store].
   exact(runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutT Store Different). }
 assert(PresentA:forall k,(k<n)%nat -> sA(S k)aT<>None).
 { intros k Bound;destruct(StoresA k Bound)as[stored Store].
   destruct(runtime_store_effect _ _ _ _ _ _ _ _ _ LayoutT Store)as[o[a[ty[bits[R[M[V[T[W Final]]]]]]]]].
   rewrite Final;unfold aT;rewrite replace_allocation_same;discriminate. }
 assert(CellsA:forall j m,(j<n)%nat -> (S j<=m<=n)%nat ->
   index_cells_agree iw dT[make_bits iw Index(start+Z.of_nat j*step)](sA(S j))(sA m)).
 { intros j m Bound Range';induction m as[|m IH];[lia|].
   destruct(Nat.eq_dec(S m)(S j))as[Same|Different].
   - rewrite Same;apply index_cells_agree_allocation;[exact(PresentA j Bound)|apply allocation_agree_refl].
   - eapply index_cells_agree_trans;[apply IH;lia|].
     destruct(StoresA m ltac:(lia))as[stored Store].
     eapply runtime_store_disjoint_cells;[exact LayoutT|exact Store|exact(OffsetA j Bound)|exact(OffsetA m ltac:(lia))|].
     assert(Distinct:normalize_bits iw Index(start+Z.of_nat j*step)<>normalize_bits iw Index(start+Z.of_nat m*step)).
     { intro E;apply normalize_index_injective in E;[nia|apply Range;exact Bound|apply Range;lia]. }
     pose proof(storage_bytes_positive(view_element dT))as Positive.
     destruct(Z.lt_total(normalize_bits iw Index(start+Z.of_nat j*step))(normalize_bits iw Index(start+Z.of_nat m*step)))
       as[Less|[Equal|More]];[right;nia|contradiction|left;nia]. }
 assert(OutsideA:forall k,(k<=n)%nat -> forall id,id<>aT -> allocation_agree(sA k)M0 id).
 { induction k as[|k IH];intros Bound id Different;[rewrite FirstA;apply allocation_agree_refl|].
   eapply allocation_agree_trans;[apply allocation_agree_eq;apply FrameA;[lia|exact Different]|apply IH;[lia|exact Different]]. }
 assert(Global:forall id,id<>aT -> allocation_agree MB0 M0 id).
 { intros id Different;eapply allocation_agree_trans;[exact(EquivB id)|rewrite<-LastA;apply OutsideA;[lia|exact Different]]. }
 (* the consumer alone, and the producer's and the consumer's writes to T *)
 assert(StoresB:forall k,(k<n)%nat -> exists u,
   eval_runtime_memref_store iw cfg(execution_access_context context)(sB k)bT[make_bits iw Index(start+Z.of_nat k*step)]u
   =Returned(sB(S k))).
 { intros k Bound;destruct(loop_run_steps _ _ _ _ _ _ _ LB k Bound)as[_ Step].
   eapply consumer_iteration_store;[exact EBU|exact LayoutT|exact Step]. }
 assert(FrameB:forall k,(k<n)%nat -> forall id,id<>aT -> sB(S k)id=sB k id).
 { intros k Bound id Different;destruct(StoresB k Bound)as[u Store].
   exact(runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutT Store Different). }
 set(offset:=fun k=>Z.of_nat(storage_bytes(view_element dT))*normalize_bits iw Index(start+Z.of_nat k*step)).
 set(cells:=fun k address=>offset k<=address<offset k+Z.of_nat(storage_bytes(view_element dT))).
 assert(Disjoint:forall j k,(j<n)%nat -> (k<n)%nat -> j<>k ->
   offset k+Z.of_nat(storage_bytes(view_element dT))<=offset j \/ offset j+Z.of_nat(storage_bytes(view_element dT))<=offset k).
 { intros j k Bj Bk Different;unfold offset.
   assert(Distinct:normalize_bits iw Index(start+Z.of_nat j*step)<>normalize_bits iw Index(start+Z.of_nat k*step)).
   { intro E;apply normalize_index_injective in E;[nia|apply Range;exact Bj|apply Range;exact Bk]. }
   pose proof(storage_bytes_positive(view_element dT))as Positive.
   destruct(Z.lt_total(normalize_bits iw Index(start+Z.of_nat j*step))(normalize_bits iw Index(start+Z.of_nat k*step)))
     as[Less|[Equal|More]];[right;nia|contradiction|left;nia]. }
 assert(PresentN:forall k,(k<n)%nat -> sA n aT<>None).
 { intros k Bound;destruct(CellsA k n Bound ltac:(lia)(offset k)(OffsetA k Bound))as[_[b[_[Here _]]]].
   unfold aT;rewrite Here;discriminate. }
 assert(AgreeN:allocation_agree(sA n)MB0 aT) by(rewrite LastA;apply allocation_agree_sym;exact(EquivB aT)).
 assert(PresentB0:forall k,(k<n)%nat -> MB0 aT<>None).
 { intros k Bound Missing;pose proof AgreeN as E;unfold allocation_agree in E;rewrite Missing in E.
   destruct(sA n aT)eqn:Here;[contradiction|exact(PresentN k Bound eq_refl)]. }
 assert(CellsB:forall k j,(k<n)%nat -> (j<=k)%nat ->
   index_cells_agree iw dT[make_bits iw Index(start+Z.of_nat k*step)](sB O)(sB j)).
 { intros k j Bk Bj;induction j as[|j IH].
   - apply index_cells_agree_allocation;[rewrite FirstB;exact(PresentB0 k Bk)|apply allocation_agree_refl].
   - eapply index_cells_agree_trans;[apply IH;lia|];destruct(StoresB j ltac:(lia))as[u Store].
     eapply runtime_store_disjoint_cells;[exact LayoutT|exact Store|exact(OffsetA k Bk)|exact(OffsetA j ltac:(lia))|].
     exact(Disjoint k j Bk ltac:(lia)ltac:(lia)). }
 assert(ExceptA:forall k,(k<=n)%nat -> allocation_agree_except(sA k)M0 aT(fun address=>exists j,(j<k)%nat /\ cells j address)).
 { induction k as[|k IH];intros Bound.
   - rewrite FirstA;apply allocation_agree_except_of_agree,allocation_agree_refl.
   - destruct(StoresA k ltac:(lia))as[stored Store].
     pose proof(runtime_store_one_except _ _ _ _ _ _ _ _ _ _ _ LayoutT Store(OffsetA k ltac:(lia))_(IH ltac:(lia)))as E.
     eapply allocation_agree_except_weaken;[|exact E].
     intros address[[j[Bj Cj]]|Ck];[exists j;split;[lia|exact Cj]|exists k;split;[lia|exact Ck]]. }
 assert(PresentM0:(0<n)%nat -> M0 aT<>None).
 { intros Positive;destruct(StoresA O Positive)as[stored Store].
   destruct(runtime_store_effect _ _ _ _ _ _ _ _ _ LayoutT Store)as[o[a[ty[bits[R[M _]]]]]].
   rewrite FirstA in M;unfold aT;rewrite M;discriminate. }
 assert(ViewA:forall j k,(k<=j)%nat -> (j<n)%nat ->
   index_view_agree iw dT[make_bits iw Index(start+Z.of_nat j*step)]M0(sA k)).
 { intros j k Bj Bn;induction k as[|k IH].
   - rewrite FirstA;apply index_view_agree_of_agree;[apply PresentM0;lia|apply allocation_agree_refl].
   - eapply index_view_agree_trans;[apply IH;lia|];destruct(StoresA k ltac:(lia))as[stored Store].
     eapply runtime_store_disjoint_view;[exact LayoutT|exact Store|exact(OffsetA j Bn)|exact(OffsetA k ltac:(lia))|].
     exact(Disjoint j k Bn ltac:(lia)ltac:(lia)). }
 (* the consumer's and the fused loop in lockstep *)
 assert(Invariant:forall k,(k<=n)%nat ->
   (forall id,id<>aT -> allocation_agree(sB k)MB0 id) /\ (forall id,id<>aT -> allocation_agree(sF k)M0 id) /\
   allocation_agree_except(sF k)(sB k)aT(fun address=>exists j,(k<=j<n)%nat /\ cells j address) /\
   (forall j,(k<=j)%nat -> (j<n)%nat -> index_view_agree iw dT[make_bits iw Index(start+Z.of_nat j*step)]M0(sF k))).
 { induction k as[|k IH];intros Bound.
   - rewrite FirstB,FirstF;split;[intros;apply allocation_agree_refl|];split;[intros;apply allocation_agree_refl|].
     split;[|intros j _ Bj;apply index_view_agree_of_agree;[apply PresentM0;lia|apply allocation_agree_refl]].
     apply allocation_agree_except_sym.
     pose proof(allocation_agree_except_trans _ _ _ _ _ _
       (allocation_agree_except_of_agree _ _ _(fun _=>False)(allocation_agree_sym _ _ _ AgreeN))(ExceptA n(le_n n)))as E.
     eapply allocation_agree_except_weaken;[|exact E].
     intros address[[]|[j[Bj Cj]]];exists j;split;[lia|exact Cj].
   - destruct(IH ltac:(lia))as[InvB[InvF1[InvT InvV]]].
     destruct(loop_run_steps _ _ _ _ _ _ _ LA k ltac:(lia))as[_ StepA'].
     destruct(loop_run_steps _ _ _ _ _ _ _ LB k ltac:(lia))as[_ StepB'].
     destruct(loop_run_steps _ _ _ _ _ _ _ LF k ltac:(lia))as[_ StepF'].
     assert(Cells:index_cells_agree iw dT[make_bits iw Index(start+Z.of_nat k*step)](sA(S k))(sB k)).
     { eapply index_cells_agree_trans;[apply(CellsA k n);lia|].
       eapply index_cells_agree_trans;[apply index_cells_agree_allocation;[exact(PresentN k ltac:(lia))|exact AgreeN]|].
       rewrite<-FirstB;apply CellsB;lia. }
     assert(SelfA:index_view_agree iw dT[make_bits iw Index(start+Z.of_nat k*step)](sA k)(sF k)).
     { eapply index_view_agree_trans;[apply index_view_agree_sym;apply ViewA;lia|apply InvV;lia]. }
     destruct(fused_iteration_self true false EA EB EF _ _ _ _ M0 MB0 _ _ _ _ _ _ bT dT bT dT TopA TopB EAT EBT LayoutT EBU LayoutT
       (loads_outside_self_preserved _ _ _ _ _ _ _ _(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA)LoadsA)
       (loads_outside_self_preserved _ _ _ _ _ _ _ _(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB)LoadsB)
       (fun _=>SelfA)(fun F=>ltac:(discriminate))(fun F=>ltac:(discriminate))Global
       (OutsideA k ltac:(lia))(fun id A _=>InvB id A)(fun id A _=>InvF1 id A)
       (fun Keep=>ltac:(rewrite Dropped in Keep;discriminate))StepA' StepB' StepF' Cells)
       as[stored[u[mF2[StoreA'[StoreB'[StoreF'[FrameK[_ DropT]]]]]]]].
     rewrite(DropT Dropped)in StoreF'.
     split;[|split;[|split]].
     + intros id Different;eapply allocation_agree_trans;
         [apply allocation_agree_eq;exact(FrameB k ltac:(lia)id Different)|exact(InvB id Different)].
     + intros id Different;eapply allocation_agree_trans;
         [apply allocation_agree_eq;exact(runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutT StoreF' Different)|exact(InvF1 id Different)].
     + pose proof(runtime_store_same_except _ _ _ _ _ _ _ _ _ _ _ _ LayoutT StoreF' StoreB'(OffsetA k ltac:(lia))_ InvT)as E.
       eapply allocation_agree_except_weaken;[|exact E].
       intros address[[j[Bj Cj]]Out].
       destruct(Nat.eq_dec j k)as[->|Different];[contradiction|exists j;split;[lia|exact Cj]].
     + intros j Bj Bn;eapply index_view_agree_trans;[apply InvV;lia|].
       eapply runtime_store_disjoint_view;[exact LayoutT|exact StoreF'|exact(OffsetA j Bn)|exact(OffsetA k ltac:(lia))|].
       exact(Disjoint j k Bn ltac:(lia)ltac:(lia)). }
 destruct(Invariant n(le_n n))as[InvB[InvF1[InvT _]]].
 rewrite LastB,LastF in *.
 apply equiv_allocation_agree;intros id;destruct(Nat.eq_dec id aT)as[->|NotT].
 - apply allocation_agree_sym;eapply allocation_agree_of_except;[|exact InvT];intros address[j[Bj _]];lia.
 - eapply allocation_agree_trans;[apply InvB;exact NotT|].
   eapply allocation_agree_trans;[apply Global;exact NotT|apply allocation_agree_sym;apply InvF1;exact NotT].
Qed.
Theorem fused_region_drop_self_mode : forall selfA EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF bT dT bU dU,
 keep=false ->
 (forall id,In id paramsA -> EA0 id<>None /\ EA0 id=EF0 (sigma id)) ->
 (forall id,In id paramsB -> EB0 id<>None /\ EB0 id=EF0 (rho id)) ->
 bound_link EA0 EB0 loA loB -> bound_link EA0 EB0 hiA hiB -> bound_link EA0 EB0 stA stB ->
 EA0 TA=Some bT -> EB0 TB=Some bT -> runtime_view_layout bT=Some dT -> view_offset dT=0 -> view_strides dT=[1] ->
 EB0 UB=Some bU -> runtime_view_layout bU=Some dU -> view_offset dU=0 -> view_strides dU=[1] ->
 view_allocation dT<>view_allocation dU ->
 loads_outside_self selfA bodyA EA0 (view_allocation dT) (view_allocation dU) TA iA ->
 loads_outside_self true (preB++postB) EB0 (view_allocation dT) (view_allocation dU) UB iB ->
 byte_memory_equiv MB0 finalA ->
 eval_region_in_context fuelA iw cfg context ReturnExit []
   (flat_region prefixA loA hiA stA iA (store_region TA vA iA bodyA)) EA0 M0=Returned (valuesA,finalA) ->
 eval_region_in_context fuelB iw cfg context ReturnExit []
   (flat_region prefixB loB hiB stB iB (store_region UB uB iB (preB++[LoadInstruction xB TB [iB]]++postB))) EB0 MB0
   =Returned (valuesB,finalB) ->
 eval_region_in_context fuelF iw cfg context ReturnExit []
   (flat_region (PA++PB) (sigma loA) (sigma hiA) (sigma stA) (sigma iA)
     (store_region (rho UB) (rho uB) (sigma iA) (FA++keep_store keep (sigma TA) (sigma vA) (sigma iA)++FP++FQ))) EF0 M0
   =Returned (valuesF,finalF) ->
 byte_memory_equiv_outside (view_allocation dT) finalB finalF.
Proof.
 intros selfA EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF bT dT bU dU
   Dropped ParamsA ParamsB LinkLo LinkHi LinkSt BoundTA BoundTB LayoutT OffsetT StridesT BoundUB LayoutU OffsetU0 StridesU DistinctTU
   LoadsA LoadsB EquivB RunA RunB RunF.
 set(aT:=view_allocation dT)in *;set(aU:=view_allocation dU)in *.
 destruct(flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RunA)
   as[rA[EA[mA0[loV[hiV[stV[PrefA[LoA[HiA[StA LoopA]]]]]]]]]].
 destruct(flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RunB)
   as[rB[EB[mB0[loB'[hiB'[stB'[PrefB[LoB[HiB[StB LoopB]]]]]]]]]].
 destruct(flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RunF)
   as[rF[EF[mF0[loF[hiF[stF[PrefF[LoF[HiF[StF LoopF]]]]]]]]]].
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPrefixA PrefA)as MemA0;subst mA0.
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPrefixB PrefB)as MemB0;subst mB0.
 pose proof(renamed_primitives_primitive _ _ _ _ RenamedPrefixA)as PrimPA;rewrite PrimPrefixA in PrimPA;symmetry in PrimPA.
 pose proof(renamed_primitives_primitive _ _ _ _ RenamedPrefixB)as PrimPB;rewrite PrimPrefixB in PrimPB;symmetry in PrimPB.
 assert(PrimPAB:forallb fusion_primitiveb(PA++PB)=true) by(rewrite forallb_app,PrimPA,PrimPB;reflexivity).
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPAB PrefF)as MemF0;subst mF0.
 destruct(prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PrefF)as[r1[EFa[mFa[PPA PPB]]]].
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPA PPA)as MemFa;subst mFa.
 assert(TopSubA:forall id,In id topA -> In id fusion_supportA).
 { intros id Member;right;apply in_or_app;left;exact Member. }
 assert(TopSubB:forall id,In id topB -> In id(xB::fusion_supportB)).
 { intros id Member;right;right;apply in_or_app;left;exact Member. }
 (* the prefixes *)
 assert(StartA:scoped_renamed_environment(fun id=>In id topA)sigma EA0 EF0).
 { intros id Member.
   destruct(in_dec Nat.eq_dec id(fusion_result_ids prefixA))as[Result|NotResult].
   - rewrite(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimPrefixA PrefA Result).
     symmetry;eapply(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimPA PPA).
     rewrite(renamed_primitives_results _ _ _ _ RenamedPrefixA);apply in_map;exact Result.
   - rewrite TopAShape in Member;apply in_app_or in Member as[Param|Res];[|contradiction].
     exact(proj2(ParamsA id Param)). }
 destruct(primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ M0 M0 _ _ _ _ _ _ Context PrimPrefixA RenamedPrefixA
   (scoped_renaming_injective_subset _ _ _ TopSubA InjectiveA)StartA
   ltac:(intros view Member;rewrite LoadFreeA in Member;contradiction)PrefA PPA)as[_[_ RelA1]].
 pose proof(prefix_preserves _ _ _ _ _ _ _ _ _ _ PPB)as PresFb.
 assert(StartB:scoped_renamed_environment(fun id=>In id topB)rho EB0 EFa).
 { intros id Member.
   destruct(in_dec Nat.eq_dec id(fusion_result_ids prefixB))as[Result|NotResult].
   - rewrite(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimPrefixB PrefB Result).
     symmetry;eapply(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimPB PPB).
     rewrite(renamed_primitives_results _ _ _ _ RenamedPrefixB);apply in_map;exact Result.
   - rewrite TopBShape in Member;apply in_app_or in Member as[Param|Res];[|contradiction].
     destruct(ParamsB id Param)as[Present Same].
     destruct(EB0 id)as[value|]eqn:Bound;[|contradiction].
     rewrite(prefix_preserves _ _ _ _ _ _ _ _ _ _ PPA _ _ (eq_sym Same));reflexivity. }
 destruct(primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ MB0 M0 _ _ _ _ _ _ Context PrimPrefixB RenamedPrefixB
   (scoped_renaming_injective_subset _ _ _ TopSubB InjectiveB)StartB
   ltac:(intros view Member;rewrite LoadFreeB in Member;contradiction)PrefB PPB)as[_[_ RelB1]].
 assert(TopA:forall id,In id topA -> EA id<>None /\ EA id=EF (sigma id)).
 { intros id Member;assert(Present:EA id<>None).
   { pose proof Member as Member';rewrite TopAShape in Member';apply in_app_or in Member' as[Param|Res].
     - destruct(EA0 id)as[value|]eqn:Bound;[|exfalso;exact(proj1(ParamsA id Param)Bound)].
       rewrite(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA _ _ Bound);discriminate.
     - exact(primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ PrimPrefixA PrefA Res). }
   split;[exact Present|];rewrite(RelA1 id Member).
   destruct(EFa(sigma id))as[value|]eqn:Bound;[|rewrite<-(RelA1 id Member)in Bound;contradiction].
   rewrite(PresFb _ _ Bound);reflexivity. }
 assert(TopB:forall id,In id topB -> EB id<>None /\ EB id=EF (rho id)).
 { intros id Member;split;[|exact(RelB1 id Member)].
   rewrite TopBShape in Member;apply in_app_or in Member as[Param|Res].
   - destruct(EB0 id)as[value|]eqn:Bound;[|exfalso;exact(proj1(ParamsB id Param)Bound)].
     rewrite(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB _ _ Bound);discriminate.
   - exact(primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ PrimPrefixB PrefB Res). }
 (* the loop bounds *)
 assert(ParamsA':forall id,In id paramsA -> EA0 id<>None) by(intros id Member;exact(proj1(ParamsA id Member))).
 assert(SameLookupF:forall id,In id topA -> lookup_scalar EF(sigma id)=lookup_scalar EA id).
 { intros id Member;unfold lookup_scalar;rewrite(proj2(TopA id Member));reflexivity. }
 rewrite(SameLookupF _ LowerA),LoA in LoF;injection LoF as <-.
 rewrite(SameLookupF _ UpperA),HiA in HiF;injection HiF as <-.
 rewrite(SameLookupF _ StepA),StA in StF;injection StF as <-.
 assert(SameLookupB:forall a b,bound_link EA0 EB0 a b -> lookup_scalar EB b=lookup_scalar EA a).
 { intros a b Link;unfold lookup_scalar;rewrite(bound_link_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ ParamsA' Link PrefA PrefB);reflexivity. }
 rewrite(SameLookupB _ _ LinkLo),LoA in LoB;injection LoB as <-.
 rewrite(SameLookupB _ _ LinkHi),HiA in HiB;injection HiB as <-.
 rewrite(SameLookupB _ _ LinkSt),StA in StB;injection StB as <-.
 destruct(eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopA)as[StepPositive[StartRange RunLoopA]].
 destruct(eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopB)as[_[_ RunLoopB]].
 destruct(eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopF)as[_[_ RunLoopF]].
 set(start:=loop_value iw loV)in *;set(upper:=loop_value iw hiV)in *;set(step:=loop_value iw stV)in *.
 destruct(run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopA)as[_[n[sA[FirstA[LastA LA]]]]].
 destruct(run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopB)as[_[nB[sB[FirstB[LastB LB]]]]].
 destruct(run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopF)as[_[nF[sF[FirstF[LastF LF]]]]].
 pose proof(loop_run_count _ _ _ _ _ _ _ _ _ _ LA LB)as CountB;subst nB.
 pose proof(loop_run_count _ _ _ _ _ _ _ _ _ _ LA LF)as CountF;subst nF.
 assert(Range:forall k,(k<n)%nat -> signed_index_range iw (start+Z.of_nat k*step)).
 { intros[|k]Bound;[replace(start+Z.of_nat 0*step)with start by lia;exact StartRange|].
   exact(loop_run_next _ _ _ _ _ _ _ LA k ltac:(lia)). }
 assert(EAT:EA TA=Some bT) by(apply(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA);exact BoundTA).
 assert(EBT:EB TB=Some bT) by(apply(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB);exact BoundTB).
 assert(EBU:EB UB=Some bU) by(apply(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB);exact BoundUB).
 (* the producer alone *)
 assert(StoresA:forall k,(k<n)%nat -> exists stored,
   eval_runtime_memref_store iw cfg(execution_access_context context)(sA k)bT[make_bits iw Index(start+Z.of_nat k*step)]stored
   =Returned(sA(S k))).
 { intros k Bound;destruct(loop_run_steps _ _ _ _ _ _ _ LA k Bound)as[_ Step].
   eapply producer_iteration_store;[exact EAT|exact LayoutT|exact Step]. }
 assert(OffsetA:forall k,(k<n)%nat -> resolve_memref_access iw dT[make_bits iw Index(start+Z.of_nat k*step)]=
   Returned(Z.of_nat(storage_bytes(view_element dT))*normalize_bits iw Index(start+Z.of_nat k*step))).
 { intros k Bound;destruct(StoresA k Bound)as[stored Store].
   destruct(runtime_store_effect _ _ _ _ _ _ _ _ _ LayoutT Store)as[offset[_[_[_[Offset _]]]]].
   rewrite Offset;f_equal;exact(successful_direct_iteration_offset _ _ _ _ OffsetT StridesT Offset). }
 assert(FrameA:forall k,(k<n)%nat -> forall id,id<>aT -> sA(S k)id=sA k id).
 { intros k Bound id Different;destruct(StoresA k Bound)as[stored Store].
   exact(runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutT Store Different). }
 assert(PresentA:forall k,(k<n)%nat -> sA(S k)aT<>None).
 { intros k Bound;destruct(StoresA k Bound)as[stored Store].
   destruct(runtime_store_effect _ _ _ _ _ _ _ _ _ LayoutT Store)as[o[a[ty[bits[R[M[V[T[W Final]]]]]]]]].
   rewrite Final;unfold aT;rewrite replace_allocation_same;discriminate. }
 assert(CellsA:forall j m,(j<n)%nat -> (S j<=m<=n)%nat ->
   index_cells_agree iw dT[make_bits iw Index(start+Z.of_nat j*step)](sA(S j))(sA m)).
 { intros j m Bound Range';induction m as[|m IH];[lia|].
   destruct(Nat.eq_dec(S m)(S j))as[Same|Different].
   - rewrite Same;apply index_cells_agree_allocation;[exact(PresentA j Bound)|apply allocation_agree_refl].
   - eapply index_cells_agree_trans;[apply IH;lia|].
     destruct(StoresA m ltac:(lia))as[stored Store].
     eapply runtime_store_disjoint_cells;[exact LayoutT|exact Store|exact(OffsetA j Bound)|exact(OffsetA m ltac:(lia))|].
     assert(Distinct:normalize_bits iw Index(start+Z.of_nat j*step)<>normalize_bits iw Index(start+Z.of_nat m*step)).
     { intro E;apply normalize_index_injective in E;[nia|apply Range;exact Bound|apply Range;lia]. }
     pose proof(storage_bytes_positive(view_element dT))as Positive.
     destruct(Z.lt_total(normalize_bits iw Index(start+Z.of_nat j*step))(normalize_bits iw Index(start+Z.of_nat m*step)))
       as[Less|[Equal|More]];[right;nia|contradiction|left;nia]. }
 assert(OutsideA:forall k,(k<=n)%nat -> forall id,id<>aT -> allocation_agree(sA k)M0 id).
 { induction k as[|k IH];intros Bound id Different;[rewrite FirstA;apply allocation_agree_refl|].
   eapply allocation_agree_trans;[apply allocation_agree_eq;apply FrameA;[lia|exact Different]|apply IH;[lia|exact Different]]. }
 assert(Global:forall id,id<>aT -> allocation_agree MB0 M0 id).
 { intros id Different;eapply allocation_agree_trans;[exact(EquivB id)|rewrite<-LastA;apply OutsideA;[lia|exact Different]]. }
 (* the consumer alone, and the fused loop's writes to U *)
 assert(StoresB:forall k,(k<n)%nat -> exists u,
   eval_runtime_memref_store iw cfg(execution_access_context context)(sB k)bU[make_bits iw Index(start+Z.of_nat k*step)]u
   =Returned(sB(S k))).
 { intros k Bound;destruct(loop_run_steps _ _ _ _ _ _ _ LB k Bound)as[_ Step].
   eapply consumer_iteration_store;[exact EBU|exact LayoutU|exact Step]. }
 assert(OffsetU:forall k,(k<n)%nat -> resolve_memref_access iw dU[make_bits iw Index(start+Z.of_nat k*step)]=
   Returned(Z.of_nat(storage_bytes(view_element dU))*normalize_bits iw Index(start+Z.of_nat k*step))).
 { intros k Bound;destruct(StoresB k Bound)as[u Store].
   destruct(runtime_store_effect _ _ _ _ _ _ _ _ _ LayoutU Store)as[offset[_[_[_[Offset _]]]]].
   rewrite Offset;f_equal;exact(successful_direct_iteration_offset _ _ _ _ OffsetU0 StridesU Offset). }
 assert(DisjointU:forall j k,(j<n)%nat -> (k<n)%nat -> j<>k ->
   Z.of_nat(storage_bytes(view_element dU))*normalize_bits iw Index(start+Z.of_nat k*step)+Z.of_nat(storage_bytes(view_element dU))<=
     Z.of_nat(storage_bytes(view_element dU))*normalize_bits iw Index(start+Z.of_nat j*step) \/
   Z.of_nat(storage_bytes(view_element dU))*normalize_bits iw Index(start+Z.of_nat j*step)+Z.of_nat(storage_bytes(view_element dU))<=
     Z.of_nat(storage_bytes(view_element dU))*normalize_bits iw Index(start+Z.of_nat k*step)).
 { intros j k Bj Bk Different.
   assert(Distinct:normalize_bits iw Index(start+Z.of_nat j*step)<>normalize_bits iw Index(start+Z.of_nat k*step)).
   { intro E;apply normalize_index_injective in E;[nia|apply Range;exact Bj|apply Range;exact Bk]. }
   pose proof(storage_bytes_positive(view_element dU))as Positive.
   destruct(Z.lt_total(normalize_bits iw Index(start+Z.of_nat j*step))(normalize_bits iw Index(start+Z.of_nat k*step)))
     as[Less|[Equal|More]];[right;nia|contradiction|left;nia]. }
 assert(FrameB:forall k,(k<n)%nat -> forall id,id<>aU -> sB(S k)id=sB k id).
 { intros k Bound id Different;destruct(StoresB k Bound)as[u Store].
   exact(runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutU Store Different). }
 assert(PresentU:(0<n)%nat -> MB0 aU<>None).
 { intros Positive;destruct(StoresB O Positive)as[u Store].
   destruct(runtime_store_effect _ _ _ _ _ _ _ _ _ LayoutU Store)as[o[a[ty[bits[R[M _]]]]]].
   rewrite FirstB in M;unfold aU;rewrite M;discriminate. }
 assert(AgreeU0:allocation_agree MB0 M0 aU) by(apply Global;intro E;apply DistinctTU;symmetry;exact E).
 assert(PresentM0U:(0<n)%nat -> M0 aU<>None).
 { intros Positive Missing;pose proof AgreeU0 as E;unfold allocation_agree in E;rewrite Missing in E.
   destruct(MB0 aU)eqn:Here;[contradiction|exact(PresentU Positive eq_refl)]. }
 assert(ViewB:forall j k,(k<=j)%nat -> (j<n)%nat ->
   index_view_agree iw dU[make_bits iw Index(start+Z.of_nat j*step)]MB0(sB k)).
 { intros j k Bj Bn;induction k as[|k IH].
   - rewrite FirstB;apply index_view_agree_of_agree;[apply PresentU;lia|apply allocation_agree_refl].
   - eapply index_view_agree_trans;[apply IH;lia|];destruct(StoresB k ltac:(lia))as[u Store].
     eapply runtime_store_disjoint_view;[exact LayoutU|exact Store|exact(OffsetU j Bn)|exact(OffsetU k ltac:(lia))|].
     exact(DisjointU j k Bn ltac:(lia)ltac:(lia)). }
 assert(DisjointT:forall j k,(j<n)%nat -> (k<n)%nat -> j<>k ->
   Z.of_nat(storage_bytes(view_element dT))*normalize_bits iw Index(start+Z.of_nat k*step)+Z.of_nat(storage_bytes(view_element dT))<=
     Z.of_nat(storage_bytes(view_element dT))*normalize_bits iw Index(start+Z.of_nat j*step) \/
   Z.of_nat(storage_bytes(view_element dT))*normalize_bits iw Index(start+Z.of_nat j*step)+Z.of_nat(storage_bytes(view_element dT))<=
     Z.of_nat(storage_bytes(view_element dT))*normalize_bits iw Index(start+Z.of_nat k*step)).
 { intros j k Bj Bk Different.
   assert(Distinct:normalize_bits iw Index(start+Z.of_nat j*step)<>normalize_bits iw Index(start+Z.of_nat k*step)).
   { intro E;apply normalize_index_injective in E;[nia|apply Range;exact Bj|apply Range;exact Bk]. }
   pose proof(storage_bytes_positive(view_element dT))as Positive.
   destruct(Z.lt_total(normalize_bits iw Index(start+Z.of_nat j*step))(normalize_bits iw Index(start+Z.of_nat k*step)))
     as[Less|[Equal|More]];[right;nia|contradiction|left;nia]. }
 assert(PresentM0:(0<n)%nat -> M0 aT<>None).
 { intros Positive;destruct(StoresA O Positive)as[stored Store].
   destruct(runtime_store_effect _ _ _ _ _ _ _ _ _ LayoutT Store)as[o[a[ty[bits[R[M _]]]]]].
   rewrite FirstA in M;unfold aT;rewrite M;discriminate. }
 assert(ViewA:forall j k,(k<=j)%nat -> (j<n)%nat ->
   index_view_agree iw dT[make_bits iw Index(start+Z.of_nat j*step)]M0(sA k)).
 { intros j k Bj Bn;induction k as[|k IH].
   - rewrite FirstA;apply index_view_agree_of_agree;[apply PresentM0;lia|apply allocation_agree_refl].
   - eapply index_view_agree_trans;[apply IH;lia|];destruct(StoresA k ltac:(lia))as[stored Store].
     eapply runtime_store_disjoint_view;[exact LayoutT|exact Store|exact(OffsetA j Bn)|exact(OffsetA k ltac:(lia))|].
     exact(DisjointT j k Bn ltac:(lia)ltac:(lia)). }
 assert(AgreeN:allocation_agree(sA n)MB0 aT) by(rewrite LastA;apply allocation_agree_sym;exact(EquivB aT)).
 assert(PresentN:forall k,(k<n)%nat -> sA n aT<>None).
 { intros k Bound;destruct(CellsA k n Bound ltac:(lia)_(OffsetA k Bound))as[_[b[_[Here _]]]].
   unfold aT;rewrite Here;discriminate. }
 assert(PresentB0:forall k,(k<n)%nat -> MB0 aT<>None).
 { intros k Bound Missing;pose proof AgreeN as E;unfold allocation_agree in E;rewrite Missing in E.
   destruct(sA n aT)eqn:Here;[contradiction|exact(PresentN k Bound eq_refl)]. }
 (* the consumer's and the fused loop in lockstep *)
 assert(Invariant:forall k,(k<=n)%nat ->
   (forall id,id<>aU -> allocation_agree(sB k)MB0 id) /\ (forall id,id<>aU -> allocation_agree(sF k)M0 id) /\
   allocation_agree(sF k)(sB k)aU /\
   (forall j,(k<=j)%nat -> (j<n)%nat -> index_view_agree iw dU[make_bits iw Index(start+Z.of_nat j*step)]M0(sF k))).
 { induction k as[|k IH];intros Bound.
   - rewrite FirstB,FirstF;split;[intros;apply allocation_agree_refl|];split;[intros;apply allocation_agree_refl|].
     split;[apply allocation_agree_sym;exact AgreeU0|].
     intros j _ Bj;apply index_view_agree_of_agree;[apply PresentM0U;lia|apply allocation_agree_refl].
   - destruct(IH ltac:(lia))as[InvB[InvF1[InvF2 InvV]]].
     destruct(loop_run_steps _ _ _ _ _ _ _ LA k ltac:(lia))as[_ StepA'].
     destruct(loop_run_steps _ _ _ _ _ _ _ LB k ltac:(lia))as[_ StepB'].
     destruct(loop_run_steps _ _ _ _ _ _ _ LF k ltac:(lia))as[_ StepF'].
     assert(Cells:index_cells_agree iw dT[make_bits iw Index(start+Z.of_nat k*step)](sA(S k))(sB k)).
     { eapply index_cells_agree_trans;[apply(CellsA k n);lia|].
       eapply index_cells_agree_trans;[apply index_cells_agree_allocation;[exact(PresentN k ltac:(lia))|exact AgreeN]|].
       apply index_cells_agree_allocation;[exact(PresentB0 k ltac:(lia))|].
       apply allocation_agree_sym;apply InvB;exact DistinctTU. }
     assert(SelfB:index_view_agree iw dU[make_bits iw Index(start+Z.of_nat k*step)](sB k)(sF k)).
     { eapply index_view_agree_trans;[apply index_view_agree_sym;apply ViewB;lia|].
       eapply index_view_agree_trans;[apply index_view_agree_of_agree;[apply PresentU;lia|exact AgreeU0]|apply InvV;lia]. }
     assert(SelfA:index_view_agree iw dT[make_bits iw Index(start+Z.of_nat k*step)](sA k)(sF k)).
     { eapply index_view_agree_trans;[apply index_view_agree_sym;apply ViewA;lia|].
       apply index_view_agree_of_agree;[apply PresentM0;lia|apply allocation_agree_sym;apply InvF1;exact DistinctTU]. }
     destruct(fused_iteration_self selfA true EA EB EF _ _ _ _ M0 MB0 _ _ _ _ _ _ bT dT bU dU TopA TopB EAT EBT LayoutT EBU LayoutU
       (loads_outside_self_preserved _ _ _ _ _ _ _ _(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA)LoadsA)
       (loads_outside_self_preserved _ _ _ _ _ _ _ _(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB)LoadsB)
       (fun _=>SelfA)(fun _=>SelfB)(fun _ Keep=>ltac:(rewrite Dropped in Keep;discriminate))Global
       (OutsideA k ltac:(lia))(fun id _ B=>InvB id B)(fun id _ B=>InvF1 id B)
       (fun Keep=>ltac:(rewrite Dropped in Keep;discriminate))StepA' StepB' StepF' Cells)
       as[stored[u[mF2[StoreA'[StoreB'[StoreF'[FrameK[_ DropT]]]]]]]].
     rewrite(DropT Dropped)in StoreF'.
     split;[|split;[|split]].
     + intros id Different;eapply allocation_agree_trans;
         [apply allocation_agree_eq;exact(FrameB k ltac:(lia)id Different)|exact(InvB id Different)].
     + intros id NotU;eapply allocation_agree_trans;
         [apply allocation_agree_eq;exact(runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutU StoreF' NotU)|exact(InvF1 id NotU)].
     + destruct(runtime_store_agree _ _ _ _ _ _ _ _ _ _ LayoutU(allocation_agree_sym _ _ _ InvF2)StoreB')as[other[Other Agree]].
       rewrite StoreF' in Other;injection Other as <-;apply allocation_agree_sym;exact Agree.
     + intros j Bj Bn;eapply index_view_agree_trans;[apply InvV;lia|].
       eapply runtime_store_disjoint_view;[exact LayoutU|exact StoreF'|exact(OffsetU j Bn)|exact(OffsetU k ltac:(lia))|].
       exact(DisjointU j k Bn ltac:(lia)ltac:(lia)). }
 destruct(Invariant n(le_n n))as[InvB[InvF1[InvF2 _]]].
 rewrite LastB,LastF in *.
 intros id NotT;destruct(Nat.eq_dec id aU)as[->|NotU].
 - apply allocation_agree_sym;exact InvF2.
 - eapply allocation_agree_trans;[apply InvB;exact NotU|].
   eapply allocation_agree_trans;[apply Global;exact NotT|apply allocation_agree_sym;apply InvF1;assumption].
Qed.

Theorem fused_region_drop_self : forall EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF bT dT bU dU,
 keep=false ->
 (forall id,In id paramsA -> EA0 id<>None /\ EA0 id=EF0 (sigma id)) ->
 (forall id,In id paramsB -> EB0 id<>None /\ EB0 id=EF0 (rho id)) ->
 bound_link EA0 EB0 loA loB -> bound_link EA0 EB0 hiA hiB -> bound_link EA0 EB0 stA stB ->
 EA0 TA=Some bT -> EB0 TB=Some bT -> runtime_view_layout bT=Some dT -> view_offset dT=0 -> view_strides dT=[1] ->
 EB0 UB=Some bU -> runtime_view_layout bU=Some dU -> view_offset dU=0 -> view_strides dU=[1] ->
 view_allocation dT<>view_allocation dU ->
 loads_outside_self false bodyA EA0 (view_allocation dT) (view_allocation dU) TA iA ->
 loads_outside_self true (preB++postB) EB0 (view_allocation dT) (view_allocation dU) UB iB ->
 byte_memory_equiv MB0 finalA ->
 eval_region_in_context fuelA iw cfg context ReturnExit []
   (flat_region prefixA loA hiA stA iA (store_region TA vA iA bodyA)) EA0 M0=Returned (valuesA,finalA) ->
 eval_region_in_context fuelB iw cfg context ReturnExit []
   (flat_region prefixB loB hiB stB iB (store_region UB uB iB (preB++[LoadInstruction xB TB [iB]]++postB))) EB0 MB0
   =Returned (valuesB,finalB) ->
 eval_region_in_context fuelF iw cfg context ReturnExit []
   (flat_region (PA++PB) (sigma loA) (sigma hiA) (sigma stA) (sigma iA)
     (store_region (rho UB) (rho uB) (sigma iA) (FA++keep_store keep (sigma TA) (sigma vA) (sigma iA)++FP++FQ))) EF0 M0
   =Returned (valuesF,finalF) ->
 byte_memory_equiv_outside (view_allocation dT) finalB finalF.
Proof. exact (fused_region_drop_self_mode false). Qed.

End Iteration.
