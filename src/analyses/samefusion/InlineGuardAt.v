(** * Guarded producer inlining at any start memories (form F3g, multi-consumer, #1638).
    [guard_kernel_fusion] (InlineGuardForm.v) relates the consumer [B] run
    right after the producer [A] to the fused kernel [F] run from [A]'s start
    memory. When [A] is inlined into several consumers, later consumers start
    from memories that other stages have changed. This file states the same
    simulation for any start memories [MB0] (of [B]) and [MF0] (of [F]):
    they agree outside [T]'s allocation, [MB0] holds [A]'s output on [T],
    and [MF0] still holds [A]'s start memory [M0] on [T] and on every
    allocation [A] loads. The check is [guard_check] unchanged. No premise,
    no numerical foundation: serial source semantics only. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeTypes
  Structured RuntimeStructured StructuredIR StaticStructured RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence KernelArguments LaunchContext FiniteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.base Require Import ContractArguments.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.execution Require Import IterationFootprints ScopedStructuredRenaming StructuredEquality RegionComparison.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.memory Require Import RankOneAccess.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexTransport SameIndexLoop SameIndexIteration SameIndexForm
  InlineRegion InlineForm InlineGuardRegion InlineGuardForm.
Import ListNotations.
Open Scope nat_scope.

Theorem guard_kernel_fusion_at : forall iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA separations
 linked plan argsA argsB argumentsA argumentsB argumentsF entries fuelA fuelB fuelF M0 MB0 MF0
 valuesA valuesB valuesF finalA finalB finalF,
 check_execution_context iw context=Returned tt ->
 guard_check paramsA bodyA paramsB bodyB paramsF bodyF separations linked=Some plan ->
 (forall p q,linked p q=true -> nth_error argsA p=nth_error argsB q) ->
 NoDup (map fst paramsA) -> NoDup (map fst paramsB) -> NoDup (map fst paramsF) ->
 attach_arguments paramsA argsA=Returned argumentsA -> attach_arguments paramsB argsB=Returned argumentsB ->
 attach_arguments paramsF (argsA++argsB)=Returned argumentsF ->
 input_contract_valid iw cfg (map snd paramsA) schemaA argsA entries ->
 Forall (argument_separation (argsA++argsB)) separations ->
 (forall dT,argument_view argsA (gp_positionT plan)=Some dT ->
   (forall id,id<>view_allocation dT -> allocation_agree MB0 MF0 id) /\
   allocation_agree MB0 finalA (view_allocation dT) /\ allocation_agree MF0 M0 (view_allocation dT)) ->
 (forall view b d,In view (fusion_load_views (sl_body (gp_A plan))) -> argument_environment argumentsA view=Some b ->
   runtime_view_layout b=Some d -> allocation_agree MF0 M0 (view_allocation d)) ->
 eval_region_in_context fuelA iw cfg context ReturnExit [] bodyA (argument_environment argumentsA) M0=Returned (valuesA,finalA) ->
 eval_region_in_context fuelB iw cfg context ReturnExit [] bodyB (argument_environment argumentsB) MB0=Returned (valuesB,finalB) ->
 eval_region_in_context fuelF iw cfg context ReturnExit [] bodyF (argument_environment argumentsF) MF0=Returned (valuesF,finalF) ->
 exists view,argument_view argsA (gp_positionT plan)=Some view /\
   byte_memory_equiv_outside (view_allocation view) finalB finalF /\
   allocation_agree finalB finalA (view_allocation view).
Proof.
 intros iw cfg context paramsA bodyA paramsB bodyB paramsF bodyF schemaA separations linked plan
   argsA argsB argumentsA argumentsB argumentsF entries fuelA fuelB fuelF M0 MB0 MF0 valuesA valuesB valuesF finalA finalB finalF
   Context Check Linked IdsA IdsB IdsF AttachA AttachB AttachF ContractA Separated HB HL RunA RunB RunF.
 unfold guard_check in Check.
 destruct(guard_extract paramsA bodyA paramsB bodyB paramsF bodyF linked)as[found|]eqn:Extract;[|discriminate].
 destruct(guard_checkb paramsA paramsB paramsF bodyB separations linked found)eqn:Valid;[|discriminate].
 injection Check as Found;subst found.
 destruct(guard_extract_sound _ _ _ _ _ _ _ _ Extract)as[DescA[[width View][UpperPos ShapeF]]].
 apply describe_store_loop_sound in DescA.
 unfold guard_checkb in Valid;cbv beta zeta in Valid;repeat rewrite Bool.andb_true_iff in Valid.
 destruct Valid as[[[[[[[[[[[[[[[[[[[[PrimPrefix LoadFreePrefix]PrimBody]ValueIn]LengthF]SigmaParams]RhoParams]
   RenamedPrefix]Injective0]Region]LowerC]StepC]LinkT]PosT]PosTB]PosN]Ext0]ExtSmall]SepLoadsA]SepLoadsB]SepStoresB].
 apply nat_list_eqb_spec in LoadFreePrefix,SigmaParams,RhoParams.
 apply Nat.eqb_eq in LengthF.
 apply renamed_primitivesb_sound in RenamedPrefix.
 apply scoped_injectiveb_sound in Injective0.
 apply memb_sound in ValueIn.
 apply option_nat_eqb_sound in PosT,PosTB,PosN.
 apply index_constantb_sound in LowerC,StepC.
 apply Z.leb_le in Ext0,ExtSmall.
 set(A:=gp_A plan)in *.
 set(sigma0:=rename_of(gp_sigma0 plan))in *;set(rho:=rename_of(gp_rho plan))in *.
 set(EA0:=argument_environment argumentsA);set(EB0:=argument_environment argumentsB);set(EF0:=argument_environment argumentsF).
 set(pT:=gp_positionT plan)in *;set(qT:=gp_positionTB plan)in *.
 set(TB:=nth qT(map fst paramsB)O)in *.
 set(topA:=map fst paramsA++fusion_result_ids(sl_prefix A))in *.
 pose proof(attach_length _ _ _ AttachA)as LengthA;pose proof(attach_length _ _ _ AttachB)as LengthB.
 (* the intermediate *)
 destruct(attach_lookup _ _ _ _ _ IdsA AttachA PosT)as[bT[ValueT EnvT]].
 destruct(attach_lookup _ _ _ _ _ IdsB AttachB PosTB)as[bT'[ValueTB EnvTB]].
 rewrite<-(Linked _ _ LinkT),ValueT in ValueTB;injection ValueTB as <-.
 destruct(find_iteration_view_sound _ _ _ _ _ View)as[ty[ParamTy Shape]].
 assert(Signature:nth_error(map snd paramsA)pT=Some ty) by(rewrite nth_error_map,ParamTy;reflexivity).
 assert(Layout:exists dT,runtime_view_layout bT=Some dT /\ argument_view argsA pT=Some dT /\
   view_offset dT=0%Z /\ view_extents dT=[gp_extent plan] /\ view_strides dT=[1%Z]).
 { destruct(iteration_view_shape_sound _ _ _ Shape)as[->|[format ->]].
   - destruct(input_contract_rank_one_view _ _ _ _ _ _ _ _ _ _ ContractA Signature ValueT)
       as[view[allocation[->[Arg[_[_[_[_[_[_[Off[Ext Str]]]]]]]]]]]].
     exists view;auto.
   - destruct(input_contract_rank_one_floating_view _ _ _ _ _ _ _ _ _ _ _ ContractA Signature ValueT)
       as[view[allocation[->[Arg[_[_[_[_[_[_[Off[Ext[Str _]]]]]]]]]]]]].
     exists view;auto. }
 destruct Layout as[dT[LayoutT[ArgT[OffsetT[ExtentT StridesT]]]]].
 (* the producer *)
 rewrite DescA in RunA.
 destruct(guard_producer iw cfg context Context(sl_prefix A)(sl_body A)(sl_lower A)(sl_upper A)(sl_step A)
   (sl_induction A)(sl_view A)(sl_value A)EA0 M0 finalA fuelA valuesA bT dT
   PrimPrefix PrimBody LowerC StepC EnvT LayoutT OffsetT StridesT RunA)
   as[fuelP[remP[EA1[hi[PrefixA[HiA[FrameA[TableA UntouchedA]]]]]]]].
 (* the fused kernel's prefix *)
 rewrite ShapeF in RunF.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ RunF)as[remF[EF1[mF1[PrefixF RunRF]]]].
 pose proof(renamed_primitives_primitive _ _ _ _ RenamedPrefix)as PrimPF;rewrite PrimPrefix in PrimPF;symmetry in PrimPF.
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPF PrefixF)as MF1;subst mF1.
 assert(ParamsA:forall id,In id(map fst paramsA) -> EA0 id<>None /\ EA0 id=EF0(sigma0 id)).
 { intros id Member;apply In_nth_error in Member as[p Position].
   destruct(attach_lookup _ _ _ _ _ IdsA AttachA Position)as[value[Value Env]].
   assert(Bound:p<length(map fst paramsA)) by(apply nth_error_Some;congruence).
   assert(PositionF:nth_error(map fst paramsF)p=Some(sigma0 id)).
   { rewrite<-(firstn_skipn(length(map fst paramsA))(map fst paramsF)),nth_error_app1 by(rewrite length_firstn;lia).
     rewrite<-SigmaParams,nth_error_map,Position;reflexivity. }
   destruct(attach_lookup _ _ _ _ _ IdsF AttachF PositionF)as[value'[ValueF' EnvF]].
   rewrite nth_error_app1 in ValueF' by lia;rewrite Value in ValueF';injection ValueF' as <-.
   unfold EA0,EF0;rewrite Env,EnvF;split;[discriminate|reflexivity]. }
 assert(StartPrefix:scoped_renamed_environment(fun id=>In id topA)sigma0 EA0 EF0).
 { intros id Member.
   destruct(in_dec Nat.eq_dec id(map fst paramsA))as[Param|NotParam];[exact(proj2(ParamsA id Param))|].
   assert(Result:In id(fusion_result_ids(sl_prefix A))).
   { apply in_app_or in Member as[M|M];[contradiction|exact M]. }
   rewrite(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimPrefix PrefixA Result).
   symmetry;eapply(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimPF PrefixF).
   rewrite(renamed_primitives_results _ _ _ _ RenamedPrefix);apply in_map;exact Result. }
 destruct(primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context PrimPrefix RenamedPrefix Injective0
   StartPrefix ltac:(intros view Member;rewrite LoadFreePrefix in Member;contradiction)PrefixA PrefixF)
   as[_[_ RelPrefix]].
 pose proof(instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ PrefixA)as PresA.
 pose proof(instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ PrefixF)as PresF.
 (* the allocations the producer loads *)
 set(LA:=fun id=>exists view,In view(fusion_load_views(sl_body A)) /\ exists b d,EA0 view=Some b /\
   runtime_view_layout b=Some d /\ view_allocation d=id).
 assert(ValueT':nth_error(argsA++argsB)pT=Some bT).
 { rewrite nth_error_app1 by(eapply nth_error_bound;exact ValueT);exact ValueT. }
 assert(ArgViewT:argument_view(argsA++argsB)pT=Some dT) by(rewrite(argument_view_layout _ _ _ ValueT');exact LayoutT).
 assert(LoadA:forall view,In view(fusion_load_views(sl_body A)) -> exists p b d,
   nth_error(map fst paramsA)p=Some view /\ nth_error argsA p=Some b /\ EA0 view=Some b /\
   runtime_view_layout b=Some d /\ view_allocation d<>view_allocation dT).
 { intros view Member;rewrite forallb_forall in SepLoadsA;specialize(SepLoadsA view Member).
   destruct(find_position view(map fst paramsA))as[p|]eqn:Find;[|discriminate].
   apply find_position_sound in Find.
   destruct(attach_lookup _ _ _ _ _ IdsA AttachA Find)as[b[Value Env]].
   destruct(separatedb_sound _ _ _ _ Separated SepLoadsA)as[lv[tv[Lv[Tv Dt]]]].
   rewrite ArgViewT in Tv;injection Tv as <-.
   assert(ValueP:nth_error(argsA++argsB)p=Some b) by(rewrite nth_error_app1 by(eapply nth_error_bound;exact Value);exact Value).
   rewrite(argument_view_layout _ _ _ ValueP)in Lv.
   exists p,b,lv;auto. }
 assert(LANotT:forall id,LA id -> id<>view_allocation dT).
 { intros id[view[Member[b[d[Eb[Ld <-]]]]]].
   destruct(LoadA view Member)as[p[b'[d'[_[_[Eb'[Ld' Different]]]]]]].
   rewrite Eb in Eb';injection Eb' as <-;rewrite Ld in Ld';injection Ld' as <-;exact Different. }
 assert(NTop:In(sl_upper A)topA).
 { apply in_or_app;left;apply nth_error_In with(gp_positionN plan);exact PosN. }
 (* the consumer's region against the fused region *)
 assert(Sim:valuesB=valuesF /\ guard_memory dT M0 finalA LA finalB finalF).
 { eapply(guard_region_execution iw cfg context Context(sl_body A)(sl_induction A)(sl_value A)(sl_upper A)topA sigma0 rho TB
     EA1 EB0 bT dT(gp_extent plan)hi M0 finalA LA PrimBody LayoutT ExtentT ExtSmall EnvTB).
   - intros a Member;apply in_app_or in Member as[Param|Result].
     + destruct(ParamsA a Param)as[Present _];destruct(EA0 a)eqn:E;[rewrite(PresA _ _ E);discriminate|contradiction].
     + exact(primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ PrimPrefix PrefixA Result).
   - exact NTop.
   - exact(lookup_scalar_some _ _ _ HiA).
   - intros view Member;destruct(LoadA view Member)as[p[b[d[_[_[Eb[Ld _]]]]]]].
     exists b,d;split;[exact(PresA _ _ Eb)|split;[exact Ld|exists view;split;[exact Member|exists b,d;auto]]].
   - intros z Range Below;destruct(TableA z(proj1 Range)Below)as[EAz[fz[rem[EAz'[sAz[value[B[P[F[V L]]]]]]]]]].
     exists EAz,fz,rem,EAz',sAz,value;split;[exact B|split;[exact P|split;[|split;[exact V|exact L]]]].
     intros id LAid;exact(F id(LANotT id LAid)).
   - intros z Range Above mB mF loaded AgreeB AgreeF Load.
     rewrite(runtime_load_agree _ _ _ mF M0 _ _ _ LayoutT AgreeF),UntouchedA by lia.
     rewrite<-(runtime_load_agree _ _ _ mB finalA _ _ _ LayoutT AgreeB);exact Load.
   - exact ValueIn.
   - exact(guard_regionb_sound _ _ _ _ _ _ _ _ _ _ Region).
   - split.
     + intros view Member NotTB;rewrite forallb_forall in SepLoadsB;specialize(SepLoadsB view Member).
       apply Nat.eqb_neq in NotTB;rewrite NotTB in SepLoadsB;cbn[orb]in SepLoadsB.
       destruct(find_position view(map fst paramsB))as[q|]eqn:Find;[|discriminate].
       apply find_position_sound in Find.
       destruct(attach_lookup _ _ _ _ _ IdsB AttachB Find)as[b[Value Env]].
       destruct(separatedb_sound _ _ _ _ Separated SepLoadsB)as[lv[tv[Lv[Tv Dt]]]].
       rewrite ArgViewT in Tv;injection Tv as <-.
       assert(ValueQ:nth_error(argsA++argsB)(length(map fst paramsA)+q)=Some b).
       { rewrite nth_error_app2 by lia;rewrite LengthA.
         replace(length(map fst paramsA)+q-length(map fst paramsA))with q by lia;exact Value. }
       rewrite(argument_view_layout _ _ _ ValueQ)in Lv.
       exists b,lv;auto.
     + intros view Member;rewrite forallb_forall in SepStoresB;specialize(SepStoresB view Member).
       destruct(find_position view(map fst paramsB))as[q|]eqn:Find;[|discriminate].
       apply Bool.andb_true_iff in SepStoresB as[SepT SepA].
       apply find_position_sound in Find.
       destruct(attach_lookup _ _ _ _ _ IdsB AttachB Find)as[b[Value Env]].
       destruct(separatedb_sound _ _ _ _ Separated SepT)as[sv[tv[Sv[Tv Dt]]]].
       rewrite ArgViewT in Tv;injection Tv as <-.
       assert(ValueQ:nth_error(argsA++argsB)(length(map fst paramsA)+q)=Some b).
       { rewrite nth_error_app2 by lia;rewrite LengthA.
         replace(length(map fst paramsA)+q-length(map fst paramsA))with q by lia;exact Value. }
       rewrite(argument_view_layout _ _ _ ValueQ)in Sv.
       exists b,sv;split;[exact Env|split;[exact Sv|split;[exact Dt|]]].
       intros[lview[LMember[lb[ld[Elb[Lld Same]]]]]].
       rewrite forallb_forall in SepA;specialize(SepA lview LMember).
       destruct(find_position lview(map fst paramsA))as[p|]eqn:FindL;[|discriminate].
       apply find_position_sound in FindL.
       destruct(attach_lookup _ _ _ _ _ IdsA AttachA FindL)as[lb'[ValueL EnvL]].
       unfold EA0 in Elb;rewrite Elb in EnvL;injection EnvL as <-.
       destruct(separatedb_sound _ _ _ _ Separated SepA)as[lv[sv'[Lv[Sv' Dl]]]].
       rewrite(argument_view_layout _ _ _ ValueQ),Sv in Sv';injection Sv' as <-.
       assert(ValueP:nth_error(argsA++argsB)p=Some lb) by(rewrite nth_error_app1 by(eapply nth_error_bound;exact ValueL);exact ValueL).
       rewrite(argument_view_layout _ _ _ ValueP),Lld in Lv;injection Lv as <-.
       exact(Dl Same).
   - split;[intros id value E;exact E|split].
     + intros id value E.
       destruct(argument_environment_position _ _ _ _ _ AttachB E)as[q[Pos Val]].
       assert(Bound:q<length(map fst paramsB)) by(apply nth_error_Some;congruence).
       assert(PositionF:nth_error(map fst paramsF)(length(map fst paramsA)+q)=Some(rho id)).
       { rewrite<-(firstn_skipn(length(map fst paramsA))(map fst paramsF)),nth_error_app2 by(rewrite length_firstn;lia).
         rewrite length_firstn,Nat.min_l by lia;replace(length(map fst paramsA)+q-length(map fst paramsA))with q by lia.
         rewrite<-RhoParams,nth_error_map,Pos;reflexivity. }
       destruct(attach_lookup _ _ _ _ _ IdsF AttachF PositionF)as[value'[ValueF' EnvF]].
       rewrite nth_error_app2 in ValueF' by lia;rewrite LengthA in ValueF'.
       replace(length(map fst paramsA)+q-length(map fst paramsA))with q in ValueF' by lia.
       rewrite Val in ValueF';injection ValueF' as <-.
       apply PresF;exact EnvF.
     + intros a value Member E;rewrite<-(RelPrefix a Member);exact E.
   - destruct(HB dT ArgT)as[HOut[HT HFT]].
     split;[exact HOut|split;[exact HT|split;[|exact HFT]]].
     intros id[view[Member[b[d[Eb[Ld <-]]]]]].
     exact(HL view b d Member Eb Ld).
   - exact RunB.
   - exact RunRF. }
 destruct Sim as[_[Outside[AgreeT _]]].
 exists dT;split;[exact ArgT|split;[exact Outside|exact AgreeT]].
Qed.
