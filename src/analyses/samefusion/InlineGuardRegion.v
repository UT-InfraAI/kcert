(** * Guarded producer inlining (form F3g, #1638): the consumer side.
    Form F3 ([InlineRegion.v]) replaces every load [x = load TB[e]] of a
    consumer [B] by a renamed copy of the producer's body. That is only sound
    when the producer wrote every word [B] can read, so F3 requires a constant
    producer bound covering [T]. F3g lifts that requirement: each inlined site
    becomes

      c = arith.cmpi slt, e', N'
      x' = scf.if c { the producer's body at i := e'; yield y }
           else     { y0 = load TB'[e']; yield y0 }

    where [N'] is the producer's (runtime) loop bound. On the inlined branch
    the producer wrote [f(e)] at [T[e]] ([GuardTable]); on the other branch
    the producer never touched [T[e]], so the fused region reads the word the
    producer's initial memory held there ([GuardUntouched]), which the fused
    region never overwrites. The simulation relates two given serial runs, as
    [inline_region_execution] does. No premise and no numerical foundation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding Structured
  RuntimeStructured StructuredIR StaticStructured RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence LaunchContext.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame ScopedStructuredRenaming.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.memory Require Import RankOneAccess.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexTransport SameIndexLoop InlineRegion.
Import ListNotations.

(** The guard: a signed index comparison. *)
Definition guard_compare : scalar_operation :=
 {|scalar_instruction:=Compare SLt;scalar_operands:=[Index;Index];scalar_result:=Integer W1;scalar_properties:=[]|}.

Lemma guard_compare_eval : forall iw z hi v,
 eval_scalar iw guard_compare [Bits Index z;hi]=Returned v ->
 (exists hb c,hi=Bits Index hb /\ v=Bits (Integer W1) c /\
   (c=0 <-> ~(signed_bits iw Index z<loop_value iw hi)%Z)) \/ (exists t,v=Poison t).
Proof.
 intros iw z hi v E;unfold eval_scalar in E.
 destruct(validate_scalar_operation iw guard_compare);[|discriminate].
 destruct(scalar_arguments_check iw(scalar_operands guard_compare)[Bits Index z;hi])eqn:Args;[|discriminate].
 apply scalar_arguments_check_sound in Args;unfold scalar_arguments_well_formed in Args.
 inversion Args as[|t1 a1 ts1 as1 H1 Rest];subst.
 inversion Rest as[|t2 a2 ts2 as2 [T _] _];subst.
 destruct hi as[t hb|t];cbn[value_type]in T;subst t.
 - cbn in E;injection E as <-;left.
   exists hb;eexists;split;[reflexivity|split;[reflexivity|]].
   cbn[loop_value].
   destruct(signed_bits iw Index z<?signed_bits iw Index hb)%Z eqn:L.
   + apply Z.ltb_lt in L;unfold make_bits,normalize_bits;cbn;split;[discriminate|intro N;contradiction].
   + apply Z.ltb_ge in L;unfold make_bits,normalize_bits;cbn;split;[intros _;lia|reflexivity].
 - cbn in E;injection E as <-;right;eexists;reflexivity.
Qed.

(** ** The relation *)
Section Relation.
Variables (bodyA:list structured_instruction) (iA vA nA:nat) (topA:list nat).
Variables (sigma0 rho:nat->nat) (TB:nat).

Definition guard_block (y e:nat) (block:list structured_instruction) : Prop :=
 exists sigma,renamed_primitives (fun id=>In id (inline_supportA bodyA iA topA)) sigma bodyA block /\
   scoped_renaming_injective (fun id=>In id (inline_supportA bodyA iA topA)) sigma /\
   sigma iA=rho e /\ sigma vA=y /\ (forall a,In a topA -> sigma a=sigma0 a).

Definition guard_site (x e:nat) (renamed:structured_region) (following:structured_region) (related:structured_region->Prop) :=
 exists c types y y0 block rest,
   renamed=RegionDo (ScalarInstruction c guard_compare [rho e;sigma0 nA])
     (RegionDo (IfInstruction c [rho x] types (fold_right RegionDo (RegionEnd YieldExit [y]) block)
        (RegionDo (LoadInstruction y0 (rho TB) [rho e]) (RegionEnd YieldExit [y0]))) rest) /\
   guard_block y e block /\ related rest.

Fixpoint guard_region (body renamed:structured_region) : Prop :=
 match body with
 | RegionEnd kind ids=>renamed=RegionEnd kind (map rho ids)
 | RegionDo instruction following=>
   match instruction with
   | LoadInstruction x view indices=>
       if Nat.eqb view TB then
         match indices with
         | [e]=>guard_site x e renamed following (guard_region following)
         | _=>False end
       else exists rest,renamed=RegionDo (LoadInstruction (rho x) (rho view) (map rho indices)) rest /\
         guard_region following rest
   | ScalarInstruction result operation operands=>exists rest,
       renamed=RegionDo (ScalarInstruction (rho result) operation (map rho operands)) rest /\ guard_region following rest
   | FloatingInstruction result operation operands=>exists rest,
       renamed=RegionDo (FloatingInstruction (rho result) operation (map rho operands)) rest /\ guard_region following rest
   | StoreInstruction view value indices=>exists rest,
       renamed=RegionDo (StoreInstruction (rho view) (rho value) (map rho indices)) rest /\ guard_region following rest
   | ForInstruction lower upper step induction arguments initial results types nested=>exists nested' rest,
       renamed=RegionDo (ForInstruction (rho lower) (rho upper) (rho step) (rho induction) (map rho arguments)
         (map rho initial) (map rho results) types nested') rest /\
       guard_region nested nested' /\ guard_region following rest
   | IfInstruction condition results types yes no=>exists yes' no' rest,
       renamed=RegionDo (IfInstruction (rho condition) (map rho results) types yes' no') rest /\
       guard_region yes yes' /\ guard_region no no' /\ guard_region following rest
   | _=>False end end.
End Relation.

(** ** The simulation *)
Section Simulation.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Context : check_execution_context iw context=Returned tt.
Variables (bodyA:list structured_instruction) (iA vA nA:nat) (topA:list nat).
Variables (sigma0 rho:nat->nat) (TB:nat).
Variables (EA1 E:runtime_environment) (bT:runtime_binding) (dT:memref_descriptor) (extent:Z) (hi:scalar_value).
Variables (M0 finalA:byte_memory) (LA:nat->Prop).
Hypothesis PrimitiveA : forallb fusion_primitiveb bodyA=true.
Hypothesis LayoutT : runtime_view_layout bT=Some dT.
Hypothesis ExtentT : view_extents dT=[extent].
Hypothesis ExtentSmall : (extent<=2^31)%Z.
Hypothesis BoundT : E TB=Some bT.
Hypothesis TopBound : forall a,In a topA -> EA1 a<>None.
Hypothesis NTop : In nA topA.
Hypothesis NBound : EA1 nA=Some (ScalarBinding hi).
Hypothesis LoadsA : forall view,In view (fusion_load_views bodyA) ->
 exists binding layout,EA1 view=Some binding /\ runtime_view_layout binding=Some layout /\ LA (view_allocation layout).
Hypothesis GuardTable : forall z,(0<=z<extent)%Z -> (z<loop_value iw hi)%Z -> exists EAz fuelz rem EAz' sAz value,
 bind_fresh EA1 iA (ScalarBinding (Bits Index z))=Returned EAz /\
 eval_instruction_prefix fuelz iw cfg context bodyA EAz sAz=Returned (rem,(EAz',sAz)) /\
 (forall id,LA id -> allocation_agree sAz M0 id) /\ EAz' vA=Some value /\
 (forall m loaded,allocation_agree m finalA (view_allocation dT) ->
   eval_runtime_memref_load iw cfg (execution_access_context context) m bT [Bits Index z]=Returned loaded -> loaded=value).
Hypothesis GuardUntouched : forall z,(0<=z<extent)%Z -> (loop_value iw hi<=z)%Z ->
 forall mB mF loaded,allocation_agree mB finalA (view_allocation dT) -> allocation_agree mF M0 (view_allocation dT) ->
 eval_runtime_memref_load iw cfg (execution_access_context context) mB bT [Bits Index z]=Returned loaded ->
 eval_runtime_memref_load iw cfg (execution_access_context context) mF bT [Bits Index z]=Returned loaded.

Definition guard_env (envB envF:runtime_environment) :=
 existing_bindings_preserved E envB /\ bound_renamed rho envB envF /\
 (forall a value,In a topA -> EA1 a=Some value -> envF (sigma0 a)=Some value).
Definition guard_memory (mB mF:byte_memory) :=
 (forall id,id<>view_allocation dT -> allocation_agree mB mF id) /\
 allocation_agree mB finalA (view_allocation dT) /\ (forall id,LA id -> allocation_agree mF M0 id) /\
 allocation_agree mF M0 (view_allocation dT).

Lemma guard_env_bind : forall envB envF id value nextB nextF,
 guard_env envB envF -> bind_fresh envB id value=Returned nextB ->
 bind_fresh envF (rho id) value=Returned nextF -> guard_env nextB nextF.
Proof.
 intros envB envF id value nextB nextF[P[H T]]BB BF;split;[|split].
 - intros x v E';eapply bind_fresh_preserves_existing;[exact BB|exact(P _ _ E')].
 - eapply bound_renamed_bind_fresh;eassumption.
 - intros a v M A;eapply bind_fresh_preserves_existing;[exact BF|exact(T _ _ M A)].
Qed.

Lemma guard_view_binding : forall envB view binding,
 existing_bindings_preserved E envB -> E view=Some binding -> runtime_view_layout binding<>None ->
 lookup_runtime_view envB view=Returned binding.
Proof.
 intros envB view binding P B L;pose proof(P _ _ B)as Bound;unfold lookup_runtime_view;rewrite Bound.
 destruct binding;cbn in L|-*;try reflexivity;contradiction.
Qed.

Lemma guard_load_index_range : forall m args loaded,
 eval_runtime_memref_load iw cfg (execution_access_context context) m bT args=Returned loaded ->
 exists z,args=[Bits Index z] /\ (0<=z<extent)%Z.
Proof. intros m args loaded Load;exact(load_index_range iw cfg context bT dT extent LayoutT ExtentT m args loaded Load). Qed.

Lemma signed_small : forall z,(0<=z<extent)%Z -> signed_bits iw Index z=z.
Proof.
 intros z R;apply signed_nonnegative_index.
 assert(Half:(2^31<=scalar_half iw Index)%Z) by(destruct iw;vm_compute;discriminate).
 lia.
Qed.

Lemma guard_views_tail : forall instruction following,
 inline_views TB E dT LA (RegionDo instruction following) -> inline_views TB E dT LA following.
Proof.
 intros instruction following[L S];split;intros view Member;[apply L|apply S];cbn;apply in_or_app;right;exact Member.
Qed.
Lemma guard_views_nested : forall lower upper step induction arguments initial results types nested following,
 inline_views TB E dT LA (RegionDo (ForInstruction lower upper step induction arguments initial results types nested) following) ->
 inline_views TB E dT LA nested.
Proof.
 intros lower upper step induction arguments initial results types nested following[L S];
 split;intros view Member;[apply L|apply S];cbn;apply in_or_app;left;exact Member.
Qed.

Lemma guard_views_yes : forall condition results types yes no following,
 inline_views TB E dT LA (RegionDo (IfInstruction condition results types yes no) following) ->
 inline_views TB E dT LA yes.
Proof.
 intros condition results types yes no following[L S];
 split;intros view Member;[apply L|apply S];cbn;apply in_or_app;left;apply in_or_app;left;exact Member.
Qed.
Lemma guard_views_no : forall condition results types yes no following,
 inline_views TB E dT LA (RegionDo (IfInstruction condition results types yes no) following) ->
 inline_views TB E dT LA no.
Proof.
 intros condition results types yes no following[L S];
 split;intros view Member;[apply L|apply S];cbn;apply in_or_app;left;apply in_or_app;right;exact Member.
Qed.

Hypothesis ValueIn : In vA (fusion_result_ids bodyA).

Theorem guard_region_execution : forall fuelB fuelF body renamed expected types envB envF mB mF valuesB valuesF finalB finalF,
 guard_region bodyA iA vA nA topA sigma0 rho TB body renamed -> inline_views TB E dT LA body ->
 guard_env envB envF -> guard_memory mB mF ->
 eval_region_in_context fuelB iw cfg context expected types body envB mB=Returned (valuesB,finalB) ->
 eval_region_in_context fuelF iw cfg context expected types renamed envF mF=Returned (valuesF,finalF) ->
 valuesB=valuesF /\ guard_memory finalB finalF.
Proof.
 induction fuelB as[|fuelB IH];intros fuelF body renamed expected types envB envF mB mF valuesB valuesF finalB finalF
   Related Views Env Mem RunB RunF.
 { cbn[eval_region_in_context]in RunB;rewrite Context in RunB;discriminate. }
 destruct body as[kind ids|instruction following].
 { (* the region's end *)
   cbn[guard_region]in Related;subst renamed.
   destruct fuelF as[|fuelF];[cbn[eval_region_in_context]in RunF;rewrite Context in RunF;discriminate|].
   cbn[eval_region_in_context]in RunB,RunF;rewrite Context in RunB,RunF;cbn[bind_execution]in RunB,RunF.
   destruct(exit_eqb kind expected);[|discriminate].
   destruct(lookup_bindings envB ids)as[vs|r| |r|r]eqn:Lookup;cbn[bind_execution]in RunB;try discriminate.
   destruct Env as[_[Bound _]].
   rewrite(bound_renamed_lookup_bindings _ _ _ _ _ Bound Lookup)in RunF;cbn[bind_execution]in RunF.
   unfold check_runtime_region_result,check_typed_region_result in RunB,RunF;cbn[bind_execution]in RunB,RunF.
   destruct(runtime_arguments_check iw types vs);[|discriminate].
   injection RunB as <- <-;injection RunF as <- <-;auto. }
 cbn[eval_region_in_context]in RunB;rewrite Context in RunB;cbn[bind_execution]in RunB.
 destruct(eval_instruction_in_context iw cfg context fuelB(eval_region_in_context fuelB iw cfg context)instruction envB mB)
   as[[envB' mB']|r| |r|r]eqn:StepB;cbn[bind_execution]in RunB;try discriminate.
 pose proof(guard_views_tail _ _ Views)as ViewsTail.
 destruct Env as[Pres[Bound Top]].
 destruct instruction as[result operation operands|x view indices|view value indices|
   result view dimension|result source ty|result source offsets sizes steps ty|
   result operation operands|operation operands|condition results ltypes yes no|
   lower upper step induction arguments initial results ltypes nested|result operation operands|name];
   cbn[guard_region]in Related;try contradiction.
 - (* scalar *)
   destruct Related as[rest[->Rest]].
   destruct fuelF as[|fuelF];[cbn[eval_region_in_context]in RunF;rewrite Context in RunF;discriminate|].
   cbn[eval_region_in_context]in RunF;rewrite Context in RunF;cbn[bind_execution]in RunF.
   destruct(eval_instruction_in_context iw cfg context fuelF(eval_region_in_context fuelF iw cfg context)
     (ScalarInstruction(rho result)operation(map rho operands))envF mF)as[[envF' mF']|r| |r|r]eqn:StepF;
   cbn[bind_execution]in RunF;try discriminate.
   unfold eval_instruction_in_context in StepB,StepF;rewrite Context in StepB,StepF;cbn[bind_execution]in StepB,StepF.
   destruct(lookup_scalars envB operands)as[args|r| |r|r]eqn:Args;cbn[bind_execution]in StepB;try discriminate.
   rewrite(bound_renamed_lookup_scalars _ _ _ _ _ Bound Args)in StepF;cbn[bind_execution]in StepF.
   destruct(eval_scalar iw operation args)as[v|r| |r|r];cbn[bind_execution]in StepB,StepF;try discriminate.
   destruct(bind_fresh envB result(ScalarBinding v))as[nB|r| |r|r]eqn:BB;cbn[bind_execution]in StepB;try discriminate.
   destruct(bind_fresh envF(rho result)(ScalarBinding v))as[nF|r| |r|r]eqn:BF;cbn[bind_execution]in StepF;try discriminate.
   injection StepB as <- <-;injection StepF as <- <-.
   eapply IH;[exact Rest|exact ViewsTail|eapply guard_env_bind;[exact(conj Pres(conj Bound Top))|exact BB|exact BF]|
     exact Mem|exact RunB|exact RunF].
 - (* load *)
   destruct(Nat.eqb view TB)eqn:IsT.
   + (* a guarded site *)
     apply Nat.eqb_eq in IsT;subst view.
     destruct indices as[|e[|e' es]];try contradiction.
     destruct Related as[c[gtypes[y[y0[block[rest[->[[sigma[Renamed[Injective[SigmaI[SigmaV SigmaTop]]]]]Rest]]]]]]]].
     unfold eval_instruction_in_context in StepB;rewrite Context in StepB;cbn[bind_execution]in StepB.
     assert(ViewT:lookup_runtime_view envB TB=Returned bT).
     { apply guard_view_binding;[exact Pres|exact BoundT|rewrite LayoutT;discriminate]. }
     rewrite ViewT in StepB;cbn[bind_execution]in StepB.
     destruct(lookup_scalars envB[e])as[args|r| |r|r]eqn:Args;cbn[bind_execution]in StepB;try discriminate.
     destruct(eval_runtime_memref_load iw cfg(execution_access_context context)mB bT args)
       as[loaded|r| |r|r]eqn:Load;cbn[bind_execution]in StepB;try discriminate.
     destruct(bind_fresh envB x loaded)as[nB|r| |r|r]eqn:BB;cbn[bind_execution]in StepB;try discriminate.
     injection StepB as <- <-.
     destruct(guard_load_index_range _ _ _ Load)as[z[->Range]].
     assert(EnvE:envB e=Some(ScalarBinding(Bits Index z))).
     { cbn[lookup_scalars]in Args;destruct(envB e)as[[s|d|f|fmt d]|];try discriminate.
       injection Args as ->;reflexivity. }
     pose proof(Bound _ _ EnvE)as EnvFE.
     pose proof(Top _ _ NTop NBound)as EnvFN.
     (* the comparison *)
     destruct fuelF as[|fuelF];[cbn[eval_region_in_context]in RunF;rewrite Context in RunF;discriminate|].
     cbn[eval_region_in_context]in RunF;rewrite Context in RunF;cbn[bind_execution]in RunF.
     unfold eval_instruction_in_context at 1 in RunF;rewrite Context in RunF;cbn[bind_execution]in RunF.
     cbn[lookup_scalars]in RunF;rewrite EnvFE,EnvFN in RunF;cbn[bind_execution]in RunF.
     destruct(eval_scalar iw guard_compare[Bits Index z;hi])as[v|r| |r|r]eqn:Compare;
     cbn[bind_execution]in RunF;try discriminate.
     destruct(bind_fresh envF c(ScalarBinding v))as[envF1|r| |r|r]eqn:BC;cbn[bind_execution]in RunF;try discriminate.
     destruct(bind_fresh_shape _ _ _ _ BC)as[FreeC[HereC OtherC]].
     pose proof(bind_fresh_preserves_existing _ _ _ _ BC)as PresC.
     (* the branch *)
     destruct fuelF as[|fuelF];[cbn[eval_region_in_context]in RunF;rewrite Context in RunF;discriminate|].
     cbn[eval_region_in_context]in RunF;rewrite Context in RunF;cbn[bind_execution]in RunF.
     match type of RunF with context[eval_instruction_in_context ?i ?g ?k ?f ?r ?ins envF1 mF]=>
       destruct(eval_instruction_in_context i g k f r ins envF1 mF)as[[envF2 mF2]|r'| |r'|r']eqn:StepIf end;
     cbn[bind_execution]in RunF;try discriminate.
     unfold eval_instruction_in_context in StepIf;rewrite Context in StepIf;cbn[bind_execution]in StepIf.
     unfold lookup_scalar in StepIf;rewrite HereC in StepIf;cbn[bind_execution]in StepIf.
     unfold bind_instruction_results in StepIf.
     unfold eval_runtime_if,eval_typed_if in StepIf.
     destruct(guard_compare_eval _ _ _ _ Compare)as[[hb[cv[Hi[->Cv]]]]|[t ->]].
     2:{ destruct(scalar_arguments_check iw[Integer W1][Poison t]);cbn in StepIf;discriminate. }
     rewrite signed_small in Cv by exact Range.
     assert(CheckC:scalar_arguments_check iw[Integer W1][Bits(Integer W1)cv]=true).
     { destruct(scalar_arguments_check iw[Integer W1][Bits(Integer W1)cv]);[reflexivity|discriminate]. }
     rewrite CheckC in StepIf.
     (* the word both branches produce *)
     assert(Branch:(exists w,(if cv=?0 then eval_region_in_context fuelF iw cfg context YieldExit gtypes
         (RegionDo(LoadInstruction y0(rho TB)[rho e])(RegionEnd YieldExit[y0]))envF1 mF
       else eval_region_in_context fuelF iw cfg context YieldExit gtypes
         (fold_right RegionDo(RegionEnd YieldExit[y])block)envF1 mF)=Returned([w],mF) /\ w=loaded) \/
       (forall o,(if cv=?0 then eval_region_in_context fuelF iw cfg context YieldExit gtypes
         (RegionDo(LoadInstruction y0(rho TB)[rho e])(RegionEnd YieldExit[y0]))envF1 mF
       else eval_region_in_context fuelF iw cfg context YieldExit gtypes
         (fold_right RegionDo(RegionEnd YieldExit[y])block)envF1 mF)=o -> match o with Returned _=>False | _=>True end)).
     { destruct Mem as[M1[M2[M3 M4]]].
       assert(ViewTF:lookup_runtime_view envF1(rho TB)=Returned bT).
       { apply(bound_renamed_lookup_view rho envB envF1 TB bT);[intros i w Ei;apply PresC,Bound,Ei|exact ViewT]. }
       destruct(cv=?0)eqn:Zero.
       - (* the producer did not write T[z] *)
         apply Z.eqb_eq in Zero;apply Cv in Zero.
         destruct(eval_region_in_context fuelF iw cfg context YieldExit gtypes
           (RegionDo(LoadInstruction y0(rho TB)[rho e])(RegionEnd YieldExit[y0]))envF1 mF)
           as[[vs mo]|r| |r|r]eqn:O;[|right;intros o' <-;exact I..].
         left.
         destruct fuelF as[|fuelF];[cbn[eval_region_in_context]in O;rewrite Context in O;discriminate|].
         cbn[eval_region_in_context]in O;rewrite Context in O;cbn[bind_execution]in O.
         unfold eval_instruction_in_context in O;rewrite Context in O;cbn[bind_execution]in O.
         rewrite ViewTF in O;cbn[bind_execution lookup_scalars]in O.
         rewrite(PresC _ _ EnvFE)in O;cbn[bind_execution]in O.
         rewrite(GuardUntouched z Range ltac:(lia) mB mF loaded M2 M4 Load)in O;cbn[bind_execution]in O.
         destruct(bind_fresh envF1 y0 loaded)as[envY|r| |r|r]eqn:BY;cbn[bind_execution]in O;try discriminate.
         destruct fuelF as[|fuelF];[cbn[eval_region_in_context]in O;rewrite Context in O;discriminate|].
         cbn[eval_region_in_context]in O;rewrite Context in O;cbn[bind_execution exit_eqb lookup_bindings]in O.
         destruct(bind_fresh_shape _ _ _ _ BY)as[_[HereY _]];rewrite HereY in O;cbn[bind_execution]in O.
         unfold check_runtime_region_result,check_typed_region_result in O;cbn[bind_execution]in O.
         destruct(runtime_arguments_check iw gtypes[loaded]);[|discriminate].
         injection O as <- <-;exists loaded;split;reflexivity.
       - (* the producer wrote f(z) at T[z] *)
         assert(Below:(z<loop_value iw hi)%Z).
         { destruct(Z.lt_ge_cases z(loop_value iw hi))as[L|L];[exact L|].
           apply Z.eqb_neq in Zero;exfalso;apply Zero,Cv;lia. }
         destruct(GuardTable z Range Below)as[EAz[fuelz[rem[EAz'[sAz[value[BindA[RunA[SAz[ValueA Loaded]]]]]]]]]].
         pose proof(Loaded _ _ M2 Load)as Same;subst loaded.
         destruct(eval_region_in_context fuelF iw cfg context YieldExit gtypes
           (fold_right RegionDo(RegionEnd YieldExit[y])block)envF1 mF)
           as[[vs mo]|r| |r|r]eqn:O;[|right;intros o' <-;exact I..].
         left.
         destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ O)as[remF[envF3[mF3[RunBlock RunEnd]]]].
         destruct(bind_fresh_shape _ _ _ _ BindA)as[FreeI[HereI OtherI]].
         assert(StartA:scoped_renamed_environment(fun id=>In id(inline_supportA bodyA iA topA))sigma EAz envF1).
         { intros id Member.
           destruct(Nat.eq_dec id iA)as[->|NotI].
           { rewrite HereI,SigmaI;symmetry;apply PresC;exact EnvFE. }
           destruct(in_dec Nat.eq_dec id topA)as[InTop|NotTop].
           { rewrite OtherI by exact NotI;rewrite(SigmaTop _ InTop).
             destruct(EA1 id)as[w|]eqn:W;[symmetry;apply PresC;exact(Top _ _ InTop W)|exfalso;exact(TopBound _ InTop W)]. }
           assert(Result:In id(fusion_result_ids bodyA)).
           { destruct Member as[E'|Member];[congruence|];apply in_app_or in Member as[M|M];[contradiction|exact M]. }
           rewrite(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimitiveA RunA Result).
           pose proof(renamed_primitives_primitive _ _ _ _ Renamed)as PrimBlock;rewrite PrimitiveA in PrimBlock;
           symmetry in PrimBlock.
           symmetry;eapply(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimBlock RunBlock).
           rewrite(renamed_primitives_results _ _ _ _ Renamed);apply in_map;exact Result. }
         assert(LoadsAgree:loads_agree bodyA EAz sAz mF).
         { intros lv Member;destruct(LoadsA lv Member)as[b[d[Bd[Ld LAd]]]].
           exists b,d;split;[|split;[exact Ld|]].
           - rewrite OtherI;[exact Bd|intro E';subst lv;rewrite Bd in FreeI;discriminate].
           - eapply allocation_agree_trans;[exact(SAz _ LAd)|apply allocation_agree_sym;exact(M3 _ LAd)]. }
         destruct(primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context PrimitiveA Renamed Injective
           StartA LoadsAgree RunA RunBlock)as[_[MF3 RelA]];subst mF3.
         assert(VIn:In vA(inline_supportA bodyA iA topA)) by(right;apply in_or_app;right;exact ValueIn).
         pose proof(RelA vA VIn)as VF;rewrite ValueA,SigmaV in VF.
         destruct remF as[|remF];[cbn[eval_region_in_context]in RunEnd;rewrite Context in RunEnd;discriminate|].
         cbn[eval_region_in_context]in RunEnd;rewrite Context in RunEnd;cbn[bind_execution exit_eqb lookup_bindings]in RunEnd.
         rewrite<-VF in RunEnd;cbn[bind_execution]in RunEnd.
         unfold check_runtime_region_result,check_typed_region_result in RunEnd;cbn[bind_execution]in RunEnd.
         destruct(runtime_arguments_check iw gtypes[value]);[|discriminate].
         injection RunEnd as <- <-;exists value;split;reflexivity. }
     destruct Branch as[[w[BranchRun ->]]|Fails].
     2:{ exfalso.
         match type of StepIf with context[check_typed_region_result ?k ?o]=>
           destruct o as[[vs mo]|r| |r|r]eqn:O end;
         try(pose proof(Fails _ O)as F;exact F);cbn in StepIf;discriminate. }
     match type of StepIf with context[check_typed_region_result ?k ?o]=>
       assert(Eo:o=Returned([loaded],mF)) by exact BranchRun;rewrite Eo in StepIf end.
     unfold check_typed_region_result in StepIf;cbn[bind_execution]in StepIf.
     destruct(runtime_arguments_check iw gtypes[loaded]);[|discriminate].
     cbn[bind_execution bind_runtime_values]in StepIf.
     destruct(bind_fresh envF1(rho x)loaded)as[nF|r| |r|r]eqn:BF;cbn[bind_execution]in StepIf;try discriminate.
     injection StepIf as <- <-.
     eapply IH;[exact Rest|exact ViewsTail| |exact Mem|exact RunB|exact RunF].
     split;[intros i w E';eapply bind_fresh_preserves_existing;[exact BB|exact(Pres _ _ E')]|split].
     * eapply bound_renamed_bind_fresh;[|exact BB|exact BF].
       intros i w Ei;apply PresC,Bound,Ei.
     * intros a w M A;eapply bind_fresh_preserves_existing;[exact BF|apply PresC;exact(Top _ _ M A)].
   + (* a load of another view *)
     destruct Related as[rest[->Rest]].
     destruct Views as[LoadViews _].
     destruct(LoadViews view ltac:(cbn;left;reflexivity)ltac:(intro E';subst view;rewrite Nat.eqb_refl in IsT;discriminate))
       as[b[d[Eb[Ld Alloc]]]].
     destruct fuelF as[|fuelF];[cbn[eval_region_in_context]in RunF;rewrite Context in RunF;discriminate|].
     cbn[eval_region_in_context]in RunF;rewrite Context in RunF;cbn[bind_execution]in RunF.
     destruct(eval_instruction_in_context iw cfg context fuelF(eval_region_in_context fuelF iw cfg context)
       (LoadInstruction(rho x)(rho view)(map rho indices))envF mF)as[[envF' mF']|r| |r|r]eqn:StepF;
     cbn[bind_execution]in RunF;try discriminate.
     unfold eval_instruction_in_context in StepB,StepF;rewrite Context in StepB,StepF;cbn[bind_execution]in StepB,StepF.
     assert(ViewB:lookup_runtime_view envB view=Returned b).
     { apply guard_view_binding;[exact Pres|exact Eb|rewrite Ld;discriminate]. }
     rewrite ViewB in StepB;rewrite(bound_renamed_lookup_view _ _ _ _ _ Bound ViewB)in StepF;cbn[bind_execution]in StepB,StepF.
     destruct(lookup_scalars envB indices)as[args|r| |r|r]eqn:Args;cbn[bind_execution]in StepB;try discriminate.
     rewrite(bound_renamed_lookup_scalars _ _ _ _ _ Bound Args)in StepF;cbn[bind_execution]in StepF.
     destruct Mem as[M1 M2M3].
     rewrite(runtime_load_agree _ _ _ mF mB _ _ _ Ld(allocation_agree_sym _ _ _ (M1 _ Alloc)))in StepF.
     destruct(eval_runtime_memref_load iw cfg(execution_access_context context)mB b args)
       as[loaded|r| |r|r];cbn[bind_execution]in StepB,StepF;try discriminate.
     destruct(bind_fresh envB x loaded)as[nB|r| |r|r]eqn:BB;cbn[bind_execution]in StepB;try discriminate.
     destruct(bind_fresh envF(rho x)loaded)as[nF|r| |r|r]eqn:BF;cbn[bind_execution]in StepF;try discriminate.
     injection StepB as <- <-;injection StepF as <- <-.
     eapply IH;[exact Rest|exact ViewsTail|eapply guard_env_bind;[exact(conj Pres(conj Bound Top))|exact BB|exact BF]|
       exact(conj M1 M2M3)|exact RunB|exact RunF].
 - (* store *)
   destruct Related as[rest[->Rest]].
   destruct Views as[_ StoreViews].
   destruct(StoreViews view ltac:(cbn;left;reflexivity))as[b[d[Eb[Ld[NotT NotLA]]]]].
   destruct fuelF as[|fuelF];[cbn[eval_region_in_context]in RunF;rewrite Context in RunF;discriminate|].
   cbn[eval_region_in_context]in RunF;rewrite Context in RunF;cbn[bind_execution]in RunF.
   destruct(eval_instruction_in_context iw cfg context fuelF(eval_region_in_context fuelF iw cfg context)
     (StoreInstruction(rho view)(rho value)(map rho indices))envF mF)as[[envF' mF']|r| |r|r]eqn:StepF;
   cbn[bind_execution]in RunF;try discriminate.
   unfold eval_instruction_in_context in StepB,StepF;rewrite Context in StepB,StepF;cbn[bind_execution]in StepB,StepF.
   assert(ViewB:lookup_runtime_view envB view=Returned b).
   { apply guard_view_binding;[exact Pres|exact Eb|rewrite Ld;discriminate]. }
   rewrite ViewB in StepB;rewrite(bound_renamed_lookup_view _ _ _ _ _ Bound ViewB)in StepF;cbn[bind_execution]in StepB,StepF.
   destruct(lookup_binding envB value)as[stored|r| |r|r]eqn:Stored;cbn[bind_execution]in StepB;try discriminate.
   rewrite(bound_renamed_lookup_binding _ _ _ _ _ Bound Stored)in StepF;cbn[bind_execution]in StepF.
   destruct(lookup_scalars envB indices)as[args|r| |r|r]eqn:Args;cbn[bind_execution]in StepB;try discriminate.
   rewrite(bound_renamed_lookup_scalars _ _ _ _ _ Bound Args)in StepF;cbn[bind_execution]in StepF.
   destruct(eval_runtime_memref_store iw cfg(execution_access_context context)mB b args stored)
     as[sB|r| |r|r]eqn:StoreB;cbn[bind_execution]in StepB;try discriminate.
   destruct(eval_runtime_memref_store iw cfg(execution_access_context context)mF b args stored)
     as[sF|r| |r|r]eqn:StoreF;cbn[bind_execution]in StepF;try discriminate.
   injection StepB as <- <-;injection StepF as <- <-.
   destruct Mem as[M1[M2[M3 M4]]].
   eapply IH;[exact Rest|exact ViewsTail|exact(conj Pres(conj Bound Top))| |exact RunB|exact RunF].
   split;[|split;[|split]].
   + intros id NotTid;destruct(Nat.eq_dec id(view_allocation d))as[->|Other].
     * destruct(runtime_store_agree _ _ _ _ _ _ _ _ _ _ Ld(M1 _ NotT)StoreB)as[other[Other Agree]].
       rewrite StoreF in Other;injection Other as <-;exact Agree.
     * eapply allocation_agree_trans;[apply allocation_agree_eq;exact(runtime_store_other _ _ _ _ _ _ _ _ _ _ Ld StoreB Other)|].
       eapply allocation_agree_trans;[exact(M1 _ NotTid)|].
       apply allocation_agree_eq;symmetry;exact(runtime_store_other _ _ _ _ _ _ _ _ _ _ Ld StoreF Other).
   + eapply allocation_agree_trans;[|exact M2].
     apply allocation_agree_eq;exact(runtime_store_other _ _ _ _ _ _ _ _ _ _ Ld StoreB(fun E'=>NotT(eq_sym E'))).
   + intros id L;eapply allocation_agree_trans;[|exact(M3 _ L)].
     apply allocation_agree_eq;exact(runtime_store_other _ _ _ _ _ _ _ _ _ _ Ld StoreF(fun E'=>NotLA(eq_ind _ LA L _ E'))).
   + eapply allocation_agree_trans;[|exact M4].
     apply allocation_agree_eq;exact(runtime_store_other _ _ _ _ _ _ _ _ _ _ Ld StoreF(fun E'=>NotT(eq_sym E'))).
 - (* if: the same branch on both sides *)
   destruct Related as[yes'[no'[rest[->[Yes[No Rest]]]]]].
   pose proof(guard_views_yes _ _ _ _ _ _ Views)as ViewsYes.
   pose proof(guard_views_no _ _ _ _ _ _ Views)as ViewsNo.
   destruct fuelF as[|fuelF];[cbn[eval_region_in_context]in RunF;rewrite Context in RunF;discriminate|].
   cbn[eval_region_in_context]in RunF;rewrite Context in RunF;cbn[bind_execution]in RunF.
   destruct(eval_instruction_in_context iw cfg context fuelF(eval_region_in_context fuelF iw cfg context)
     (IfInstruction(rho condition)(map rho results)ltypes yes' no')envF mF)as[[envF' mF']|r| |r|r]eqn:StepF;
   cbn[bind_execution]in RunF;try discriminate.
   unfold eval_instruction_in_context in StepB,StepF;rewrite Context in StepB,StepF;cbn[bind_execution]in StepB,StepF.
   destruct(lookup_scalar envB condition)as[cv|r| |r|r]eqn:Cond;cbn[bind_execution]in StepB;try discriminate.
   rewrite(bound_renamed_lookup_scalar _ _ _ _ _ Bound Cond)in StepF;cbn[bind_execution]in StepF.
   unfold bind_instruction_results,eval_runtime_if,eval_typed_if in StepB,StepF.
   destruct(scalar_arguments_check iw[Integer W1][cv]);[|discriminate].
   destruct cv as[t z|t];[|discriminate].
   assert(Branch:forall bodyX renamedX,guard_region bodyA iA vA nA topA sigma0 rho TB bodyX renamedX ->
     inline_views TB E dT LA bodyX -> forall oB oF,
     eval_region_in_context fuelB iw cfg context YieldExit ltypes bodyX envB mB=oB ->
     eval_region_in_context fuelF iw cfg context YieldExit ltypes renamedX envF mF=oF ->
     forall vB sB,check_typed_region_result(runtime_arguments_check iw ltypes)oB=Returned(vB,sB) ->
     forall vF sF,check_typed_region_result(runtime_arguments_check iw ltypes)oF=Returned(vF,sF) ->
     vB=vF /\ guard_memory sB sF).
   { intros bodyX renamedX RelX ViewsX oB oF EB EF vB sB CB vF sF CF;subst oB oF.
     destruct(eval_region_in_context fuelB iw cfg context YieldExit ltypes bodyX envB mB)as[[xB yB]|r| |r|r]eqn:RB;
       cbn in CB;try discriminate.
     destruct(eval_region_in_context fuelF iw cfg context YieldExit ltypes renamedX envF mF)as[[xF yF]|r| |r|r]eqn:RF;
       cbn in CF;try discriminate.
     destruct(runtime_arguments_check iw ltypes xB);[|discriminate];injection CB as <- <-.
     destruct(runtime_arguments_check iw ltypes xF);[|discriminate];injection CF as <- <-.
     exact(IH fuelF bodyX renamedX YieldExit ltypes envB envF mB mF xB xF yB yF RelX ViewsX
       (conj Pres(conj Bound Top))Mem RB RF). }
   match type of StepB with context[check_typed_region_result ?k ?o]=>
     destruct(check_typed_region_result k o)as[[vB sB]|r| |r|r]eqn:CB end;cbn[bind_execution]in StepB;try discriminate.
   match type of StepF with context[check_typed_region_result ?k ?o]=>
     destruct(check_typed_region_result k o)as[[vF sF]|r| |r|r]eqn:CF end;cbn[bind_execution]in StepF;try discriminate.
   assert(Same:vB=vF /\ guard_memory sB sF).
   { destruct(z=?0)%Z.
     - exact(Branch no no' No ViewsNo _ _ eq_refl eq_refl vB sB CB vF sF CF).
     - exact(Branch yes yes' Yes ViewsYes _ _ eq_refl eq_refl vB sB CB vF sF CF). }
   destruct Same as[<- MemIf].
   destruct(bind_runtime_values envB results vB)as[nB|r| |r|r]eqn:BB;cbn[bind_execution]in StepB;try discriminate.
   destruct(bind_runtime_values envF(map rho results)vB)as[nF|r| |r|r]eqn:BF;cbn[bind_execution]in StepF;try discriminate.
   injection StepB as <- <-;injection StepF as <- <-.
   eapply IH;[exact Rest|exact ViewsTail| |exact MemIf|exact RunB|exact RunF].
   split;[intros yy w E';eapply bind_values_preserves;[exact BB|exact(Pres _ _ E')]|split].
   + eapply bound_renamed_bind_values;eassumption.
   + intros a w M A;eapply bind_values_preserves;[exact BF|exact(Top _ _ M A)].
 - (* for *)
   destruct Related as[nested'[rest[->[Nested Rest]]]].
   pose proof(guard_views_nested _ _ _ _ _ _ _ _ _ _ Views)as ViewsNested.
   destruct fuelF as[|fuelF];[cbn[eval_region_in_context]in RunF;rewrite Context in RunF;discriminate|].
   cbn[eval_region_in_context]in RunF;rewrite Context in RunF;cbn[bind_execution]in RunF.
   destruct(eval_instruction_in_context iw cfg context fuelF(eval_region_in_context fuelF iw cfg context)
     (ForInstruction(rho lower)(rho upper)(rho step)(rho induction)(map rho arguments)(map rho initial)(map rho results)
       ltypes nested')envF mF)as[[envF' mF']|r| |r|r]eqn:StepF;
   cbn[bind_execution]in RunF;try discriminate.
   unfold eval_instruction_in_context in StepB,StepF;rewrite Context in StepB,StepF;cbn[bind_execution]in StepB,StepF.
   destruct(lookup_scalar envB lower)as[lo|r| |r|r]eqn:Lo;cbn[bind_execution]in StepB;try discriminate.
   destruct(lookup_scalar envB upper)as[hi'|r| |r|r]eqn:Hi;cbn[bind_execution]in StepB;try discriminate.
   destruct(lookup_scalar envB step)as[delta|r| |r|r]eqn:St;cbn[bind_execution]in StepB;try discriminate.
   destruct(lookup_bindings envB initial)as[vs|r| |r|r]eqn:Init;cbn[bind_execution]in StepB;try discriminate.
   rewrite(bound_renamed_lookup_scalar _ _ _ _ _ Bound Lo),(bound_renamed_lookup_scalar _ _ _ _ _ Bound Hi),
     (bound_renamed_lookup_scalar _ _ _ _ _ Bound St),(bound_renamed_lookup_bindings _ _ _ _ _ Bound Init)in StepF.
   cbn[bind_execution]in StepF;rewrite !length_map in StepF.
   destruct(Nat.eqb(length arguments)(length ltypes)&&Nat.eqb(length results)(length ltypes));[|discriminate].
   unfold bind_instruction_results in StepB,StepF.
   match type of StepB with context[eval_runtime_for ?f ?i ?t ?g lo hi' delta vs mB]=>
     destruct(eval_runtime_for f i t g lo hi' delta vs mB)as[[outB stB]|r| |r|r]eqn:LoopB end;
   cbn[bind_execution]in StepB;try discriminate.
   match type of StepF with context[eval_runtime_for ?f ?i ?t ?g lo hi' delta vs mF]=>
     destruct(eval_runtime_for f i t g lo hi' delta vs mF)as[[outF stF]|r| |r|r]eqn:LoopF end;
   cbn[bind_execution]in StepF;try discriminate.
   edestruct(eval_runtime_for_related guard_memory)as[SameOut MemLoop];[|exact Mem|exact LoopB|exact LoopF|].
   { intros i carried c1 c2 v1 s1 v2 s2 MemC BodyB BodyF;cbn beta in BodyB,BodyF.
     destruct(bind_runtime_values envB(induction::arguments)(ScalarBinding(make_bits iw Index i)::carried))
       as[localB|r| |r|r]eqn:BindB;cbn[bind_execution]in BodyB;try discriminate.
     destruct(bind_runtime_values envF(rho induction::map rho arguments)(ScalarBinding(make_bits iw Index i)::carried))
       as[localF|r| |r|r]eqn:BindF;cbn[bind_execution]in BodyF;try discriminate.
     eapply IH;[exact Nested|exact ViewsNested| |exact MemC|exact BodyB|exact BodyF].
     split;[intros yy w E';eapply bind_values_preserves;[exact BindB|exact(Pres _ _ E')]|split].
     - eapply(bound_renamed_bind_values rho(induction::arguments));[exact Bound|exact BindB|exact BindF].
     - intros a w M A;eapply bind_values_preserves;[exact BindF|exact(Top _ _ M A)]. }
   subst outF.
   destruct(bind_runtime_values envB results outB)as[nB|r| |r|r]eqn:BB;cbn[bind_execution]in StepB;try discriminate.
   destruct(bind_runtime_values envF(map rho results)outB)as[nF|r| |r|r]eqn:BF;cbn[bind_execution]in StepF;try discriminate.
   injection StepB as <- <-;injection StepF as <- <-.
   eapply IH;[exact Rest|exact ViewsTail| |exact MemLoop|exact RunB|exact RunF].
   split;[intros yy w E';eapply bind_values_preserves;[exact BB|exact(Pres _ _ E')]|split].
   + eapply bound_renamed_bind_values;eassumption.
   + intros a w M A;eapply bind_values_preserves;[exact BF|exact(Top _ _ M A)].
 - (* floating *)
   destruct Related as[rest[->Rest]].
   destruct fuelF as[|fuelF];[cbn[eval_region_in_context]in RunF;rewrite Context in RunF;discriminate|].
   cbn[eval_region_in_context]in RunF;rewrite Context in RunF;cbn[bind_execution]in RunF.
   destruct(eval_instruction_in_context iw cfg context fuelF(eval_region_in_context fuelF iw cfg context)
     (FloatingInstruction(rho result)operation(map rho operands))envF mF)as[[envF' mF']|r| |r|r]eqn:StepF;
   cbn[bind_execution]in RunF;try discriminate.
   unfold eval_instruction_in_context in StepB,StepF;rewrite Context in StepB,StepF;cbn[bind_execution]in StepB,StepF.
   destruct(lookup_bindings envB operands)as[args|r| |r|r]eqn:Args;cbn[bind_execution]in StepB;try discriminate.
   rewrite(bound_renamed_lookup_bindings _ _ _ _ _ Bound Args)in StepF;cbn[bind_execution]in StepF.
   destruct(eval_floating_in(config_hardware cfg)iw operation args)as[v|r| |r|r];cbn[bind_execution]in StepB,StepF;try discriminate.
   destruct(bind_fresh envB result v)as[nB|r| |r|r]eqn:BB;cbn[bind_execution]in StepB;try discriminate.
   destruct(bind_fresh envF(rho result)v)as[nF|r| |r|r]eqn:BF;cbn[bind_execution]in StepF;try discriminate.
   injection StepB as <- <-;injection StepF as <- <-.
   eapply IH;[exact Rest|exact ViewsTail|eapply guard_env_bind;[exact(conj Pres(conj Bound Top))|exact BB|exact BF]|
     exact Mem|exact RunB|exact RunF].
Qed.
End Simulation.
