(** * Producer inlining (form F3): the consumer side.
    A consumer region [B] reads the producer's output view [T] through the
    parameter [TB]. The fused region is [B] renamed by [rho], with every load
    [x = load TB[e]] replaced by a renamed copy of the producer's straight-line
    body whose induction is [rho e] and whose stored value is [rho x]. [B] may
    be any nest of [scf.for] loops over scalar, floating, load and store
    instructions.

    The simulation relates two given serial runs: [B] on a memory whose [T]
    allocation holds the producer's words (the producer's table, [Table]) and
    the fused region on a memory that agrees with [B]'s outside [T] and with
    the producer's initial memory on every allocation the producer loads.
    Environments are related one way: a binding of [B] is a binding of the
    fused region under [rho]. No premise and no numerical foundation: the
    statement is about serial source semantics. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding Structured RuntimeStructured StructuredIR StaticStructured RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence LaunchContext.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame ScopedStructuredRenaming.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexTransport.
Import ListNotations.

(** ** One-way environment relation under a renaming *)
Definition bound_renamed (rho:nat->nat) (first second:runtime_environment) :=
 forall id value,first id=Some value -> second (rho id)=Some value.

Lemma bound_renamed_preserved : forall rho first second later,
 bound_renamed rho first second -> existing_bindings_preserved second later -> bound_renamed rho first later.
Proof. intros rho first second later H P id value E;apply P,H,E. Qed.

Lemma bound_renamed_lookup_scalar : forall rho first second id value,
 bound_renamed rho first second -> lookup_scalar first id=Returned value -> lookup_scalar second (rho id)=Returned value.
Proof.
 intros rho first second id value H E;unfold lookup_scalar in *.
 destruct(first id)as[b|]eqn:F;[|discriminate];rewrite(H _ _ F);exact E.
Qed.
Lemma bound_renamed_lookup_scalars : forall rho first second ids values,
 bound_renamed rho first second -> lookup_scalars first ids=Returned values ->
 lookup_scalars second (map rho ids)=Returned values.
Proof.
 intros rho first second ids;induction ids as[|id rest IH];intros values H E;[exact E|].
 cbn[lookup_scalars map]in E|-*;destruct(first id)as[[v|d|f|fmt d]|]eqn:F;try discriminate.
 rewrite(H _ _ F);destruct(lookup_scalars first rest)as[vs|r| |r|r]eqn:R;cbn[bind_execution]in E|-*;try discriminate.
 rewrite(IH _ H eq_refl);exact E.
Qed.
Lemma bound_renamed_lookup_binding : forall rho first second id value,
 bound_renamed rho first second -> lookup_binding first id=Returned value -> lookup_binding second (rho id)=Returned value.
Proof.
 intros rho first second id value H E;unfold lookup_binding in *.
 destruct(first id)as[b|]eqn:F;[|discriminate];rewrite(H _ _ F);exact E.
Qed.
Lemma bound_renamed_lookup_bindings : forall rho first second ids values,
 bound_renamed rho first second -> lookup_bindings first ids=Returned values ->
 lookup_bindings second (map rho ids)=Returned values.
Proof.
 intros rho first second ids;induction ids as[|id rest IH];intros values H E;[exact E|].
 cbn[lookup_bindings map]in E|-*;destruct(first id)as[b|]eqn:F;[|discriminate].
 rewrite(H _ _ F);destruct(lookup_bindings first rest)as[vs|r| |r|r]eqn:R;cbn[bind_execution]in E|-*;try discriminate.
 rewrite(IH _ H eq_refl);exact E.
Qed.
Lemma bound_renamed_lookup_view : forall rho first second id value,
 bound_renamed rho first second -> lookup_runtime_view first id=Returned value ->
 lookup_runtime_view second (rho id)=Returned value.
Proof.
 intros rho first second id value H E;unfold lookup_runtime_view in *.
 destruct(first id)as[b|]eqn:F;[|discriminate];rewrite(H _ _ F);exact E.
Qed.

Lemma bound_renamed_bind_fresh : forall rho first second id value local local',
 bound_renamed rho first second -> bind_fresh first id value=Returned local ->
 bind_fresh second (rho id) value=Returned local' -> bound_renamed rho local local'.
Proof.
 intros rho first second id value local local' H B B' other v E.
 destruct(bind_fresh_shape _ _ _ _ B)as[_[Here Other]];destruct(bind_fresh_shape _ _ _ _ B')as[Free'[Here' Other']].
 destruct(Nat.eq_dec other id)as[->|Different].
 - rewrite Here in E;injection E as <-;exact Here'.
 - rewrite Other in E by exact Different.
   pose proof(H _ _ E)as Bound.
   destruct(Nat.eq_dec(rho other)(rho id))as[Same|Distinct].
   + rewrite Same,Free' in Bound;discriminate.
   + rewrite Other' by exact Distinct;exact Bound.
Qed.
Lemma bound_renamed_bind_values : forall rho ids first second values local local',
 bound_renamed rho first second -> bind_runtime_values first ids values=Returned local ->
 bind_runtime_values second (map rho ids) values=Returned local' -> bound_renamed rho local local'.
Proof.
 intros rho ids;induction ids as[|id rest IH];intros first second[|value values]local local' H B B';
 cbn[bind_runtime_values map]in B,B';try discriminate.
 - injection B as <-;injection B' as <-;exact H.
 - destruct(bind_fresh first id value)as[mid|r| |r|r]eqn:F;cbn[bind_execution]in B;try discriminate.
   destruct(bind_fresh second(rho id)value)as[mid'|r| |r|r]eqn:F';cbn[bind_execution]in B';try discriminate.
   eapply IH;[eapply bound_renamed_bind_fresh;eassumption|exact B|exact B'].
Qed.
Lemma bind_values_preserves : forall ids env values local,
 bind_runtime_values env ids values=Returned local -> existing_bindings_preserved env local.
Proof.
 induction ids as[|id rest IH];intros env[|value values]local B;cbn[bind_runtime_values]in B;try discriminate.
 - injection B as <-;intros x v E;exact E.
 - destruct(bind_fresh env id value)as[mid|r| |r|r]eqn:F;cbn[bind_execution]in B;try discriminate.
   intros x v E;eapply IH;[exact B|eapply bind_fresh_preserves_existing;eassumption].
Qed.

(** ** Two given loop runs with related bodies *)
Lemma run_typed_for_related : forall (P:byte_memory->byte_memory->Prop) fuel1 fuel2 iw check
 (body1 body2:typed_loop_body runtime_binding) iv upper step values m1 m2 out1 f1 out2 f2,
 (forall i vs c1 c2 v1 s1 v2 s2,P c1 c2 -> body1 i vs c1=Returned (v1,s1) -> body2 i vs c2=Returned (v2,s2) ->
   v1=v2 /\ P s1 s2) ->
 P m1 m2 ->
 run_typed_for fuel1 iw check body1 iv upper step values m1=Returned (out1,f1) ->
 run_typed_for fuel2 iw check body2 iv upper step values m2=Returned (out2,f2) ->
 out1=out2 /\ P f1 f2.
Proof.
 intros P fuel1;induction fuel1 as[|fuel1 IH];
 intros fuel2 iw check body1 body2 iv upper step values m1 m2 out1 f1 out2 f2 Body Start Run1 Run2;
 destruct fuel2 as[|fuel2];cbn[run_typed_for]in Run1,Run2;destruct(iv<?upper)%Z;try discriminate;
 try(injection Run1 as <- <-;injection Run2 as <- <-;split;[reflexivity|exact Start]).
 destruct(signed_index_rangeb iw(iv+step));[|discriminate].
 unfold check_typed_region_result in Run1,Run2.
 destruct(body1 iv values m1)as[[v1 s1]|r| |r|r]eqn:B1;cbn[bind_execution]in Run1;try discriminate.
 destruct(body2 iv values m2)as[[v2 s2]|r| |r|r]eqn:B2;cbn[bind_execution]in Run2;try discriminate.
 destruct(Body _ _ _ _ _ _ _ _ Start B1 B2)as[<- Next].
 destruct(check v1);cbn[bind_execution]in Run1,Run2;[|discriminate].
 eapply IH;eassumption.
Qed.
Lemma eval_runtime_for_related : forall (P:byte_memory->byte_memory->Prop) fuel1 fuel2 iw types
 (body1 body2:typed_loop_body runtime_binding) lower upper step values m1 m2 out1 f1 out2 f2,
 (forall i vs c1 c2 v1 s1 v2 s2,P c1 c2 -> body1 i vs c1=Returned (v1,s1) -> body2 i vs c2=Returned (v2,s2) ->
   v1=v2 /\ P s1 s2) ->
 P m1 m2 ->
 eval_runtime_for fuel1 iw types body1 lower upper step values m1=Returned (out1,f1) ->
 eval_runtime_for fuel2 iw types body2 lower upper step values m2=Returned (out2,f2) ->
 out1=out2 /\ P f1 f2.
Proof.
 intros P fuel1 fuel2 iw types body1 body2 lower upper step values m1 m2 out1 f1 out2 f2 Body Start Run1 Run2.
 unfold eval_runtime_for,eval_typed_for in Run1,Run2.
 destruct(scalar_arguments_check iw[Index;Index;Index][lower;upper;step]&&runtime_arguments_check iw types values);
 [|discriminate].
 destruct lower,upper,step;try discriminate.
 destruct(0<?signed_bits iw Index bits1)%Z;[|discriminate].
 eapply run_typed_for_related;eassumption.
Qed.

(** ** The views a region loads and stores *)
Fixpoint region_load_views (body:structured_region) : list nat :=
 match body with
 | RegionEnd _ _=>[]
 | RegionDo instruction following=>
   match instruction with
   | LoadInstruction _ view _=>[view]
   | IfInstruction _ _ _ yes no=>region_load_views yes++region_load_views no
   | ForInstruction _ _ _ _ _ _ _ _ nested=>region_load_views nested
   | _=>[] end ++ region_load_views following end.
Fixpoint region_store_views (body:structured_region) : list nat :=
 match body with
 | RegionEnd _ _=>[]
 | RegionDo instruction following=>
   match instruction with
   | StoreInstruction view _ _=>[view]
   | IfInstruction _ _ _ yes no=>region_store_views yes++region_store_views no
   | ForInstruction _ _ _ _ _ _ _ _ nested=>region_store_views nested
   | _=>[] end ++ region_store_views following end.

(** ** The relation between a consumer region and its fused region *)
Section Relation.
Variables (bodyA:list structured_instruction) (iA vA:nat) (topA:list nat).
Variables (sigma0 rho:nat->nat) (TB:nat).

Definition inline_supportA := iA::topA++fusion_result_ids bodyA.

Definition inline_block (x e:nat) (block:list structured_instruction) : Prop :=
 exists sigma,renamed_primitives (fun id=>In id inline_supportA) sigma bodyA block /\
   scoped_renaming_injective (fun id=>In id inline_supportA) sigma /\
   sigma iA=rho e /\ sigma vA=rho x /\ (forall a,In a topA -> sigma a=sigma0 a).

Fixpoint inline_region (body renamed:structured_region) : Prop :=
 match body with
 | RegionEnd kind ids=>renamed=RegionEnd kind (map rho ids)
 | RegionDo instruction following=>
   match instruction with
   | LoadInstruction x view indices=>
       if Nat.eqb view TB then
         match indices with
         | [e]=>exists block rest,renamed=fold_right RegionDo rest block /\ inline_block x e block /\
             inline_region following rest
         | _=>False end
       else exists rest,renamed=RegionDo (LoadInstruction (rho x) (rho view) (map rho indices)) rest /\
         inline_region following rest
   | ScalarInstruction result operation operands=>exists rest,
       renamed=RegionDo (ScalarInstruction (rho result) operation (map rho operands)) rest /\ inline_region following rest
   | FloatingInstruction result operation operands=>exists rest,
       renamed=RegionDo (FloatingInstruction (rho result) operation (map rho operands)) rest /\ inline_region following rest
   | StoreInstruction view value indices=>exists rest,
       renamed=RegionDo (StoreInstruction (rho view) (rho value) (map rho indices)) rest /\ inline_region following rest
   | ForInstruction lower upper step induction arguments initial results types nested=>exists nested' rest,
       renamed=RegionDo (ForInstruction (rho lower) (rho upper) (rho step) (rho induction) (map rho arguments)
         (map rho initial) (map rho results) types nested') rest /\
       inline_region nested nested' /\ inline_region following rest
   | IfInstruction condition results types yes no=>exists yes' no' rest,
       renamed=RegionDo (IfInstruction (rho condition) (map rho results) types yes' no') rest /\
       inline_region yes yes' /\ inline_region no no' /\ inline_region following rest
   | _=>False end end.
End Relation.

(** ** The simulation *)
Section Simulation.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Context : check_execution_context iw context=Returned tt.
Variables (bodyA:list structured_instruction) (iA vA:nat) (topA:list nat).
Variables (sigma0 rho:nat->nat) (TB:nat).
Variables (EA1 E:runtime_environment) (bT:runtime_binding) (dT:memref_descriptor) (extent:Z).
Variables (M0 finalA:byte_memory) (LA:nat->Prop).
Hypothesis PrimitiveA : forallb fusion_primitiveb bodyA=true.
Hypothesis LayoutT : runtime_view_layout bT=Some dT.
Hypothesis ExtentT : view_extents dT=[extent].
Hypothesis BoundT : E TB=Some bT.
Hypothesis TopBound : forall a,In a topA -> EA1 a<>None.
Hypothesis LoadsA : forall view,In view (fusion_load_views bodyA) ->
 exists binding layout,EA1 view=Some binding /\ runtime_view_layout binding=Some layout /\ LA (view_allocation layout).
Hypothesis Table : forall z,(0<=z<extent)%Z -> exists EAz fuelz rem EAz' sAz value,
 bind_fresh EA1 iA (ScalarBinding (Bits Index z))=Returned EAz /\
 eval_instruction_prefix fuelz iw cfg context bodyA EAz sAz=Returned (rem,(EAz',sAz)) /\
 (forall id,LA id -> allocation_agree sAz M0 id) /\ EAz' vA=Some value /\
 (forall m loaded,allocation_agree m finalA (view_allocation dT) ->
   eval_runtime_memref_load iw cfg (execution_access_context context) m bT [Bits Index z]=Returned loaded -> loaded=value).

Definition inline_env (envB envF:runtime_environment) :=
 existing_bindings_preserved E envB /\ bound_renamed rho envB envF /\
 (forall a value,In a topA -> EA1 a=Some value -> envF (sigma0 a)=Some value).
Definition inline_memory (mB mF:byte_memory) :=
 (forall id,id<>view_allocation dT -> allocation_agree mB mF id) /\
 allocation_agree mB finalA (view_allocation dT) /\ (forall id,LA id -> allocation_agree mF M0 id).
Definition inline_views (body:structured_region) :=
 (forall view,In view (region_load_views body) -> view<>TB -> exists binding layout,E view=Some binding /\
   runtime_view_layout binding=Some layout /\ view_allocation layout<>view_allocation dT) /\
 (forall view,In view (region_store_views body) -> exists binding layout,E view=Some binding /\
   runtime_view_layout binding=Some layout /\ view_allocation layout<>view_allocation dT /\ ~LA (view_allocation layout)).

Lemma inline_env_preserved : forall envB envF later,
 inline_env envB envF -> existing_bindings_preserved envF later -> inline_env envB later.
Proof.
 intros envB envF later[P[H T]]G;split;[exact P|split;[eapply bound_renamed_preserved;eassumption|]].
 intros a v M B;apply G,T;assumption.
Qed.

Lemma inline_views_tail : forall instruction following,
 inline_views (RegionDo instruction following) -> inline_views following.
Proof.
 intros instruction following[L S];split;intros view Member;[apply L|apply S];cbn;apply in_or_app;right;exact Member.
Qed.
Lemma inline_views_nested : forall lower upper step induction arguments initial results types nested following,
 inline_views (RegionDo (ForInstruction lower upper step induction arguments initial results types nested) following) ->
 inline_views nested.
Proof.
 intros lower upper step induction arguments initial results types nested following[L S];
 split;intros view Member;[apply L|apply S];cbn;apply in_or_app;left;exact Member.
Qed.

(** A load that returned at a rank-one view decodes to an in-range index. *)
Lemma decode_indices_single : forall args z,decode_indices iw args=Some [z] -> args=[Bits Index z].
Proof.
 intros[|a[|b rest]]z D.
 - discriminate.
 - destruct a as[ty bits|ty];[|discriminate].
   destruct ty;try discriminate;simpl in D.
   match type of D with context[if ?c then _ else _]=>destruct c end;[|discriminate].
   injection D as ->;reflexivity.
 - exfalso;destruct a as[ty bits|ty];[|discriminate].
   destruct ty;try discriminate;simpl in D.
   match type of D with context[if ?c then _ else _]=>destruct c end;[|discriminate].
   destruct b as[ty' bits'|ty'];[|discriminate].
   destruct ty';try discriminate;simpl in D.
   match type of D with context[if ?c then _ else _]=>destruct c end;[|discriminate].
   destruct(decode_indices iw rest);discriminate.
Qed.

Lemma load_index_range : forall m args loaded,
 eval_runtime_memref_load iw cfg (execution_access_context context) m bT args=Returned loaded ->
 exists z,args=[Bits Index z] /\ (0<=z<extent)%Z.
Proof.
 intros m args loaded Load.
 rewrite runtime_load_erasure_equation,LayoutT in Load;destruct(runtime_view_check bT);[|discriminate].
 unfold eval_memref_load in Load.
 destruct(admit_descriptor iw cfg m dT)as[[]|r| |r|r];cbn[bind_execution]in Load;try discriminate.
 destruct(resolve_memref_access iw dT args)as[offset|r| |r|r]eqn:Offset;cbn[bind_execution]in Load;try discriminate.
 unfold resolve_memref_access in Offset.
 destruct(decode_indices iw args)as[indices|]eqn:Decode;[|discriminate].
 destruct(indices_check(view_extents dT)indices)eqn:Check;[|discriminate].
 rewrite ExtentT in Check.
 destruct indices as[|z[|z' zs]];cbn in Check;try discriminate.
 - rewrite Bool.andb_true_r,Bool.andb_true_iff,Z.leb_le,Z.ltb_lt in Check.
   exists z;split;[exact(decode_indices_single _ _ Decode)|exact Check].
 - destruct((0<=?z)%Z&&(z<?extent)%Z);discriminate.
Qed.

Lemma inline_env_bind : forall envB envF id value nextB nextF,
 inline_env envB envF -> bind_fresh envB id value=Returned nextB ->
 bind_fresh envF (rho id) value=Returned nextF -> inline_env nextB nextF.
Proof.
 intros envB envF id value nextB nextF[P[H T]]BB BF;split;[|split].
 - intros x v E';eapply bind_fresh_preserves_existing;[exact BB|exact(P _ _ E')].
 - eapply bound_renamed_bind_fresh;eassumption.
 - intros a v M A;eapply bind_fresh_preserves_existing;[exact BF|exact(T _ _ M A)].
Qed.

Lemma inline_view_binding : forall envB view binding,
 existing_bindings_preserved E envB -> E view=Some binding -> runtime_view_layout binding<>None ->
 lookup_runtime_view envB view=Returned binding.
Proof.
 intros envB view binding P B L;pose proof(P _ _ B)as Bound;unfold lookup_runtime_view;rewrite Bound.
 destruct binding;cbn in L|-*;try reflexivity;contradiction.
Qed.

Lemma inline_views_yes : forall condition results types yes no following,
 inline_views (RegionDo (IfInstruction condition results types yes no) following) -> inline_views yes.
Proof.
 intros condition results types yes no following[L S];
 split;intros view Member;[apply L|apply S];cbn;apply in_or_app;left;apply in_or_app;left;exact Member.
Qed.
Lemma inline_views_no : forall condition results types yes no following,
 inline_views (RegionDo (IfInstruction condition results types yes no) following) -> inline_views no.
Proof.
 intros condition results types yes no following[L S];
 split;intros view Member;[apply L|apply S];cbn;apply in_or_app;left;apply in_or_app;right;exact Member.
Qed.

Hypothesis ValueIn : In vA (fusion_result_ids bodyA).

Theorem inline_region_execution : forall fuelB fuelF body renamed expected types envB envF mB mF valuesB valuesF finalB finalF,
 inline_region bodyA iA vA topA sigma0 rho TB body renamed -> inline_views body ->
 inline_env envB envF -> inline_memory mB mF ->
 eval_region_in_context fuelB iw cfg context expected types body envB mB=Returned (valuesB,finalB) ->
 eval_region_in_context fuelF iw cfg context expected types renamed envF mF=Returned (valuesF,finalF) ->
 valuesB=valuesF /\ inline_memory finalB finalF.
Proof.
 induction fuelB as[|fuelB IH];intros fuelF body renamed expected types envB envF mB mF valuesB valuesF finalB finalF
   Related Views Env Mem RunB RunF.
 { cbn[eval_region_in_context]in RunB;rewrite Context in RunB;discriminate. }
 destruct body as[kind ids|instruction following].
 { (* the region's end *)
   cbn[inline_region]in Related;subst renamed.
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
 pose proof(inline_views_tail _ _ Views)as ViewsTail.
 destruct Env as[Pres[Bound Top]].
 destruct instruction as[result operation operands|x view indices|view value indices|
   result view dimension|result source ty|result source offsets sizes steps ty|
   result operation operands|operation operands|condition results ltypes yes no|
   lower upper step induction arguments initial results ltypes nested|result operation operands|name];
   cbn[inline_region]in Related;try contradiction.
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
   eapply IH;[exact Rest|exact ViewsTail|eapply inline_env_bind;[exact(conj Pres(conj Bound Top))|exact BB|exact BF]|
     exact Mem|exact RunB|exact RunF].
 - (* load *)
   destruct(Nat.eqb view TB)eqn:IsT.
   + (* an inlined site *)
     apply Nat.eqb_eq in IsT;subst view.
     destruct indices as[|e[|e' es]];try contradiction.
     destruct Related as[block[rest[->[[sigma[Renamed[Injective[SigmaI[SigmaV SigmaTop]]]]]Rest]]]].
     unfold eval_instruction_in_context in StepB;rewrite Context in StepB;cbn[bind_execution]in StepB.
     assert(ViewT:lookup_runtime_view envB TB=Returned bT).
     { apply inline_view_binding;[exact Pres|exact BoundT|rewrite LayoutT;discriminate]. }
     rewrite ViewT in StepB;cbn[bind_execution]in StepB.
     destruct(lookup_scalars envB[e])as[args|r| |r|r]eqn:Args;cbn[bind_execution]in StepB;try discriminate.
     destruct(eval_runtime_memref_load iw cfg(execution_access_context context)mB bT args)
       as[loaded|r| |r|r]eqn:Load;cbn[bind_execution]in StepB;try discriminate.
     destruct(bind_fresh envB x loaded)as[nB|r| |r|r]eqn:BB;cbn[bind_execution]in StepB;try discriminate.
     injection StepB as <- <-.
     destruct(load_index_range _ _ _ Load)as[z[->Range]].
     destruct(Table z Range)as[EAz[fuelz[rem[EAz'[sAz[value[BindA[RunA[SAz[ValueA Loaded]]]]]]]]]].
     destruct Mem as[M1[M2 M3]].
     pose proof(Loaded _ _ M2 Load)as Same;subst loaded.
     destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ RunF)as[remF[envF1[mF1[RunBlock RunRest]]]].
     assert(EnvE:envB e=Some(ScalarBinding(Bits Index z))).
     { cbn[lookup_scalars]in Args;destruct(envB e)as[[s|d|f|fmt d]|];try discriminate.
       injection Args as ->;reflexivity. }
     destruct(bind_fresh_shape _ _ _ _ BindA)as[FreeI[HereI OtherI]].
     assert(StartA:scoped_renamed_environment(fun id=>In id(inline_supportA bodyA iA topA))sigma EAz envF).
     { intros id Member.
       destruct(Nat.eq_dec id iA)as[->|NotI].
       { rewrite HereI,SigmaI;symmetry;exact(Bound _ _ EnvE). }
       destruct(in_dec Nat.eq_dec id topA)as[InTop|NotTop].
       { rewrite OtherI by exact NotI;rewrite(SigmaTop _ InTop).
         destruct(EA1 id)as[w|]eqn:W;[symmetry;exact(Top _ _ InTop W)|exfalso;exact(TopBound _ InTop W)]. }
       assert(Result:In id(fusion_result_ids bodyA)).
       { destruct Member as[E'|Member];[congruence|];apply in_app_or in Member as[M|M];[contradiction|exact M]. }
       rewrite(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimitiveA RunA Result).
       pose proof(renamed_primitives_primitive _ _ _ _ Renamed)as PrimBlock;rewrite PrimitiveA in PrimBlock;symmetry in PrimBlock.
       symmetry;eapply(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimBlock RunBlock).
       rewrite(renamed_primitives_results _ _ _ _ Renamed);apply in_map;exact Result. }
     assert(LoadsAgree:loads_agree bodyA EAz sAz mF).
     { intros lv Member;destruct(LoadsA lv Member)as[b[d[Bd[Ld LAd]]]].
       exists b,d;split;[|split;[exact Ld|]].
       - rewrite OtherI;[exact Bd|intro E';subst lv;rewrite Bd in FreeI;discriminate].
       - eapply allocation_agree_trans;[exact(SAz _ LAd)|apply allocation_agree_sym;exact(M3 _ LAd)]. }
     destruct(primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context PrimitiveA Renamed Injective
       StartA LoadsAgree RunA RunBlock)as[_[MF1 RelA]];subst mF1.
     assert(VIn:In vA(inline_supportA bodyA iA topA)) by(right;apply in_or_app;right;exact ValueIn).
     pose proof(RelA vA VIn)as VF;rewrite ValueA,SigmaV in VF.
     pose proof(instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ RunBlock)as PresBlock.
     eapply IH;[exact Rest|exact ViewsTail| |exact(conj M1(conj M2 M3))|exact RunB|exact RunRest].
     split;[intros y w E';eapply bind_fresh_preserves_existing;[exact BB|exact(Pres _ _ E')]|split].
     * intros y w E';destruct(bind_fresh_shape _ _ _ _ BB)as[_[HereX OtherX]].
       destruct(Nat.eq_dec y x)as[->|NotX];[rewrite HereX in E';injection E' as <-;symmetry;exact VF|].
       rewrite OtherX in E' by exact NotX;apply PresBlock,Bound,E'.
     * intros a w M A;apply PresBlock,(Top _ _ M A).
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
     { apply inline_view_binding;[exact Pres|exact Eb|rewrite Ld;discriminate]. }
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
     eapply IH;[exact Rest|exact ViewsTail|eapply inline_env_bind;[exact(conj Pres(conj Bound Top))|exact BB|exact BF]|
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
   { apply inline_view_binding;[exact Pres|exact Eb|rewrite Ld;discriminate]. }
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
   destruct Mem as[M1[M2 M3]].
   eapply IH;[exact Rest|exact ViewsTail|exact(conj Pres(conj Bound Top))| |exact RunB|exact RunF].
   split;[|split].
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
 - (* if: the same branch on both sides *)
   destruct Related as[yes'[no'[rest[->[Yes[No Rest]]]]]].
   pose proof(inline_views_yes _ _ _ _ _ _ Views)as ViewsYes.
   pose proof(inline_views_no _ _ _ _ _ _ Views)as ViewsNo.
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
   assert(Branch:forall bodyX renamedX,inline_region bodyA iA vA topA sigma0 rho TB bodyX renamedX ->
     inline_views bodyX -> forall oB oF,
     eval_region_in_context fuelB iw cfg context YieldExit ltypes bodyX envB mB=oB ->
     eval_region_in_context fuelF iw cfg context YieldExit ltypes renamedX envF mF=oF ->
     forall vB sB,check_typed_region_result(runtime_arguments_check iw ltypes)oB=Returned(vB,sB) ->
     forall vF sF,check_typed_region_result(runtime_arguments_check iw ltypes)oF=Returned(vF,sF) ->
     vB=vF /\ inline_memory sB sF).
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
   assert(Same:vB=vF /\ inline_memory sB sF).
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
   pose proof(inline_views_nested _ _ _ _ _ _ _ _ _ _ Views)as ViewsNested.
   destruct fuelF as[|fuelF];[cbn[eval_region_in_context]in RunF;rewrite Context in RunF;discriminate|].
   cbn[eval_region_in_context]in RunF;rewrite Context in RunF;cbn[bind_execution]in RunF.
   destruct(eval_instruction_in_context iw cfg context fuelF(eval_region_in_context fuelF iw cfg context)
     (ForInstruction(rho lower)(rho upper)(rho step)(rho induction)(map rho arguments)(map rho initial)(map rho results)
       ltypes nested')envF mF)as[[envF' mF']|r| |r|r]eqn:StepF;
   cbn[bind_execution]in RunF;try discriminate.
   unfold eval_instruction_in_context in StepB,StepF;rewrite Context in StepB,StepF;cbn[bind_execution]in StepB,StepF.
   destruct(lookup_scalar envB lower)as[lo|r| |r|r]eqn:Lo;cbn[bind_execution]in StepB;try discriminate.
   destruct(lookup_scalar envB upper)as[hi|r| |r|r]eqn:Hi;cbn[bind_execution]in StepB;try discriminate.
   destruct(lookup_scalar envB step)as[delta|r| |r|r]eqn:St;cbn[bind_execution]in StepB;try discriminate.
   destruct(lookup_bindings envB initial)as[vs|r| |r|r]eqn:Init;cbn[bind_execution]in StepB;try discriminate.
   rewrite(bound_renamed_lookup_scalar _ _ _ _ _ Bound Lo),(bound_renamed_lookup_scalar _ _ _ _ _ Bound Hi),
     (bound_renamed_lookup_scalar _ _ _ _ _ Bound St),(bound_renamed_lookup_bindings _ _ _ _ _ Bound Init)in StepF.
   cbn[bind_execution]in StepF;rewrite !length_map in StepF.
   destruct(Nat.eqb(length arguments)(length ltypes)&&Nat.eqb(length results)(length ltypes));[|discriminate].
   unfold bind_instruction_results in StepB,StepF.
   match type of StepB with context[eval_runtime_for ?f ?i ?t ?g lo hi delta vs mB]=>
     destruct(eval_runtime_for f i t g lo hi delta vs mB)as[[outB stB]|r| |r|r]eqn:LoopB end;
   cbn[bind_execution]in StepB;try discriminate.
   match type of StepF with context[eval_runtime_for ?f ?i ?t ?g lo hi delta vs mF]=>
     destruct(eval_runtime_for f i t g lo hi delta vs mF)as[[outF stF]|r| |r|r]eqn:LoopF end;
   cbn[bind_execution]in StepF;try discriminate.
   edestruct(eval_runtime_for_related inline_memory)as[SameOut MemLoop];[|exact Mem|exact LoopB|exact LoopF|].
   { intros i carried c1 c2 v1 s1 v2 s2 MemC BodyB BodyF;cbn beta in BodyB,BodyF.
     destruct(bind_runtime_values envB(induction::arguments)(ScalarBinding(make_bits iw Index i)::carried))
       as[localB|r| |r|r]eqn:BindB;cbn[bind_execution]in BodyB;try discriminate.
     destruct(bind_runtime_values envF(rho induction::map rho arguments)(ScalarBinding(make_bits iw Index i)::carried))
       as[localF|r| |r|r]eqn:BindF;cbn[bind_execution]in BodyF;try discriminate.
     eapply IH;[exact Nested|exact ViewsNested| |exact MemC|exact BodyB|exact BodyF].
     split;[intros y w E';eapply bind_values_preserves;[exact BindB|exact(Pres _ _ E')]|split].
     - eapply(bound_renamed_bind_values rho(induction::arguments));[exact Bound|exact BindB|exact BindF].
     - intros a w M A;eapply bind_values_preserves;[exact BindF|exact(Top _ _ M A)]. }
   subst outF.
   destruct(bind_runtime_values envB results outB)as[nB|r| |r|r]eqn:BB;cbn[bind_execution]in StepB;try discriminate.
   destruct(bind_runtime_values envF(map rho results)outB)as[nF|r| |r|r]eqn:BF;cbn[bind_execution]in StepF;try discriminate.
   injection StepB as <- <-;injection StepF as <- <-.
   eapply IH;[exact Rest|exact ViewsTail| |exact MemLoop|exact RunB|exact RunF].
   split;[intros y w E';eapply bind_values_preserves;[exact BB|exact(Pres _ _ E')]|split].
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
   eapply IH;[exact Rest|exact ViewsTail|eapply inline_env_bind;[exact(conj Pres(conj Bound Top))|exact BB|exact BF]|
     exact Mem|exact RunB|exact RunF].
Qed.
End Simulation.
