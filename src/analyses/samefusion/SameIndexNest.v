(** * One event of a same-index fused output-fold producer (form F1, output-fold producers).
    An event of the producer is one run of its output body: readonly folds
    and primitives computing [vA], then its only store, [T[oA] := vA]. The
    fused event runs the producer's renamed body, the store of the
    intermediate when it is kept, and the consumer's renamed body with its
    load of the intermediate replaced by [vA] and its induction renamed to
    the producer's output index [oA]. Given the producer's event [k], the
    consumer's iteration [k] (after the whole producer) and the fused event
    [k], the allocation invariant of [SameIndexIteration] is kept. The
    events' environments are hypotheses, so the statement does not depend on
    the loop nest around them (see [SameIndexNestRegion]). *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR StaticStructured RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence LaunchContext.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame ScopedStructuredRenaming.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.memory Require Import RankOneAccess IndexProvenance.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexTransport SameIndexLoop SameIndexIteration SameIndexFold.
Import ListNotations.

(** Every view of the list is bound in [env] outside [aT] and [aU]. *)
Definition views_outside (views:list nat) (env:runtime_environment) aT aU : Prop :=
 forall view,In view views -> exists binding layout,env view=Some binding /\
   runtime_view_layout binding=Some layout /\ view_allocation layout<>aT /\ view_allocation layout<>aU.
Lemma views_outside_agree : forall views env local aT aU M0 m n,
 existing_bindings_preserved env local -> views_outside views env aT aU ->
 (forall id,id<>aT -> id<>aU -> allocation_agree m M0 id) -> (forall id,id<>aT -> id<>aU -> allocation_agree n M0 id) ->
 views_agree views local m n.
Proof.
 intros views env local aT aU M0 m n Preserved Outside Left Right view Member.
 destruct(Outside view Member)as[binding[layout[Bound[Layout[NotT NotU]]]]].
 exists binding,layout;split;[apply Preserved;exact Bound|split;[exact Layout|]].
 eapply allocation_agree_trans;[apply Left;assumption|apply allocation_agree_sym;apply Right;assumption].
Qed.
Lemma views_outside_preserved : forall views env local aT aU,
 existing_bindings_preserved env local -> views_outside views env aT aU -> views_outside views local aT aU.
Proof.
 intros views env local aT aU Preserved Outside view Member.
 destruct(Outside view Member)as[binding[layout[Bound Rest]]];exists binding,layout;split;[apply Preserved;exact Bound|exact Rest].
Qed.

Lemma renamed_fold_kind : forall scope rename instruction renamed,
 renamed_fold scope rename instruction renamed -> fold_instructionb renamed=true.
Proof.
 intros scope rename instruction renamed Related.
 destruct instruction;cbn[renamed_fold]in Related;
 try(destruct Related as[Primitive[_ Rename]];cbn in Rename,Primitive;try discriminate;injection Rename as <-;
   unfold fold_instructionb;cbn;reflexivity).
 destruct Related as[prims[ids[prims'[_[Prim[-> [_[_ Renamed]]]]]]]].
 pose proof(renamed_primitives_primitive _ _ _ _ Renamed)as Same.
 unfold fold_instructionb,fold_parts;cbn[fusion_primitiveb orb];rewrite yield_prims_region,<-Same,Prim;reflexivity.
Qed.
Lemma renamed_folds_kind : forall scope rename source target,
 renamed_folds scope rename source target -> forallb fold_instructionb target=true.
Proof.
 intros scope rename source;induction source as[|i rest IH];intros[|j js]H;cbn in H;try contradiction;[reflexivity|].
 destruct H as[Head Tail];cbn[forallb];rewrite(renamed_fold_kind _ _ _ _ Head),(IH _ Tail);reflexivity.
Qed.
Lemma renamed_folds_results : forall scope rename source target,
 renamed_folds scope rename source target -> fusion_result_ids target=map rename (fusion_result_ids source).
Proof.
 intros scope rename source;induction source as[|i rest IH];intros[|j js]H;cbn in H;try contradiction;[reflexivity|].
 destruct H as[Head Tail];cbn[fusion_result_ids flat_map];rewrite map_app;
 change(flat_map instruction_result_ids js)with(fusion_result_ids js);change(flat_map instruction_result_ids rest)with(fusion_result_ids rest).
 rewrite(IH _ Tail);f_equal.
 destruct i;cbn[renamed_fold]in Head;
 try(destruct Head as[_[_ Rename]];cbn in Rename;try discriminate;injection Rename as <-;reflexivity).
 destruct Head as[prims[ids[prims'[_[_[-> _]]]]]];reflexivity.
Qed.

(** ** Helpers for loop nests. *)
Lemma finite_choice : forall (A:Type) (inhabitant:A) (P:nat->A->Prop) n,
 (forall k,(k<n)%nat -> exists x,P k x) -> exists f,forall k,(k<n)%nat -> P k (f k).
Proof.
 intros A d P n;induction n as[|n IH];intros H;[exists(fun _=>d);intros;lia|].
 destruct IH as[f Hf];[intros k B;apply H;lia|].
 destruct(H n ltac:(lia))as[x Hx].
 exists(fun k=>if Nat.eqb k n then x else f k);intros k B.
 destruct(Nat.eqb_spec k n)as[->|D];[exact Hx|apply Hf;lia].
Qed.
Lemma make_bits_small : forall iw z,(0<=z<scalar_modulus iw Index)%Z -> make_bits iw Index z=Bits Index z.
Proof. intros iw z R;unfold make_bits;rewrite normalize_bits_small by exact R;reflexivity. Qed.
Lemma loop_value_make_bits : forall iw z,(0<=z<scalar_half iw Index)%Z -> loop_value iw (make_bits iw Index z)=z.
Proof.
 intros iw z R;pose proof(index_modulus_twice iw)as T;pose proof(scalar_modulus_positive iw Index).
 unfold loop_value,make_bits,signed_bits;rewrite !(normalize_bits_small iw Index z) by lia.
 destruct(z>=?scalar_half iw Index)eqn:E;[apply Z.geb_le in E;lia|reflexivity].
Qed.
Lemma loop_run_count_value : forall iw g upper count states,
 loop_run iw g 0 1 upper count states -> (0<=upper)%Z -> Z.of_nat count=upper.
Proof.
 intros iw g upper count states Run Nonneg.
 pose proof(loop_run_stop _ _ _ _ _ _ _ Run)as Stop.
 destruct count as[|n];[lia|].
 destruct(loop_run_steps _ _ _ _ _ _ _ Run n ltac:(lia))as[Below _];lia.
Qed.
Lemma primitives_fold : forall instructions,forallb fusion_primitiveb instructions=true -> forallb fold_instructionb instructions=true.
Proof.
 induction instructions as[|i rest IH];intros H;[reflexivity|].
 cbn[forallb]in H|-*;apply Bool.andb_true_iff in H as[A B];rewrite(IH B);unfold fold_instructionb;rewrite A;reflexivity.
Qed.

Definition row_region setup lower upper step induction body :=
 fold_right RegionDo (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) (RegionEnd YieldExit [])) setup.
Definition nest_region prefix lower upper step row setup clower cupper cstep column body :=
 flat_region prefix lower upper step row (row_region setup clower cupper cstep column body).

Theorem row_region_returned : forall setup lower upper step induction body fuel iw cfg context env memory values final,
 check_execution_context iw context=Returned tt ->
 eval_region_in_context fuel iw cfg context YieldExit [] (row_region setup lower upper step induction body) env memory
   =Returned (values,final) ->
 exists rest local middle lo hi st,
   eval_instruction_prefix fuel iw cfg context setup env memory=Returned (S rest,(local,middle)) /\
   lookup_scalar local lower=Returned lo /\ lookup_scalar local upper=Returned hi /\ lookup_scalar local step=Returned st /\
   eval_runtime_for rest iw [] (flat_loop_body iw (eval_region_in_context rest iw cfg context) local induction body)
     lo hi st [] middle=Returned ([],final).
Proof.
 intros setup lower upper step induction body fuel iw cfg context env memory values final Context Run.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)as[remaining[local[middle[Prefix Tail]]]].
 destruct remaining as[|rest];cbn[eval_region_in_context]in Tail;rewrite Context in Tail;cbn[bind_execution]in Tail;[discriminate|].
 exists rest,local,middle.
 unfold eval_instruction_in_context in Tail;rewrite Context in Tail;cbn[bind_execution]in Tail.
 destruct(lookup_scalar local lower)as[lo|r| |r|r];cbn[bind_execution]in Tail;try discriminate.
 destruct(lookup_scalar local upper)as[hi|r| |r|r];cbn[bind_execution]in Tail;try discriminate.
 destruct(lookup_scalar local step)as[st|r| |r|r];cbn[bind_execution]in Tail;try discriminate.
 cbn[lookup_bindings bind_execution length Nat.eqb andb]in Tail.
 unfold bind_instruction_results in Tail.
 destruct(eval_runtime_for rest iw[](fun iv carried m=>bind_execution(bind_runtime_values local[induction]
   (ScalarBinding(make_bits iw Index iv)::carried))(fun next=>eval_region_in_context rest iw cfg context YieldExit[]body next m))
   lo hi st[]middle)as[[out state]|r| |r|r]eqn:Loop;cbn[bind_execution]in Tail;try discriminate.
 destruct out as[|v vs];cbn[bind_runtime_values bind_execution]in Tail;[|discriminate].
 destruct rest as[|rest'];cbn[eval_region_in_context]in Tail;rewrite Context in Tail;cbn[bind_execution]in Tail;[discriminate|].
 cbn[exit_eqb lookup_bindings bind_execution check_runtime_region_result]in Tail.
 unfold check_runtime_region_result,check_typed_region_result in Tail;cbn in Tail.
 injection Tail as _ <-.
 exists lo,hi,st;split;[exact Prefix|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|exact Loop].
Qed.

(** A value fixed by the caller (a parameter bound to an index constant) or by a prefix constant. *)
Definition fixed_bound (env:runtime_environment) facts id z : Prop :=
 affine_lookup facts id=Some (affine_literal z) \/ env id=Some (ScalarBinding (Bits Index z)).

Lemma affine_literal_value : forall iw row column facts env id z,
 affine_environment_models iw row column facts env -> affine_lookup facts id=Some (affine_literal z) ->
 env id=Some (ScalarBinding (make_bits iw Index z)).
Proof.
 intros iw row column facts env id z Models Lookup;rewrite(Models _ _ (affine_lookup_member _ _ _ Lookup)).
 unfold affine_value,affine_literal;cbn;do 3 f_equal;ring.
Qed.
Lemma lookup_scalar_some : forall env id value,env id=Some (ScalarBinding value) -> lookup_scalar env id=Returned value.
Proof. intros env id value E;unfold lookup_scalar;rewrite E;reflexivity. Qed.

(** Two-level states read as one flat sequence of events. *)
Local Open Scope nat_scope.
Definition flat_states (C:nat->nat->byte_memory) P N (last:byte_memory) k :=
 if Nat.ltb k N then C (k/P) (k mod P) else last.
Lemma flat_index : forall R P k,(k<R*P)%nat -> (0<P)%nat /\ k=(k/P)*P+k mod P /\ (k mod P<P)%nat /\ (k/P<R)%nat.
Proof.
 intros R P k B;assert(Pos:(0<P)%nat) by(destruct P;[lia|lia]).
 split;[exact Pos|];split;[rewrite Nat.mul_comm;apply Nat.div_mod;lia|];split;[apply Nat.mod_upper_bound;lia|].
 apply Nat.Div0.div_lt_upper_bound;lia.
Qed.
Lemma flat_states_step : forall (C:nat->nat->byte_memory) (S:nat->byte_memory) R P k,
 (forall r,(r<R)%nat -> C r O=S r /\ C r P=S (Datatypes.S r)) -> (k<R*P)%nat ->
 flat_states C P (R*P) (S R) k=C (k/P) (k mod P) /\ flat_states C P (R*P) (S R) (Datatypes.S k)=C (k/P) (Datatypes.S (k mod P)).
Proof.
 intros C S R P k Rows B;destruct(flat_index _ _ _ B)as[Pos[Split[Mod Div]]].
 unfold flat_states;split;[apply Nat.ltb_lt in B;rewrite B;reflexivity|].
 set(r:=k/P)in *;set(c:=k mod P)in *.
 destruct(Nat.ltb_spec(Datatypes.S k)(R*P))as[Less|More].
 - destruct(Nat.eq_dec(Datatypes.S c)P)as[Full|Part].
   + assert(E1:Datatypes.S k/P=Datatypes.S r).
     { symmetry;apply Nat.div_unique with 0%nat;lia. }
     assert(E2:Datatypes.S k mod P=0%nat).
     { symmetry;apply Nat.mod_unique with(Datatypes.S r);lia. }
     rewrite E1,E2,Full.
     assert(Datatypes.S r<R)%nat by nia.
     rewrite(proj1(Rows(Datatypes.S r)ltac:(lia))),(proj2(Rows r Div));reflexivity.
   + assert(E1:Datatypes.S k/P=r) by(symmetry;apply Nat.div_unique with(Datatypes.S c);lia).
     assert(E2:Datatypes.S k mod P=Datatypes.S c) by(symmetry;apply Nat.mod_unique with r;lia).
     rewrite E1,E2;reflexivity.
 - assert(Full:Datatypes.S c=P) by nia.
   assert(Last:Datatypes.S r=R) by nia.
   rewrite Full,(proj2(Rows r Div)),Last;reflexivity.
Qed.
Lemma flat_states_zero : forall (C:nat->nat->byte_memory) (S:nat->byte_memory) R P,
 (forall r,(r<R)%nat -> C r O=S r /\ C r P=S (Datatypes.S r)) -> flat_states C P (R*P) (S R) O=S O.
Proof.
 intros C S R P Rows;unfold flat_states.
 destruct(Nat.ltb_spec 0(R*P))as[Pos|Zero].
 - destruct(flat_index R P 0 Pos)as[P0[_[_ _]]].
   rewrite Nat.Div0.div_0_l,Nat.Div0.mod_0_l;exact(proj1(Rows 0%nat ltac:(nia))).
 - assert(Same:forall r,(r<=R)%nat -> S r=S O).
   { induction r as[|r IH];intros B;[reflexivity|].
     destruct(Nat.eq_dec P 0)as[->|NotZero];[|nia].
     destruct(Rows r ltac:(lia))as[A B'];rewrite<-B',A;apply IH;lia. }
   apply Same;lia.
Qed.
Local Close Scope nat_scope.

Section NestEvent.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Context : check_execution_context iw context=Returned tt.
Variables (keep:bool) (sigma rho:nat->nat).
Variables (topA topB:list nat) (bodyA preB postB FA FP FQ:list structured_instruction).
Variables (TA vA oA xB TB UB uB iB:nat).
Definition nest_supportA := topA++fusion_result_ids bodyA.
Hypothesis FoldA : forallb fold_instructionb bodyA=true.
Hypothesis PrimitivePre : forallb fusion_primitiveb preB=true.
Hypothesis PrimitivePost : forallb fusion_primitiveb postB=true.
Hypothesis RenamedA : renamed_folds nest_supportA sigma bodyA FA.
Hypothesis RenamedPre : renamed_primitives (fun id=>In id (fusion_supportB topB preB postB iB)) rho preB FP.
Hypothesis RenamedPost : renamed_primitives (fun id=>In id (xB::fusion_supportB topB preB postB iB)) rho postB FQ.
Hypothesis InjectiveA : scoped_renaming_injective (fun id=>In id (nest_supportA++fold_inner bodyA)) sigma.
Hypothesis InjectiveB : scoped_renaming_injective (fun id=>In id (xB::fusion_supportB topB preB postB iB)) rho.
Hypothesis LoadFresh : ~In xB (fusion_supportB topB preB postB iB).
Hypothesis StoredA : In TA topA.
Hypothesis ValueA : In vA nest_supportA.
Hypothesis IndexA : In oA nest_supportA.
Hypothesis IntermediateB : In TB topB.
Hypothesis OutputB : In UB topB.
Hypothesis OutputValue : In uB (xB::fusion_supportB topB preB postB iB).
Hypothesis LinkIndex : rho iB=sigma oA.
Hypothesis LinkValue : rho xB=sigma vA.

Let regionA := store_region TA vA oA bodyA.
Let regionB := store_region UB uB iB (preB++[LoadInstruction xB TB [iB]]++postB).
Let regionF := store_region (rho UB) (rho uB) (sigma oA) (FA++keep_store keep (sigma TA) (sigma vA) (sigma oA)++FP++FQ).
Let fusion_supportB := fusion_supportB topB preB postB iB.

Theorem nest_fused_event_core : forall EA EB EF iv fuelA fuelB fuelF M0 MB0 mA mA' mB mB' mF mF' bT dT bU dU valuesA valuesF,
 (forall id,In id topA -> EA id<>None /\ EA id=EF (sigma id)) ->
 (forall id,In id topB -> EB id<>None /\ EB id=EF (rho id)) ->
 EA TA=Some bT -> EB TB=Some bT -> runtime_view_layout bT=Some dT ->
 EB UB=Some bU -> runtime_view_layout bU=Some dU -> 
 views_outside (fold_load_views bodyA) EA (view_allocation dT) (view_allocation dU) ->
 loads_outside (preB++postB) EB (view_allocation dT) (view_allocation dU) ->
 (forall id,id<>view_allocation dT -> allocation_agree MB0 M0 id) ->
 (forall id,id<>view_allocation dT -> allocation_agree mA M0 id) ->
 (forall id,id<>view_allocation dT -> id<>view_allocation dU -> allocation_agree mB MB0 id) ->
 (forall id,id<>view_allocation dT -> id<>view_allocation dU -> allocation_agree mF M0 id) ->
 (keep=true -> allocation_agree mF mA (view_allocation dT)) ->
 (forall fuel memory remaining local final,eval_instruction_prefix fuel iw cfg context bodyA EA memory=Returned (remaining,(local,final)) ->
   local oA=Some (ScalarBinding (make_bits iw Index iv))) ->
 eval_region_in_context fuelA iw cfg context YieldExit [] regionA EA mA=Returned (valuesA,mA') ->
 flat_loop_body iw (eval_region_in_context fuelB iw cfg context) EB iB regionB iv [] mB=Returned ([],mB') ->
 eval_region_in_context fuelF iw cfg context YieldExit [] regionF EF mF=Returned (valuesF,mF') ->
 index_cells_agree iw dT [make_bits iw Index iv] mA' mB ->
 exists stored u mF2,
   eval_runtime_memref_store iw cfg (execution_access_context context) mA bT [make_bits iw Index iv] stored=Returned mA' /\
   eval_runtime_memref_store iw cfg (execution_access_context context) mB bU [make_bits iw Index iv] u=Returned mB' /\
   eval_runtime_memref_store iw cfg (execution_access_context context) mF2 bU [make_bits iw Index iv] u=Returned mF' /\
   (forall id,id<>view_allocation dT -> mF2 id=mF id) /\ (keep=true -> allocation_agree mA' mF2 (view_allocation dT)) /\
   (keep=false -> mF2=mF).
Proof.
 intros EA EB EF iv fuelA fuelB fuelF M0 MB0 mA mA' mB mB' mF mF' bT dT bU dU valuesA valuesF
   TopA TopB BoundTA BoundTB LayoutT BoundUB LayoutU LoadsA LoadsB Global
   InvA InvB InvF1 InvF3 OIndex RunA RunB RunF Cells.
 set(aT:=view_allocation dT)in *;set(aU:=view_allocation dU)in *.
 (* the producer's event *)
 destruct(store_tail_returned _ _ _ _ _ _ _ _ _ _ _ _ Context RunA)
   as[rA[EA1[mA1[bT'[val[argsA[PrefA[ViewA[ValA[IdxA StoreA]]]]]]]]]].
 pose proof(fold_prefix_memory _ _ _ Context _ _ _ _ _ _ _ FoldA PrefA)as MemA;subst mA1.
 pose proof(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA)as PresA.
 assert(EA1T:EA1 TA=Some bT) by(apply PresA;exact BoundTA).
 rewrite(lookup_runtime_view_layout _ _ _ _ EA1T LayoutT)in ViewA;injection ViewA as <-.
 pose proof(OIndex _ _ _ _ _ PrefA)as OA.
 assert(IdxEA1:lookup_scalars EA1[oA]=Returned[make_bits iw Index iv]) by(cbn[lookup_scalars];rewrite OA;reflexivity).
 rewrite IdxEA1 in IdxA;injection IdxA as <-.
 pose proof(lookup_binding_some _ _ _ ValA)as EA1v.
 (* the fused event *)
 destruct(store_tail_returned _ _ _ _ _ _ _ _ _ _ _ _ Context RunF)
   as[rF[EF4[mF4[bU'[u[argsF[PrefF[ViewF[ValF[IdxF StoreF]]]]]]]]]].
 destruct(prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PrefF)as[r1[EF1[mF1[PFA PRest]]]].
 destruct(prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PRest)as[r2[EF2[mF2[PK PRest2]]]].
 destruct(prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PRest2)as[r3[EF3[mF3[PFP PFQ]]]].
 pose proof(renamed_folds_kind _ _ _ _ RenamedA)as FoldFA.
 pose proof(renamed_primitives_primitive _ _ _ _ RenamedPre)as PrimFP;rewrite PrimitivePre in PrimFP;symmetry in PrimFP.
 pose proof(renamed_primitives_primitive _ _ _ _ RenamedPost)as PrimFQ;rewrite PrimitivePost in PrimFQ;symmetry in PrimFQ.
 (* the producer's relation at the start of the event *)
 assert(StartA:scoped_renamed_environment(fun id=>In id nest_supportA)sigma EA EF).
 { intros id Member.
   destruct(in_dec Nat.eq_dec id(fusion_result_ids bodyA))as[Result|NotResult].
   - rewrite(fold_prefix_results_fresh _ _ _ Context _ _ _ _ _ _ _ _ FoldA PrefA Result).
     symmetry;eapply(fold_prefix_results_fresh _ _ _ Context _ _ _ _ _ _ _ _ FoldFA PFA).
     rewrite(renamed_folds_results _ _ _ _ RenamedA);apply in_map;exact Result.
   - apply in_app_or in Member as[Top|Res];[|contradiction].
     exact(proj2(TopA id Top)). }
 destruct(fold_prefix_transport _ _ _ Context _ _ _ _ _ _ _ _ mA mF _ _ _ _ _ _ FoldA RenamedA InjectiveA StartA
   ltac:(eapply views_outside_agree;[intros id value B;exact B|exact LoadsA|exact (fun id A B=>InvA id A)|exact InvF1])
   PrefA PFA)as[_[MemF1 RelA]].
 subst mF1.
 pose proof(prefix_preserves _ _ _ _ _ _ _ _ _ _ PFA)as PresF1.
 assert(ValF1:EF1(sigma vA)=Some val) by (rewrite<-(RelA vA ValueA);exact EA1v).
 (* the kept or dropped store of the intermediate *)
 assert(Kept:EF2=EF1 /\ (forall id,id<>aT -> mF2 id=mF id) /\ (keep=true -> allocation_agree mA' mF2 aT) /\ (keep=false -> mF2=mF)).
 { destruct keep;cbn[keep_store]in PK.
   - cbn[eval_instruction_prefix]in PK;rewrite Context in PK;cbn[bind_execution]in PK;destruct r1 as[|r1];[discriminate|].
     unfold eval_instruction_in_context in PK;rewrite Context in PK;cbn[bind_execution]in PK.
     rewrite(scoped_lookup_view _ _ _ _ _ RelA ltac:(apply in_or_app;left;exact StoredA))in PK.
     rewrite(scoped_lookup_binding _ _ _ _ _ RelA ValueA)in PK.
     change[sigma oA]with(map sigma[oA])in PK.
     rewrite(scoped_lookup_scalars _ _ _ _ _ RelA ltac:(constructor;[exact IndexA|constructor]))in PK.
     rewrite(lookup_runtime_view_layout _ _ _ _ EA1T LayoutT),ValA,IdxEA1 in PK.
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
 pose proof PresF1 as PreservedF.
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
     + rewrite HereB,LinkIndex,<-(RelA oA IndexA),OA;reflexivity.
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
 rewrite(lookup_runtime_view_layout _ _ _ _ EB1T LayoutT),(bind_fresh_lookup_scalar_index iw _ _ _ _ BindB _ PresB1)in PLoad.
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
 rewrite(bind_fresh_lookup_scalar_index iw _ _ _ _ BindB _ PresBx)in IdxB;injection IdxB as <-.
 rewrite(scoped_lookup_view _ _ _ _ _ RelB3 ltac:(right;right;apply in_or_app;left;exact OutputB))in ViewF.
 rewrite(lookup_runtime_view_layout _ _ _ _ EB3U LayoutU)in ViewF;injection ViewF as <-.
 rewrite(scoped_lookup_binding _ _ _ _ _ RelB3 OutputValue),ValB in ValF;injection ValF as <-.
 rewrite<-LinkIndex in IdxF;change[rho iB]with(map rho[iB])in IdxF.
 rewrite(scoped_lookup_scalars _ _ _ _ _ RelB3 ltac:(constructor;[right;left;reflexivity|constructor]))in IdxF.
 rewrite(bind_fresh_lookup_scalar_index iw _ _ _ _ BindB _ PresBx)in IdxF;injection IdxF as <-.
 exists val,u',mF2;split;[exact StoreA|];split;[exact StoreB|];split;[exact StoreF|].
 split;[exact FrameK|];split;[exact KeepT|exact DropT].
Qed.

Theorem nest_fused_event : forall EA EB EF iv fuelA fuelB fuelF M0 MB0 mA mA' mB mB' mF mF' bT dT bU dU valuesA valuesF,
 (forall id,In id topA -> EA id<>None /\ EA id=EF (sigma id)) ->
 (forall id,In id topB -> EB id<>None /\ EB id=EF (rho id)) ->
 EA TA=Some bT -> EB TB=Some bT -> runtime_view_layout bT=Some dT ->
 EB UB=Some bU -> runtime_view_layout bU=Some dU -> view_allocation dT<>view_allocation dU ->
 views_outside (fold_load_views bodyA) EA (view_allocation dT) (view_allocation dU) ->
 loads_outside (preB++postB) EB (view_allocation dT) (view_allocation dU) ->
 (forall id,id<>view_allocation dT -> allocation_agree MB0 M0 id) ->
 fusion_invariant keep (view_allocation dT) (view_allocation dU) M0 MB0 mA mB mF ->
 (forall fuel memory remaining local final,eval_instruction_prefix fuel iw cfg context bodyA EA memory=Returned (remaining,(local,final)) ->
   local oA=Some (ScalarBinding (make_bits iw Index iv))) ->
 eval_region_in_context fuelA iw cfg context YieldExit [] regionA EA mA=Returned (valuesA,mA') ->
 flat_loop_body iw (eval_region_in_context fuelB iw cfg context) EB iB regionB iv [] mB=Returned ([],mB') ->
 eval_region_in_context fuelF iw cfg context YieldExit [] regionF EF mF=Returned (valuesF,mF') ->
 index_cells_agree iw dT [make_bits iw Index iv] mA' mB ->
 fusion_invariant keep (view_allocation dT) (view_allocation dU) M0 MB0 mA' mB' mF' /\
 (exists stored,eval_runtime_memref_store iw cfg (execution_access_context context) mA bT [make_bits iw Index iv] stored=Returned mA').
Proof.
 intros EA EB EF iv fuelA fuelB fuelF M0 MB0 mA mA' mB mB' mF mF' bT dT bU dU valuesA valuesF
   TopA TopB BoundTA BoundTB LayoutT BoundUB LayoutU DistinctTU LoadsA LoadsB Global
   [InvA[InvB[InvF1[InvF2 InvF3]]]] OIndex RunA RunB RunF Cells.
 set(aT:=view_allocation dT)in *;set(aU:=view_allocation dU)in *.
 destruct(nest_fused_event_core EA EB EF iv fuelA fuelB fuelF M0 MB0 mA mA' mB mB' mF mF'
   bT dT bU dU valuesA valuesF TopA TopB BoundTA BoundTB LayoutT BoundUB LayoutU LoadsA LoadsB Global
   InvA (fun id _ different=>InvB id different) InvF1 InvF3 OIndex RunA RunB RunF Cells)
   as[val[u'[mF2[StoreA[StoreB[StoreF[FrameK[KeepT _]]]]]]]].
 assert(InvF2':forall id,id<>aT -> id<>aU -> allocation_agree mF2 M0 id).
 { intros id A B;eapply allocation_agree_trans;[apply allocation_agree_eq;apply FrameK;exact A|apply InvF1;assumption]. }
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

Lemma nest_producer_event_store : forall EA iv fuelA mA mA' bT dT valuesA,
 EA TA=Some bT -> runtime_view_layout bT=Some dT ->
 (forall fuel memory remaining local final,eval_instruction_prefix fuel iw cfg context bodyA EA memory=Returned (remaining,(local,final)) ->
   local oA=Some (ScalarBinding (make_bits iw Index iv))) ->
 eval_region_in_context fuelA iw cfg context YieldExit [] regionA EA mA=Returned (valuesA,mA') ->
 exists stored,eval_runtime_memref_store iw cfg (execution_access_context context) mA bT [make_bits iw Index iv] stored=Returned mA'.
Proof.
 intros EA iv fuelA mA mA' bT dT valuesA BoundTA LayoutT OIndex RunA.
 destruct(store_tail_returned _ _ _ _ _ _ _ _ _ _ _ _ Context RunA)
   as[rA'[EA1[mA1[bT'[val[argsA[PrefA[ViewA[ValA[IdxA StoreA]]]]]]]]]].
 pose proof(fold_prefix_memory _ _ _ Context _ _ _ _ _ _ _ FoldA PrefA)as MemA;subst mA1.
 assert(EA1T:EA1 TA=Some bT) by(apply(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA);exact BoundTA).
 rewrite(lookup_runtime_view_layout _ _ _ _ EA1T LayoutT)in ViewA;injection ViewA as <-.
 cbn[lookup_scalars]in IdxA;rewrite(OIndex _ _ _ _ _ PrefA)in IdxA;injection IdxA as <-.
 exists val;exact StoreA.
Qed.

Variables (prefixA prefixB PA PB setupA SA:list structured_instruction) (paramsA paramsB:list nat).
Variables (loA hiA stA rA loC hiC stC cA loB hiB stB:nat) (zR zP zB:Z).
Definition nest_topA0 := paramsA++fusion_result_ids prefixA.
Definition nest_topR := nest_topA0++rA::fusion_result_ids setupA.
Hypothesis TopAShape : topA=nest_topR++[cA].
Hypothesis TopBShape : topB=paramsB++fusion_result_ids prefixB.
Hypothesis PrimPrefixA : forallb fusion_primitiveb prefixA=true.
Hypothesis PrimPrefixB : forallb fusion_primitiveb prefixB=true.
Hypothesis PrimSetup : forallb fusion_primitiveb setupA=true.
Hypothesis LoadFreeA : fusion_load_views prefixA=[].
Hypothesis LoadFreeB : fusion_load_views prefixB=[].
Hypothesis LoadFreeSetup : fusion_load_views setupA=[].
Hypothesis RenamedPrefixA : renamed_primitives (fun id=>In id nest_topA0) sigma prefixA PA.
Hypothesis RenamedPrefixB : renamed_primitives (fun id=>In id topB) rho prefixB PB.
Hypothesis RenamedSetup : renamed_primitives (fun id=>In id nest_topR) sigma setupA SA.
Hypothesis BoundsA : Forall (fun id=>In id nest_topA0) [loA;hiA;stA;loC;hiC;stC].
Definition nest_facts0 := affine_prefix_facts [] prefixA.
Definition nest_factsB := affine_prefix_facts [] prefixB.
Hypothesis LitLoA : affine_lookup nest_facts0 loA=Some (affine_literal 0).
Hypothesis LitStA : affine_lookup nest_facts0 stA=Some (affine_literal 1).
Hypothesis LitLoC : affine_lookup nest_facts0 loC=Some (affine_literal 0).
Hypothesis LitStC : affine_lookup nest_facts0 stC=Some (affine_literal 1).
Hypothesis LitHiC : affine_lookup nest_facts0 hiC=Some (affine_literal zP).
Hypothesis LitLoB : affine_lookup nest_factsB loB=Some (affine_literal 0).
Hypothesis LitStB : affine_lookup nest_factsB stB=Some (affine_literal 1).
Hypothesis OutputIndex : affine_lookup (affine_prefix_facts ((cA,affine_column_index)::
   affine_prefix_facts ((rA,affine_row_index)::nest_facts0) setupA) bodyA) oA=
 Some {|affine_row:=zP;affine_column:=1;affine_constant:=0|}.
Hypothesis Ranges : (0<=zR<scalar_half iw Index)%Z /\ (0<=zP<scalar_half iw Index)%Z /\ zB=(zR*zP)%Z /\
 (zB<scalar_half iw Index)%Z /\ (1<scalar_half iw Index)%Z.

Let rowA := row_region setupA loC hiC stC cA regionA.
Let rowF := row_region SA (sigma loC) (sigma hiC) (sigma stC) (sigma cA) regionF.

Theorem nest_fused_region_modes : forall inplace:bool, forall EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF bT dT bU dU,
 (forall id,In id paramsA -> EA0 id<>None /\ EA0 id=EF0 (sigma id)) ->
 (forall id,In id paramsB -> EB0 id<>None /\ EB0 id=EF0 (rho id)) ->
 fixed_bound EA0 nest_facts0 hiA zR -> fixed_bound EB0 nest_factsB hiB zB ->
 EA0 TA=Some bT -> EB0 TB=Some bT -> runtime_view_layout bT=Some dT -> view_offset dT=0%Z -> view_strides dT=[1%Z] ->
 EB0 UB=Some bU -> runtime_view_layout bU=Some dU -> (if inplace then keep=false /\ bU=bT /\ dU=dT else view_allocation dT<>view_allocation dU) ->
 views_outside (fold_load_views bodyA) EA0 (view_allocation dT) (view_allocation dU) ->
 loads_outside (preB++postB) EB0 (view_allocation dT) (view_allocation dU) ->
 byte_memory_equiv MB0 finalA ->
 eval_region_in_context fuelA iw cfg context ReturnExit [] (flat_region prefixA loA hiA stA rA rowA) EA0 M0=Returned (valuesA,finalA) ->
 eval_region_in_context fuelB iw cfg context ReturnExit [] (flat_region prefixB loB hiB stB iB regionB) EB0 MB0=Returned (valuesB,finalB) ->
 eval_region_in_context fuelF iw cfg context ReturnExit []
   (flat_region (PA++PB) (sigma loA) (sigma hiA) (sigma stA) (sigma rA) rowF) EF0 M0=Returned (valuesF,finalF) ->
 (if inplace then byte_memory_equiv finalB finalF else byte_memory_equiv_outside (view_allocation dT) finalB finalF /\ (keep=true -> byte_memory_equiv finalB finalF)).
Proof.
 intros inplace EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF bT dT bU dU
   ParamsA ParamsB FixedA FixedB BoundTA BoundTB LayoutT OffsetT StridesT BoundUB LayoutU Mode
   LoadsA LoadsB EquivB RunA RunB RunF.
 destruct Ranges as[RangeR[RangeP[Product[RangeB One]]]].
 set(aT:=view_allocation dT)in *;set(aU:=view_allocation dU)in *.
 destruct(flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RunA)
   as[rA'[EA[mA0[loV[hiV[stV[PrefA[LoA'[HiA'[StA' LoopA]]]]]]]]]].
 destruct(flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RunB)
   as[rB'[EB[mB0[loB'[hiB'[stB'[PrefB[LoB'[HiB'[StB' LoopB]]]]]]]]]].
 destruct(flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context RunF)
   as[rF'[EF[mF0[loF[hiF[stF[PrefF[LoF[HiF[StF LoopF]]]]]]]]]].
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPrefixA PrefA)as MemA0;subst mA0.
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPrefixB PrefB)as MemB0;subst mB0.
 pose proof(renamed_primitives_primitive _ _ _ _ RenamedPrefixA)as PrimPA;rewrite PrimPrefixA in PrimPA;symmetry in PrimPA.
 pose proof(renamed_primitives_primitive _ _ _ _ RenamedPrefixB)as PrimPB;rewrite PrimPrefixB in PrimPB;symmetry in PrimPB.
 pose proof(renamed_primitives_primitive _ _ _ _ RenamedSetup)as PrimSA;rewrite PrimSetup in PrimSA;symmetry in PrimSA.
 assert(PrimPAB:forallb fusion_primitiveb(PA++PB)=true) by(rewrite forallb_app,PrimPA,PrimPB;reflexivity).
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPAB PrefF)as MemF0;subst mF0.
 destruct(prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ PrefF)as[r1[EFa[mFa[PPA PPB]]]].
 pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimPA PPA)as MemFa;subst mFa.
 assert(SupportA:forall id,In id topA -> In id(nest_supportA++fold_inner bodyA)).
 { intros id Member;apply in_or_app;left;apply in_or_app;left;exact Member. }
 assert(TopA0Sub:forall id,In id nest_topA0 -> In id topA).
 { intros id Member;rewrite TopAShape;apply in_or_app;left;apply in_or_app;left;exact Member. }
 assert(TopRSub:forall id,In id nest_topR -> In id topA).
 { intros id Member;rewrite TopAShape;apply in_or_app;left;exact Member. }
 assert(TopSubB:forall id,In id topB -> In id(xB::fusion_supportB)).
 { intros id Member;right;right;apply in_or_app;left;exact Member. }
 (* the prefixes *)
 assert(StartA:scoped_renamed_environment(fun id=>In id nest_topA0)sigma EA0 EF0).
 { intros id Member.
   destruct(in_dec Nat.eq_dec id(fusion_result_ids prefixA))as[Result|NotResult].
   - rewrite(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimPrefixA PrefA Result).
     symmetry;eapply(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimPA PPA).
     rewrite(renamed_primitives_results _ _ _ _ RenamedPrefixA);apply in_map;exact Result.
   - apply in_app_or in Member as[Param|Res];[|contradiction].
     exact(proj2(ParamsA id Param)). }
 destruct(primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ M0 M0 _ _ _ _ _ _ Context PrimPrefixA RenamedPrefixA
   (scoped_renaming_injective_subset _ _ _ (fun id M=>SupportA id(TopA0Sub id M))InjectiveA)StartA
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
 assert(TopA0:forall id,In id nest_topA0 -> EA id<>None /\ EA id=EF (sigma id)).
 { intros id Member;assert(Present:EA id<>None).
   { pose proof Member as Member';apply in_app_or in Member' as[Param|Res].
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
 (* the constant bounds *)
 assert(Models0:forall r c,affine_environment_models iw r c nest_facts0 EA).
 { intros r c;exact(fold_prefix_affine _ _ _ Context _ _ _ _ _ _ _ _ _ _ (primitives_fold _ PrimPrefixA)
     (fun id e(H:In(id,e)[])=>match H with end)PrefA). }
 assert(ModelsB:forall r c,affine_environment_models iw r c nest_factsB EB).
 { intros r c;exact(fold_prefix_affine _ _ _ Context _ _ _ _ _ _ _ _ _ _ (primitives_fold _ PrimPrefixB)
     (fun id e(H:In(id,e)[])=>match H with end)PrefB). }
 pose proof(index_modulus_twice iw)as Twice.
 assert(Fixed:forall env0 env facts id z,(0<=z<scalar_half iw Index)%Z -> existing_bindings_preserved env0 env ->
   affine_environment_models iw 0 0 facts env -> fixed_bound env0 facts id z -> env id=Some(ScalarBinding(make_bits iw Index z))).
 { intros env0 env facts id z Range Preserved Models[Lit|Param].
   - exact(affine_literal_value _ _ _ _ _ _ _ Models Lit).
   - rewrite make_bits_small by lia;apply Preserved;exact Param. }
 pose proof(Fixed _ _ _ _ _ RangeR(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA)(Models0 0%Z 0%Z)FixedA)as EAhi.
 pose proof(Fixed _ _ _ _ zB ltac:(nia)(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB)(ModelsB 0%Z 0%Z)FixedB)as EBhi.
 pose proof(affine_literal_value _ _ _ _ _ _ _ (Models0 0%Z 0%Z) LitLoA)as EAlo.
 pose proof(affine_literal_value _ _ _ _ _ _ _ (Models0 0%Z 0%Z) LitStA)as EAst.
 pose proof(affine_literal_value _ _ _ _ _ _ _ (Models0 0%Z 0%Z) LitLoC)as EAloC.
 pose proof(affine_literal_value _ _ _ _ _ _ _ (Models0 0%Z 0%Z) LitStC)as EAstC.
 pose proof(affine_literal_value _ _ _ _ _ _ _ (Models0 0%Z 0%Z) LitHiC)as EAhiC.
 pose proof(affine_literal_value _ _ _ _ _ _ _ (ModelsB 0%Z 0%Z) LitLoB)as EBlo.
 pose proof(affine_literal_value _ _ _ _ _ _ _ (ModelsB 0%Z 0%Z) LitStB)as EBst.
 inversion BoundsA as[|x l InLoA BA1];inversion BA1 as[|x' l' InHiA BA2];inversion BA2 as[|x2 l2 InStA BA3];
 inversion BA3 as[|x3 l3 InLoC BA4];inversion BA4 as[|x4 l4 InHiC BA5];inversion BA5 as[|x5 l5 InStC _].
 clear BA1 BA2 BA3 BA4 BA5 H H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10.
 assert(SameF:forall id,In id nest_topA0 -> EF(sigma id)=EA id) by(intros id M;symmetry;exact(proj2(TopA0 id M))).
 rewrite(lookup_scalar_some _ _ _ EAlo)in LoA';injection LoA' as <-.
 rewrite(lookup_scalar_some _ _ _ EAhi)in HiA';injection HiA' as <-.
 rewrite(lookup_scalar_some _ _ _ EAst)in StA';injection StA' as <-.
 rewrite(lookup_scalar_some _ _ _ EBlo)in LoB';injection LoB' as <-.
 rewrite(lookup_scalar_some _ _ _ EBhi)in HiB';injection HiB' as <-.
 rewrite(lookup_scalar_some _ _ _ EBst)in StB';injection StB' as <-.
 rewrite(lookup_scalar_some _ _ _ (eq_trans(SameF _ InLoA)EAlo))in LoF;injection LoF as <-.
 rewrite(lookup_scalar_some _ _ _ (eq_trans(SameF _ InHiA)EAhi))in HiF;injection HiF as <-.
 rewrite(lookup_scalar_some _ _ _ (eq_trans(SameF _ InStA)EAst))in StF;injection StF as <-.
 destruct(eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopA)as[_[_ RunLoopA]].
 destruct(eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopB)as[_[_ RunLoopB]].
 destruct(eval_runtime_for_run _ _ _ _ _ _ _ _ _ LoopF)as[_[_ RunLoopF]].
 rewrite !loop_value_make_bits in RunLoopA,RunLoopB,RunLoopF by lia.
 destruct(run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopA)as[_[R[sA[FirstA[LastA LA]]]]].
 destruct(run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopB)as[_[N[sB[FirstB[LastB LB]]]]].
 destruct(run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunLoopF)as[_[RF[sF[FirstF[LastF LF]]]]].
 pose proof(loop_run_count _ _ _ _ _ _ _ _ _ _ LA LF)as CountF;subst RF.
 pose proof(loop_run_count_value _ _ _ _ _ LA ltac:(lia))as CountR.
 pose proof(loop_run_count_value _ _ _ _ _ LB ltac:(lia))as CountN.
 set(P:=Z.to_nat zP).
 assert(CountNP:N=(R*P)%nat) by(apply Nat2Z.inj;rewrite Nat2Z.inj_mul,CountR,CountN;unfold P;rewrite Z2Nat.id by lia;lia).
 assert(PZ:Z.of_nat P=zP) by(unfold P;rewrite Z2Nat.id by lia;reflexivity).
 assert(EAT:EA TA=Some bT) by(apply(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA);exact BoundTA).
 assert(EBT:EB TB=Some bT) by(apply(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB);exact BoundTB).
 assert(EBU:EB UB=Some bU) by(apply(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB);exact BoundUB).
 assert(InjR:scoped_renaming_injective(fun id=>In id nest_topR)sigma).
 { eapply scoped_renaming_injective_subset;[|exact InjectiveA];intros id M;apply SupportA,TopRSub;exact M. }
 assert(InjTop:scoped_renaming_injective(fun id=>In id topA)sigma).
 { eapply scoped_renaming_injective_subset;[|exact InjectiveA];exact SupportA. }
 (* each row: the setup, the related row environments and the column loops *)
 assert(Rows:forall r,(r<R)%nat -> exists cs:(nat->byte_memory)*(nat->byte_memory),
   exists rA1 rF1 fA fF,
   (forall id,In id nest_topR -> rA1 id<>None /\ rA1 id=rF1(sigma id)) /\
   existing_bindings_preserved EA rA1 /\ existing_bindings_preserved EF rF1 /\
   (forall c,affine_environment_models iw(Z.of_nat r)c(affine_prefix_facts((rA,affine_row_index)::nest_facts0)setupA)rA1) /\
   loop_run iw(flat_loop_body iw(eval_region_in_context fA iw cfg context)rA1 cA regionA)0 1 zP P(fst cs) /\
   loop_run iw(flat_loop_body iw(eval_region_in_context fF iw cfg context)rF1(sigma cA)regionF)0 1 zP P(snd cs) /\
   fst cs O=sA r /\ fst cs P=sA(S r) /\ snd cs O=sF r /\ snd cs P=sF(S r)).
 { intros r Bound.
   destruct(loop_run_steps _ _ _ _ _ _ _ LA r Bound)as[_ StepA].
   destruct(loop_run_steps _ _ _ _ _ _ _ LF r Bound)as[_ StepF].
   replace(0+Z.of_nat r*1)%Z with(Z.of_nat r)in StepA,StepF by lia.
   destruct(flat_loop_body_returned _ _ _ _ _ _ _ _ StepA)as[EAr[BindA BodyA]].
   destruct(flat_loop_body_returned _ _ _ _ _ _ _ _ StepF)as[EFr[BindF BodyF]].
   destruct(row_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context BodyA)
     as[qA[EA1[mA1[lo1[hi1[st1[SetA[Lo1[Hi1[St1 InnerA]]]]]]]]]].
   destruct(row_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context BodyF)
     as[qF[EF1[mF1[lo2[hi2[st2[SetF[Lo2[Hi2[St2 InnerF]]]]]]]]]].
   pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimSetup SetA)as MA;subst mA1.
   pose proof(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimSA SetF)as MF;subst mF1.
   destruct(bind_fresh_shape _ _ _ _ BindA)as[FreeA[HereA OtherA]].
   destruct(bind_fresh_shape _ _ _ _ BindF)as[FreeF[HereF OtherF]].
   assert(PresA1:existing_bindings_preserved EA EA1).
   { intros id v B;apply(prefix_preserves _ _ _ _ _ _ _ _ _ _ SetA);rewrite OtherA;[exact B|intro E;subst id;congruence]. }
   assert(PresF1:existing_bindings_preserved EF EF1).
   { intros id v B;apply(prefix_preserves _ _ _ _ _ _ _ _ _ _ SetF);rewrite OtherF;[exact B|intro E;subst id;congruence]. }
   assert(StartR:scoped_renamed_environment(fun id=>In id nest_topR)sigma EAr EFr).
   { intros id Member.
     destruct(in_dec Nat.eq_dec id(fusion_result_ids setupA))as[Result|NotResult].
     - rewrite(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimSetup SetA Result).
       symmetry;eapply(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ PrimSA SetF).
       rewrite(renamed_primitives_results _ _ _ _ RenamedSetup);apply in_map;exact Result.
     - destruct(Nat.eq_dec id rA)as[->|NotRow];[rewrite HereA,HereF;reflexivity|].
       assert(Top:In id nest_topA0).
       { apply in_app_or in Member as[Top|[E|Res]];[exact Top|congruence|contradiction]. }
       rewrite OtherA by exact NotRow;rewrite OtherF;[exact(proj2(TopA0 id Top))|].
       intro E;apply NotRow;apply InjR;[apply in_or_app;left;exact Top|apply in_or_app;right;left;reflexivity|exact E]. }
   destruct(primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ (sA r)(sF r)_ _ _ _ _ _ Context PrimSetup RenamedSetup InjR StartR
     ltac:(intros view Member;rewrite LoadFreeSetup in Member;contradiction)SetA SetF)as[_[_ RelR]].
   assert(SameLookup:forall id,In id nest_topA0 -> EA1 id=EA id /\ EF1(sigma id)=EA id).
   { intros id M;destruct(EA id)as[v|]eqn:B;[|exfalso;exact(proj1(TopA0 id M)B)].
     split;[exact(PresA1 _ _ B)|apply PresF1;rewrite<-(proj2(TopA0 id M));exact B]. }
   rewrite(lookup_scalar_some _ _ _ (eq_trans(proj1(SameLookup _ InLoC))EAloC))in Lo1;injection Lo1 as <-.
   rewrite(lookup_scalar_some _ _ _ (eq_trans(proj1(SameLookup _ InHiC))EAhiC))in Hi1;injection Hi1 as <-.
   rewrite(lookup_scalar_some _ _ _ (eq_trans(proj1(SameLookup _ InStC))EAstC))in St1;injection St1 as <-.
   rewrite(lookup_scalar_some _ _ _ (eq_trans(proj2(SameLookup _ InLoC))EAloC))in Lo2;injection Lo2 as <-.
   rewrite(lookup_scalar_some _ _ _ (eq_trans(proj2(SameLookup _ InHiC))EAhiC))in Hi2;injection Hi2 as <-.
   rewrite(lookup_scalar_some _ _ _ (eq_trans(proj2(SameLookup _ InStC))EAstC))in St2;injection St2 as <-.
   destruct(eval_runtime_for_run _ _ _ _ _ _ _ _ _ InnerA)as[_[_ RunInA]].
   destruct(eval_runtime_for_run _ _ _ _ _ _ _ _ _ InnerF)as[_[_ RunInF]].
   rewrite !loop_value_make_bits in RunInA,RunInF by lia.
   destruct(run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunInA)as[_[PA'[csA[FA0[FAP LcA]]]]].
   destruct(run_typed_for_loop_run _ _ _ _ _ _ _ _ _ RunInF)as[_[PF'[csF[FF0[FFP LcF]]]]].
   pose proof(loop_run_count _ _ _ _ _ _ _ _ _ _ LcA LcF)as SameP;subst PF'.
   assert(PA'P:PA'=P) by(apply Nat2Z.inj;rewrite PZ;exact(loop_run_count_value _ _ _ _ _ LcA ltac:(lia))).
   rewrite PA'P in LcA,LcF,FAP,FFP.
   exists(csA,csF),EA1,EF1,qA,qF;cbn[fst snd].
   split;[|split;[exact PresA1|split;[exact PresF1|split;[|split;[exact LcA|split;[exact LcF|auto]]]]]].
   - intros id Member;split;[|exact(RelR id Member)].
     apply in_app_or in Member as[Top|[<-|Res]].
     + rewrite(proj1(SameLookup _ Top));exact(proj1(TopA0 id Top)).
     + apply(prefix_preserves _ _ _ _ _ _ _ _ _ _ SetA)in HereA;rewrite HereA;discriminate.
     + exact(primitive_prefix_results_bound _ _ _ _ _ _ _ _ _ _ _ PrimSetup SetA Res).
   - intros c;refine(fold_prefix_affine _ _ _ Context _ _ _ _ _ _ _ _ _ _ (primitives_fold _ PrimSetup)_ SetA).
     intros id e[E|Member].
     + injection E as E1 E2;subst id e;rewrite HereA;unfold affine_value,affine_row_index;cbn[affine_row affine_column affine_constant];
       do 3 f_equal;ring.
     + rewrite OtherA;[exact(Models0 _ c _ _ Member)|].
       intro E;subst id;pose proof(Models0(Z.of_nat r)c _ _ Member)as B;rewrite B in FreeA;discriminate. }
 destruct(finite_choice _ ((fun _=>M0),(fun _=>M0)) _ R Rows)as[choice Choice].
 set(CA:=fun r=>fst(choice r));set(CF:=fun r=>snd(choice r)).
 assert(RowsA:forall r,(r<R)%nat -> CA r O=sA r /\ CA r P=sA(S r)).
 { intros r B;destruct(Choice r B)as[_[_[_[_[_[_[_[_[_[_[A1[A2 _]]]]]]]]]]]];auto. }
 assert(RowsF:forall r,(r<R)%nat -> CF r O=sF r /\ CF r P=sF(S r)).
 { intros r B;destruct(Choice r B)as[_[_[_[_[_[_[_[_[_[_[_[_[F1 F2]]]]]]]]]]]]];auto. }
 set(fA:=flat_states CA P(R*P)(sA R));set(fF:=flat_states CF P(R*P)(sF R)).
 (* each event *)
 assert(Events:forall k,(k<N)%nat -> exists colA colF gA gF,
   (forall id,In id topA -> colA id<>None /\ colA id=colF(sigma id)) /\
   existing_bindings_preserved EA colA /\ existing_bindings_preserved EF colF /\
   (forall fuel memory remaining local final,eval_instruction_prefix fuel iw cfg context bodyA colA memory=Returned(remaining,(local,final)) ->
     local oA=Some(ScalarBinding(make_bits iw Index(Z.of_nat k)))) /\
   eval_region_in_context gA iw cfg context YieldExit [] regionA colA(fA k)=Returned([],fA(S k)) /\
   eval_region_in_context gF iw cfg context YieldExit [] regionF colF(fF k)=Returned([],fF(S k))).
 { intros k Bound;rewrite CountNP in Bound.
   destruct(flat_index _ _ _ Bound)as[Pos[Split[Mod Div]]].
   destruct(flat_states_step _ _ _ _ _ RowsA Bound)as[A0 A1].
   destruct(flat_states_step _ _ _ _ _ RowsF Bound)as[F0 F1].
   fold fA in A0,A1;fold fF in F0,F1;rewrite A0,A1,F0,F1.
   set(r:=(k/P)%nat)in *;set(c:=(k mod P)%nat)in *.
   destruct(Choice r Div)as[rA1[rF1[gA[gF[RelR[PresA1[PresF1[ModelsR[LcA[LcF _]]]]]]]]]].
   fold(CA r)(CF r)in LcA,LcF.
   destruct(loop_run_steps _ _ _ _ _ _ _ LcA c Mod)as[_ StepA].
   destruct(loop_run_steps _ _ _ _ _ _ _ LcF c Mod)as[_ StepF].
   replace(0+Z.of_nat c*1)%Z with(Z.of_nat c)in StepA,StepF by lia.
   destruct(flat_loop_body_returned _ _ _ _ _ _ _ _ StepA)as[colA[BindA BodyA]].
   destruct(flat_loop_body_returned _ _ _ _ _ _ _ _ StepF)as[colF[BindF BodyF]].
   destruct(bind_fresh_shape _ _ _ _ BindA)as[FreeA[HereA OtherA]].
   destruct(bind_fresh_shape _ _ _ _ BindF)as[FreeF[HereF OtherF]].
   exists colA,colF,gA,gF;split;[|split;[|split;[|split;[|split;[exact BodyA|exact BodyF]]]]].
   - intros id Member;rewrite TopAShape in Member;apply in_app_or in Member as[Top|[<-|[]]].
     + destruct(RelR id Top)as[Present Same].
       assert(NotC:id<>cA) by(intro E;subst id;contradiction).
       rewrite OtherA by exact NotC;rewrite OtherF;[split;assumption|].
       intro E;apply NotC;apply InjTop;[rewrite TopAShape;apply in_or_app;left;exact Top|
         rewrite TopAShape;apply in_or_app;right;left;reflexivity|exact E].
     + rewrite HereA,HereF;split;[discriminate|reflexivity].
   - intros id v B;rewrite OtherA;[exact(PresA1 _ _ B)|intro E;subst id;rewrite(PresA1 _ _ B)in FreeA;discriminate].
   - intros id v B;rewrite OtherF;[exact(PresF1 _ _ B)|intro E;subst id;rewrite(PresF1 _ _ B)in FreeF;discriminate].
   - intros fuel memory remaining local final Body.
     assert(ModelsC:affine_environment_models iw(Z.of_nat r)(Z.of_nat c)((cA,affine_column_index)::
       affine_prefix_facts((rA,affine_row_index)::nest_facts0)setupA)colA).
     { intros id e[E|Member].
       - injection E as E1 E2;subst id e;rewrite HereA;unfold affine_value,affine_column_index;
         cbn[affine_row affine_column affine_constant];do 3 f_equal;ring.
       - rewrite OtherA;[exact(ModelsR _ _ _ Member)|].
         intro E;subst id;pose proof(ModelsR(Z.of_nat c)_ _ Member)as B;rewrite B in FreeA;discriminate. }
     pose proof(fold_prefix_affine _ _ _ Context _ _ _ _ _ _ _ _ _ _ FoldA ModelsC Body)as ModelsO.
     rewrite(ModelsO _ _(affine_lookup_member _ _ _ OutputIndex)).
     unfold affine_value;cbn[affine_row affine_column affine_constant].
     do 3 f_equal;rewrite Split,Nat2Z.inj_add,Nat2Z.inj_mul,PZ;ring. }
 (* the producer alone *)
 assert(Range:forall k,(k<=N)%nat -> signed_index_range iw(Z.of_nat k)).
 { intros k B;unfold signed_index_range;split;[lia|].
   pose proof(proj1(Nat2Z.inj_le k N)B);nia. }
 assert(FirstFA:fA O=M0).
 { unfold fA;rewrite(flat_states_zero _ _ _ _ RowsA);exact FirstA. }
 assert(FirstFF:fF O=M0).
 { unfold fF;rewrite(flat_states_zero _ _ _ _ RowsF);exact FirstF. }
 assert(LastFA:fA N=finalA).
 { unfold fA,flat_states;rewrite CountNP,Nat.ltb_irrefl;exact LastA. }
 assert(LastFF:fF N=finalF).
 { unfold fF,flat_states;rewrite CountNP,Nat.ltb_irrefl;exact LastF. }
 assert(StoresA:forall k,(k<N)%nat -> exists stored,
   eval_runtime_memref_store iw cfg(execution_access_context context)(fA k)bT[make_bits iw Index(Z.of_nat k)]stored=Returned(fA(S k))).
 { intros k Bound;destruct(Events k Bound)as[colA[_[gA[_[_[PresA1[_[OIndex[EvA _]]]]]]]]].
   eapply nest_producer_event_store;[|exact LayoutT|exact OIndex|exact EvA].
   apply PresA1;exact EAT. }
 assert(OffsetA:forall k,(k<N)%nat -> resolve_memref_access iw dT[make_bits iw Index(Z.of_nat k)]=
   Returned(Z.of_nat(storage_bytes(view_element dT))*normalize_bits iw Index(Z.of_nat k))%Z).
 { intros k Bound;destruct(StoresA k Bound)as[stored Store].
   destruct(runtime_store_effect _ _ _ _ _ _ _ _ _ LayoutT Store)as[offset[_[_[_[Offset _]]]]].
   rewrite Offset;f_equal;exact(successful_direct_iteration_offset _ _ _ _ OffsetT StridesT Offset). }
 assert(FrameA:forall k,(k<N)%nat -> forall id,id<>aT -> fA(S k)id=fA k id).
 { intros k Bound id Different;destruct(StoresA k Bound)as[stored Store].
   exact(runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutT Store Different). }
 assert(PresentA:forall k,(k<N)%nat -> fA(S k)aT<>None).
 { intros k Bound;destruct(StoresA k Bound)as[stored Store].
   destruct(runtime_store_effect _ _ _ _ _ _ _ _ _ LayoutT Store)as[o[a[ty[bits[Rs[M[V[T[W Final]]]]]]]]].
   rewrite Final;unfold aT;rewrite replace_allocation_same;discriminate. }
 assert(CellsA:forall j m,(j<N)%nat -> (S j<=m<=N)%nat ->
   index_cells_agree iw dT[make_bits iw Index(Z.of_nat j)](fA(S j))(fA m)).
 { intros j m Bound Range';induction m as[|m IH];[lia|].
   destruct(Nat.eq_dec(S m)(S j))as[Same|Different].
   - rewrite Same;apply index_cells_agree_allocation;[exact(PresentA j Bound)|apply allocation_agree_refl].
   - eapply index_cells_agree_trans;[apply IH;lia|].
     destruct(StoresA m ltac:(lia))as[stored Store].
     eapply runtime_store_disjoint_cells;[exact LayoutT|exact Store|exact(OffsetA j Bound)|exact(OffsetA m ltac:(lia))|].
     assert(Distinct:normalize_bits iw Index(Z.of_nat j)<>normalize_bits iw Index(Z.of_nat m)).
     { intro E;apply normalize_index_injective in E;[lia|apply Range;lia|apply Range;lia]. }
     pose proof(storage_bytes_positive(view_element dT))as Positive.
     destruct(Z.lt_total(normalize_bits iw Index(Z.of_nat j))(normalize_bits iw Index(Z.of_nat m)))
       as[Less|[Equal|More]];[right;nia|contradiction|left;nia]. }
 assert(OutsideA:forall k,(k<=N)%nat -> forall id,id<>aT -> allocation_agree(fA k)M0 id).
 { induction k as[|k IH];intros Bound id Different;[rewrite FirstFA;apply allocation_agree_refl|].
   eapply allocation_agree_trans;[apply allocation_agree_eq;apply FrameA;[lia|exact Different]|apply IH;[lia|exact Different]]. }
 assert(Global:forall id,id<>aT -> allocation_agree MB0 M0 id).
 { intros id Different;eapply allocation_agree_trans;[exact(EquivB id)|rewrite<-LastFA;apply OutsideA;[lia|exact Different]]. }
 destruct inplace.
 { destruct Mode as[Dropped[-> ->]].
 (* the consumer alone, and the producer's and the consumer's writes to T *)
 assert(StoresB:forall k,(k<N)%nat -> exists u,
   eval_runtime_memref_store iw cfg(execution_access_context context)(sB k)bT[make_bits iw Index(Z.of_nat k)]u
   =Returned(sB(S k))).
 { intros k Bound;destruct(loop_run_steps _ _ _ _ _ _ _ LB k Bound)as[_ Step].
   replace (0+Z.of_nat k*1)%Z with (Z.of_nat k) in Step by lia.
   eapply (consumer_iteration_store iw cfg context Context keep sigma rho topB preB postB FA FP FQ TA vA oA xB TB UB uB iB PrimitivePre PrimitivePost OutputB);[exact EBU|exact LayoutT|exact Step]. }
 assert(FrameB:forall k,(k<N)%nat -> forall id,id<>aT -> sB(S k)id=sB k id).
 { intros k Bound id Different;destruct(StoresB k Bound)as[u Store].
   exact(runtime_store_other _ _ _ _ _ _ _ _ _ _ LayoutT Store Different). }
 set(offset:=fun k=>Z.of_nat(storage_bytes(view_element dT))*normalize_bits iw Index(Z.of_nat k)).
 set(cells:=fun k address=>offset k<=address<offset k+Z.of_nat(storage_bytes(view_element dT))).
 assert(Disjoint:forall j k,(j<N)%nat -> (k<N)%nat -> j<>k ->
   offset k+Z.of_nat(storage_bytes(view_element dT))<=offset j \/ offset j+Z.of_nat(storage_bytes(view_element dT))<=offset k).
 { intros j k Bj Bk Different;unfold offset.
   assert(Distinct:normalize_bits iw Index(Z.of_nat j)<>normalize_bits iw Index(Z.of_nat k)).
   { intro E;apply normalize_index_injective in E;[nia|apply Range;lia|apply Range;lia]. }
   pose proof(storage_bytes_positive(view_element dT))as Positive.
   destruct(Z.lt_total(normalize_bits iw Index(Z.of_nat j))(normalize_bits iw Index(Z.of_nat k)))
     as[Less|[Equal|More]];[right;nia|contradiction|left;nia]. }
 assert(PresentN:forall k,(k<N)%nat -> fA N aT<>None).
 { intros k Bound;destruct(CellsA k N Bound ltac:(lia)(offset k)(OffsetA k Bound))as[_[b[_[Here _]]]].
   unfold aT;rewrite Here;discriminate. }
 assert(AgreeN:allocation_agree(fA N)MB0 aT) by(rewrite LastFA;apply allocation_agree_sym;exact(EquivB aT)).
 assert(PresentB0:forall k,(k<N)%nat -> MB0 aT<>None).
 { intros k Bound Missing;pose proof AgreeN as E;unfold allocation_agree in E;rewrite Missing in E.
   destruct(fA N aT)eqn:Here;[contradiction|exact(PresentN k Bound eq_refl)]. }
 assert(CellsB:forall k j,(k<N)%nat -> (j<=k)%nat ->
   index_cells_agree iw dT[make_bits iw Index(Z.of_nat k)](sB O)(sB j)).
 { intros k j Bk Bj;induction j as[|j IH].
   - apply index_cells_agree_allocation;[rewrite FirstB;exact(PresentB0 k Bk)|apply allocation_agree_refl].
   - eapply index_cells_agree_trans;[apply IH;lia|];destruct(StoresB j ltac:(lia))as[u Store].
     eapply runtime_store_disjoint_cells;[exact LayoutT|exact Store|exact(OffsetA k Bk)|exact(OffsetA j ltac:(lia))|].
     exact(Disjoint k j Bk ltac:(lia)ltac:(lia)). }
 assert(ExceptA:forall k,(k<=N)%nat -> allocation_agree_except(fA k)M0 aT(fun address=>exists j,(j<k)%nat /\ cells j address)).
 { induction k as[|k IH];intros Bound.
   - rewrite FirstFA;apply allocation_agree_except_of_agree,allocation_agree_refl.
   - destruct(StoresA k ltac:(lia))as[stored Store].
     pose proof(runtime_store_one_except _ _ _ _ _ _ _ _ _ _ _ LayoutT Store(OffsetA k ltac:(lia))_(IH ltac:(lia)))as E.
     eapply allocation_agree_except_weaken;[|exact E].
     intros address[[j[Bj Cj]]|Ck];[exists j;split;[lia|exact Cj]|exists k;split;[lia|exact Ck]]. }
 (* the consumer's and the fused loop in lockstep *)
 assert(Invariant:forall k,(k<=N)%nat ->
   (forall id,id<>aT -> allocation_agree(sB k)MB0 id) /\ (forall id,id<>aT -> allocation_agree(fF k)M0 id) /\
   allocation_agree_except(fF k)(sB k)aT(fun address=>exists j,(k<=j<N)%nat /\ cells j address)).
 { induction k as[|k IH];intros Bound.
   - rewrite FirstB,FirstFF;split;[intros;apply allocation_agree_refl|];split;[intros;apply allocation_agree_refl|].
     apply allocation_agree_except_sym.
     pose proof(allocation_agree_except_trans _ _ _ _ _ _
       (allocation_agree_except_of_agree _ _ _(fun _=>False)(allocation_agree_sym _ _ _ AgreeN))(ExceptA N(le_n N)))as E.
     eapply allocation_agree_except_weaken;[|exact E].
     intros address[[]|[j[Bj Cj]]];exists j;split;[lia|exact Cj].
   - destruct(IH ltac:(lia))as[InvB[InvF1 InvT]].
     destruct(Events k ltac:(lia))as[colA[colF[gA[gF[TopAk[PresAk[PresFk[OIndex[EvA EvF]]]]]]]]].
     destruct(loop_run_steps _ _ _ _ _ _ _ LB k ltac:(lia))as[_ StepB'].
     replace(0+Z.of_nat k*1)%Z with(Z.of_nat k)in StepB' by lia.
     assert(Cells:index_cells_agree iw dT[make_bits iw Index(Z.of_nat k)](fA(S k))(sB k)).
     { eapply index_cells_agree_trans;[apply(CellsA k N);lia|].
       eapply index_cells_agree_trans;[apply index_cells_agree_allocation;[exact(PresentN k ltac:(lia))|exact AgreeN]|].
       rewrite<-FirstB;apply CellsB;lia. }
     destruct(nest_fused_event_core colA EB colF _ _ _ _ M0 MB0 _ _ _ _ _ _ bT dT bT dT _ _
       TopAk(fun id M=>conj(proj1(TopB id M))(eq_trans(proj2(TopB id M))
         ltac:(destruct(EF(rho id))eqn:B;[exact(eq_sym(PresFk _ _ B))|exfalso;apply(proj1(TopB id M));
           rewrite(proj2(TopB id M));exact B])))
       (PresAk _ _ EAT)EBT LayoutT EBU LayoutT
       (views_outside_preserved _ _ _ _ _(fun id v B=>PresAk _ _(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA id v B))LoadsA)
       (loads_outside_preserved _ _ _ _ _(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB)LoadsB)Global
       (OutsideA k ltac:(lia))(fun id A _=>InvB id A)(fun id A _=>InvF1 id A)
       (fun Keep=>ltac:(rewrite Dropped in Keep;discriminate)) OIndex
       EvA StepB' EvF Cells)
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
 destruct(Invariant N(le_n N))as[InvB[InvF1 InvT]].
 rewrite LastB,LastFF in *.
 apply equiv_allocation_agree;intros id;destruct(Nat.eq_dec id aT)as[->|NotT].
 - apply allocation_agree_sym;eapply allocation_agree_of_except;[|exact InvT];intros address[j[Bj _]];lia.
 - eapply allocation_agree_trans;[apply InvB;exact NotT|].
   eapply allocation_agree_trans;[apply Global;exact NotT|apply allocation_agree_sym;apply InvF1;exact NotT].
 }
 rename Mode into DistinctTU.
 (* the three runs in lockstep *)
 assert(Invariant:forall k,(k<=N)%nat -> fusion_invariant keep aT aU M0 MB0(fA k)(sB k)(fF k)).
 { induction k as[|k IH];intros Bound.
   - rewrite FirstFA,FirstB,FirstFF;split;[intros;apply allocation_agree_refl|];split;[intros;apply allocation_agree_refl|].
     split;[intros;apply allocation_agree_refl|];split;[|intros;apply allocation_agree_refl].
     apply allocation_agree_sym;apply Global;intro E;apply DistinctTU;symmetry;exact E.
   - destruct(Events k ltac:(lia))as[colA[colF[gA[gF[TopAk[PresAk[PresFk[OIndex[EvA EvF]]]]]]]]].
     destruct(loop_run_steps _ _ _ _ _ _ _ LB k ltac:(lia))as[_ StepB'].
     replace(0+Z.of_nat k*1)%Z with(Z.of_nat k)in StepB' by lia.
     pose proof(IH ltac:(lia))as Current.
     assert(Cells:index_cells_agree iw dT[make_bits iw Index(Z.of_nat k)](fA(S k))(sB k)).
     { eapply index_cells_agree_trans;[apply(CellsA k N);lia|].
       assert(PresentN:fA N aT<>None).
       { destruct(CellsA k N ltac:(lia)ltac:(lia)(Z.of_nat(storage_bytes(view_element dT))*
           normalize_bits iw Index(Z.of_nat k))%Z(OffsetA k ltac:(lia)))as[_[b[_[Here _]]]].
         unfold aT;rewrite Here;discriminate. }
       eapply index_cells_agree_trans;[apply index_cells_agree_allocation;[exact PresentN|]|].
       + rewrite LastFA;apply allocation_agree_sym;exact(EquivB aT).
       + apply index_cells_agree_allocation.
         * intro Missing;change(view_allocation dT)with aT in Missing;pose proof(EquivB aT)as E;unfold allocation_agree in E.
           rewrite Missing,<-LastFA in E;destruct(fA N aT)eqn:Here;[exact E|exact(PresentN eq_refl)].
         * destruct Current as[_[InvB _]];apply allocation_agree_sym;apply InvB;exact DistinctTU. }
     exact(proj1(nest_fused_event colA EB colF _ _ _ _ M0 MB0 _ _ _ _ _ _ bT dT bU dU _ _
       TopAk(fun id M=>conj(proj1(TopB id M))(eq_trans(proj2(TopB id M))
         ltac:(destruct(EF(rho id))eqn:B;[exact(eq_sym(PresFk _ _ B))|exfalso;apply(proj1(TopB id M));
           rewrite(proj2(TopB id M));exact B])))
       (PresAk _ _ EAT)EBT LayoutT EBU LayoutU DistinctTU
       (views_outside_preserved _ _ _ _ _(fun id v B=>PresAk _ _(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefA id v B))LoadsA)
       (loads_outside_preserved _ _ _ _ _(prefix_preserves _ _ _ _ _ _ _ _ _ _ PrefB)LoadsB)Global Current OIndex
       EvA StepB' EvF Cells)). }
 destruct(Invariant N(le_n N))as[_[InvB[InvF1[InvF2 InvF3]]]].
 rewrite LastB,LastFF in *;split.
 - intros id Different;destruct(Nat.eq_dec id aU)as[->|NotU].
   + apply allocation_agree_sym;exact InvF2.
   + eapply allocation_agree_trans;[apply InvB;exact NotU|].
     eapply allocation_agree_trans;[apply Global;exact Different|apply allocation_agree_sym;apply InvF1;assumption].
 - intros Keep id;destruct(Nat.eq_dec id aT)as[->|NotT].
   + eapply allocation_agree_trans;[apply InvB;exact DistinctTU|].
     eapply allocation_agree_trans;[exact(EquivB aT)|rewrite<-LastFA;apply allocation_agree_sym;exact(InvF3 Keep)].
   + destruct(Nat.eq_dec id aU)as[->|NotU].
     * apply allocation_agree_sym;exact InvF2.
     * eapply allocation_agree_trans;[apply InvB;exact NotU|].
       eapply allocation_agree_trans;[apply Global;exact NotT|apply allocation_agree_sym;apply InvF1;assumption].
Qed.

Theorem nest_fused_region : forall EA0 EB0 EF0 fuelA fuelB fuelF M0 MB0 valuesA valuesB valuesF finalA finalB finalF bT dT bU dU,
 (forall id,In id paramsA -> EA0 id<>None /\ EA0 id=EF0 (sigma id)) ->
 (forall id,In id paramsB -> EB0 id<>None /\ EB0 id=EF0 (rho id)) ->
 fixed_bound EA0 nest_facts0 hiA zR -> fixed_bound EB0 nest_factsB hiB zB ->
 EA0 TA=Some bT -> EB0 TB=Some bT -> runtime_view_layout bT=Some dT -> view_offset dT=0%Z -> view_strides dT=[1%Z] ->
 EB0 UB=Some bU -> runtime_view_layout bU=Some dU -> view_allocation dT<>view_allocation dU ->
 views_outside (fold_load_views bodyA) EA0 (view_allocation dT) (view_allocation dU) ->
 loads_outside (preB++postB) EB0 (view_allocation dT) (view_allocation dU) ->
 byte_memory_equiv MB0 finalA ->
 eval_region_in_context fuelA iw cfg context ReturnExit [] (flat_region prefixA loA hiA stA rA rowA) EA0 M0=Returned (valuesA,finalA) ->
 eval_region_in_context fuelB iw cfg context ReturnExit [] (flat_region prefixB loB hiB stB iB regionB) EB0 MB0=Returned (valuesB,finalB) ->
 eval_region_in_context fuelF iw cfg context ReturnExit []
   (flat_region (PA++PB) (sigma loA) (sigma hiA) (sigma stA) (sigma rA) rowF) EF0 M0=Returned (valuesF,finalF) ->
 byte_memory_equiv_outside (view_allocation dT) finalB finalF /\ (keep=true -> byte_memory_equiv finalB finalF).
Proof.
 intros; eapply (nest_fused_region_modes false); eassumption.
Qed.

End NestEvent.
