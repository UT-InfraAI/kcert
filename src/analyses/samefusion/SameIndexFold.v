(** * Readonly serial folds in a same-index producer (form F1, output-fold producers).
    A fold instruction is an [scf.for] whose body is a list of scalar,
    floating and load instructions followed by its yield. A list of such
    folds and primitives, run in one environment and memory, is run again
    under an SSA renaming in another environment and another memory that
    agrees on every allocation the loads (also those inside the folds) read:
    both memories are unchanged and the renamed environments stay related.
    As in [SameIndexTransport], both runs are given and the lemma relates them. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding Structured RuntimeStructured StructuredIR StaticStructured RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame ScopedStructuredRenaming RuntimeResultReadFrames StructuredFuelMonotonicity.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexTransport.
Import ListNotations.

Fixpoint yield_prims region : option (list structured_instruction*list nat) :=
 match region with
 | RegionEnd YieldExit ids=>Some ([],ids)
 | RegionEnd _ _=>None
 | RegionDo instruction following=>match yield_prims following with
   | Some (prims,ids)=>Some (instruction::prims,ids) | None=>None end end.
Definition yield_region prims ids := fold_right RegionDo (RegionEnd YieldExit ids) prims.
Theorem yield_prims_sound : forall region prims ids,yield_prims region=Some (prims,ids) -> region=yield_region prims ids.
Proof.
 induction region as[kind ids|instruction following IH];intros prims ids' E;cbn[yield_prims]in E.
 - destruct kind;try discriminate;injection E as <- <-;reflexivity.
 - destruct(yield_prims following)as[[p i]|]eqn:F;[|discriminate];injection E as <- <-.
   rewrite(IH _ _ eq_refl);reflexivity.
Qed.
Lemma yield_prims_region : forall prims ids,yield_prims (yield_region prims ids)=Some (prims,ids).
Proof.
 induction prims as[|i rest IH];intros ids;[reflexivity|].
 change(yield_region(i::rest)ids)with(RegionDo i(yield_region rest ids));cbn[yield_prims];rewrite IH;reflexivity.
Qed.

(** The parts of a fold instruction: its binders (induction and carried arguments), body primitives and yield. *)
Definition fold_parts instruction : option (list nat*list structured_instruction*list nat) :=
 match instruction with
 | ForInstruction _ _ _ induction arguments _ _ _ body=>match yield_prims body with
   | Some (prims,ids)=>if forallb fusion_primitiveb prims then Some (induction::arguments,prims,ids) else None
   | None=>None end
 | _=>None end.
Definition fold_instructionb instruction :=
 fusion_primitiveb instruction || match fold_parts instruction with Some _=>true | None=>false end.
Definition fold_load_views_of instruction :=
 match fold_parts instruction with Some (_,prims,_)=>fusion_load_views prims | None=>fusion_load_view instruction end.
Definition fold_load_views instructions := flat_map fold_load_views_of instructions.
Definition fold_inner_of instruction :=
 match fold_parts instruction with Some (binders,prims,_)=>binders++fusion_result_ids prims | None=>[] end.
Definition fold_inner instructions := flat_map fold_inner_of instructions.

Definition views_agree (views:list nat) (env:runtime_environment) (memory other:byte_memory) : Prop :=
 forall view,In view views -> exists binding layout,env view=Some binding /\
   runtime_view_layout binding=Some layout /\ allocation_agree memory other (view_allocation layout).
Lemma views_agree_preserved : forall views env local memory other,
 existing_bindings_preserved env local -> views_agree views env memory other -> views_agree views local memory other.
Proof.
 intros views env local memory other Preserved Agree view Member.
 destruct(Agree view Member)as[binding[layout[Bound Rest]]];exists binding,layout;split;[apply Preserved;exact Bound|exact Rest].
Qed.
Lemma views_agree_app : forall first second env memory other,
 views_agree (first++second) env memory other -> views_agree first env memory other /\ views_agree second env memory other.
Proof. intros first second env memory other H;split;intros view Member;apply H;apply in_or_app;auto. Qed.

(** Renamed instruction pairs. A fold's body is renamed in the scope extended by its own binders and results. *)
Definition renamed_fold (scope:list nat) rename instruction renamed : Prop :=
 match instruction with
 | ForInstruction lower upper step induction arguments initial results types body=>
   exists prims ids prims',yield_prims body=Some (prims,ids) /\ forallb fusion_primitiveb prims=true /\
   renamed=ForInstruction (rename lower) (rename upper) (rename step) (rename induction) (map rename arguments)
     (map rename initial) (map rename results) types (yield_region prims' (map rename ids)) /\
   Forall (fun id=>In id scope) (lower::upper::step::initial++results) /\
   Forall (fun id=>In id (scope++induction::arguments++fusion_result_ids prims)) ids /\
   renamed_primitives (fun id=>In id (scope++induction::arguments++fusion_result_ids prims)) rename prims prims'
 | _=>fusion_primitiveb instruction=true /\ scoped_primitive_ids (fun id=>In id scope) instruction /\
   vector_rename_instruction rename instruction=Some renamed
 end.
Fixpoint renamed_folds (scope:list nat) rename (source target:list structured_instruction) : Prop :=
 match source,target with
 | [],[]=>True
 | instruction::following,renamed::rest=>renamed_fold scope rename instruction renamed /\ renamed_folds scope rename following rest
 | _,_=>False end.

Lemma bind_runtime_values_fresh : forall ids env values local,
 bind_runtime_values env ids values=Returned local -> forall id,In id ids -> env id=None.
Proof.
 induction ids as[|id rest IH];intros env values local Bind other Member;[contradiction|].
 destruct values as[|value values];cbn[bind_runtime_values]in Bind;[discriminate|].
 destruct(bind_fresh env id value)as[next|r| |r|r]eqn:Fresh;cbn[bind_execution]in Bind;try discriminate.
 destruct(bind_fresh_shape _ _ _ _ Fresh)as[Free[Here Other]].
 destruct Member as[<-|Member];[exact Free|].
 destruct(env other)as[v|]eqn:Bound;[|reflexivity].
 destruct(Nat.eq_dec other id)as[->|Different];[rewrite Bound in Free;discriminate|].
 pose proof(IH _ _ _ Bind other Member)as None';rewrite Other in None' by exact Different;congruence.
Qed.
Lemma bind_runtime_values_preserves : forall ids env values local,
 bind_runtime_values env ids values=Returned local -> existing_bindings_preserved env local.
Proof.
 induction ids as[|id rest IH];intros env values local Bind other value Bound;
 destruct values as[|v values];cbn[bind_runtime_values]in Bind;try discriminate;[injection Bind as <-;exact Bound|].
 destruct(bind_fresh env id v)as[next|r| |r|r]eqn:Fresh;cbn[bind_execution]in Bind;try discriminate.
 destruct(bind_fresh_shape _ _ _ _ Fresh)as[Free[Here Other]].
 eapply IH;[exact Bind|];rewrite Other;[exact Bound|intro E;subst;rewrite Bound in Free;discriminate].
Qed.

Section Fold.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Context : check_execution_context iw context=Returned tt.

Lemma yield_end_returned : forall fuel types ids env memory values final,
 eval_region_in_context fuel iw cfg context YieldExit types (RegionEnd YieldExit ids) env memory=Returned (values,final) ->
 final=memory /\ lookup_bindings env ids=Returned values.
Proof.
 intros fuel types ids env memory values final Run;destruct fuel as[|fuel];cbn[eval_region_in_context]in Run;
 rewrite Context in Run;cbn[bind_execution]in Run;[discriminate|].
 cbn[exit_eqb]in Run;unfold check_runtime_region_result,check_typed_region_result in Run.
 destruct(lookup_bindings env ids)as[found|r| |r|r];cbn[bind_execution]in Run;try discriminate.
 cbn in Run;destruct(runtime_arguments_check iw types found);[injection Run as <- <-;auto|discriminate].
Qed.

Theorem yield_region_transport : forall prims prims' ids scope rename fuel fuel' env env' memory other types values final values' final',
 forallb fusion_primitiveb prims=true -> renamed_primitives (fun id=>In id scope) rename prims prims' ->
 Forall (fun id=>In id scope) ids -> scoped_renaming_injective (fun id=>In id scope) rename ->
 scoped_renamed_environment (fun id=>In id scope) rename env env' -> loads_agree prims env memory other ->
 eval_region_in_context fuel iw cfg context YieldExit types (yield_region prims ids) env memory=Returned (values,final) ->
 eval_region_in_context fuel' iw cfg context YieldExit types (yield_region prims' (map rename ids)) env' other=Returned (values',final') ->
 values=values' /\ final=memory /\ final'=other.
Proof.
 intros prims prims' ids scope rename fuel fuel' env env' memory other types values final values' final'
   Primitive Renamed Ids Injective Agree Loads Source Target.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Source)as[r1[local[state[Prefix Tail]]]].
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Target)as[r2[local'[state'[Prefix' Tail']]]].
 destruct(primitive_prefix_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Primitive Renamed Injective Agree Loads
   Prefix Prefix')as[-> [-> Related]].
 destruct(yield_end_returned _ _ _ _ _ _ _ Tail)as[-> Look].
 destruct(yield_end_returned _ _ _ _ _ _ _ Tail')as[-> Look'].
 rewrite(scoped_lookup_bindings _ _ _ _ _ Related Ids),Look in Look';injection Look' as ->;auto.
Qed.

Theorem run_typed_for_lockstep : forall (A:Type) fuel fuel' check (g g':typed_loop_body A) iv upper step values memory other
 out final out' final',
 (forall iv values next middle next' middle',g iv values memory=Returned (next,middle) ->
   g' iv values other=Returned (next',middle') -> next=next' /\ middle=memory /\ middle'=other) ->
 run_typed_for fuel iw check g iv upper step values memory=Returned (out,final) ->
 run_typed_for fuel' iw check g' iv upper step values other=Returned (out',final') ->
 out=out' /\ final=memory /\ final'=other.
Proof.
 intros A;induction fuel as[|fuel IH];intros fuel' check g g' iv upper step values memory other out final out' final' Step Source Target;
 destruct fuel' as[|fuel'];cbn[run_typed_for]in Source,Target;destruct(iv<?upper);
 try(injection Source as <- <-;injection Target as <- <-;auto);try discriminate.
 destruct(signed_index_rangeb iw(iv+step));[|discriminate].
 unfold check_typed_region_result in Source,Target.
 destruct(g iv values memory)as[[next middle]|r| |r|r]eqn:G;cbn[bind_execution]in Source;try discriminate.
 destruct(g' iv values other)as[[next' middle']|r| |r|r]eqn:G';cbn[bind_execution]in Target;try discriminate.
 destruct(Step _ _ _ _ _ _ G G')as[<- [-> ->]].
 destruct(check next);cbn[bind_execution]in Source,Target;[|discriminate].
 eapply IH;eassumption.
Qed.

Lemma fold_primitive_result_fresh : forall fuel run instruction env memory local final id,
 fold_instructionb instruction=true ->
 eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) ->
 In id (instruction_result_ids instruction) -> env id=None.
Proof.
 intros fuel run instruction env memory local final id Fold Execute Member.
 unfold fold_instructionb in Fold;destruct(fusion_primitiveb instruction)eqn:Primitive.
 - eapply primitive_result_fresh;eassumption.
 - destruct instruction;cbn[fusion_primitiveb]in Primitive;try discriminate;cbn[fold_parts orb]in Fold;try discriminate.
   cbn[instruction_result_ids]in Member.
   unfold eval_instruction_in_context in Execute;rewrite Context in Execute;cbn[bind_execution]in Execute.
   destruct(lookup_scalar env lower);cbn[bind_execution]in Execute;try discriminate.
   destruct(lookup_scalar env upper);cbn[bind_execution]in Execute;try discriminate.
   destruct(lookup_scalar env step);cbn[bind_execution]in Execute;try discriminate.
   destruct(lookup_bindings env initial);cbn[bind_execution]in Execute;try discriminate.
   destruct(Nat.eqb(length arguments)(length types)&&Nat.eqb(length results)(length types));[|discriminate].
   unfold bind_instruction_results in Execute.
   match type of Execute with context[bind_execution ?loop _]=>destruct loop as[[out state]|r| |r|r];
     cbn[bind_execution]in Execute;try discriminate end.
   destruct(bind_runtime_values env results out)as[next|r| |r|r]eqn:Bind;cbn[bind_execution]in Execute;try discriminate.
   exact(bind_runtime_values_fresh _ _ _ _ Bind _ Member).
Qed.
Theorem fold_prefix_results_fresh : forall instructions fuel env memory remaining local final id,
 forallb fold_instructionb instructions=true ->
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (remaining,(local,final)) ->
 In id (fusion_result_ids instructions) -> env id=None.
Proof.
 induction instructions as[|instruction following IH];intros fuel env memory remaining local final id Fold Execute Member;[contradiction|].
 cbn[forallb]in Fold;apply Bool.andb_true_iff in Fold as[Head Rest].
 cbn[eval_instruction_prefix]in Execute;rewrite Context in Execute;cbn[bind_execution]in Execute;destruct fuel as[|fuel];[discriminate|].
 destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
   as[[middle state]|r| |r|r]eqn:Step;cbn[bind_execution]in Execute;try discriminate.
 cbn[fusion_result_ids flat_map]in Member;apply in_app_or in Member as[Member|Member].
 - eapply fold_primitive_result_fresh;eassumption.
 - destruct(env id)as[value|]eqn:Bound;[|reflexivity].
   pose proof(structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Step id value Bound)as Later.
   rewrite(IH _ _ _ _ _ _ _ Rest Execute Member)in Later;discriminate.
Qed.

(** The body closure of a fold, as the instruction semantics builds it. *)
Definition fold_body (fuel:nat) env induction arguments types body : typed_loop_body runtime_binding :=
 fun iv carried m=>bind_execution (bind_runtime_values env (induction::arguments) (ScalarBinding (make_bits iw Index iv)::carried))
   (fun local=>eval_region_in_context fuel iw cfg context YieldExit types body local m).

Lemma fold_for_returned : forall fuel run lower upper step induction arguments initial results types body env memory local final,
 eval_instruction_in_context iw cfg context fuel run (ForInstruction lower upper step induction arguments initial results types body)
   env memory=Returned (local,final) ->
 run=eval_region_in_context fuel iw cfg context ->
 exists lo hi st values out,lookup_scalar env lower=Returned lo /\ lookup_scalar env upper=Returned hi /\
   lookup_scalar env step=Returned st /\ lookup_bindings env initial=Returned values /\
   length arguments=length types /\ length results=length types /\
   eval_runtime_for fuel iw types (fold_body fuel env induction arguments types body) lo hi st values memory=Returned (out,final) /\
   bind_runtime_values env results out=Returned local.
Proof.
 intros fuel run lower upper step induction arguments initial results types body env memory local final Execute ->.
 unfold eval_instruction_in_context in Execute;rewrite Context in Execute;cbn[bind_execution]in Execute.
 destruct(lookup_scalar env lower)as[lo|r| |r|r];cbn[bind_execution]in Execute;try discriminate.
 destruct(lookup_scalar env upper)as[hi|r| |r|r];cbn[bind_execution]in Execute;try discriminate.
 destruct(lookup_scalar env step)as[st|r| |r|r];cbn[bind_execution]in Execute;try discriminate.
 destruct(lookup_bindings env initial)as[values|r| |r|r];cbn[bind_execution]in Execute;try discriminate.
 destruct(Nat.eqb(length arguments)(length types))eqn:LA;[|discriminate].
 destruct(Nat.eqb(length results)(length types))eqn:LR;[|discriminate].
 cbn[andb]in Execute;unfold bind_instruction_results in Execute.
 match type of Execute with context[bind_execution(eval_runtime_for ?f ?w ?t ?g lo hi st values memory)_]=>
   destruct(eval_runtime_for f w t g lo hi st values memory)as[[out state]|r| |r|r]eqn:Loop;cbn[bind_execution]in Execute;
   try discriminate end.
 destruct(bind_runtime_values env results out)as[next|r| |r|r]eqn:Bind;cbn[bind_execution]in Execute;try discriminate.
 injection Execute as <- <-.
 exists lo,hi,st,values,out;apply Nat.eqb_eq in LA,LR;repeat split;auto.
Qed.

Lemma eval_runtime_for_unfold : forall fuel types (g:runtime_loop_body) lo hi st values memory out final,
 eval_runtime_for fuel iw types g lo hi st values memory=Returned (out,final) ->
 exists a b c,lo=Bits Index a /\ hi=Bits Index b /\ st=Bits Index c /\ runtime_arguments_check iw types values=true /\
   run_typed_for fuel iw (runtime_arguments_check iw types) g (signed_bits iw Index a) (signed_bits iw Index b)
     (signed_bits iw Index c) values memory=Returned (out,final).
Proof.
 intros fuel types g lo hi st values memory out final Run;unfold eval_runtime_for,eval_typed_for in Run.
 destruct(scalar_arguments_check iw[Index;Index;Index][lo;hi;st])eqn:Types;cbn[andb]in Run;[|discriminate].
 destruct(runtime_arguments_check iw types values)eqn:Check;[|discriminate].
 destruct lo as[tl a|tl],hi as[th b|th],st as[ts c|ts];try discriminate.
 destruct(0<?signed_bits iw Index c)%Z;[|discriminate].
 cbn in Types;repeat rewrite Bool.andb_true_iff in Types.
 destruct Types as[[A _][[B _][[C _] _]]].
 destruct tl,th,ts;cbn in A,B,C;try discriminate;exists a,b,c;auto.
Qed.

Theorem fold_instruction_transport : forall instruction renamed scope rename fuel fuel' env env' memory other local final local' final',
 renamed_fold scope rename instruction renamed ->
 scoped_renaming_injective (fun id=>In id (scope++fold_inner_of instruction)) rename ->
 scoped_renamed_environment (fun id=>In id scope) rename env env' ->
 views_agree (fold_load_views_of instruction) env memory other ->
 eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env memory=Returned (local,final) ->
 eval_instruction_in_context iw cfg context fuel' (eval_region_in_context fuel' iw cfg context) renamed env' other=Returned (local',final') ->
 final=memory /\ final'=other /\ scoped_renamed_environment (fun id=>In id scope) rename local local'.
Proof.
 intros instruction renamed scope rename fuel fuel' env env' memory other local final local' final'
   Related Injective Agree Loads Source Target.
 assert(InjectiveScope:scoped_renaming_injective(fun id=>In id scope)rename).
 { eapply scoped_renaming_injective_subset;[|exact Injective];intros id M;apply in_or_app;left;exact M. }
 destruct instruction as[result operation operands|result view indices|view value indices|
   result view dimension|result source ty|result source offsets sizes steps ty|
   result operation operands|operation operands|condition results types yes no|
   lower upper step induction arguments initial results types body|result operation operands|name].
 all:cbn[renamed_fold]in Related.
 all:try(destruct Related as[Primitive[Ids Rename]];
   match type of Source with context[eval_instruction_in_context _ _ _ _ _ ?i _ _]=>
     assert(Loads':loads_agree[i]env memory other) by(intros v M;apply Loads;unfold fold_load_views_of;
       cbn in M|-*;rewrite ?app_nil_r in M;exact M) end;
   destruct(primitive_memory_transport _ _ _ _ _ fuel'(eval_region_in_context fuel' iw cfg context)_ _ _ _ _ _ Primitive Loads' Source)
     as[-> Other];
   destruct(scoped_renamed_primitive _ _ _ _ _ fuel' fuel'(eval_region_in_context fuel' iw cfg context)
     (eval_region_in_context fuel' iw cfg context)_ _ _ _ _ _ _ Context InjectiveScope Agree Ids Rename Other)
     as[after[Mapped Updated]];
   rewrite Mapped in Target;injection Target as <- <-;auto;fail).
 all:try(destruct Related as[Primitive _];discriminate).
 destruct Related as[prims[ids[prims'[Yield[Primitive[-> [Outer[IdsScope Renamed]]]]]]]].
 apply yield_prims_sound in Yield;subst body.
 inversion Outer as[|h t Lower Outer1];subst;inversion Outer1 as[|h t Upper Outer2];subst;
 inversion Outer2 as[|h t Step Lists];subst;apply Forall_app in Lists as[Initial Results].
 destruct(fold_for_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Source eq_refl)
   as[lo[hi[st[values[out[Lo[Hi[St[Init[LA[LR[Loop Bind]]]]]]]]]]]].
 destruct(fold_for_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Target eq_refl)
   as[lo'[hi'[st'[values'[out'[Lo'[Hi'[St'[Init'[_[_[Loop' Bind']]]]]]]]]]]].
 rewrite(scoped_lookup_scalar _ _ _ _ _ Agree Lower),Lo in Lo';injection Lo' as <-.
 rewrite(scoped_lookup_scalar _ _ _ _ _ Agree Upper),Hi in Hi';injection Hi' as <-.
 rewrite(scoped_lookup_scalar _ _ _ _ _ Agree Step),St in St';injection St' as <-.
 rewrite(scoped_lookup_bindings _ _ _ _ _ Agree Initial),Init in Init';injection Init' as <-.
 destruct(eval_runtime_for_unfold _ _ _ _ _ _ _ _ _ _ Loop)as[a[b[c[-> [-> [-> [_ Run]]]]]]].
 destruct(eval_runtime_for_unfold _ _ _ _ _ _ _ _ _ _ Loop')as[a'[b'[c'[E1[E2[E3[_ Run']]]]]]].
 injection E1 as <-;injection E2 as <-;injection E3 as <-.
 set(inner:=induction::arguments++fusion_result_ids prims).
 assert(FoldInner:fold_inner_of(ForInstruction lower upper step induction arguments initial results types(yield_region prims ids))=inner).
 { unfold fold_inner_of;cbn[fold_parts].
   rewrite yield_prims_region,Primitive;reflexivity. }
 rewrite FoldInner in Injective.
 assert(LoadsBody:loads_agree prims env memory other).
 { intros v M;apply Loads;unfold fold_load_views_of;cbn[fold_parts].
   rewrite yield_prims_region,Primitive;exact M. }
 assert(StepProp:forall iv carried next middle next' middle',
   fold_body fuel env induction arguments types(yield_region prims ids)iv carried memory=Returned(next,middle) ->
   fold_body fuel' env'(rename induction)(map rename arguments)types(yield_region prims'(map rename ids))iv carried other
     =Returned(next',middle') -> next=next' /\ middle=memory /\ middle'=other).
 2:{ destruct(run_typed_for_lockstep _ _ _ _ _ _ _ _ _ _ memory other _ _ _ _ StepProp Run Run')as[<- [-> ->]].
     destruct(scoped_renamed_bind_values _ _ _ _ _ _ _ Results InjectiveScope Agree Bind)as[after[Mapped Updated]].
     rewrite Mapped in Bind';injection Bind' as <-;auto. }
 intros iv carried next middle next' middle' Body Body'.
 unfold fold_body in Body,Body'.
 destruct(bind_runtime_values env(induction::arguments)(ScalarBinding(make_bits iw Index iv)::carried))
   as[bodyenv|r| |r|r]eqn:BindIn;cbn[bind_execution]in Body;try discriminate.
 destruct(bind_runtime_values env'(rename induction::map rename arguments)(ScalarBinding(make_bits iw Index iv)::carried))
   as[bodyenv'|r| |r|r]eqn:BindIn';cbn[bind_execution]in Body';try discriminate.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Body)as[q1[l1[s1[P1 _]]]].
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Body')as[q2[l2[s2[P2 _]]]].
 pose proof(renamed_primitives_primitive _ _ _ _ Renamed)as Primitive';rewrite Primitive in Primitive';symmetry in Primitive'.
 assert(Start:scoped_renamed_environment(fun id=>In id(scope++inner))rename env env').
 { intros id Member;destruct(in_dec Nat.eq_dec id scope)as[InScope|NotScope];[exact(Agree id InScope)|].
   apply in_app_or in Member as[M|M];[contradiction|].
   assert(Free:env id=None /\ env'(rename id)=None).
   { unfold inner in M;destruct M as[<-|M].
     - split;[exact(bind_runtime_values_fresh _ _ _ _ BindIn _ (or_introl eq_refl))|].
       exact(bind_runtime_values_fresh _ _ _ _ BindIn' _ (or_introl eq_refl)).
     - apply in_app_or in M as[M|M].
       + split;[exact(bind_runtime_values_fresh _ _ _ _ BindIn _ (in_cons _ _ _ M))|].
         apply(bind_runtime_values_fresh _ _ _ _ BindIn');right;apply in_map;exact M.
       + split.
         * destruct(env id)as[v|]eqn:Bound;[|reflexivity].
           pose proof(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ Primitive P1 M)as None'.
           rewrite(bind_runtime_values_preserves _ _ _ _ BindIn _ _ Bound)in None';discriminate.
         * destruct(env'(rename id))as[v|]eqn:Bound;[|reflexivity].
           pose proof(primitive_prefix_results_fresh _ _ _ _ _ _ _ _ _ _ _ Primitive' P2
             ltac:(rewrite(renamed_primitives_results _ _ _ _ Renamed);apply in_map;exact M))as None'.
           rewrite(bind_runtime_values_preserves _ _ _ _ BindIn' _ _ Bound)in None';discriminate. }
   destruct Free as[F1 F2];rewrite F1,F2;reflexivity. }
 assert(Binders:Forall(fun id=>In id(scope++inner))(induction::arguments)).
 { apply Forall_forall;intros x M;apply in_or_app;right;unfold inner;destruct M as[<-|M];[left;reflexivity|].
   right;apply in_or_app;left;exact M. }
 destruct(scoped_renamed_bind_values(induction::arguments)(fun id=>In id(scope++inner))_ _ _ _ _
   Binders Injective Start BindIn)as[after[Mapped Updated]].
 cbn[map]in Mapped;rewrite Mapped in BindIn';injection BindIn' as <-.
 assert(LoadsBody':loads_agree prims bodyenv memory other).
 { exact(views_agree_preserved _ _ _ _ _(bind_runtime_values_preserves _ _ _ _ BindIn)LoadsBody). }
 exact(yield_region_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Primitive Renamed IdsScope Injective Updated LoadsBody' Body Body').
Qed.

Theorem fold_prefix_transport : forall instructions renamed scope rename fuel fuel' env env' memory other remaining local final
 remaining' local' final',
 forallb fold_instructionb instructions=true ->
 renamed_folds scope rename instructions renamed ->
 scoped_renaming_injective (fun id=>In id (scope++fold_inner instructions)) rename ->
 scoped_renamed_environment (fun id=>In id scope) rename env env' ->
 views_agree (fold_load_views instructions) env memory other ->
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (remaining,(local,final)) ->
 eval_instruction_prefix fuel' iw cfg context renamed env' other=Returned (remaining',(local',final')) ->
 final=memory /\ final'=other /\ scoped_renamed_environment (fun id=>In id scope) rename local local'.
Proof.
 induction instructions as[|instruction following IH];
 intros[|renamed rest]scope rename fuel fuel' env env' memory other remaining local final remaining' local' final'
 Fold Related Injective Agree Loads Source Target;cbn[renamed_folds]in Related;try contradiction.
 - cbn in Source,Target;injection Source as _ <- <-;injection Target as _ <- <-;auto.
 - destruct Related as[Head Tail];cbn[forallb]in Fold;apply Bool.andb_true_iff in Fold as[_ Rest].
   cbn[eval_instruction_prefix]in Source,Target;rewrite Context in Source,Target;cbn[bind_execution]in Source,Target.
   destruct fuel as[|fuel];[discriminate|];destruct fuel' as[|fuel'];[discriminate|].
   destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
     as[[middle state]|r| |r|r]eqn:Step;cbn[bind_execution]in Source;try discriminate.
   destruct(eval_instruction_in_context iw cfg context fuel'(eval_region_in_context fuel' iw cfg context)renamed env' other)
     as[[middle' state']|r| |r|r]eqn:Step';cbn[bind_execution]in Target;try discriminate.
   cbn[fold_load_views flat_map]in Loads;apply views_agree_app in Loads as[HeadLoads TailLoads].
   destruct(fold_instruction_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _ Head
     ltac:(eapply scoped_renaming_injective_subset;[|exact Injective];intros id M;apply in_app_or in M as[M|M];
       apply in_or_app;[left;exact M|right;cbn[fold_inner flat_map];apply in_or_app;left;exact M])
     Agree HeadLoads Step Step')as[-> [-> Updated]].
   eapply IH;[exact Rest|exact Tail| |exact Updated| |exact Source|exact Target].
   + eapply scoped_renaming_injective_subset;[|exact Injective];intros id M;apply in_app_or in M as[M|M];
     apply in_or_app;[left;exact M|right;cbn[fold_inner flat_map];apply in_or_app;right;exact M].
   + eapply views_agree_preserved;[eapply structured_instruction_preserves_existing;exact Step|exact TailLoads].
Qed.

Theorem fold_prefix_memory : forall instructions fuel env memory remaining local final,
 forallb fold_instructionb instructions=true ->
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (remaining,(local,final)) -> final=memory.
Proof.
 induction instructions as[|instruction following IH];intros fuel env memory remaining local final Fold Execute;
 cbn[eval_instruction_prefix]in Execute;[injection Execute as _ _ <-;reflexivity|].
 cbn[forallb]in Fold;apply Bool.andb_true_iff in Fold as[Head Rest].
 rewrite Context in Execute;cbn[bind_execution]in Execute;destruct fuel as[|fuel];[discriminate|].
 destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
   as[[middle state]|r| |r|r]eqn:Step;cbn[bind_execution]in Execute;try discriminate.
 enough(state=memory) by(subst state;eapply IH;eassumption).
 unfold fold_instructionb in Head;destruct(fusion_primitiveb instruction)eqn:Primitive.
 - exact(primitive_prefix_memory[instruction]_ _ _(S fuel)env memory fuel middle state ltac:(cbn;rewrite Primitive;reflexivity)
     ltac:(cbn[eval_instruction_prefix];rewrite Context;cbn[bind_execution];rewrite Step;reflexivity)).
 - destruct instruction;cbn[fusion_primitiveb]in Primitive;try discriminate;cbn[fold_parts orb]in Head;try discriminate.
   destruct(yield_prims body)as[[prims ids]|]eqn:Yield;[|discriminate].
   destruct(forallb fusion_primitiveb prims)eqn:Prims;[|discriminate].
   apply yield_prims_sound in Yield;subst body.
   destruct(fold_for_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step eq_refl)
     as[lo[hi[st[values[out[_[_[_[_[_[_[Loop _]]]]]]]]]]]].
   destruct(eval_runtime_for_unfold _ _ _ _ _ _ _ _ _ _ Loop)as[a[b[c[_[_[_[_ Run]]]]]]].
   refine(proj1(proj2(run_typed_for_lockstep _ _ _ _ _ _ _ _ _ _ memory memory _ _ _ _ _ Run Run))).
   intros iv carried next middle0 next' middle0' Body Body'.
   rewrite Body in Body';injection Body' as <- <-.
   unfold fold_body in Body.
   match type of Body with context[bind_runtime_values ?e ?i ?v]=>
     destruct(bind_runtime_values e i v)as[bodyenv|r| |r|r];cbn[bind_execution]in Body;try discriminate end.
   destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Body)as[q1[l1[s1[P1 Tail]]]].
   rewrite(primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ Prims P1)in Tail.
   destruct(yield_end_returned _ _ _ _ _ _ _ Tail)as[-> _];auto.
Qed.

(** Affine index facts across a fold prefix: folds bind no index, scalars are followed as in [IndexProvenance]. *)
Theorem fold_prefix_affine : forall instructions fuel row column facts env memory remaining local final,
 forallb fold_instructionb instructions=true -> affine_environment_models iw row column facts env ->
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (remaining,(local,final)) ->
 affine_environment_models iw row column (affine_prefix_facts facts instructions) local.
Proof.
 induction instructions as[|instruction following IH];intros fuel row column facts env memory remaining local final Fold Models Execute;
 cbn[eval_instruction_prefix]in Execute;[injection Execute as _ <- _;exact Models|].
 cbn[forallb]in Fold;apply Bool.andb_true_iff in Fold as[Head Rest].
 rewrite Context in Execute;cbn[bind_execution]in Execute;destruct fuel as[|fuel];[discriminate|].
 destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
   as[[middle state]|r| |r|r]eqn:Step;cbn[bind_execution]in Execute;try discriminate.
 cbn[affine_prefix_facts];eapply IH;[exact Rest| |exact Execute].
 destruct instruction;
 try(cbn[affine_instruction_facts];eapply affine_environment_preserved;[exact Models|];
   eapply structured_instruction_preserves_existing;exact Step).
 eapply affine_instruction_facts_sound;[reflexivity|exact Models|exact Step].
Qed.
End Fold.
