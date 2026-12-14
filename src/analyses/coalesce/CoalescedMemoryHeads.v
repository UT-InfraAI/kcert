(** Only source memory instructions can produce a coalesced memory frontier. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext ThreadStep Trace.
From Kcert.Analyses Require Import coalesce.CoalescedIRRewrite coalesce.CoalescedMacroProgress.
Import ListNotations.
Definition coalesced_memory_instruction instruction:=match instruction with LoadInstruction _ _ _|StoreInstruction _ _ _=>true|_=>false end.
Lemma coalesced_rewrite_memory_free:forall groups original roots setup fresh instruction items next,
 coalesced_memory_instruction instruction=false->
 coalesced_rewrite_instruction groups original roots setup fresh instruction=Some(items,next)->
 forallb(fun item=>negb(coalesced_memory_instruction item))items=true.
Proof.
 intros groups original roots setup fresh instruction items next Free Rewrite;destruct instruction;
 cbn[coalesced_memory_instruction]in Free;try discriminate;cbn[coalesced_rewrite_instruction]in Rewrite.
 all:repeat match type of Rewrite with
 |context[if ?test then _ else _]=>destruct test;try discriminate
 |context[match coalesced_rewrite_region ?a ?b ?c ?d ?e ?f with _=>_ end]=>let region:=fresh "region" in let last:=fresh "counter" in destruct(coalesced_rewrite_region a b c d e f)as[[region last]|];[|discriminate]
 end.
 all:try(destruct operands;[|discriminate];destruct(identity_axis operation),(identity_kind operation)).
 all:repeat match type of Rewrite with context[if ?test then _ else _]=>destruct test;try discriminate end.
 all:try(destruct(identity_axis operation),(identity_kind operation)).
 all:inversion Rewrite;reflexivity.
Qed.
Lemma coalesced_rewrite_nonempty:forall groups original roots setup fresh instruction items next,
 coalesced_rewrite_instruction groups original roots setup fresh instruction=Some(items,next)->
 exists head tail,items=head::tail.
Proof.
 intros groups original roots setup fresh instruction items next Rewrite;destruct instruction;
 cbn[coalesced_rewrite_instruction]in Rewrite.
 all:repeat match type of Rewrite with
 |context[if ?test then _ else _]=>destruct test;try discriminate
 |context[match coalesced_rewrite_region ?a ?b ?c ?d ?e ?f with _=>_ end]=>let region:=fresh "region" in let last:=fresh "counter" in destruct(coalesced_rewrite_region a b c d e f)as[[region last]|];[|discriminate]
 end.
 all:try(destruct indices as[|index[|extra rem]];try discriminate).
 all:try(destruct operands;[|discriminate];destruct(identity_axis operation),(identity_kind operation)).
 all:repeat match type of Rewrite with context[if ?test then _ else _]=>destruct test;try discriminate end.
 all:try(destruct(identity_axis operation),(identity_kind operation)).
 all:inversion Rewrite;do 2 eexists;reflexivity.
Qed.
Lemma coalesced_access_memory_instruction:forall iw cfg context expected types instruction following environment rest memory event,
 thread_access iw cfg context(ThreadRunning expected types(RegionDo instruction following)environment rest)memory=Returned(Some event)->
 coalesced_memory_instruction instruction=true.
Proof. intros;destruct instruction;cbn[thread_access]in H;discriminate||reflexivity. Qed.
Theorem coalesced_rewrite_memory_origin:forall groups original roots setup fresh instruction items next item,
 coalesced_rewrite_instruction groups original roots setup fresh instruction=Some(items,next)->In item items->
 coalesced_memory_instruction item=true->coalesced_memory_instruction instruction=true.
Proof.
 intros groups original roots setup fresh instruction items next item Rewrite Member Memory.
 destruct(coalesced_memory_instruction instruction)eqn:Source;[reflexivity|].
 pose proof(coalesced_rewrite_memory_free _ _ _ _ _ _ _ _ Source Rewrite)as Free.
 apply forallb_forall with(x:=item)in Free;[rewrite Memory in Free;discriminate|exact Member].
Qed.
Theorem coalesced_memory_observation_present:forall iw cfg context expected types instruction following environment rest memory observation,
 coalesced_memory_instruction instruction=true->
 thread_access iw cfg context(ThreadRunning expected types(RegionDo instruction following)environment rest)memory=Returned observation->
 exists event,observation=Some event.
Proof.
 intros iw cfg context expected types instruction following environment rest memory observation Memory Access.
 destruct instruction;cbn[coalesced_memory_instruction]in Memory;try discriminate;cbn[thread_access]in Access.
 all:repeat match type of Access with context[bind_execution ?outcome _]=>
 let payload:=fresh "payload" in let reason:=fresh "reason" in
 destruct outcome as[payload|reason| |reason|reason];cbn[bind_execution]in Access;try discriminate end.
 all:repeat match goal with pair:(_*_)%type|-_=>destruct pair end.
 all:inversion Access;subst observation;eauto.
Qed.
Theorem coalesced_history_memory_boundary:forall iw cfg context instructions following initial expected types rest control memory event,
 coalesced_macro_history iw context instructions following initial expected types rest control->
 thread_access iw cfg context control memory=Returned(Some event)->
 exists environment,control=ThreadRunning expected types following environment rest /\
 PurePrefix.eval_pure_prefix iw context instructions initial=Returned environment.
Proof.
 intros iw cfg context instructions following initial expected types rest control memory event
 [done[remaining[environment[Syntax[Pure[Execute Shape]]]]]]Access;subst control.
 destruct remaining as[|instruction remaining].
 - cbn[fold_right]in Access|-*;exists environment;split;[reflexivity|].
   rewrite app_nil_r in Syntax;subst instructions;exact Execute.
 - cbn[forallb]in Pure;apply andb_true_iff in Pure as[Head Tail].
   destruct instruction;cbn[PurePrefix.pure_prefix_instruction]in Head;try discriminate;discriminate Access.
Qed.
