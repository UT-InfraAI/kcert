(** * Actual nested readonly accesses retain immutable source input identity. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.IterationControl readonly.ReadonlyGlobalPrefixContext execution.StructuredControlFrame readonly.ReadonlyPrefixReadSetTransport correspondence.OriginalInputOutputEvents collective.BlockPoolConflicts base.SuffixSourceScope.
Import ListNotations.
Fixpoint structured_input_views region:list nat:=match region with
 |RegionEnd _ _=>[]
 |RegionDo instruction following=>
   (match instruction with
    |LoadInstruction _ view _=>[view]
    |IfInstruction _ _ _ yes no=>structured_input_views yes++structured_input_views no
    |ForInstruction _ _ _ _ _ _ _ _ body=>structured_input_views body
    |_=>[]end)++structured_input_views following end.
Lemma structured_part_input_views :forall child root,
 structured_region_part child root ->forall view,In view(structured_input_views child) ->In view(structured_input_views root).
Proof.
 intros child root Part;induction Part;intros view Member;cbn [structured_input_views];try exact Member.
 - apply in_or_app;right;apply IHPart;exact Member.
 - apply in_or_app;left;apply IHPart;exact Member.
 - apply in_or_app;left;apply in_or_app;left;apply IHPart;exact Member.
 - apply in_or_app;left;apply in_or_app;right;apply IHPart;exact Member.
Qed.
Definition original_input_scopeb root instructions :=forallb(fun view=>existsb(Nat.eqb view)(readonly_prefix_views instructions))(structured_input_views root).
Lemma original_input_scopeb_sound :forall root instructions,
 original_input_scopeb root instructions=true ->forall view,In view(structured_input_views root) ->In view(readonly_prefix_views instructions).
Proof.
 intros root instructions Checked view Member;unfold original_input_scopeb in Checked;apply forallb_forall with(x:=view)in Checked;[|exact Member].
 apply existsb_exists in Checked as[actual[Present Equal]];apply Nat.eqb_eq in Equal;subst actual;exact Present.
Qed.
Theorem actual_structured_load_is_original_input :forall iw cfg signature schema values entries parameters instructions root
 expected types view result indices following env rest memory event context,
 input_contract_valid iw cfg signature schema values entries ->direct_parameter_loadsb parameters instructions=true ->
 original_input_scopeb root instructions=true ->
 structured_control_frame root(parameter_environment parameters values)(ThreadRunning expected types(RegionDo(LoadInstruction result view indices)following)env rest) ->
 thread_access iw cfg context(ThreadRunning expected types(RegionDo(LoadInstruction result view indices)following)env rest)memory=Returned(Some event) ->
 input_read_event(original_input_allocation_ids parameters values instructions)event.
Proof.
 intros iw cfg signature schema values entries parameters instructions root expected types view result indices following env rest memory event context
 Contract Direct Scope [Part[Parameters Parent]]Access.
 assert(Member:In view(readonly_prefix_views instructions)).
 { eapply original_input_scopeb_sound;[exact Scope|];eapply structured_part_input_views;[exact Part|];cbn [structured_input_views];left;reflexivity. }
 cbn [thread_access]in Access;unfold lookup_runtime_view in Access.
 destruct(env view)as[binding|]eqn:Known;cbn [bind_execution]in Access;try discriminate.
 destruct binding as[scalar|descriptor|floating|format descriptor];cbn [bind_execution]in Access;try discriminate.
 - destruct(lookup_scalars env indices)as[args|reason| |reason|reason]eqn:Arguments;cbn [bind_execution]in Access;try discriminate.
   destruct(traced_runtime_memref_load iw cfg(execution_access_context context)memory(MemrefBinding descriptor)args)as[[value recorded]|reason| |reason|reason]eqn:Load;
     cbn [bind_execution]in Access;try discriminate;inversion Access;subst recorded.
   eapply checked_original_load_input_event;eassumption.
 - destruct(lookup_scalars env indices)as[args|reason| |reason|reason]eqn:Arguments;cbn [bind_execution]in Access;try discriminate.
   destruct(traced_runtime_memref_load iw cfg(execution_access_context context)memory(FloatingMemrefBinding format descriptor)args)as[[value recorded]|reason| |reason|reason]eqn:Load;
     cbn [bind_execution]in Access;try discriminate;inversion Access;subst recorded.
   eapply checked_original_load_input_event;eassumption.
Qed.
Theorem actual_known_original_load_input_event :forall iw cfg signature schema values entries parameters instructions expected types view result indices following env rest memory event context,
 input_contract_valid iw cfg signature schema values entries ->direct_parameter_loadsb parameters instructions=true ->
 In view(readonly_prefix_views instructions) ->parameter_environment parameters values env ->
 thread_access iw cfg context(ThreadRunning expected types(RegionDo(LoadInstruction result view indices)following)env rest)memory=Returned(Some event) ->
 input_read_event(original_input_allocation_ids parameters values instructions)event.
Proof.
 intros iw cfg signature schema values entries parameters instructions expected types view result indices following env rest memory event context
 Contract Direct Member Parameters Access.
 cbn[thread_access]in Access;unfold lookup_runtime_view in Access.
 destruct(env view)as[binding|]eqn:Known;cbn[bind_execution]in Access;try discriminate.
 destruct binding as[scalar|descriptor|floating|format descriptor];cbn[bind_execution]in Access;try discriminate.
 - destruct(lookup_scalars env indices)as[args|reason| |reason|reason];cbn[bind_execution]in Access;try discriminate.
   destruct(traced_runtime_memref_load iw cfg(execution_access_context context)memory(MemrefBinding descriptor)args)as[[value recorded]|reason| |reason|reason]eqn:Load;
   cbn[bind_execution]in Access;try discriminate;inversion Access;subst recorded;eapply checked_original_load_input_event;eassumption.
 - destruct(lookup_scalars env indices)as[args|reason| |reason|reason];cbn[bind_execution]in Access;try discriminate.
   destruct(traced_runtime_memref_load iw cfg(execution_access_context context)memory(FloatingMemrefBinding format descriptor)args)as[[value recorded]|reason| |reason|reason]eqn:Load;
   cbn[bind_execution]in Access;try discriminate;inversion Access;subst recorded;eapply checked_original_load_input_event;eassumption.
Qed.
Theorem actual_scoped_suffix_load_input_event :forall iw cfg signature schema values entries parameters instructions root ids suffix rootenv
 expected types view result indices following env rest memory event context,
 input_contract_valid iw cfg signature schema values entries ->direct_parameter_loadsb parameters instructions=true ->
 original_input_scopeb root instructions=true ->parameter_environment parameters values env ->
 source_suffix_control root ids suffix rootenv(ThreadRunning expected types(RegionDo(LoadInstruction result view indices)following)env rest) ->
 (forall local,ThreadRunning expected types(RegionDo(LoadInstruction result view indices)following)env rest<>
  ThreadRunning ReturnExit[]suffix local FinishThread) ->
 thread_access iw cfg context(ThreadRunning expected types(RegionDo(LoadInstruction result view indices)following)env rest)memory=Returned(Some event) ->
 input_read_event(original_input_allocation_ids parameters values instructions)event.
Proof.
 intros iw cfg signature schema values entries parameters instructions root ids suffix rootenv expected types view result indices following env rest memory event context
 Contract Direct Checked Parameters Scope NotReady Access.
 inversion Scope;subst.
 - exfalso;apply(NotReady env);reflexivity.
 - eapply actual_known_original_load_input_event;[exact Contract|exact Direct| |exact Parameters|exact Access].
   eapply original_input_scopeb_sound;[exact Checked|].
   eapply structured_part_input_views;[eassumption|cbn[structured_input_views];left;reflexivity].
Qed.
