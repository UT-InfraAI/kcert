(** Partial address macros retain exact original observations and root bindings. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ThreadStep.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixCorrespondence base.BoundedEnvironment execution.StructuredControlFrame readonly.ReadonlyPrefixReadSetTransport admission.PrimitivePrefixAdmissionControl coalesce.CoalescedMacroProgress.
Import ListNotations.
Theorem coalesced_macro_original_observations:forall iw context instructions following initial expected types rest region env bound observations,
 forallb(fresh_pure_instructionb bound)instructions=true->
 (forall id,In id observations->(id<bound)%nat)->
 coalesced_macro_history iw context instructions following initial expected types rest(ThreadRunning expected types region env rest)->
 environments_agree_on observations initial env.
Proof.
 intros iw context instructions following initial expected types rest region env bound observations Fresh Observed
 [done[remaining[local[Syntax[Pure[Execute Shape]]]]]];inversion Shape;subst local.
 rewrite Syntax,forallb_app in Fresh;apply andb_true_iff in Fresh as[Done Remaining].
 pose proof(pure_prefix_preserves_below _ _ _ _ _ _ Done Execute)as Agree.
 intros id Member;apply Agree,Observed,Member.
Qed.
Theorem coalesced_macro_retains_bindings:forall iw context instructions following initial expected types rest region env P,
 environment_frame_property P->P initial->
 coalesced_macro_history iw context instructions following initial expected types rest(ThreadRunning expected types region env rest)->P env.
Proof.
 intros iw context instructions following initial expected types rest region env P Stable Initial
 [done[remaining[local[Syntax[Pure[Execute Shape]]]]]];inversion Shape;subst local.
 eapply Stable;[eapply pure_prefix_preserves_existing;exact Execute|exact Initial].
Qed.
Theorem coalesced_macro_history_boundary:forall iw context instructions following initial expected types rest env,
 coalesced_macro_history iw context instructions following initial expected types rest(ThreadRunning expected types following env rest)->
 eval_pure_prefix iw context instructions initial=Returned env.
Proof.
 intros iw context instructions following initial expected types rest env
 [done[remaining[local[Syntax[Pure[Execute Shape]]]]]].
 destruct remaining as[|instruction remaining].
 - cbn[fold_right]in Shape;injection Shape as Same;subst local;rewrite app_nil_r in Syntax;subst instructions;exact Execute.
 - exfalso;apply(nonempty_region_prefix_not_self following instruction remaining);injection Shape as Region;exact Region.
Qed.
