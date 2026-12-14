(** Checked residual guards retain their actual execution history at every step. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep Trace.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PrefixExecution execution.StructuredControlFrame admission.PrimitivePrefixAdmissionControl.
From Kcert.Analyses Require Import prefix.PurePrefixHistory.
Import ListNotations.
Definition actual_pure_prefix_history iw context instructions following initial control :=
 exists done remaining env,instructions=done++remaining /\forallb pure_prefix_instruction remaining=true /\
 eval_pure_prefix iw context done initial=Returned env /\
 control=ThreadRunning ReturnExit[](fold_right RegionDo following remaining)env FinishThread.
Definition checked_pure_prefix_control iw scope cfg context base final_facts instructions following initial control :=
 readonly_primitive_prefix_control iw scope cfg context base final_facts following control /\
 actual_pure_prefix_history iw context instructions following initial control.
Theorem checked_pure_prefix_initial :forall iw scope cfg context base facts instructions
 (checked:checked_readonly_primitive_prefix iw scope facts instructions)env following,
 forallb pure_prefix_instruction instructions=true ->
 admission_environment_models iw cfg(execution_access_context context)base facts env ->
 checked_pure_prefix_control iw scope cfg context base(readonly_primitive_final_facts _ _ _ _ checked)
 instructions following env(ThreadRunning ReturnExit[](fold_right RegionDo following instructions)env FinishThread).
Proof.
 intros;split;[eapply checked_primitive_prefix_initial;exact H0|].
 exists [],instructions,env;cbn;auto.
Qed.
Theorem actual_pure_prefix_history_step :forall iw context instructions following initial control cfg memory active final,
 check_execution_context iw context=Returned tt ->actual_pure_prefix_history iw context instructions following initial control ->
 (forall env,control<>ThreadRunning ReturnExit[]following env FinishThread)->
 step_thread iw cfg context control memory=Returned(active,final)->
 final=memory /\actual_pure_prefix_history iw context instructions following initial active.
Proof.
 intros iw context instructions following initial control cfg memory active final Context History NotReady Step.
 destruct History as(done&remaining&env&Syntax&Pure&Execute&Shape);subst control.
 destruct remaining as[|instruction remaining];[exfalso;apply(NotReady env);reflexivity|].
 cbn[forallb]in Pure;apply andb_true_iff in Pure as[First Rest].
 cbn[fold_right]in Step.
 destruct(actual_pure_prefix_head_step _ _ _ _ _ _ _ _ _ _ First Context Step)
 as(local&Head&Memory&Active);split;[exact Memory|].
 exists(done++[instruction]),remaining,local;split.
 - rewrite Syntax;rewrite <-app_assoc;reflexivity.
 - split;[exact Rest|];split;[eapply pure_prefix_history_add_step;eassumption|exact Active].
Qed.
Theorem checked_pure_prefix_step_preserves :forall iw scope cfg context base final_facts instructions following initial control memory active final,
 scope context ->check_execution_context iw context=Returned tt ->memory_initialized_extension base memory ->
 checked_pure_prefix_control iw scope cfg context base final_facts instructions following initial control ->
 (forall env,control<>ThreadRunning ReturnExit[]following env FinishThread)->
 step_thread iw cfg context control memory=Returned(active,final)->
 final=memory /\checked_pure_prefix_control iw scope cfg context base final_facts instructions following initial active.
Proof.
 intros iw scope cfg context base final_facts instructions following initial control memory active final Scope Context Initialized[Cap History]NotReady Step.
 destruct(readonly_primitive_prefix_progress_preserves _ _ _ _ _ _ _ _ _ _ _ Scope Context Initialized Cap NotReady Step)as[Memory Next].
 destruct(actual_pure_prefix_history_step _ _ _ _ _ _ _ _ _ _ Context History NotReady Step)as[Same Past].
 split;[exact Memory|split;assumption].
Qed.
Theorem checked_pure_prefix_progress :forall iw scope cfg context base final_facts instructions following initial control memory,
 scope context ->check_execution_context iw context=Returned tt ->memory_initialized_extension base memory ->
 checked_pure_prefix_control iw scope cfg context base final_facts instructions following initial control ->
 (forall env,control<>ThreadRunning ReturnExit[]following env FinishThread)->
 exists active,step_thread iw cfg context control memory=Returned(active,memory) /\
 checked_pure_prefix_control iw scope cfg context base final_facts instructions following initial active.
Proof.
 intros iw scope cfg context base final_facts instructions following initial control memory Scope Context Initialized[Cap History]NotReady.
 destruct(readonly_primitive_prefix_progress _ _ _ _ _ _ _ _ _ Scope Context Initialized Cap NotReady)as[active[Step Next]].
 exists active;split;[exact Step|];split;[exact Next|].
 exact(proj2(actual_pure_prefix_history_step _ _ _ _ _ _ _ _ _ _ Context History NotReady Step)).
Qed.
Theorem actual_pure_prefix_history_boundary :forall iw context instructions following initial env,
 actual_pure_prefix_history iw context instructions following initial(ThreadRunning ReturnExit[]following env FinishThread)->
 eval_pure_prefix iw context instructions initial=Returned env.
Proof.
 intros iw context instructions following initial env History.
 destruct History as(done&remaining&current&Syntax&Pure&Execute&Shape).
 destruct remaining as[|instruction remaining].
 - cbn[fold_right]in Shape;injection Shape as Same;subst current;rewrite app_nil_r in Syntax;subst;exact Execute.
 - exfalso;apply(nonempty_region_prefix_not_self following instruction remaining);injection Shape as Region;exact Region.
Qed.
Theorem checked_pure_prefix_boundary :forall iw scope cfg context base final_facts instructions following initial env,
 checked_pure_prefix_control iw scope cfg context base final_facts instructions following initial(ThreadRunning ReturnExit[]following env FinishThread)->
 admission_environment_models iw cfg(execution_access_context context)base final_facts env /\
 eval_pure_prefix iw context instructions initial=Returned env.
Proof. intros;destruct H as[Cap History];split;[eapply readonly_primitive_prefix_boundary;exact Cap|eapply actual_pure_prefix_history_boundary;exact History]. Qed.
Theorem actual_pure_prefix_history_retains_frame :forall iw context instructions following initial expected types region env rest P,
 environment_frame_property P ->P initial ->
 actual_pure_prefix_history iw context instructions following initial(ThreadRunning expected types region env rest)->P env.
Proof.
 intros iw context instructions following initial expected types region env rest P Stable Initial History.
 destruct History as(done&remaining&current&Syntax&Pure&Execute&Shape);inversion Shape;subst current.
 eapply Stable;[eapply pure_prefix_preserves_existing;exact Execute|exact Initial].
Qed.
Theorem actual_pure_prefix_history_nonboundary_is_silent :forall iw context instructions following initial control cfg memory,
 actual_pure_prefix_history iw context instructions following initial control ->
 (forall env,control<>ThreadRunning ReturnExit[]following env FinishThread)->
 thread_access iw cfg context control memory=Returned None.
Proof.
 intros iw context instructions following initial control cfg memory History NotReady.
 destruct History as(done&remaining&env&Syntax&Pure&Execute&Shape);subst control.
 destruct remaining as[|instruction remaining];[exfalso;apply(NotReady env);reflexivity|].
 cbn[forallb]in Pure;apply andb_true_iff in Pure as[First Rest].
 destruct instruction;cbn[pure_prefix_instruction]in First;try discriminate;reflexivity.
Qed.
Theorem actual_pure_prefix_history_boundary_cases :forall iw context instructions following initial control,
 actual_pure_prefix_history iw context instructions following initial control ->
 (exists env,control=ThreadRunning ReturnExit[]following env FinishThread)\/
 (forall env,control<>ThreadRunning ReturnExit[]following env FinishThread).
Proof.
 intros iw context instructions following initial control History.
 destruct History as(done&remaining&env&Syntax&Pure&Execute&Shape);subst control.
 destruct remaining as[|instruction remaining].
 - left;exists env;reflexivity.
 - right;intros current Equal;apply(nonempty_region_prefix_not_self following instruction remaining).
   injection Equal as Region;exact(eq_sym Region).
Qed.
