(** Reserved scratch roots cannot become ordinary carried memrefs.
    Returned and initially carried values must use non-root SSA identities. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeTypes Structured RuntimeStructured StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence FixedViews.
From Kcert.Analyses Require Import coalesce.CoalescedIRRewrite.
Import ListNotations.
Section Roots.
Variable roots:list nat.
Definition root_environment_views P (env:runtime_environment) : Prop :=
  forall id binding,env id=Some binding -> ~In id roots -> binding_views P binding.
Fixpoint root_fixed_views_region region : bool := match region with
  | RegionEnd _ ids=>coalesced_scalar_ids roots ids | RegionDo instruction next=>root_fixed_views_instruction instruction && root_fixed_views_region next end
with root_fixed_views_instruction instruction : bool := match instruction with
  | CastInstruction _ _ _ | SubViewInstruction _ _ _ _ _ _=>false
  | IfInstruction _ _ _ yes no=>root_fixed_views_region yes && root_fixed_views_region no
  | ForInstruction _ _ _ _ _ initial _ _ body=>coalesced_scalar_ids roots initial && root_fixed_views_region body | _=>true end.
Definition root_resume_views P parent : Prop :=
  root_fixed_views_region (resume_region parent)=true /\ root_environment_views P (resume_environment parent).
Fixpoint root_continuation_views P continuation : Prop := match continuation with
  | FinishThread=>True
  | ResumeBranch parent rest=>root_resume_views P parent /\ root_continuation_views P rest
  | ResumeLoop loop rest=>root_resume_views P (loop_parent loop) /\ root_fixed_views_region (loop_region loop)=true /\ root_continuation_views P rest end.
Definition root_control_views P control : Prop := match control with
  | ThreadFinished=>True
  | ThreadRunning _ _ region env continuation=>root_fixed_views_region region=true /\ root_environment_views P env /\ root_continuation_views P continuation end.
Lemma root_bind_fresh_views : forall P env id value next,
  root_environment_views P env -> binding_views P value -> bind_fresh env id value=Returned next -> root_environment_views P next.
Proof.
  intros P env id value next Henv Hvalue E other binding Eb Outside.
  destruct (Nat.eq_dec other id) as [->|Hneq].
  - rewrite (bind_fresh_lookup _ _ _ _ E) in Eb;inversion Eb;subst;exact Hvalue.
  - rewrite (bind_fresh_frame _ _ _ _ _ E Hneq) in Eb;eapply Henv;[exact Eb|exact Outside].
Qed.
Lemma root_bind_runtime_values_views : forall ids values P env next,
  root_environment_views P env -> Forall (binding_views P) values ->
  bind_runtime_values env ids values=Returned next -> root_environment_views P next.
Proof.
  induction ids as [|id ids IH];intros [|value values] P env next Henv Hvalues E;cbn [bind_runtime_values] in E;try discriminate.
  - inversion E;subst;exact Henv.
  - inversion Hvalues;subst.
    destruct (bind_fresh env id value) as [local|r| |r|r] eqn:Ef;cbn [bind_execution] in E;try discriminate.
    eapply IH;[eapply root_bind_fresh_views;eassumption|eassumption|exact E].
Qed.
Lemma root_lookup_bindings_views : forall ids P env values,
 root_environment_views P env->coalesced_scalar_ids roots ids=true->
 lookup_bindings env ids=Returned values->Forall(binding_views P)values.
Proof.
 induction ids as[|id ids IH];intros P env values Environment Safe Lookup;cbn[lookup_bindings]in Lookup.
 - inversion Lookup;constructor.
 - unfold coalesced_scalar_ids in Safe;cbn[forallb]in Safe;apply andb_true_iff in Safe as[Head Tail].
   destruct(env id)as[binding|]eqn:Known;[|discriminate].
   destruct(lookup_bindings env ids)as[rest|reason| |reason|reason]eqn:Rest;cbn[bind_execution]in Lookup;try discriminate.
   inversion Lookup;subst values;constructor.
   + eapply Environment;[exact Known|].
     apply negb_true_iff in Head;intro Member;unfold coalesced_scratch_id in Head.
     assert(Present:existsb(Nat.eqb id)roots=true).
     { apply existsb_exists;exists id;split;[exact Member|apply Nat.eqb_refl]. }
     congruence.
   + eapply IH;[exact Environment|exact Tail|exact Rest].
Qed.
Lemma root_resume_parent_views : forall P parent continuation values next,
  root_resume_views P parent -> root_continuation_views P continuation -> Forall (binding_views P) values ->
  resume_parent parent continuation values=Returned next -> root_control_views P next.
Proof.
  intros P parent continuation values next [Hr He] Hk Hv E;unfold resume_parent in E.
  destruct (bind_runtime_values _ _ _) as [local|r| |r|r] eqn:Eb;cbn [bind_execution] in E;try discriminate.
  inversion E;subst;split;[exact Hr|];split;[eapply root_bind_runtime_values_views;eassumption|exact Hk].
Qed.
Lemma root_enter_loop_views : forall P iw parent induction arguments types body iv upper step values continuation next,
  root_resume_views P parent -> root_fixed_views_region body=true -> root_continuation_views P continuation -> Forall (binding_views P) values ->
  enter_loop iw parent induction arguments types body iv upper step values continuation=Returned next -> root_control_views P next.
Proof.
  intros P iw parent induction arguments types body iv upper step values continuation next Hp Hb Hk Hv E.
  unfold enter_loop in E;destruct (runtime_arguments_check iw types values);[|discriminate].
  destruct (iv <? upper)%Z.
  - destruct (signed_index_rangeb iw (iv+step));[|discriminate].
    destruct (bind_runtime_values _ _ _) as [local|r| |r|r] eqn:Eb;cbn [bind_execution] in E;try discriminate.
    inversion E;subst;split;[exact Hb|];split.
    + eapply root_bind_runtime_values_views;[exact (proj2 Hp)| |exact Eb].
      constructor;[exact I|exact Hv].
    + change (root_resume_views P parent /\ root_fixed_views_region body=true /\ root_continuation_views P continuation);auto.
  - eapply root_resume_parent_views;eassumption.
Qed.
Lemma root_resume_continuation_views : forall P iw continuation values next,
  root_continuation_views P continuation -> Forall (binding_views P) values ->
  resume_continuation iw continuation values=Returned next -> root_control_views P next.
Proof.
  intros P iw [|parent rest|loop rest] values next Hk Hv E;cbn [resume_continuation] in E;cbn [root_continuation_views] in Hk.
  - destruct values;[inversion E;exact I|discriminate].
  - eapply root_resume_parent_views;[exact (proj1 Hk)|exact (proj2 Hk)|exact Hv|exact E].
  - eapply root_enter_loop_views;[exact (proj1 Hk)|exact (proj1 (proj2 Hk))|exact (proj2 (proj2 Hk))|exact Hv|exact E].
Qed.
Lemma root_begin_loop_views : forall P iw parent induction arguments types body lower upper step values continuation next,
  root_resume_views P parent -> root_fixed_views_region body=true -> root_continuation_views P continuation -> Forall (binding_views P) values ->
  begin_loop iw parent induction arguments types body lower upper step values continuation=Returned next -> root_control_views P next.
Proof.
  intros P iw parent induction arguments types body lower upper step values continuation next Hp Hb Hk Hv E.
  unfold begin_loop in E;destruct (Nat.eqb (List.length arguments) (List.length types) && Nat.eqb (List.length (resume_results parent)) (List.length types));[|discriminate].
  destruct (scalar_arguments_check iw [Index;Index;Index] [lower;upper;step] && runtime_arguments_check iw types values);[|discriminate].
  destruct lower,upper,step;try discriminate;destruct (0 <? signed_bits iw Index bits1)%Z;[|discriminate].
  eapply root_enter_loop_views;eassumption.
Qed.
Lemma root_begin_branch_views : forall P iw parent types yes no condition env continuation next,
  root_resume_views P parent -> root_fixed_views_region yes=true -> root_fixed_views_region no=true -> root_environment_views P env -> root_continuation_views P continuation ->
  begin_branch iw parent types yes no condition env continuation=Returned next -> root_control_views P next.
Proof.
  intros P iw parent types yes no condition env continuation next Hp Hy Hn He Hk E.
  unfold begin_branch in E;destruct (scalar_arguments_check iw [Integer W1] [condition]);[|discriminate].
  destruct condition;[|discriminate];inversion E;subst;split.
  - destruct (bits =? 0)%Z;assumption.
  - split;[exact He|change (root_resume_views P parent /\ root_continuation_views P continuation);auto].
Qed.
Lemma runtime_load_views : forall P iw cfg ctx memory source args value,
  eval_runtime_memref_load iw cfg ctx memory source args=Returned value -> binding_views P value.
Proof.
  intros P iw cfg ctx memory source args value H;destruct value;try exact I.
  - exfalso;apply (proj1 (runtime_load_result_no_view _ _ _ _ _ _ _ view H));reflexivity.
  - exfalso;apply (proj2 (runtime_load_result_no_view _ _ _ _ _ _ _ view H) format);reflexivity.
Qed.
Lemma floating_result_views : forall P hw iw op args value,
  eval_floating_in hw iw op args=Returned value -> binding_views P value.
Proof.
  intros P hw iw op args value H;destruct value;try exact I.
  - exfalso;eapply eval_floating_in_no_memref;[exact H|reflexivity].
  - exfalso;eapply eval_floating_in_no_floating_memref;[exact H|reflexivity].
Qed.
Lemma root_fixed_views_primitive_environment : forall P iw cfg context fuel run instruction env memory local next_memory,
  primitive_instruction instruction=true -> root_fixed_views_instruction instruction=true -> root_environment_views P env ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,next_memory) -> root_environment_views P local.
Proof.
  intros P iw cfg context fuel run instruction env memory local next_memory Hprimitive Hfixed Henv E.
  destruct instruction;cbn [primitive_instruction] in Hprimitive;cbn [root_fixed_views_instruction] in Hfixed;try discriminate.
  all:unfold eval_instruction_in_context in E;
    destruct (check_execution_context iw context) as [[]|r| |r|r];cbn [bind_execution] in E;try discriminate.
  all:try (destruct context;[discriminate|]).
  all:repeat match type of E with
    | context [bind_execution ?outcome ?callback]=>let Eq:=fresh "Eoperation" in
        let payload:=fresh "payload" in let reason:=fresh "reason" in
        destruct outcome as [payload|reason| |reason|reason] eqn:Eq;cbn [bind_execution] in E;try discriminate
    end.
  all:inversion E;subst.
  all:try exact Henv.
  all:eapply root_bind_fresh_views;[exact Henv| |eassumption];try exact I.
  all: first [eapply runtime_load_views;eassumption | eapply floating_result_views;eassumption].
Qed.
Theorem root_step_thread_views : forall P iw cfg context control memory next next_memory,
  root_control_views P control -> step_thread iw cfg context control memory=Returned (next,next_memory) -> root_control_views P next.
Proof.
  intros P iw cfg context [expected types region env continuation|] memory next next_memory Hviews E.
  2:{ unfold step_thread in E;destruct (check_execution_context iw context) as [[]|r| |r|r];discriminate. }
  destruct Hviews as [Hr [He Hk]].
  destruct (check_execution_context iw context) as [[]|r| |r|r] eqn:Ec.
  2-5:unfold step_thread in E;rewrite Ec in E;discriminate.
  destruct region as [kind ids|instruction following].
  - unfold step_thread in E;rewrite Ec in E;cbn [bind_execution] in E.
    destruct (exit_eqb kind expected);[|discriminate].
    destruct (lookup_bindings env ids) as [values|r| |r|r] eqn:Ev;cbn [bind_execution] in E;try discriminate.
    destruct (runtime_arguments_check iw types values);[|discriminate].
    destruct (resume_continuation iw continuation values) as [active|r| |r|r] eqn:Er;cbn [bind_execution] in E;try discriminate.
    inversion E;subst;eapply root_resume_continuation_views;[exact Hk|eapply root_lookup_bindings_views;[exact He|exact Hr|exact Ev]|exact Er].
  - cbn [root_fixed_views_region] in Hr;apply Bool.andb_true_iff in Hr as [Hi Hfollowing].
    destruct (primitive_instruction instruction) eqn:Ep.
    + rewrite (step_thread_primitive_correspondence iw cfg context expected types instruction following env continuation memory 0 no_nested_runner Ep Ec) in E.
      destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[local after]|r| |r|r] eqn:Ei;cbn [bind_execution] in E;try discriminate.
      inversion E;subst;split;[exact Hfollowing|];split;[eapply root_fixed_views_primitive_environment;eassumption|exact Hk].
    + unfold step_thread in E;rewrite Ec in E;cbn [bind_execution] in E.
      destruct instruction;cbn [primitive_instruction] in Ep;try discriminate.
      * apply Bool.andb_true_iff in Hi as [Hy Hn].
        destruct (lookup_scalar env condition) as [value|r| |r|r];cbn [bind_execution] in E;try discriminate.
        destruct (begin_branch _ _ _ _ _ _ _ _) as [active|r| |r|r] eqn:Eb;cbn [bind_execution] in E;try discriminate.
        inversion E;subst;eapply root_begin_branch_views;[ |exact Hy|exact Hn|exact He|exact Hk|exact Eb].
        split;[exact Hfollowing|exact He].
      * apply Bool.andb_true_iff in Hi as [InitialSafe BodySafe].
        destruct (lookup_scalar env lower) as [lo|r| |r|r];cbn [bind_execution] in E;try discriminate.
        destruct (lookup_scalar env upper) as [hi|r| |r|r];cbn [bind_execution] in E;try discriminate.
        destruct (lookup_scalar env step) as [delta|r| |r|r];cbn [bind_execution] in E;try discriminate.
        destruct (lookup_bindings env initial) as [values|r| |r|r] eqn:Ev;cbn [bind_execution] in E;try discriminate.
        destruct (begin_loop _ _ _ _ _ _ _ _ _ _ _) as [active|r| |r|r] eqn:Eb;cbn [bind_execution] in E;try discriminate.
        inversion E;subst;eapply root_begin_loop_views;[ |exact BodySafe|exact Hk| |exact Eb].
        -- split;[exact Hfollowing|exact He].
        -- eapply root_lookup_bindings_views;eassumption.
Qed.
Theorem root_thread_execution_views : forall P iw cfg context control memory next next_memory,
  thread_execution iw cfg context control memory next next_memory -> root_control_views P control -> root_control_views P next.
Proof. intros P iw cfg context control memory next next_memory E;induction E;intros Hviews;[exact Hviews|apply IHE;eapply root_step_thread_views;eassumption]. Qed.

End Roots.
