(** * Replay completed scalar definitions with fresh SSA identities.
    Successful source execution supplies expression facts. Checked live
    aliases transfer operands and retain exact results, including poison. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import execution.IterationFootprints prefix.PurePrefix execution.StructuredBindingFrame execution.StructuredControlFrame memory.StoreScheduling execution.RegionComparison base.BoundedEnvironment prefix.PurePrefixCorrespondence.
Import ListNotations.

Record scalar_execution_fact := {
  replay_source_result:nat;
  replay_source_operation:scalar_operation;
  replay_source_operands:list nat
}.
Definition scalar_execution_models iw facts (env:runtime_environment) := forall fact,In fact facts ->
  exists args value,lookup_scalars env (replay_source_operands fact)=Returned args /\
    eval_scalar iw (replay_source_operation fact) args=Returned value /\
    env (replay_source_result fact)=Some (ScalarBinding value).
Definition live_scalar_aliases aliases (env:runtime_environment) := forall first second,In (first,second) aliases ->
  exists value,env first=Some (ScalarBinding value) /\ env second=Some (ScalarBinding value).
Definition live_scalar_equal_check aliases first second := Nat.eqb first second ||
  existsb (fun pair=>Nat.eqb first (fst pair) && Nat.eqb second (snd pair)) aliases.
Fixpoint live_scalar_operands_check aliases first second := match first,second with
  | [],[]=>true
  | a::rest,b::next=>live_scalar_equal_check aliases a b && live_scalar_operands_check aliases rest next
  | _,_=>false end.
Definition advance_scalar_execution_facts facts instruction := match instruction with
  | ScalarInstruction result operation operands=>
      {|replay_source_result:=result;replay_source_operation:=operation;replay_source_operands:=operands|}::facts
  | _=>facts end.
Theorem scalar_execution_models_empty : forall iw env,scalar_execution_models iw [] env.
Proof. intros iw env fact H;contradiction. Qed.
Theorem live_scalar_aliases_empty : forall env,live_scalar_aliases [] env.
Proof. intros env first second H;contradiction. Qed.
Theorem scalar_execution_models_frame : forall iw facts,environment_frame_property (scalar_execution_models iw facts).
Proof.
  intros iw facts before after Hframe Hfacts fact Hin.
  destruct (Hfacts fact Hin) as [args [value [Ha [Hv Hr]]]].
  exists args,value;split;[eapply existing_scalars_lookup;eassumption|];split;[exact Hv|eapply Hframe;exact Hr].
Qed.
Theorem live_scalar_aliases_frame : forall aliases,environment_frame_property (live_scalar_aliases aliases).
Proof.
  intros aliases before after Hframe Hfacts first second Hin.
  destruct (Hfacts first second Hin) as [value [Ha Hb]];exists value;split;eapply Hframe;eassumption.
Qed.
Theorem advance_scalar_execution_facts_sound : forall iw facts instruction cfg context fuel run env memory local final,
  scalar_execution_models iw facts env ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) ->
  scalar_execution_models iw (advance_scalar_execution_facts facts instruction) local.
Proof.
  intros iw facts instruction cfg context fuel run env memory local final Hfacts E.
  pose proof (structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ E) as Hframe.
  pose proof (scalar_execution_models_frame iw facts env local Hframe Hfacts) as Hlocal.
  destruct instruction;try exact Hlocal.
  unfold eval_instruction_in_context in E.
  destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
  destruct (lookup_scalars env operands) as [args|reason| |reason|reason] eqn:Ha;cbn [bind_execution] in E;try discriminate.
  destruct (eval_scalar iw operation args) as [value|reason| |reason|reason] eqn:Hv;cbn [bind_execution] in E;try discriminate.
  destruct (bind_fresh env result (ScalarBinding value)) as [next|reason| |reason|reason] eqn:Hb;cbn [bind_execution] in E;try discriminate.
  inversion E;subst next final.
  intros fact [Heq|Hin];[subst fact|apply Hlocal;exact Hin].
  exists args,value;split;[eapply existing_scalars_lookup;[exact Hframe|exact Ha]|];split;[exact Hv|].
  eapply bind_fresh_lookup;exact Hb.
Qed.
Theorem live_scalar_equal_check_sound : forall aliases first second env,
  live_scalar_equal_check aliases first second=true -> live_scalar_aliases aliases env -> env first=env second.
Proof.
  intros aliases first second env H Henv;apply Bool.orb_true_iff in H as [H|H].
  - apply Nat.eqb_eq in H;subst;reflexivity.
  - apply existsb_exists in H as [[a b] [Hin Hab]].
    apply Bool.andb_true_iff in Hab as [Ha Hb];cbn in Ha,Hb;apply Nat.eqb_eq in Ha;apply Nat.eqb_eq in Hb;subst.
    destruct (Henv _ _ Hin) as [value [-> ->]];reflexivity.
Qed.
Theorem live_scalar_operands_check_sound : forall first second aliases env,
  live_scalar_operands_check aliases first second=true -> live_scalar_aliases aliases env ->
  lookup_scalars env first=lookup_scalars env second.
Proof.
  induction first as [|id rest IH];intros [|other next] aliases env H Henv;cbn [live_scalar_operands_check] in H;try discriminate;[reflexivity|].
  apply Bool.andb_true_iff in H as [Hhead Htail];cbn [lookup_scalars].
  rewrite (live_scalar_equal_check_sound _ _ _ _ Hhead Henv),(IH _ _ _ Htail Henv);reflexivity.
Qed.
Fixpoint find_scalar_replay facts aliases operation operands := match facts with
  | []=>None
  | fact::rest=>if scalar_operation_eqb (replay_source_operation fact) operation &&
      live_scalar_operands_check aliases (replay_source_operands fact) operands
    then Some (replay_source_result fact) else find_scalar_replay rest aliases operation operands end.
Theorem find_scalar_replay_sound : forall facts aliases operation operands result iw env,
  find_scalar_replay facts aliases operation operands=Some result -> scalar_execution_models iw facts env ->
  live_scalar_aliases aliases env -> exists args value,lookup_scalars env operands=Returned args /\
    eval_scalar iw operation args=Returned value /\ env result=Some (ScalarBinding value).
Proof.
  induction facts as [|fact rest IH];intros aliases operation operands result iw env H Hfacts Halias;[discriminate|].
  cbn [find_scalar_replay] in H;destruct (scalar_operation_eqb (replay_source_operation fact) operation &&
    live_scalar_operands_check aliases (replay_source_operands fact) operands) eqn:Hmatch.
  - inversion H;subst;apply Bool.andb_true_iff in Hmatch as [Hop Hargs];apply scalar_operation_eqb_spec in Hop.
    destruct (Hfacts fact ltac:(left;reflexivity)) as [args [value [Ha [Hv Hr]]]].
    exists args,value;split;[rewrite <-(live_scalar_operands_check_sound _ _ _ _ Hargs Halias);exact Ha|].
    split;[rewrite <-Hop;exact Hv|exact Hr].
  - eapply IH;[exact H|intros f Hin;apply Hfacts;right;exact Hin|exact Halias].
Qed.

Definition replay_scalar_result instruction := match instruction with ScalarInstruction result _ _=>result | _=>0%nat end.
Definition replay_result_ids prefix := map replay_scalar_result prefix.
Fixpoint scalar_replay_prefix_check bound facts aliases prefix := match prefix with
  | []=>Some aliases
  | ScalarInstruction result operation operands::rest=>if Nat.leb bound result then
      match find_scalar_replay facts aliases operation operands with
      | Some original=>scalar_replay_prefix_check bound facts ((original,result)::aliases) rest
      | None=>None end else None
  | _=>None end.
Theorem scalar_replay_prefix_pure : forall prefix bound facts aliases final,
  scalar_replay_prefix_check bound facts aliases prefix=Some final -> forallb pure_prefix_instruction prefix=true.
Proof.
  induction prefix as [|instruction rest IH];intros bound facts aliases final H;[reflexivity|].
  destruct instruction;cbn [scalar_replay_prefix_check] in H;try discriminate.
  destruct (Nat.leb bound result);[|discriminate];destruct (find_scalar_replay facts aliases operation operands) as [original|];[|discriminate].
  cbn [forallb pure_prefix_instruction];eapply IH;exact H.
Qed.
Theorem scalar_replay_prefix_fresh : forall prefix bound facts aliases final,
  scalar_replay_prefix_check bound facts aliases prefix=Some final -> forallb (fresh_pure_instructionb bound) prefix=true.
Proof.
  induction prefix as [|instruction rest IH];intros bound facts aliases final H;[reflexivity|].
  destruct instruction;cbn [scalar_replay_prefix_check] in H;try discriminate.
  destruct (Nat.leb bound result) eqn:Hr;[|discriminate];destruct (find_scalar_replay facts aliases operation operands) as [original|];[|discriminate].
  cbn [forallb fresh_pure_instructionb pure_instruction_result];rewrite Hr;cbn; eapply IH;exact H.
Qed.
Theorem scalar_replay_prefix_complete : forall prefix bound facts aliases final iw context env,
  scalar_replay_prefix_check bound facts aliases prefix=Some final ->
  NoDup (replay_result_ids prefix) -> (forall id,In id (replay_result_ids prefix) -> env id=None) ->
  check_execution_context iw context=Returned tt -> scalar_execution_models iw facts env -> live_scalar_aliases aliases env ->
  exists after,eval_pure_prefix iw context prefix env=Returned after /\
    scalar_execution_models iw facts after /\ live_scalar_aliases final after /\ environments_agree_below bound env after.
Proof.
  induction prefix as [|instruction rest IH];intros bound facts aliases final iw context env H Hunique Hunbound Hcontext Hfacts Halias.
  - cbn [scalar_replay_prefix_check] in H;inversion H;subst final;exists env;repeat split;try assumption;apply environments_agree_below_refl.
  - destruct instruction;cbn [scalar_replay_prefix_check] in H;try discriminate.
    destruct (Nat.leb bound result) eqn:Hresult;[|discriminate].
    destruct (find_scalar_replay facts aliases operation operands) as [original|] eqn:Hfind;[|discriminate].
    destruct (find_scalar_replay_sound _ _ _ _ _ _ _ Hfind Hfacts Halias) as [args [value [Ha [Hv Hr]]]].
    cbn [replay_result_ids map replay_scalar_result] in Hunique;inversion Hunique as [|? ? Houtside Hrest];subst.
    assert (Efresh:env result=None) by (apply Hunbound;left;reflexivity).
    set (local:=fun id=>if Nat.eqb id result then Some (ScalarBinding value) else env id).
    assert (Ebind:bind_fresh env result (ScalarBinding value)=Returned local) by (unfold bind_fresh;rewrite Efresh;reflexivity).
    assert (Ehead:eval_pure_instruction iw context (ScalarInstruction result operation operands) env=Returned local).
    { unfold eval_pure_instruction;rewrite Hcontext;cbn [bind_execution];rewrite Ha;cbn [bind_execution];rewrite Hv;cbn [bind_execution];exact Ebind. }
    pose proof (pure_instruction_preserves_existing _ _ _ _ _ Ehead) as Hframe.
    assert (Haliases:live_scalar_aliases ((original,result)::aliases) local).
    { intros a b [Heq|Hin].
      - inversion Heq;subst;exists value;split;[eapply Hframe;exact Hr|eapply bind_fresh_lookup;exact Ebind].
      - eapply live_scalar_aliases_frame;[exact Hframe|exact Halias|exact Hin]. }
    destruct (IH bound facts ((original,result)::aliases) final iw context local H Hrest
      ltac:(intros id Hin;rewrite (bind_fresh_frame _ _ _ _ _ Ebind);[apply Hunbound;right;exact Hin|intros Heq;subst;contradiction])
      Hcontext (scalar_execution_models_frame _ _ _ _ Hframe Hfacts) Haliases)
      as [after [Eafter [Hafter [Hfinal Hagree]]]].
    exists after;split;[cbn [eval_pure_prefix];rewrite Ehead;cbn [bind_execution];exact Eafter|].
    split;[exact Hafter|];split;[exact Hfinal|].
    eapply environments_agree_below_trans;[eapply fresh_binding_preserves_below;[apply Nat.leb_le;exact Hresult|exact Ebind]|exact Hagree].
Qed.

Fixpoint scalar_prefix_execution_facts facts prefix := match prefix with
  | []=>facts
  | instruction::rest=>scalar_prefix_execution_facts (advance_scalar_execution_facts facts instruction) rest end.
Theorem advance_pure_scalar_execution_facts_sound : forall iw facts instruction context env local,
  scalar_execution_models iw facts env -> eval_pure_instruction iw context instruction env=Returned local ->
  scalar_execution_models iw (advance_scalar_execution_facts facts instruction) local.
Proof.
  intros iw facts instruction context env local Hfacts E.
  pose proof (pure_instruction_preserves_existing _ _ _ _ _ E) as Hframe.
  pose proof (scalar_execution_models_frame iw facts env local Hframe Hfacts) as Hlocal.
  destruct instruction;try exact Hlocal.
  unfold eval_pure_instruction in E.
  destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
  destruct (lookup_scalars env operands) as [args|reason| |reason|reason] eqn:Ha;cbn [bind_execution] in E;try discriminate.
  destruct (eval_scalar iw operation args) as [value|reason| |reason|reason] eqn:Hv;cbn [bind_execution] in E;try discriminate.
  intros fact [Heq|Hin];[subst fact|apply Hlocal;exact Hin].
  exists args,value;split;[eapply existing_scalars_lookup;[exact Hframe|exact Ha]|];split;[exact Hv|].
  eapply bind_fresh_lookup;exact E.
Qed.
Theorem scalar_prefix_execution_facts_sound : forall prefix facts iw context env local,
  scalar_execution_models iw facts env -> eval_pure_prefix iw context prefix env=Returned local ->
  scalar_execution_models iw (scalar_prefix_execution_facts facts prefix) local.
Proof.
  induction prefix as [|instruction rest IH];intros facts iw context env local Hfacts E;cbn [eval_pure_prefix] in E.
  - inversion E;subst;exact Hfacts.
  - destruct (eval_pure_instruction iw context instruction env) as [middle|reason| |reason|reason] eqn:Ehead;
      cbn [bind_execution] in E;try discriminate.
    eapply IH;[eapply advance_pure_scalar_execution_facts_sound;[exact Hfacts|exact Ehead]|exact E].
Qed.

Fixpoint replay_id_uniqueb ids := match ids with
  | []=>true
  | id::rest=>negb (existsb (Nat.eqb id) rest) && replay_id_uniqueb rest end.
Theorem replay_id_uniqueb_spec : forall ids,replay_id_uniqueb ids=true <-> NoDup ids.
Proof.
  induction ids as [|id rest IH];cbn [replay_id_uniqueb].
  - split;intros;[constructor|reflexivity].
  - split.
    + intros H;apply Bool.andb_true_iff in H as [Hhead Htail];apply Bool.negb_true_iff in Hhead.
      constructor;[|apply IH;exact Htail].
      intros Hin;assert (E:existsb (Nat.eqb id) rest=true).
      { apply existsb_exists;exists id;split;[exact Hin|apply Nat.eqb_refl]. }
      rewrite Hhead in E;discriminate.
    + intros H;inversion H;subst;apply Bool.andb_true_iff;split;[|apply IH;assumption].
      apply Bool.negb_true_iff;destruct (existsb (Nat.eqb id) rest) eqn:E;[|reflexivity].
      apply existsb_exists in E as [other [Hin Heq]];apply Nat.eqb_eq in Heq;subst;contradiction.
Qed.
Definition scalar_replay_ids_uniqueb prefix := replay_id_uniqueb (replay_result_ids prefix).
Theorem scalar_replay_ids_uniqueb_spec : forall prefix,
  scalar_replay_ids_uniqueb prefix=true <-> NoDup (replay_result_ids prefix).
Proof. intros;apply replay_id_uniqueb_spec. Qed.
