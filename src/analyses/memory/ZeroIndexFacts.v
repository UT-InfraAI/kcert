(** * Live source facts for exact index addition by zero.
    Successful source instructions establish each fact. Alias facts retain
    poison values, and fresh SSA bindings preserve inherited facts. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import execution.IterationFootprints execution.StructuredBindingFrame execution.StructuredControlFrame execution.RegionComparison.
Import ListNotations.

Record zero_index_facts := { zero_index_ids:list nat; zero_index_aliases:list (nat*nat) }.
Definition empty_zero_index_facts := {|zero_index_ids:=[];zero_index_aliases:=[]|}.
Definition zero_index_models iw facts (env:runtime_environment) :=
  (forall id,In id (zero_index_ids facts) -> env id=Some (ScalarBinding (make_bits iw Index 0))) /\
  (forall result base,In (result,base) (zero_index_aliases facts) -> exists value,
    env result=Some (ScalarBinding value) /\ env base=Some (ScalarBinding value)).
Definition zero_index_constant : scalar_operation :=
  {|scalar_instruction:=Constant 0;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}.
Definition zero_index_add properties : scalar_operation :=
  {|scalar_instruction:=Binary Add;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=properties|}.
Definition zero_index_add_check operation :=
  scalar_operation_eqb operation (zero_index_add []) ||
    scalar_operation_eqb operation (zero_index_add [OverflowFlags false false]).
Definition zero_index_member id ids := existsb (Nat.eqb id) ids.
Definition advance_zero_index_facts facts instruction := match instruction with
  | ScalarInstruction result operation []=>
      if scalar_operation_eqb operation zero_index_constant then
        {|zero_index_ids:=result::zero_index_ids facts;zero_index_aliases:=zero_index_aliases facts|} else facts
  | ScalarInstruction result operation [base;zero]=>
      if zero_index_add_check operation && zero_index_member zero (zero_index_ids facts) then
        {|zero_index_ids:=zero_index_ids facts;zero_index_aliases:=(result,base)::zero_index_aliases facts|} else facts
  | _=>facts end.

Theorem empty_zero_index_models : forall iw env,zero_index_models iw empty_zero_index_facts env.
Proof. intros;split;intros;contradiction. Qed.
Theorem zero_index_models_frame : forall iw facts,environment_frame_property (zero_index_models iw facts).
Proof.
  intros iw facts before after Hframe [Hz Ha];split.
  - intros;eapply Hframe;eapply Hz;exact H.
  - intros result base Hin;destruct (Ha _ _ Hin) as [value [Hr Hb]].
    exists value;split;eapply Hframe;eassumption.
Qed.
Theorem zero_index_member_sound : forall id ids,zero_index_member id ids=true -> In id ids.
Proof.
  intros id ids H;apply existsb_exists in H as [other [Hin Heq]].
  apply Nat.eqb_eq in Heq;subst;exact Hin.
Qed.
Theorem zero_index_add_check_sound : forall operation,zero_index_add_check operation=true ->
  exists properties,operation=zero_index_add properties.
Proof.
  intros operation H;apply Bool.orb_true_iff in H as [H|H];apply scalar_operation_eqb_spec in H;
    [exists []|exists [OverflowFlags false false]];exact H.
Qed.
Lemma zero_index_scalar_result : forall iw cfg context fuel run result operation operands env memory local final,
  eval_instruction_in_context iw cfg context fuel run (ScalarInstruction result operation operands) env memory=Returned (local,final) ->
  exists args value,lookup_scalars env operands=Returned args /\ eval_scalar iw operation args=Returned value /\
    local result=Some (ScalarBinding value).
Proof.
  intros;unfold eval_instruction_in_context in H.
  destruct (check_execution_context _ _) as [[]|reason| |reason|reason];cbn [bind_execution] in H;try discriminate.
  destruct (lookup_scalars _ _) as [args|reason| |reason|reason] eqn:Ha;cbn [bind_execution] in H;try discriminate.
  destruct (eval_scalar _ _ _) as [value|reason| |reason|reason] eqn:Hv;cbn [bind_execution] in H;try discriminate.
  destruct (bind_fresh _ _ _) as [next|reason| |reason|reason] eqn:Hb;cbn [bind_execution] in H;try discriminate.
  inversion H;subst;exists args,value;split;[reflexivity|];split;[exact Hv|].
  eapply bind_fresh_lookup;exact Hb.
Qed.
Lemma zero_index_constant_value : forall iw value,
  eval_scalar iw zero_index_constant []=Returned value -> value=make_bits iw Index 0.
Proof.
  intros iw value H;unfold eval_scalar in H.
  destruct (validate_scalar_operation _ _);[|discriminate].
  cbn [zero_index_constant scalar_arguments_check eval_scalar_payload bind_execution pack_scalar] in H.
  inversion H;reflexivity.
Qed.
Lemma zero_index_add_value : forall iw properties first value,
  eval_scalar iw (zero_index_add properties) [first;make_bits iw Index 0]=Returned value -> value=first.
Proof.
  intros iw properties first value H.
  pose proof (eval_scalar_requires_checked_inputs _ _ _ _ H) as [_ Hargs].
  inversion Hargs as [|t a ts rest Hfirst Hrest];subst.
  destruct Hfirst as [Htype Hwf];cbn in Htype.
  unfold eval_scalar in H;destruct (validate_scalar_operation _ _);[|discriminate].
  destruct (scalar_arguments_check _ _ _);[|discriminate].
  assert (Hz:make_bits iw Index 0=Bits Index 0).
  { unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
    split;[apply Z.le_refl|apply scalar_modulus_positive]. }
  rewrite Hz in H;destruct first as [ty bits|ty];cbn in Htype;subst ty.
  - change (Returned (make_bits iw Index (bits+0))=Returned value) in H.
    rewrite Z.add_0_r in H;unfold make_bits in H;rewrite (normalize_bits_small _ _ _ Hwf) in H.
    inversion H;reflexivity.
  - change (Returned (Poison Index)=Returned value) in H.
    inversion H;reflexivity.
Qed.
Theorem advance_zero_index_facts_sound : forall iw facts instruction cfg context fuel run env memory local final,
  zero_index_models iw facts env ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) ->
  zero_index_models iw (advance_zero_index_facts facts instruction) local.
Proof.
  intros iw facts instruction cfg context fuel run env memory local final Henv E.
  pose proof (structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ E) as Hframe.
  pose proof (zero_index_models_frame iw facts _ _ Hframe Henv) as Hlocal.
  destruct instruction;try exact Hlocal.
  destruct operands as [|base [|zero [|third rest]]];try exact Hlocal.
  - cbn [advance_zero_index_facts];destruct (scalar_operation_eqb operation zero_index_constant) eqn:Ho;[|exact Hlocal].
    apply scalar_operation_eqb_spec in Ho;subst operation.
    destruct (zero_index_scalar_result _ _ _ _ _ _ _ _ _ _ _ _ E) as [args [value [Ha [Hv Hr]]]].
    cbn [lookup_scalars] in Ha;inversion Ha;subst args.
    apply zero_index_constant_value in Hv;subst value.
    destruct Hlocal as [Hz Halias];split;cbn;intros.
    + destruct H as [<-|Hin];[exact Hr|apply Hz;exact Hin].
    + eapply Halias;exact H.
  - cbn [advance_zero_index_facts];destruct (zero_index_add_check operation && zero_index_member zero (zero_index_ids facts)) eqn:Ho;[|exact Hlocal].
    apply Bool.andb_true_iff in Ho as [Hop Hz].
    apply zero_index_add_check_sound in Hop as [properties ->].
    pose proof (proj1 Henv _ (zero_index_member_sound _ _ Hz)) as Hzero.
    destruct (zero_index_scalar_result _ _ _ _ _ _ _ _ _ _ _ _ E) as [args [value [Ha [Hv Hr]]]].
    cbn [lookup_scalars] in Ha;rewrite Hzero in Ha.
    destruct (env base) as [[first|view|floating|format view]|] eqn:Hbase;cbn [lookup_scalars bind_execution] in Ha;try discriminate.
    inversion Ha;subst args;apply zero_index_add_value in Hv;subst value.
    destruct Hlocal as [Hzero_local Halias];split;cbn;intros.
    + apply Hzero_local;exact H.
    + destruct H as [Heq|Hin].
      * inversion Heq;subst;exists first;split;[exact Hr|eapply Hframe;exact Hbase].
      * eapply Halias;exact Hin.
Qed.

Definition zero_index_equal_check facts first second := Nat.eqb first second ||
  existsb (fun pair=>Nat.eqb first (fst pair) && Nat.eqb second (snd pair)) (zero_index_aliases facts).
Theorem zero_index_equal_check_sound : forall facts first second iw env,
  zero_index_equal_check facts first second=true -> zero_index_models iw facts env -> env first=env second.
Proof.
  intros facts first second iw env H [_ Halias];apply Bool.orb_true_iff in H as [H|H].
  - apply Nat.eqb_eq in H;subst;reflexivity.
  - apply existsb_exists in H as [[result base] [Hin Hpair]].
    apply Bool.andb_true_iff in Hpair as [Hr Hb];cbn in Hr,Hb;apply Nat.eqb_eq in Hr;apply Nat.eqb_eq in Hb;subst.
    destruct (Halias _ _ Hin) as [value [-> ->]];reflexivity.
Qed.
Definition zero_index_memory_check facts first second := match first,second with
  | LoadInstruction result view [index],LoadInstruction other_result other_view [other]=>
      Nat.eqb result other_result && Nat.eqb view other_view && zero_index_equal_check facts index other
  | StoreInstruction view value [index],StoreInstruction other_view other_value [other]=>
      Nat.eqb view other_view && Nat.eqb value other_value && zero_index_equal_check facts index other
  | _,_=>false end.
Theorem zero_index_memory_check_sound : forall facts first second iw env cfg context fuel run memory,
  zero_index_memory_check facts first second=true -> zero_index_models iw facts env ->
  eval_instruction_in_context iw cfg context fuel run first env memory=
    eval_instruction_in_context iw cfg context fuel run second env memory.
Proof.
  intros facts first second iw env cfg context fuel run memory H Henv.
  destruct first;destruct second;cbn [zero_index_memory_check] in H;try discriminate;
    destruct indices as [|index [|extra rest]];try discriminate;
    destruct indices0 as [|other [|extra rest]];try discriminate;
    apply Bool.andb_true_iff in H as [Hp Hi];apply Bool.andb_true_iff in Hp as [Ha Hb];
    apply Nat.eqb_eq in Ha;apply Nat.eqb_eq in Hb;subst;
    unfold eval_instruction_in_context;cbn [lookup_scalars];
    rewrite (zero_index_equal_check_sound _ _ _ _ _ Hi Henv);reflexivity.
Qed.
