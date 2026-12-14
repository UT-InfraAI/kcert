(** * Composable admission under an execution-context premise.
    A scope can bind GPU identities to a launch. Instructions, sequences, and
    nested loops compose through the same total-execution certificate. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  StructuredIR SequenceAdmission LoopTotality.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import memory.RankOneAccess admission.LoopAdmission admission.ProgramAdmission admission.MappedLoopAdmission admission.LaunchAdmission admission.AdmissionCertificate.
Import ListNotations.
Open Scope Z_scope.

Record contextual_region_admission iw (scope:thread_execution_context->Prop) expected facts region := {
  contextual_region_budget:N;
  contextual_region_total:forall cfg context base env memory fuel,
    scope context -> check_execution_context iw context=Returned tt ->
    admission_environment_models iw cfg (execution_access_context context) base facts env ->
    memory_initialized_extension base memory -> (N.to_nat contextual_region_budget<=fuel)%nat ->
    exists final,eval_region_in_context fuel iw cfg context expected [] region env memory=Returned ([],final) /\
      memory_initialized_extension base final;
}.
Record contextual_instruction_admission iw (scope:thread_execution_context->Prop) facts instruction := {
  contextual_instruction_budget:N;
  contextual_instruction_next:admission_facts;
  contextual_instruction_total:forall cfg context base env memory fuel,
    scope context -> check_execution_context iw context=Returned tt ->
    admission_environment_models iw cfg (execution_access_context context) base facts env ->
    memory_initialized_extension base memory -> (N.to_nat contextual_instruction_budget<=fuel)%nat ->
    exists local final,eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      instruction env memory=Returned (local,final) /\
      admission_environment_models iw cfg (execution_access_context context) base contextual_instruction_next local /\
      memory_initialized_extension base final;
}.
Definition lift_instruction_admission iw scope facts instruction (checked:instruction_admission iw facts instruction) :
  contextual_instruction_admission iw scope facts instruction.
Proof.
  refine {|contextual_instruction_budget:=instruction_admission_budget _ _ _ checked;
    contextual_instruction_next:=instruction_admission_next _ _ _ checked|}.
  intros;eapply instruction_admission_total;eassumption.
Defined.
Definition contextual_empty_region iw scope expected facts kind (E:exit_eqb kind expected=true) :
  contextual_region_admission iw scope expected facts (RegionEnd kind []).
Proof.
  refine {|contextual_region_budget:=1%N|}.
  intros cfg context base env memory fuel Hscope Hcontext Henv Hmemory Hfuel.
  destruct fuel;[cbn in Hfuel;lia|].
  exists memory;split;[|exact Hmemory].
  cbn [eval_region_in_context];rewrite Hcontext;cbn [bind_execution];rewrite E;reflexivity.
Defined.
Definition contextual_sequence iw scope expected facts instruction following
  (first:contextual_instruction_admission iw scope facts instruction)
  (rest:contextual_region_admission iw scope expected (contextual_instruction_next _ _ _ _ first) following) :
  contextual_region_admission iw scope expected facts (RegionDo instruction following).
Proof.
  refine {|contextual_region_budget:=N.succ (N.max (contextual_instruction_budget _ _ _ _ first)
    (contextual_region_budget _ _ _ _ _ rest))|}.
  intros cfg context base env memory fuel Hscope Hcontext Henv Hmemory Hfuel.
  rewrite N2Nat.inj_succ,N2Nat.inj_max in Hfuel;destruct fuel;[lia|].
  destruct (contextual_instruction_total _ _ _ _ first cfg context base env memory fuel Hscope Hcontext Henv Hmemory
    ltac:(pose proof (Nat.le_max_l (N.to_nat (contextual_instruction_budget _ _ _ _ first))
      (N.to_nat (contextual_region_budget _ _ _ _ _ rest)));lia)) as [local [state [Estep [Hlocal Hstate]]]].
  destruct (contextual_region_total _ _ _ _ _ rest cfg context base local state fuel Hscope Hcontext Hlocal Hstate
    ltac:(pose proof (Nat.le_max_r (N.to_nat (contextual_instruction_budget _ _ _ _ first))
      (N.to_nat (contextual_region_budget _ _ _ _ _ rest)));lia)) as [final [Efinal Hfinal]].
  exists final;split;[|exact Hfinal].
  cbn [eval_region_in_context];rewrite Hcontext;cbn [bind_execution];rewrite Estep;cbn [bind_execution];exact Efinal.
Defined.

Theorem contextual_loop_iteration_total : forall iw scope cfg context base facts env memory induction body geometry index fuel localfacts
  (checked:contextual_region_admission iw scope YieldExit localfacts body),
  scope context -> check_execution_context iw context=Returned tt ->
  admission_bind facts induction (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))=Some localfacts ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory -> geometry_lower geometry<=index<geometry_upper_bound geometry ->
  0<=index<scalar_half iw Index -> (N.to_nat (contextual_region_budget _ _ _ _ _ checked)<=fuel)%nat ->
  exists final,
    bind_execution (bind_runtime_values env [induction] [ScalarBinding (make_bits iw Index index)])
      (fun local=>eval_region_in_context fuel iw cfg context YieldExit [] body local memory)=Returned ([],final) /\
    memory_initialized_extension base final.
Proof.
  intros iw scope cfg context base facts env memory induction body geometry index fuel localfacts checked
    Hscope Hcontext Ebindfacts Henv Hmemory Hbounds Hindex Hfuel.
  assert (Hindexvalid:value_well_formed iw (Bits Index index)).
  { unfold value_well_formed;pose proof (index_half_modulus iw);lia. }
  assert (Hvalue:admission_binding_models iw cfg (execution_access_context context) base
    (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))
    (ScalarBinding (make_bits iw Index index))).
  { exists index;unfold make_bits;rewrite (normalize_bits_small _ _ _ Hindexvalid);auto. }
  destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Ebindfacts Henv Hvalue) as [local [Ebind Hlocal]].
  destruct (contextual_region_total _ _ _ _ _ checked cfg context base local memory fuel
    Hscope Hcontext Hlocal Hmemory Hfuel) as [final [Efinal Hfinal]].
  exists final;split;[|exact Hfinal].
  cbn [bind_runtime_values];rewrite Ebind;cbn [bind_execution];exact Efinal.
Qed.
Definition contextual_bounded_loop iw scope facts lower upper step induction body geometry localfacts
  (Hgeometry:check_mapped_loop_geometry iw facts lower upper step geometry=true)
  (Ebindfacts:admission_bind facts induction
    (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))=Some localfacts)
  (checked:contextual_region_admission iw scope YieldExit localfacts body) :
  contextual_instruction_admission iw scope facts (ForInstruction lower upper step induction [] [] [] [] body).
Proof.
  refine {|contextual_instruction_budget:=N.max (contextual_region_budget _ _ _ _ _ checked)
    (Z.to_N (Z.max 0 (geometry_upper_bound geometry-geometry_lower geometry)));
    contextual_instruction_next:=facts|}.
  intros cfg context base env memory fuel Hscope Hcontext Henv Hmemory Hfuel.
  rewrite N2Nat.inj_max,Z_N_nat in Hfuel.
  assert (Hbodyfuel:(N.to_nat (contextual_region_budget _ _ _ _ _ checked)<=fuel)%nat).
  { pose proof (Nat.le_max_l (N.to_nat (contextual_region_budget _ _ _ _ _ checked))
      (Z.to_nat (Z.max 0 (geometry_upper_bound geometry-geometry_lower geometry))));lia. }
  assert (Hloopfuel:(loop_budget (geometry_lower geometry) (geometry_upper_bound geometry)<=fuel)%nat).
  { unfold loop_budget;pose proof (Nat.le_max_r (N.to_nat (contextual_region_budget _ _ _ _ _ checked))
      (Z.to_nat (Z.max 0 (geometry_upper_bound geometry-geometry_lower geometry))));lia. }
  destruct (checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeometry Henv)
    as [actual_lower [actual_upper [Elower [Eupper [Estep [Hlowerbits [Hupperbits [Hstepbits [Hlower [Hlowerbound [Hupper [Hstep Hlast]]]]]]]]]]]].
  pose (runner:=admitted_loop_runner iw cfg context fuel env induction body).
  pose (invariant:=fun (values:list runtime_binding) (state:byte_memory)=>values=[] /\ memory_initialized_extension base state).
  assert (Hiteration:forall current carried state,
    geometry_lower geometry<=current<actual_upper -> runtime_arguments_check iw [] carried=true -> invariant carried state ->
    exists next final,runner current carried state=Returned (next,final) /\ runtime_arguments_check iw [] next=true /\ invariant next final).
  { intros current carried state Hcurrent Htypes [Ecarried Hstate];subst carried.
    destruct (contextual_loop_iteration_total iw scope cfg context base facts env state induction body geometry current fuel localfacts checked
      Hscope Hcontext Ebindfacts Henv Hstate ltac:(lia) ltac:(lia) Hbodyfuel) as [final [Efinal Hfinal]].
    exists [],final;split;[exact Efinal|];split;[reflexivity|split;[reflexivity|exact Hfinal]]. }
  assert (Hbudget:(loop_budget actual_lower actual_upper<=fuel)%nat) by (unfold loop_budget in *;lia).
  pose proof (index_half_modulus iw) as Hwidth.
  destruct (run_typed_for_total runtime_binding fuel iw (runtime_arguments_check iw []) runner invariant
    (geometry_lower geometry) actual_upper (geometry_step geometry) actual_lower [] memory
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hbudget eq_refl ltac:(split;[reflexivity|exact Hmemory]) Hiteration)
    as [out [final [Erun [Htypes [Eout Hfinal]]]]];subst out.
  exists env,final;split;[|split;[exact Henv|exact Hfinal]].
  unfold eval_instruction_in_context;rewrite Hcontext;cbn [bind_execution];unfold lookup_scalar;rewrite Elower;
    cbn [bind_execution];rewrite Eupper;cbn [bind_execution];rewrite Estep;cbn [bind_execution lookup_bindings].
  unfold eval_runtime_for,eval_typed_for.
  assert (Harguments:scalar_arguments_check iw [Index;Index;Index]
    [Bits Index actual_lower;Bits Index actual_upper;Bits Index (geometry_step geometry)]=true).
  { cbn [scalar_arguments_check value_type];rewrite (proj2 (scalar_type_eqb_spec _ _) eq_refl),
      (proj2 (value_wfb_spec _ _) Hlowerbits),(proj2 (value_wfb_spec _ _) Hupperbits),
      (proj2 (value_wfb_spec _ _) Hstepbits);reflexivity. }
  rewrite Harguments;cbn [runtime_arguments_check andb].
  rewrite (signed_nonnegative_index iw actual_lower ltac:(lia)),(signed_nonnegative_index iw actual_upper ltac:(lia)),
    (signed_nonnegative_index iw (geometry_step geometry) ltac:(lia)),(proj2 (Z.ltb_lt 0 (geometry_step geometry)) ltac:(lia)).
  change (bind_instruction_results env [] (run_typed_for fuel iw (runtime_arguments_check iw []) runner
    actual_lower actual_upper (geometry_step geometry) [] memory)=Returned (env,final)).
  rewrite Erun;reflexivity.
Defined.

Definition launch_context_scope shape context :=
  exists limits physical,context=PhysicalContext limits physical /\ context_launch physical=shape.
Definition certify_contextual_launch_instruction iw shape facts instruction :
  option (contextual_instruction_admission iw (launch_context_scope shape) facts instruction).
Proof.
  destruct (check_launch_admission_instruction iw shape facts (canonical_index_instruction instruction)) as [next|] eqn:E;
    [|exact None].
  refine (Some {|contextual_instruction_budget:=0%N;contextual_instruction_next:=next|}).
  intros cfg context base env memory fuel [limits [physical [-> Hshape]]] Hcontext Henv Hmemory Hfuel.
  destruct (launch_admission_instruction_total iw cfg limits physical shape fuel
    (eval_region_in_context fuel iw cfg (PhysicalContext limits physical)) base facts env memory
    (canonical_index_instruction instruction) next Hcontext Hshape E Henv Hmemory)
    as [local [final [Estep [Hlocal Hfinal]]]].
  rewrite canonical_index_instruction_execution in Estep;exists local,final;auto.
Defined.
Fixpoint certify_contextual_region iw scope
  (instruction_checker:forall facts instruction,option (contextual_instruction_admission iw scope facts instruction))
  expected facts region {struct region} : option (contextual_region_admission iw scope expected facts region).
Proof.
  destruct region as [kind ids|instruction following].
  - destruct ids;[|exact None];destruct (exit_eqb kind expected) eqn:E;[|exact None].
    exact (Some (contextual_empty_region iw scope expected facts kind E)).
  - destruct instruction as [result operation operands|result view indices|view value indices|
      result view dimension|result source ty|result source offsets sizes steps ty|
      result operation operands|operation operands|condition results types yes no|
      lower upper step induction arguments initial results types body|result operation operands|name].
    all:try (match goal with
      | |- option (contextual_region_admission _ _ _ _ (RegionDo ?node _))=>
        lazymatch node with
        | ForInstruction _ _ _ _ _ _ _ _ _=>fail
        | _=>destruct (instruction_checker facts node) as [first|];[|exact None];
          destruct (certify_contextual_region iw scope instruction_checker expected (contextual_instruction_next _ _ _ _ first) following)
            as [rest|];[|exact None];exact (Some (contextual_sequence iw scope expected facts node following first rest))
        end
      end).
    destruct arguments;[|exact None];destruct initial;[|exact None];
    destruct results;[|exact None];destruct types;[|exact None].
    destruct (derive_loop_geometry facts lower upper step) as [geometry|] eqn:Egeometry;[|exact None].
    destruct (check_mapped_loop_geometry iw facts lower upper step geometry) eqn:Hgeometry;[|exact None].
    destruct (admission_bind facts induction (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry)))
      as [local|] eqn:Ebind;[|exact None].
    destruct (certify_contextual_region iw scope instruction_checker YieldExit local body) as [checked|];[|exact None].
    pose (first:=contextual_bounded_loop iw scope facts lower upper step induction body geometry local Hgeometry Ebind checked).
    destruct (certify_contextual_region iw scope instruction_checker expected facts following) as [rest|];[|exact None].
    exact (Some (contextual_sequence iw scope expected facts _ following first rest)).
Defined.

Definition certify_contextual_mapped_region iw shape expected facts region :=
  certify_contextual_region iw (launch_context_scope shape) (certify_contextual_launch_instruction iw shape) expected facts region.
