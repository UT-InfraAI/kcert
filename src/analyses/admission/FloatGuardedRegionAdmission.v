(** * Serial typed region admission with tracked floating-point clamp bounds.
    Extends [typed_serial_admission_extension] so checked [FloatToInteger]
    instructions (from constants or ordered clamps) compose through sequences,
    nested bounded loops (with dynamic starts and typed carries), and typed
    conditionals. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes
  RuntimeStructured StructuredIR SequenceAdmission FloatingTransportTotality LoopTotality.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import memory.RankOneAccess admission.AdmissionCertificate admission.LoopAdmission
  admission.MappedLoopAdmission admission.ValueRegionAdmission admission.ProgramAdmission
  admission.ConditionalAdmission admission.FloatToIntegerAdmission contextual.ContextualValueAdmission.
Import ListNotations.
Open Scope Z_scope.

Record fg_value_region_admission iw expected facts ffacts types region := {
  fg_region_budget : N;
  fg_region_total : forall cfg context base env memory fuel,
    check_execution_context iw context = Returned tt ->
    admission_environment_models iw cfg (execution_access_context context) base facts env ->
    float_env_models env ffacts ->
    memory_initialized_extension base memory ->
    (N.to_nat fg_region_budget <= fuel)%nat ->
    exists values final,
      eval_region_in_context fuel iw cfg context expected types region env memory = Returned (values, final) /\
      Forall2 (defined_runtime_value iw) types values /\
      memory_initialized_extension base final;
}.

Record fg_instruction_admission iw facts ffacts instruction := {
  fg_instr_budget : N;
  fg_instr_next : admission_facts;
  fg_instr_next_ffacts : float_facts;
  fg_instr_total : forall cfg context base env memory fuel,
    check_execution_context iw context = Returned tt ->
    admission_environment_models iw cfg (execution_access_context context) base facts env ->
    float_env_models env ffacts ->
    memory_initialized_extension base memory ->
    (N.to_nat fg_instr_budget <= fuel)%nat ->
    exists local final,
      eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
        instruction env memory = Returned (local, final) /\
      admission_environment_models iw cfg (execution_access_context context) base fg_instr_next local /\
      float_env_models local fg_instr_next_ffacts /\
      memory_initialized_extension base final;
}.

Definition fg_admit_terminator iw expected facts ffacts types kind ids
  (E : exit_eqb kind expected = true)
  (Hids : admission_runtime_operands_check facts ids types = true) :
  fg_value_region_admission iw expected facts ffacts types (RegionEnd kind ids).
Proof.
  refine {| fg_region_budget := 1%N |}.
  intros cfg context base env memory fuel Hcontext Henv _ Hmemory Hfuel.
  destruct fuel; [cbn in Hfuel; lia|].
  destruct (admission_runtime_operands_sound _ _ _ _ _ _ _ _ Hids Henv) as [values [Evalues Hvalues]].
  pose proof (defined_runtime_arguments_checked _ _ _ Hvalues) as Htypes.
  exists values, memory; split; [|auto].
  cbn [eval_region_in_context]; rewrite Hcontext; cbn [bind_execution]; rewrite E.
  unfold check_runtime_region_result, check_typed_region_result.
  rewrite Evalues; cbn [bind_execution]; rewrite Htypes; reflexivity.
Defined.

Definition fg_admit_sequence iw expected facts ffacts types instruction following
  (first : fg_instruction_admission iw facts ffacts instruction)
  (rest : fg_value_region_admission iw expected (fg_instr_next _ _ _ _ first)
            (fg_instr_next_ffacts _ _ _ _ first) types following) :
  fg_value_region_admission iw expected facts ffacts types (RegionDo instruction following).
Proof.
  refine {| fg_region_budget := N.succ (N.max (fg_instr_budget _ _ _ _ first)
              (fg_region_budget _ _ _ _ _ _ rest)) |}.
  intros cfg context base env memory fuel Hcontext Henv Hff Hmemory Hfuel.
  rewrite N2Nat.inj_succ, N2Nat.inj_max in Hfuel; destruct fuel; [lia|].
  destruct (fg_instr_total _ _ _ _ first cfg context base env memory fuel Hcontext Henv Hff Hmemory
    ltac:(pose proof (Nat.le_max_l (N.to_nat (fg_instr_budget _ _ _ _ first))
            (N.to_nat (fg_region_budget _ _ _ _ _ _ rest))); lia))
    as [local [state [Estep [Hlocal [Hff' Hstate]]]]].
  destruct (fg_region_total _ _ _ _ _ _ rest cfg context base local state fuel Hcontext Hlocal Hff' Hstate
    ltac:(pose proof (Nat.le_max_r (N.to_nat (fg_instr_budget _ _ _ _ first))
            (N.to_nat (fg_region_budget _ _ _ _ _ _ rest))); lia))
    as [values [final [Efinal [Hvalues Hfinal]]]].
  exists values, final; split; [|auto].
  cbn [eval_region_in_context]; rewrite Hcontext; cbn [bind_execution]; rewrite Estep; cbn [bind_execution]; exact Efinal.
Defined.

Definition fg_lift_instruction iw facts ffacts instruction
  (checked : instruction_admission iw facts instruction) :
  fg_instruction_admission iw facts ffacts instruction.
Proof.
  refine {| fg_instr_budget := instruction_admission_budget _ _ _ checked;
            fg_instr_next := instruction_admission_next _ _ _ checked;
            fg_instr_next_ffacts := update_float_facts ffacts instruction |}.
  intros cfg context base env memory fuel Hcontext Henv Hff Hmemory Hfuel.
  destruct (instruction_admission_total _ _ _ checked cfg context base env memory fuel
    Hcontext Henv Hmemory Hfuel) as [local [final [Estep [Hlocal Hfinal]]]].
  exists local, final; repeat split; try assumption.
  eapply float_env_models_step; [eapply admission_env_no_poison; exact Henv | exact Estep | exact Hff].
Defined.

Definition fg_certify_fptoi iw facts ffacts instruction :
  option (fg_instruction_admission iw facts ffacts instruction).
Proof.
  destruct (check_float_to_integer_instruction iw facts ffacts instruction) as [next|] eqn:E; [|exact None].
  refine (Some {| fg_instr_budget := 0%N;
                  fg_instr_next := next;
                  fg_instr_next_ffacts := update_float_facts ffacts instruction |}).
  intros cfg context base env memory fuel Hcontext Henv Hff Hmemory _.
  eapply float_to_integer_instruction_total; eassumption.
Defined.

Definition fg_admit_typed_if iw facts ffacts condition results types yes no resultfacts
  (Hcond : admission_runtime_operands_check facts [condition] [ScalarType (Integer W1)] = true)
  (Eres : admission_bind_typed facts results types = Some resultfacts)
  (Hyes : fg_value_region_admission iw YieldExit facts ffacts types yes)
  (Hno : fg_value_region_admission iw YieldExit facts ffacts types no) :
  fg_instruction_admission iw facts ffacts (IfInstruction condition results types yes no).
Proof.
  refine {| fg_instr_budget := N.max (fg_region_budget _ _ _ _ _ _ Hyes) (fg_region_budget _ _ _ _ _ _ Hno);
            fg_instr_next := resultfacts;
            fg_instr_next_ffacts := ffacts |}.
  intros cfg context base env memory fuel Hcontext Henv Hff Hmemory Hfuel.
  rewrite N2Nat.inj_max in Hfuel.
  destruct (admitted_boolean_lookup iw cfg (execution_access_context context) base facts env condition
    Hcond Henv) as [bits [Econd Hbits]].
  assert (Hbranch : exists values final,
    (if bits =? 0 then eval_region_in_context fuel iw cfg context YieldExit types no env memory
     else eval_region_in_context fuel iw cfg context YieldExit types yes env memory) = Returned (values, final) /\
    Forall2 (defined_runtime_value iw) types values /\ memory_initialized_extension base final).
  { destruct (bits =? 0).
    - eapply (fg_region_total _ _ _ _ _ _ Hno); try eassumption.
      pose proof (Nat.le_max_r (N.to_nat (fg_region_budget _ _ _ _ _ _ Hyes))
        (N.to_nat (fg_region_budget _ _ _ _ _ _ Hno))); lia.
    - eapply (fg_region_total _ _ _ _ _ _ Hyes); try eassumption.
      pose proof (Nat.le_max_l (N.to_nat (fg_region_budget _ _ _ _ _ _ Hyes))
        (N.to_nat (fg_region_budget _ _ _ _ _ _ Hno))); lia. }
  destruct Hbranch as [values [final [Ebranch [Hvalues Hfinal]]]].
  destruct (admission_bind_typed_sound _ _ _ _ _ _ _ _ _ _ Eres Hvalues Henv)
    as [local [Elocal Hlocal]].
  exists local, final; repeat split; try assumption.
  - unfold eval_instruction_in_context; rewrite Hcontext; cbn [bind_execution]; rewrite Econd;
    cbn [bind_execution]; unfold bind_instruction_results, eval_runtime_if, eval_typed_if;
    rewrite Hbits; destruct (bits =? 0); cbn beta iota in Ebranch |- *;
    rewrite Ebranch; unfold check_typed_region_result; cbn [bind_execution];
    rewrite (defined_runtime_arguments_checked _ _ _ Hvalues); cbn [bind_execution];
    rewrite Elocal; reflexivity.
  - eapply float_env_models_extends; [eapply bind_runtime_values_extends; exact Elocal | exact Hff].
Defined.

Definition fg_admit_empty_loop iw facts ffacts lower upper step induction arguments initial results types body geometry resultfacts
  (Hgeo : check_mapped_loop_geometry iw facts lower upper step geometry = true)
  (Hempty : geometry_upper_bound geometry <= geometry_lower geometry)
  (Harity : List.length arguments = List.length types)
  (Eres : admission_bind_typed facts results types = Some resultfacts)
  (Hinit : admission_runtime_operands_check facts initial types = true) :
  fg_instruction_admission iw facts ffacts (ForInstruction lower upper step induction arguments initial results types body).
Proof.
  refine {| fg_instr_budget := 1%N; fg_instr_next := resultfacts; fg_instr_next_ffacts := ffacts |}.
  intros cfg context base env memory fuel Hcontext Henv Hff Hmemory Hfuel.
  destruct (checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeo Henv)
    as [al [au [Elo [Ehi [Est [Hlo [Hhi [Hst [Hlob [Hlob2 [Hhib [Hstb Hlast]]]]]]]]]]]].
  destruct (admission_runtime_operands_sound _ _ _ _ _ _ _ _ Hinit Henv) as [init_vals [Einit Hinit_vals]].
  destruct (admission_bind_typed_sound _ _ _ _ _ _ _ _ _ _ Eres Hinit_vals Henv) as [local [Elocal Hlocal]].
  pose proof (admission_bind_typed_length _ _ _ _ Eres) as Hres_len.
  exists local, memory; repeat split; try assumption.
  - unfold eval_instruction_in_context; rewrite Hcontext; cbn [bind_execution];
    unfold lookup_scalar; rewrite Elo; cbn [bind_execution]; rewrite Ehi; cbn [bind_execution];
    rewrite Est; cbn [bind_execution]; rewrite Einit; cbn [bind_execution].
    rewrite (proj2 (Nat.eqb_eq _ _) Harity), (proj2 (Nat.eqb_eq _ _) Hres_len); cbn [andb].
    unfold bind_instruction_results, eval_runtime_for, eval_typed_for.
    assert (Hargs : scalar_arguments_check iw [Index; Index; Index]
      [Bits Index al; Bits Index au; Bits Index (geometry_step geometry)] = true).
    { cbn [scalar_arguments_check value_type]; rewrite (proj2 (scalar_type_eqb_spec _ _) eq_refl),
        (proj2 (value_wfb_spec _ _) Hlo), (proj2 (value_wfb_spec _ _) Hhi),
        (proj2 (value_wfb_spec _ _) Hst); reflexivity. }
    rewrite Hargs, (defined_runtime_arguments_checked _ _ _ Hinit_vals); cbn [andb].
    rewrite (signed_nonnegative_index iw al ltac:(lia)),
      (signed_nonnegative_index iw au ltac:(lia)),
      (signed_nonnegative_index iw (geometry_step geometry) ltac:(lia)).
    rewrite (proj2 (Z.ltb_lt 0 (geometry_step geometry)) ltac:(lia)).
    destruct fuel; [cbn in Hfuel; lia|].
    cbn [run_typed_for]; rewrite (proj2 (Z.ltb_ge al au) ltac:(lia)); cbn [bind_execution].
    rewrite Elocal; reflexivity.
  - eapply float_env_models_extends; [eapply bind_runtime_values_extends; exact Elocal | exact Hff].
Defined.

Definition fg_admit_bounded_loop iw facts ffacts lower upper step induction arguments initial results types body geometry
  inductionfacts localfacts resultfacts
  (Hgeo : check_mapped_loop_geometry iw facts lower upper step geometry = true)
  (Eind : admission_bind facts induction (AdmissionIndex (geometry_lower geometry) (loop_induction_upper_bound facts lower geometry)) = Some inductionfacts)
  (Eargs : admission_bind_typed inductionfacts arguments types = Some localfacts)
  (Eres : admission_bind_typed facts results types = Some resultfacts)
  (Hinit : admission_runtime_operands_check facts initial types = true)
  (Hbody : fg_value_region_admission iw YieldExit localfacts ffacts types body) :
  fg_instruction_admission iw facts ffacts (ForInstruction lower upper step induction arguments initial results types body).
Proof.
  refine {| fg_instr_budget := N.max (fg_region_budget _ _ _ _ _ _ Hbody)
              (Z.to_N (Z.max 0 (geometry_upper_bound geometry - geometry_lower geometry)) + 1)%N;
            fg_instr_next := resultfacts;
            fg_instr_next_ffacts := ffacts |}.
  intros cfg context base env memory fuel Hcontext Henv Hff Hmemory Hfuel.
  rewrite N2Nat.inj_max in Hfuel.
  destruct (checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeo Henv)
    as [al [au [Elo [Ehi [Est [Hlo [Hhi [Hst [Hlob [Hlob2 [Hhib [Hstb Hlast]]]]]]]]]]]].
  destruct (admission_runtime_operands_sound _ _ _ _ _ _ _ _ Hinit Henv) as [init_vals [Einit Hinit_vals]].
  pose proof (admission_bind_typed_length _ _ _ _ Eargs) as Harg_len.
  pose proof (admission_bind_typed_length _ _ _ _ Eres) as Hres_len.
  pose (runner := fun (iv : Z) (carried : list runtime_binding) (m : byte_memory) =>
    bind_execution (bind_runtime_values env (induction :: arguments) (ScalarBinding (make_bits iw Index iv) :: carried))
      (fun loc => eval_region_in_context fuel iw cfg context YieldExit types body loc m)).
  pose (inv := fun (carried : list runtime_binding) (m : byte_memory) =>
    Forall2 (defined_runtime_value iw) types carried /\ memory_initialized_extension base m).
  assert (Hiter : forall current carried state,
    al <= current < au ->
    (exists k, 0 <= k /\ current = al + k * geometry_step geometry) ->
    runtime_arguments_check iw types carried = true -> inv carried state ->
    exists next final, runner current carried state = Returned (next, final) /\
      runtime_arguments_check iw types next = true /\ inv next final).
  { intros current carried state Hcur Hstep_k _ [Hcar Hst_m].
    pose proof (loop_induction_upper_bound_stepped _ _ _ _ _ _ _ _ _ _ al au current Hgeo Henv Elo (proj2 Hhib) Hcur Hstep_k) as Htight.
    pose proof (loop_induction_upper_bound_le facts lower geometry) as Hle_ub.
    assert (Hiv_wf : value_well_formed iw (Bits Index current)).
    { unfold value_well_formed; pose proof (index_half_modulus iw); lia. }
    assert (Hiv_mod : admission_binding_models iw cfg (execution_access_context context) base
      (AdmissionIndex (geometry_lower geometry) (loop_induction_upper_bound facts lower geometry))
      (ScalarBinding (make_bits iw Index current))).
    { exists current; unfold make_bits; rewrite (normalize_bits_small _ _ _ Hiv_wf); split; [reflexivity | split; [exact Hiv_wf | exact Htight]]. }
    destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Eind Henv Hiv_mod) as [env1 [Eenv1 Henv1]].
    destruct (admission_bind_typed_sound _ _ _ _ _ _ _ _ _ _ Eargs Hcar Henv1) as [env2 [Eenv2 Henv2]].
    assert (Hff2 : float_env_models env2 ffacts).
    { eapply float_env_models_extends; [eapply env_extends_trans;
        [eapply bind_fresh_extends; exact Eenv1 | eapply bind_runtime_values_extends; exact Eenv2]
      | exact Hff]. }
    destruct (fg_region_total _ _ _ _ _ _ Hbody cfg context base env2 state fuel Hcontext Henv2 Hff2 Hst_m
      ltac:(pose proof (Nat.le_max_l (N.to_nat (fg_region_budget _ _ _ _ _ _ Hbody))
              (N.to_nat (Z.to_N (Z.max 0 (geometry_upper_bound geometry - geometry_lower geometry)) + 1)%N)); lia))
      as [out_vals [final [Ebody [Hout_vals Hfinal]]]].
    exists out_vals, final; split.
    - unfold runner; cbn [bind_runtime_values]; rewrite Eenv1; cbn [bind_execution]; rewrite Eenv2; cbn [bind_execution]; exact Ebody.
    - split; [apply defined_runtime_arguments_checked; exact Hout_vals | split; assumption]. }
  assert (Hloop_budget : (loop_budget al au <= fuel)%nat).
  { pose proof (Nat.le_max_r (N.to_nat (fg_region_budget _ _ _ _ _ _ Hbody))
      (N.to_nat (Z.to_N (Z.max 0 (geometry_upper_bound geometry - geometry_lower geometry)) + 1)%N)).
    unfold loop_budget; lia. }
  pose proof (index_half_modulus iw) as Hwidth.
  destruct (run_typed_for_stepped_total runtime_binding fuel iw (runtime_arguments_check iw types) runner inv
    al au (geometry_step geometry) al init_vals memory
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(exists 0; lia) Hloop_budget
    (defined_runtime_arguments_checked _ _ _ Hinit_vals)
    (conj Hinit_vals Hmemory) Hiter) as [out_vals [final [Erun [_ [Hout_vals Hfinal]]]]].
  destruct (admission_bind_typed_sound _ _ _ _ _ _ _ _ _ _ Eres Hout_vals Henv) as [local [Elocal Hlocal]].
  exists local, final; repeat split; try assumption.
  - unfold eval_instruction_in_context; rewrite Hcontext; cbn [bind_execution];
    unfold lookup_scalar; rewrite Elo; cbn [bind_execution]; rewrite Ehi; cbn [bind_execution];
    rewrite Est; cbn [bind_execution]; rewrite Einit; cbn [bind_execution].
    rewrite (proj2 (Nat.eqb_eq _ _) Harg_len), (proj2 (Nat.eqb_eq _ _) Hres_len); cbn [andb].
    unfold bind_instruction_results, eval_runtime_for, eval_typed_for.
    assert (Hargs : scalar_arguments_check iw [Index; Index; Index]
      [Bits Index al; Bits Index au; Bits Index (geometry_step geometry)] = true).
    { cbn [scalar_arguments_check value_type]; rewrite (proj2 (scalar_type_eqb_spec _ _) eq_refl),
        (proj2 (value_wfb_spec _ _) Hlo), (proj2 (value_wfb_spec _ _) Hhi),
        (proj2 (value_wfb_spec _ _) Hst); reflexivity. }
    rewrite Hargs, (defined_runtime_arguments_checked _ _ _ Hinit_vals); cbn [andb].
    rewrite (signed_nonnegative_index iw al ltac:(lia)),
      (signed_nonnegative_index iw au ltac:(lia)),
      (signed_nonnegative_index iw (geometry_step geometry) ltac:(lia)).
    rewrite (proj2 (Z.ltb_lt 0 (geometry_step geometry)) ltac:(lia)).
    change (bind_execution (run_typed_for fuel iw (runtime_arguments_check iw types) runner al au (geometry_step geometry) init_vals memory)
      (fun '(values, m) => bind_execution (bind_runtime_values env results values) (fun next => Returned (next, m))) = Returned (local, final)).
    rewrite Erun; cbn [bind_execution]; rewrite Elocal; reflexivity.
  - eapply float_env_models_extends; [eapply bind_runtime_values_extends; exact Elocal | exact Hff].
Defined.

Definition fg_certify_step (rules : list admission_rule) iw facts ffacts node :
  option (fg_instruction_admission iw facts ffacts node) :=
  match certify_registered_instruction rules iw facts node with
  | Some checked => Some (fg_lift_instruction iw facts ffacts node checked)
  | None => fg_certify_fptoi iw facts ffacts node
  end.

Fixpoint certify_fg_value_region (rules : list admission_rule) iw expected facts ffacts value_types
  (region : structured_region) {struct region} :
  option (fg_value_region_admission iw expected facts ffacts value_types region).
Proof.
  destruct region as [kind ids|instruction following].
  - destruct (exit_eqb kind expected) eqn:E; [|exact None].
    destruct (admission_runtime_operands_check facts ids value_types) eqn:Hids; [|exact None].
    exact (Some (fg_admit_terminator iw expected facts ffacts value_types kind ids E Hids)).
  - destruct instruction as [result operation operands|result view indices|view value indices|
      result view dimension|result source ty|result source offsets sizes steps ty|
      result operation operands|operation operands|condition results types yes no|
      lower upper step induction arguments initial results types body|result operation operands|name].
    all: try (match goal with
      | |- option (fg_value_region_admission _ _ _ _ _ (RegionDo ?node _)) =>
          lazymatch node with
          | ForInstruction _ _ _ _ _ _ _ _ _ => fail
          | IfInstruction _ _ _ _ _ => fail
          | _ =>
              destruct (fg_certify_step rules iw facts ffacts node) as [first|];
              [ destruct (certify_fg_value_region rules iw expected (fg_instr_next _ _ _ _ first)
                  (fg_instr_next_ffacts _ _ _ _ first) value_types following) as [rest|];
                [ exact (Some (fg_admit_sequence iw expected facts ffacts value_types node following first rest))
                | exact None ]
              | exact None ]
          end
      end).
    + (* IfInstruction *)
      destruct (admission_runtime_operands_check facts [condition] [ScalarType (Integer W1)]) eqn:Hcond; [|exact None].
      destruct (admission_bind_typed facts results types) as [resultfacts|] eqn:Eres; [|exact None].
      destruct (certify_fg_value_region rules iw YieldExit facts ffacts types yes) as [Hyes|]; [|exact None].
      destruct (certify_fg_value_region rules iw YieldExit facts ffacts types no) as [Hno|]; [|exact None].
      pose (first := fg_admit_typed_if iw facts ffacts condition results types yes no resultfacts Hcond Eres Hyes Hno).
      destruct (certify_fg_value_region rules iw expected resultfacts ffacts value_types following) as [rest|]; [|exact None].
      exact (Some (fg_admit_sequence iw expected facts ffacts value_types _ following first rest)).
    + (* ForInstruction *)
      destruct (derive_loop_geometry facts lower upper step) as [geometry|] eqn:Egeo; [|exact None].
      destruct (check_mapped_loop_geometry iw facts lower upper step geometry) eqn:Hgeo; [|exact None].
      destruct (admission_bind facts induction (AdmissionIndex (geometry_lower geometry) (loop_induction_upper_bound facts lower geometry)))
        as [inductionfacts|] eqn:Eind; [|exact None].
      destruct (admission_bind_typed inductionfacts arguments types) as [localfacts|] eqn:Eargs; [|exact None].
      destruct (admission_bind_typed facts results types) as [resultfacts|] eqn:Eres; [|exact None].
      destruct (admission_runtime_operands_check facts initial types) eqn:Hinit; [|exact None].
      destruct (Z.leb (geometry_upper_bound geometry) (geometry_lower geometry)) eqn:Hempty.
      * apply Z.leb_le in Hempty.
        pose (first := fg_admit_empty_loop iw facts ffacts lower upper step induction arguments initial results types body geometry
          resultfacts Hgeo Hempty (admission_bind_typed_length _ _ _ _ Eargs) Eres Hinit).
        destruct (certify_fg_value_region rules iw expected resultfacts ffacts value_types following) as [rest|]; [|exact None].
        exact (Some (fg_admit_sequence iw expected facts ffacts value_types _ following first rest)).
      * destruct (certify_fg_value_region rules iw YieldExit localfacts ffacts types body) as [Hbody|]; [|exact None].
        pose (first := fg_admit_bounded_loop iw facts ffacts lower upper step induction arguments initial results types body geometry
          inductionfacts localfacts resultfacts Hgeo Eind Eargs Eres Hinit Hbody).
        destruct (certify_fg_value_region rules iw expected resultfacts ffacts value_types following) as [rest|]; [|exact None].
        exact (Some (fg_admit_sequence iw expected facts ffacts value_types _ following first rest)).
Defined.

Definition fg_empty_region_admission iw expected facts region
  (checked : fg_value_region_admission iw expected facts [] [] region) :
  region_admission iw expected facts region.
Proof.
  refine {| region_admission_budget := fg_region_budget _ _ _ _ _ _ checked |}.
  intros cfg context base env memory fuel Hcontext Henv Hmemory Hfuel.
  destruct (fg_region_total _ _ _ _ _ _ checked cfg context base env memory fuel
    Hcontext Henv (float_env_models_nil env) Hmemory Hfuel) as [values [final [E [Hv Hf]]]].
  inversion Hv; subst values; exists final; split; assumption.
Defined.
