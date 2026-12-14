(** * Whole-region admission from shared instruction and loop rules.
    The checker derives loop geometry from SSA facts. It permits at most one
    bounded loop with a straight-line body and no carried results. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes
  StructuredIR SequenceAdmission LoopTotality.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import admission.LoopAdmission.
Import ListNotations.
Open Scope Z_scope.

Definition derive_loop_geometry facts lower upper step : option loop_geometry :=
  match admission_lookup facts lower,admission_lookup facts upper,admission_lookup facts step with
  | Some (AdmissionIndex lo _),Some (AdmissionIndex _ hi),Some (AdmissionIndex delta _)=>
      Some {|geometry_lower:=lo;geometry_upper_bound:=hi-1;geometry_step:=delta|}
  | _,_,_=>None end.

Fixpoint check_program_sequence iw expected facts (allow_loop:bool) region : option (nat*admission_facts) :=
  match region with
  | RegionEnd kind []=>if exit_eqb kind expected then Some (1%nat,facts) else None
  | RegionDo instruction following=>
      match instruction with
      | ForInstruction lower upper step induction [] [] [] [] body=>
          if allow_loop then
            match derive_loop_geometry facts lower upper step with
            | Some geometry=>
                if check_loop_geometry iw facts lower upper step geometry && check_loop_body iw facts induction body geometry then
                  match check_program_sequence iw expected facts false following with
                  | Some (rest,next)=>Some (S (Nat.max rest (Nat.max (admission_sequence_size body)
                      (loop_budget (geometry_lower geometry) (geometry_upper_bound geometry)))),next)
                  | None=>None end
                else None
            | None=>None end
          else None
      | _=>match check_admission_instruction iw facts instruction with
          | Some middle=>match check_program_sequence iw expected middle allow_loop following with
              | Some (rest,next)=>Some (S rest,next) | None=>None end
          | None=>None end
      end
  | _=>None end.

Theorem program_sequence_total : forall region iw cfg context expected facts allow_loop budget next base env memory fuel,
  check_program_sequence iw expected facts allow_loop region=Some (budget,next) ->
  check_execution_context iw context=Returned tt ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory -> (budget<=fuel)%nat ->
  exists final,eval_region_in_context fuel iw cfg context expected [] region env memory=Returned ([],final) /\
    memory_initialized_extension base final.
Proof.
  induction region as [kind ids|instruction following IH];intros iw cfg context expected facts allow_loop budget next base env memory fuel
    E Hcontext Henv Hmemory Hfuel.
  - destruct ids;cbn [check_program_sequence] in E;[|discriminate].
    destruct (exit_eqb kind expected) eqn:Eexit;[|discriminate].
    inversion E;subst budget next;destruct fuel as [|fuel];[lia|].
    exists memory;split;[|exact Hmemory].
    cbn [eval_region_in_context];rewrite Hcontext;cbn [bind_execution];rewrite Eexit;reflexivity.
  - assert (Hordinary:forall middle rest,
      check_admission_instruction iw facts instruction=Some middle ->
      check_program_sequence iw expected middle allow_loop following=Some (rest,next) -> budget=S rest ->
      exists final,eval_region_in_context fuel iw cfg context expected [] (RegionDo instruction following) env memory=Returned ([],final) /\
        memory_initialized_extension base final).
    { intros middle rest Einstruction Efollowing Ebudget;subst budget.
      destruct fuel as [|fuel];[lia|].
      destruct (admission_instruction_total iw cfg context fuel (eval_region_in_context fuel iw cfg context)
        facts instruction middle base env memory Hcontext Einstruction Henv Hmemory)
        as [local [state [Estep [Hlocal Hstate]]]].
      destruct (IH iw cfg context expected middle allow_loop rest next base local state fuel
        Efollowing Hcontext Hlocal Hstate ltac:(lia)) as [final [Efinal Hfinal]].
      exists final;split;[|exact Hfinal].
      cbn [eval_region_in_context];rewrite Hcontext;cbn [bind_execution];rewrite Estep;cbn [bind_execution];exact Efinal. }
    destruct instruction as [result operation operands|result view indices|view value indices|
      result view dimension|result source ty|result source offsets sizes steps ty|
      result operation operands|operation operands|condition results types yes no|
      lower upper step induction arguments initial results types body|result operation operands|name];
      cbn [check_program_sequence] in E;
      try (destruct (check_admission_instruction _ _ _) as [middle|] eqn:Einstruction;[|discriminate];
        destruct (check_program_sequence _ _ _ _ _) as [[rest finalfacts]|] eqn:Efollowing;[|discriminate];
        inversion E;subst budget finalfacts;eapply Hordinary;eassumption || reflexivity).
    destruct arguments,initial,results,types;try discriminate.
    destruct allow_loop;[|discriminate].
    destruct (derive_loop_geometry facts lower upper step) as [geometry|] eqn:Egeometry;[|discriminate].
    destruct (check_loop_geometry iw facts lower upper step geometry && check_loop_body iw facts induction body geometry)
      eqn:Echecks;[|discriminate].
    destruct (check_program_sequence iw expected facts false following) as [[rest finalfacts]|] eqn:Efollowing;[|discriminate].
    inversion E;subst budget finalfacts;apply Bool.andb_true_iff in Echecks as [Hgeometry Hbody].
    destruct fuel as [|fuel];[lia|].
    assert (Hrest:(rest<=fuel)%nat) by (pose proof (Nat.le_max_l rest
      (Nat.max (admission_sequence_size body) (loop_budget (geometry_lower geometry) (geometry_upper_bound geometry))));lia).
    assert (Hbodyfuel:(admission_sequence_size body<=fuel)%nat) by
      (pose proof (Nat.le_max_l (admission_sequence_size body) (loop_budget (geometry_lower geometry) (geometry_upper_bound geometry)));
       pose proof (Nat.le_max_r rest (Nat.max (admission_sequence_size body)
         (loop_budget (geometry_lower geometry) (geometry_upper_bound geometry))));lia).
    assert (Hloopfuel:(loop_budget (geometry_lower geometry) (geometry_upper_bound geometry)<=fuel)%nat) by
      (pose proof (Nat.le_max_r (admission_sequence_size body) (loop_budget (geometry_lower geometry) (geometry_upper_bound geometry)));
       pose proof (Nat.le_max_r rest (Nat.max (admission_sequence_size body)
         (loop_budget (geometry_lower geometry) (geometry_upper_bound geometry))));lia).
    destruct (checked_loop_execution_total iw cfg context base facts env memory lower upper step induction body geometry fuel
      Hcontext Hgeometry Hbody Henv Hmemory Hbodyfuel Hloopfuel) as [state [Estep Hstate]].
    destruct (IH iw cfg context expected facts false rest next base env state fuel
      Efollowing Hcontext Henv Hstate Hrest) as [final [Efinal Hfinal]].
    exists final;split;[|exact Hfinal].
    cbn [eval_region_in_context];rewrite Hcontext;cbn [bind_execution];rewrite Estep;cbn [bind_execution];exact Efinal.
Qed.
