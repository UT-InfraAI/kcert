(** * Actual scalar computations in a merged lane environment.
    This proof relation selects existing scalar instruction executions. It
    supplies no machine interpreter or additional compiler execution path. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR StaticStructured.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep MemoryEquivalence OperationalMemory.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.BodyCorrespondence memory.GlobalMemoryContext vector.VectorScalarRenaming vector.VectorLaneProjection.
Import ListNotations.

Fixpoint vector_replace_lane {A:Type} position (value:A) values := match values,position with
  | [],_=>[] | _::rest,O=>value::rest
  | head::rest,S next=>head::vector_replace_lane next value rest end.
Theorem vector_replace_lane_selected : forall A (values:list A) position old value,
  nth_error values position=Some old -> nth_error (vector_replace_lane position value values) position=Some value.
Proof.
  intros A values;induction values as [|head rest IH];intros [|position] old value E;cbn in *;try discriminate.
  - reflexivity.
  - eapply IH;exact E.
Qed.

Theorem vector_replace_lane_other : forall A (values:list A) position other value,
  other<>position -> nth_error (vector_replace_lane position value values) other=nth_error values other.
Proof.
  intros A values;induction values as [|head rest IH];intros [|position] [|other] value H;cbn;try reflexivity;try contradiction.
  apply IH;congruence.
Qed.

Record vector_source_lane := {
  vector_source_body:structured_region;
  vector_source_environment:runtime_environment
}.
Definition vector_lane_projections bound fresh local_ids sources merged :=
  forall lane source,nth_error sources lane=Some source ->
    vector_renamed_environment bound (vector_lane_rename bound fresh lane local_ids)
      (vector_source_environment source) merged.
Definition vector_lane_sources_finished sources :=
  Forall (fun source=>vector_source_body source=RegionEnd YieldExit []) sources.

Inductive vector_scalar_lane_plan bound fresh local_ids iw cfg context :
    list vector_source_lane -> byte_memory -> structured_region -> nat -> list vector_source_lane -> byte_memory -> Prop :=
  | VectorLanePlanEnd : forall sources memory,
      vector_lane_sources_finished sources ->
      vector_scalar_lane_plan bound fresh local_ids iw cfg context sources memory
        (RegionEnd YieldExit []) 0 sources memory
  | VectorLanePlanStep : forall sources lane instruction following environment local memory middle candidate tail steps final_sources final,
      nth_error sources lane=Some {|vector_source_body:=RegionDo instruction following;
        vector_source_environment:=environment|} ->
      bounded_elementwise_instruction bound instruction ->
      (forall result,In result (instruction_result_ids instruction) -> In result local_ids) ->
      vector_rename_instruction (vector_lane_rename bound fresh lane local_ids) instruction=Some candidate ->
      eval_instruction_in_context iw cfg context 0 no_nested_runner instruction environment memory=Returned (local,middle) ->
      vector_scalar_lane_plan bound fresh local_ids iw cfg context
        (vector_replace_lane lane {|vector_source_body:=following;vector_source_environment:=local|} sources)
        middle tail steps final_sources final ->
      vector_scalar_lane_plan bound fresh local_ids iw cfg context sources memory
        (RegionDo candidate tail) (S steps) final_sources final.

Theorem vector_lane_plan_primitive_thread_step : forall iw cfg context instruction following environment local memory final,
  check_execution_context iw context=Returned tt ->
  (exists bound,bounded_elementwise_instruction bound instruction) ->
  eval_instruction_in_context iw cfg context 0 no_nested_runner instruction environment memory=Returned (local,final) ->
  step_thread iw cfg context (ThreadRunning YieldExit [] (RegionDo instruction following) environment FinishThread) memory=
    Returned (ThreadRunning YieldExit [] following local FinishThread,final).
Proof.
  intros iw cfg context instruction following environment local memory final Hcontext [bound [ids [Eids Hids]]] E.
  assert (Hprimitive:primitive_instruction instruction=true).
  { destruct instruction;cbn [elementwise_instruction_ids] in Eids;try discriminate;reflexivity. }
  rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Hprimitive Hcontext),E;reflexivity.
Qed.

Theorem vector_lane_plan_actual_execution : forall bound fresh local_ids iw cfg context sources memory candidate steps final_sources final,
  vector_scalar_lane_plan bound fresh local_ids iw cfg context sources memory candidate steps final_sources final ->
  (bound<=fresh)%nat -> check_execution_context iw context=Returned tt -> memory_global_domains memory ->
  forall merged fuel,vector_lane_projections bound fresh local_ids sources merged -> (steps<fuel)%nat ->
    eval_region_in_context fuel iw cfg context YieldExit [] candidate merged memory=Returned ([],final) /\
    memory_global_domains final.
Proof.
  intros bound fresh local_ids iw cfg context sources memory candidate steps final_sources final Hplan.
  induction Hplan as [sources memory Hfinished|sources lane instruction following environment local memory middle candidate tail steps
    final_sources final Esource Hbounded Hlocals Erename Estep Htail IH];
    intros Hfresh Hcontext Hglobal merged fuel Hprojections Hfuel.
  - destruct fuel;[lia|].
    cbn [eval_region_in_context];rewrite Hcontext;cbn;auto.
  - destruct fuel as [|fuel];[lia|].
    pose proof (Hprojections lane _ Esource) as Hcurrent;cbn [vector_source_environment] in Hcurrent.
    destruct (vector_renamed_instruction_execution bound (vector_lane_rename bound fresh lane local_ids) iw cfg context context
      0 fuel no_nested_runner (eval_region_in_context fuel iw cfg context) instruction candidate environment merged memory local middle
      Hcontext Hcontext Hglobal (vector_lane_rename_injective _ _ _ _ Hfresh) Hcurrent Hbounded Erename Estep)
      as [after [Eafter [Hafter Hmiddle]]].
    assert (Hnext:vector_lane_projections bound fresh local_ids
      (vector_replace_lane lane {|vector_source_body:=following;vector_source_environment:=local|} sources) after).
    { intros other source Eother;destruct (Nat.eq_dec other lane) as [Heq|Hneq].
      - subst other;rewrite (vector_replace_lane_selected _ _ _ _ _ Esource) in Eother.
        inversion Eother;subst source;exact Hafter.
      - rewrite vector_replace_lane_other in Eother by exact Hneq.
        eapply (vector_primitive_preserves_other_projection bound fresh lane other local_ids
          (vector_source_environment source) iw cfg context fuel (eval_region_in_context fuel iw cfg context)
          instruction merged memory after middle Hfresh ltac:(congruence) Hbounded Hlocals
          (Hprojections other source Eother) candidate Erename Eafter). }
    cbn [eval_region_in_context];rewrite Hcontext;cbn [bind_execution];rewrite Eafter;cbn [bind_execution].
    apply IH;assumption || lia.
Qed.

Theorem vector_lane_plan_memory_equivalence : forall bound fresh local_ids iw cfg context sources memory candidate steps final_sources final,
  vector_scalar_lane_plan bound fresh local_ids iw cfg context sources memory candidate steps final_sources final ->
  forall other,byte_memory_equiv memory other -> exists last,
    vector_scalar_lane_plan bound fresh local_ids iw cfg context sources other candidate steps final_sources last /\
    byte_memory_equiv final last.
Proof.
  intros bound fresh local_ids iw cfg context sources memory candidate steps final_sources final Hplan.
  induction Hplan as [sources memory Hfinished|sources lane instruction following environment local memory middle candidate tail steps
    final_sources final Esource Hbounded Hlocals Erename Estep Htail IH];intros other Hequiv.
  - exists other;split;[constructor;exact Hfinished|exact Hequiv].
  - assert (Hprimitive:primitive_instruction instruction=true).
    { destruct Hbounded as [ids [Eids Hids]];destruct instruction;
        cbn [elementwise_instruction_ids] in Eids;try discriminate;reflexivity. }
    destruct (primitive_instruction_equiv iw cfg context 0 no_nested_runner instruction environment memory other local middle
      Hprimitive Hequiv Estep) as [next [Enext Hnext]].
    destruct (IH next Hnext) as [last [Hlast Hequivalent]].
    exists last;split;[econstructor;eassumption|exact Hequivalent].
Qed.
