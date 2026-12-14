(** * Schedule participant groups in source iteration order.
    A group executes one reference iteration through an actual collective
    trace. The scheduler retains all other groups and their saved controls. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Interleaving Barrier Trace.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import memory.GlobalMemoryContext collective.CollectivePoolExecution.
Import ListNotations.
Open Scope Z_scope.
Record iteration_group := {
  iteration_group_owner : Z;
  iteration_group_threads : list barrier_thread;
}.
Definition iteration_group_pool groups := concat (map iteration_group_threads groups).
Lemma iteration_group_pool_app : forall first second,
  iteration_group_pool (first++second)=iteration_group_pool first++iteration_group_pool second.
Proof. intros;unfold iteration_group_pool;rewrite map_app,concat_app;reflexivity. Qed.
Definition grouped_iteration_frontier settings (phase:Z->iteration_group->Prop) cutoff groups state :=
  collective_settings state=settings /\ memory_global_domains (collective_memory state) /\
  collective_threads state=iteration_group_pool groups /\ Forall (phase cutoff) groups.
Definition grouped_iteration_waiting stride (phase:Z->iteration_group->Prop) :=
  forall cutoff group,0<stride -> phase cutoff group -> iteration_group_owner group<>cutoff mod stride -> phase (cutoff+1) group.
Definition grouped_iteration_executor settings upper stride (phase:Z->iteration_group->Prop) (reference_body:runtime_loop_body) :=
  forall cutoff group state prefix suffix final,
    0<stride -> 0<=cutoff<upper -> phase cutoff group -> iteration_group_owner group=cutoff mod stride ->
    collective_settings state=settings -> memory_global_domains (collective_memory state) ->
    collective_threads state=prefix++iteration_group_threads group++suffix ->
    reference_body cutoff [] (collective_memory state)=Returned ([],final) ->
    exists schedule events next,
      run_trace schedule state=Returned
        (with_collective state (prefix++iteration_group_threads next++suffix) final (collective_publications state),events) /\
      iteration_group_owner next=iteration_group_owner group /\ phase (cutoff+1) next /\ memory_global_domains final.
Lemma distinct_group_owner_outside : forall groups prefix group suffix,
  groups=prefix++group::suffix -> NoDup (map iteration_group_owner groups) ->
  forall other,In other (prefix++suffix) -> iteration_group_owner other<>iteration_group_owner group.
Proof.
  intros groups prefix group suffix E Hunique;subst groups;rewrite map_app in Hunique.
  cbn [map] in Hunique.
  pose proof (NoDup_remove_2 (map iteration_group_owner prefix) (map iteration_group_owner suffix)
    (iteration_group_owner group) Hunique) as Hnot.
  intros other Hin Eowner;apply Hnot;rewrite <-Eowner,<-map_app;apply in_map;exact Hin.
Qed.
Theorem grouped_iteration_advance : forall settings upper stride phase reference_body cutoff groups state final,
  0<stride -> 0<=cutoff<upper -> NoDup (map iteration_group_owner groups) ->
  (forall owner,0<=owner<stride -> In owner (map iteration_group_owner groups)) ->
  grouped_iteration_waiting stride phase -> grouped_iteration_executor settings upper stride phase reference_body ->
  grouped_iteration_frontier settings phase cutoff groups state ->
  reference_body cutoff [] (collective_memory state)=Returned ([],final) ->
  exists schedule events next_groups next,
    run_trace schedule state=Returned (next,events) /\ collective_memory next=final /\
    map iteration_group_owner next_groups=map iteration_group_owner groups /\
    grouped_iteration_frontier settings phase (cutoff+1) next_groups next.
Proof.
  intros settings upper stride phase reference_body cutoff groups state final Hstride Hcutoff Hunique Hcomplete Hwaiting Hexecute
    [Es [Hglobal [Et Hgroups]]] Ebody.
  assert (Hresidue:0<=cutoff mod stride<stride) by (apply Z.mod_pos_bound;exact Hstride).
  destruct (in_map_iff iteration_group_owner groups (cutoff mod stride)) as [Hfind _].
  destruct (Hfind (Hcomplete _ Hresidue)) as [group [Eowner Hin]].
  destruct (in_split group groups Hin) as [prefix [suffix Egroups]].
  assert (Hgroup:phase cutoff group) by (apply (proj1 (Forall_forall _ _) Hgroups);exact Hin).
  assert (Epool:collective_threads state=iteration_group_pool prefix++iteration_group_threads group++iteration_group_pool suffix).
  { rewrite Et,Egroups,iteration_group_pool_app;reflexivity. }
  destruct (Hexecute cutoff group state (iteration_group_pool prefix) (iteration_group_pool suffix) final
    Hstride Hcutoff Hgroup Eowner Es Hglobal Epool Ebody) as [schedule [events [next [Erun [Eresidue [Hnext Hfinal]]]]]].
  exists schedule,events,(prefix++next::suffix),
    (with_collective state (iteration_group_pool prefix++iteration_group_threads next++iteration_group_pool suffix) final (collective_publications state));
    split;[exact Erun|];split;[reflexivity|];split.
  - rewrite Egroups,!map_app;cbn;rewrite Eresidue;reflexivity.
  - unfold grouped_iteration_frontier;cbn [with_collective collective_settings collective_memory collective_threads];
      split;[exact Es|];split;[exact Hfinal|];split.
    + rewrite iteration_group_pool_app;reflexivity.
    + apply Forall_app;split.
      * apply Forall_forall;intros other Hmember;eapply Hwaiting;[exact Hstride| |].
        -- apply (proj1 (Forall_forall _ _) Hgroups);rewrite Egroups;apply in_app_iff;left;exact Hmember.
        -- rewrite <-Eowner;eapply distinct_group_owner_outside;[exact Egroups|exact Hunique|apply in_app_iff;left;exact Hmember].
      * constructor;[exact Hnext|];apply Forall_forall;intros other Hmember;eapply Hwaiting;[exact Hstride| |].
        -- apply (proj1 (Forall_forall _ _) Hgroups);rewrite Egroups;apply in_app_iff;right;right;exact Hmember.
        -- rewrite <-Eowner;eapply distinct_group_owner_outside;[exact Egroups|exact Hunique|apply in_app_iff;right;exact Hmember].
Qed.
Theorem reference_loop_canonical_grouped : forall iterations settings upper stride phase reference_body cutoff groups state final,
  0<stride -> 0<=cutoff -> NoDup (map iteration_group_owner groups) ->
  (forall owner,0<=owner<stride -> In owner (map iteration_group_owner groups)) ->
  grouped_iteration_waiting stride phase -> grouped_iteration_executor settings upper stride phase reference_body ->
  grouped_iteration_frontier settings phase cutoff groups state ->
  run_runtime_for iterations (launch_index_width (settings_limits settings)) [] reference_body cutoff upper 1 []
    (collective_memory state)=Returned ([],final) ->
  exists schedule events next_groups next,
    run_trace schedule state=Returned (next,events) /\ collective_memory next=final /\ upper<=cutoff+Z.of_nat iterations /\
    map iteration_group_owner next_groups=map iteration_group_owner groups /\
    exists done,upper<=done /\ grouped_iteration_frontier settings phase done next_groups next.
Proof.
  induction iterations as [|iterations IH];intros settings upper stride phase reference_body cutoff groups state final
    Hstride Hcutoff Hunique Hcomplete Hwaiting Hexecute Hfrontier E;
    cbn [run_runtime_for run_typed_for] in E;destruct (cutoff <? upper) eqn:Eactive.
  - discriminate.
  - apply Z.ltb_ge in Eactive;inversion E;subst final;exists [],[],groups,state;repeat split;try reflexivity;try lia.
    exists cutoff;auto.
  - apply Z.ltb_lt in Eactive;destruct (signed_index_rangeb (launch_index_width (settings_limits settings)) (cutoff+1));[|discriminate].
    unfold check_typed_region_result in E.
    destruct (reference_body cutoff [] (collective_memory state)) as [[values memory]|r| |r|r] eqn:Ebody;
      cbn [bind_execution] in E;try discriminate.
    destruct values;[|discriminate];cbn [runtime_arguments_check bind_execution] in E.
    destruct (grouped_iteration_advance settings upper stride phase reference_body cutoff groups state memory
      Hstride ltac:(lia) Hunique Hcomplete Hwaiting Hexecute Hfrontier Ebody)
      as [prefix [first_events [middle_groups [middle [Eprefix [Ememory [Eowners Hmiddle]]]]]]].
    rewrite <-Ememory in E.
    destruct (IH settings upper stride phase reference_body (cutoff+1) middle_groups middle final
      Hstride ltac:(lia) ltac:(rewrite Eowners;exact Hunique) ltac:(rewrite Eowners;exact Hcomplete)
      Hwaiting Hexecute Hmiddle E) as [suffix [last_events [next_groups [next [Esuffix [Hfinal [Hbound [Howners Hdone]]]]]]]].
    exists (prefix++suffix),(first_events++last_events),next_groups,next;split.
    + rewrite run_trace_append,Eprefix;cbn [bind_execution];rewrite Esuffix;reflexivity.
    + split;[exact Hfinal|];split;[rewrite Nat2Z.inj_succ;lia|];split;[rewrite Howners,Eowners;reflexivity|exact Hdone].
  - apply Z.ltb_ge in Eactive;inversion E;subst final;exists [],[],groups,state;repeat split;try reflexivity;try lia.
    exists cutoff;auto.
Qed.
