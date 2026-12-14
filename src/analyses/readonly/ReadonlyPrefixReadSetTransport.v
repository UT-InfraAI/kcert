(** * Read-set transport for readonly scalar prefixes.
    Only original live reads must agree. Fresh speculative carries and guard
    constants may have unrelated types and values. Memory transport uses the
    bytes of actual source load events, with allocation headers preserved. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import StructuredIR RuntimeStructured RuntimeMemory
  ScalarSemantics FloatingOps ExecutionOutcome.
From Kcert.Spec.machine Require Import LaunchContext ByteEncoding ByteMemory AccessEvents
  AddressBinding ReferenceVisibility OperationalReplay StableReads Trace Ordering.
From Kcert.Analyses Require Import prefix.PrefixExecution readonly.ReadonlyRegion.
Import ListNotations.

Definition environments_agree_on ids (first second:runtime_environment) :=
  forall id, In id ids -> first id=second id.
Definition readonly_prefix_read_ids instruction := match instruction with
  | ScalarInstruction _ _ operands | FloatingInstruction _ _ operands => operands
  | LoadInstruction _ view indices => view::indices
  | _ => [] end.
Definition readonly_prefix_result_ids instruction := match instruction with
  | ScalarInstruction result _ _ | FloatingInstruction result _ _
  | LoadInstruction result _ _ => [result]
  | _ => [] end.
Definition readonly_prefix_load_views instruction := match instruction with
  | LoadInstruction _ view _ => [view] | _ => [] end.
Definition readonly_prefix_primitiveb instruction := match instruction with
  | ScalarInstruction _ _ _ | FloatingInstruction _ _ _ | LoadInstruction _ _ _ => true
  | _ => false end.
Definition readonly_prefix_results instructions := flat_map readonly_prefix_result_ids instructions.
Definition readonly_prefix_views instructions := flat_map readonly_prefix_load_views instructions.
Definition remove_read_id result ids := filter (fun id => negb (Nat.eqb id result)) ids.
Fixpoint readonly_prefix_required_ids instructions observations := match instructions with
  | [] => observations
  | instruction::following => readonly_prefix_read_ids instruction ++
      fold_right remove_read_id (readonly_prefix_required_ids following observations)
        (readonly_prefix_result_ids instruction)
  end.
Definition readonly_prefix_checkb instructions :=
  forallb readonly_prefix_primitiveb instructions &&
  mapping_ids_distinctb (readonly_prefix_results instructions) &&
  forallb (fun view => negb (existsb (Nat.eqb view) (readonly_prefix_results instructions)))
    (readonly_prefix_views instructions).
Definition prefix_results_fresh instructions (environment:runtime_environment) :=
  forall id, In id (readonly_prefix_results instructions) -> environment id=None.
Definition prefix_load_memory_agreement iw cfg context instructions
    (environment:runtime_environment) source target :=
  forall id binding args value event,
    In id (readonly_prefix_views instructions) -> environment id=Some binding ->
    traced_runtime_memref_load iw cfg context source binding args=Returned (value,event) ->
    read_event_effect iw cfg target event.

Lemma environments_agree_on_mono : forall small large first second,
  (forall id,In id small -> In id large) -> environments_agree_on large first second ->
  environments_agree_on small first second.
Proof. intros small large first second Included Agree id Hin;apply Agree,Included,Hin. Qed.
Lemma readset_lookup_scalars : forall ids first second,
  environments_agree_on ids first second -> lookup_scalars first ids=lookup_scalars second ids.
Proof.
  induction ids as [|id ids IH];intros first second Agree;cbn [lookup_scalars];[reflexivity|].
  rewrite (Agree id ltac:(cbn;auto)),(IH first second ltac:(intros x Hin;apply Agree;cbn;auto));reflexivity.
Qed.
Lemma readset_lookup_bindings : forall ids first second,
  environments_agree_on ids first second -> lookup_bindings first ids=lookup_bindings second ids.
Proof.
  induction ids as [|id ids IH];intros first second Agree;cbn [lookup_bindings];[reflexivity|].
  rewrite (Agree id ltac:(cbn;auto)),(IH first second ltac:(intros x Hin;apply Agree;cbn;auto));reflexivity.
Qed.
Lemma readset_lookup_view : forall first second id,
  first id=second id -> lookup_runtime_view first id=lookup_runtime_view second id.
Proof. intros;unfold lookup_runtime_view;rewrite H;reflexivity. Qed.
Lemma remove_read_id_spec : forall result ids id,
  In id (remove_read_id result ids) <-> In id ids /\ id<>result.
Proof.
  intros;unfold remove_read_id;rewrite filter_In,Bool.negb_true_iff,Nat.eqb_neq;tauto.
Qed.
Lemma readonly_prefix_checkb_sound : forall instructions,
  readonly_prefix_checkb instructions=true ->
  forallb readonly_prefix_primitiveb instructions=true /\
  NoDup (readonly_prefix_results instructions) /\
  (forall id,In id (readonly_prefix_views instructions) -> ~In id (readonly_prefix_results instructions)).
Proof.
  intros instructions Checked;unfold readonly_prefix_checkb in Checked.
  rewrite !Bool.andb_true_iff,mapping_ids_distinctb_spec in Checked.
  destruct Checked as [[Supported Distinct] Separate];split;[exact Supported|].
  split;[exact Distinct|]. rewrite forallb_forall in Separate.
  intros id Hin Hresult. specialize (Separate id Hin).
  apply Bool.negb_true_iff in Separate.
  assert (Exists:existsb (Nat.eqb id) (readonly_prefix_results instructions)=true).
  { apply existsb_exists;exists id;split;[exact Hresult|apply Nat.eqb_refl]. }
  congruence.
Qed.
Lemma readonly_prefix_primitive_readonly : forall instruction,
  readonly_prefix_primitiveb instruction=true -> readonly_primitiveb instruction=true.
Proof. intros [];cbn;intros;reflexivity || discriminate. Qed.

Lemma readonly_prefix_primitive_fuel : forall instruction iw cfg context first second run1 run2 env memory,
 readonly_prefix_primitiveb instruction=true ->
 eval_instruction_in_context iw cfg context first run1 instruction env memory=
 eval_instruction_in_context iw cfg context second run2 instruction env memory.
Proof. intros [] iw cfg context first second run1 run2 env memory Checked;cbn in Checked;try discriminate;reflexivity. Qed.

Theorem readonly_prefix_success_distinct_fuel : forall prefix first second iw cfg context env memory
 first_remaining first_env first_memory second_remaining second_env second_memory,
 forallb readonly_prefix_primitiveb prefix=true ->
 eval_instruction_prefix first iw cfg context prefix env memory=Returned(first_remaining,(first_env,first_memory))->
 eval_instruction_prefix second iw cfg context prefix env memory=Returned(second_remaining,(second_env,second_memory))->
 first_env=second_env /\first_memory=second_memory.
Proof.
 induction prefix as[|instruction prefix IH];intros first second iw cfg context env memory
 first_remaining first_env first_memory second_remaining second_env second_memory Checked First Second.
 - cbn[eval_instruction_prefix]in First,Second;inversion First;inversion Second;subst;auto.
 - cbn[forallb]in Checked;apply Bool.andb_true_iff in Checked as[Head Rest].
   cbn[eval_instruction_prefix]in First,Second.
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in First,Second;try discriminate.
   destruct first as[|first],second as[|second];try discriminate.
   rewrite <-(readonly_prefix_primitive_fuel instruction iw cfg context first second
     (eval_region_in_context first iw cfg context)(eval_region_in_context second iw cfg context)env memory Head)in Second.
   destruct(eval_instruction_in_context iw cfg context first(eval_region_in_context first iw cfg context)instruction env memory)
     as[[local state]|reason| |reason|reason];cbn[bind_execution]in First,Second;try discriminate.
   eapply IH;eassumption.
Qed.

(** Result-ID freshness is checked independently of live input agreement. *)
Theorem readset_bind_fresh : forall first second id value observations local,
  environments_agree_on (remove_read_id id observations) first second ->
  second id=None -> bind_fresh first id value=Returned local ->
  exists after,bind_fresh second id value=Returned after /\
    environments_agree_on observations local after /\
    (forall other,other<>id -> local other=first other /\ after other=second other).
Proof.
  intros first second id value observations local Agree Fresh Bind.
  unfold bind_fresh in Bind;destruct (first id) eqn:Known;[discriminate|].
  inversion Bind;subst local.
  exists (fun other=>if Nat.eqb other id then Some value else second other).
  split;[unfold bind_fresh;rewrite Fresh;reflexivity|]. split.
  - intros other Hin. destruct (Nat.eqb other id) eqn:Equal;[reflexivity|].
    apply Agree,remove_read_id_spec;split;[exact Hin|apply Nat.eqb_neq;exact Equal].
  - intros other Different;rewrite (proj2 (Nat.eqb_neq _ _) Different);auto.
Qed.

Lemma runtime_load_readset_replay : forall iw cfg context source target binding args value,
  memory_headers_equal source target ->
  (forall event,traced_runtime_memref_load iw cfg context source binding args=Returned(value,event) ->
    read_event_effect iw cfg target event) ->
  eval_runtime_memref_load iw cfg context source binding args=Returned value ->
  eval_runtime_memref_load iw cfg context target binding args=Returned value.
Proof.
  intros iw cfg context source target binding args value Headers Reads Load.
  destruct (traced_runtime_load_exists _ _ _ _ _ _ _ Load) as [event Recorded].
  eapply traced_runtime_load_result.
  eapply traced_runtime_memref_load_replay;[exact Recorded|exact Headers|apply Reads;exact Recorded].
Qed.

Theorem readonly_readset_instruction_transport : forall instruction iw cfg context fuel run
    first second source target observations local final,
  readonly_prefix_primitiveb instruction=true ->
  environments_agree_on (readonly_prefix_read_ids instruction ++
    fold_right remove_read_id observations (readonly_prefix_result_ids instruction)) first second ->
  (forall id,In id (readonly_prefix_result_ids instruction) -> second id=None) ->
  memory_headers_equal source target ->
  prefix_load_memory_agreement iw cfg (execution_access_context context) [instruction] first source target ->
  eval_instruction_in_context iw cfg context fuel run instruction first source=Returned(local,final) ->
  final=source /\ exists after,
    eval_instruction_in_context iw cfg context fuel run instruction second target=Returned(after,target) /\
    environments_agree_on observations local after /\
    (forall other,~In other (readonly_prefix_result_ids instruction) ->
      local other=first other /\ after other=second other).
Proof.
  intros instruction iw cfg context fuel run first second source target observations local final
    Checked Agree Fresh Headers Reads Execute.
  destruct instruction;try (cbn [readonly_prefix_primitiveb] in Checked;discriminate).
  all:cbn [readonly_prefix_read_ids readonly_prefix_result_ids fold_right] in Agree,Fresh|-*.
  all:assert (AgreeRest:environments_agree_on (remove_read_id result observations) first second)
    by (intros id Hin;apply Agree,in_or_app;right;exact Hin).
  all:assert (IsFresh:second result=None) by (apply Fresh;cbn;auto).
  all:unfold eval_instruction_in_context in Execute|-*.
  all:destruct (check_execution_context iw context) as [[]|reason| |reason|reason];
    cbn [bind_execution] in Execute|-*;try discriminate.
  - assert (Args:lookup_scalars first operands=lookup_scalars second operands).
    { apply readset_lookup_scalars;intros id Hin;apply Agree,in_or_app;left;exact Hin. }
    rewrite <-Args.
    destruct (lookup_scalars first operands) as [args|reason| |reason|reason];
      cbn [bind_execution] in Execute|-*;try discriminate.
    destruct (eval_scalar iw operation args) as [value|reason| |reason|reason];
      cbn [bind_execution] in Execute|-*;try discriminate.
    destruct (bind_fresh first result (ScalarBinding value)) as [next|reason| |reason|reason] eqn:Bind;
      cbn [bind_execution] in Execute;try discriminate.
    inversion Execute;subst local final;split;[reflexivity|].
    destruct (readset_bind_fresh _ _ _ _ _ _ AgreeRest IsFresh Bind) as [after [Ea [Ha Frame]]].
    exists after;rewrite Ea;split;[reflexivity|]. split;[exact Ha|].
    intros other Excluded;apply Frame;intro E;apply Excluded;cbn;auto.
  - assert (Views:lookup_runtime_view first view=lookup_runtime_view second view).
    { apply readset_lookup_view,Agree;cbn;auto. }
    assert (Args:lookup_scalars first indices=lookup_scalars second indices).
    { apply readset_lookup_scalars;intros id Hin;apply Agree;cbn;right;apply in_or_app;left;exact Hin. }
    rewrite <-Views,<-Args.
    destruct (lookup_runtime_view first view) as [descriptor|reason| |reason|reason] eqn:View;
      cbn [bind_execution] in Execute|-*;try discriminate.
    destruct (lookup_scalars first indices) as [args|reason| |reason|reason];
      cbn [bind_execution] in Execute|-*;try discriminate.
    destruct (eval_runtime_memref_load iw cfg (execution_access_context context) source descriptor args)
      as [value|reason| |reason|reason] eqn:Load;cbn [bind_execution] in Execute;try discriminate.
    assert (Binding:first view=Some descriptor).
    { unfold lookup_runtime_view in View;destruct (first view) as [binding|] eqn:Known;[|discriminate].
      destruct binding;try discriminate;inversion View;subst;reflexivity. }
    assert (NewLoad:eval_runtime_memref_load iw cfg (execution_access_context context) target descriptor args=Returned value).
    { eapply runtime_load_readset_replay;[exact Headers| |exact Load].
      intros event Recorded;eapply Reads;[cbn;auto|exact Binding|exact Recorded]. }
    rewrite NewLoad;cbn [bind_execution].
    destruct (bind_fresh first result value) as [next|reason| |reason|reason] eqn:Bind;
      cbn [bind_execution] in Execute;try discriminate.
    inversion Execute;subst local final;split;[reflexivity|].
    destruct (readset_bind_fresh _ _ _ _ _ _ AgreeRest IsFresh Bind) as [after [Ea [Ha Frame]]].
    exists after;rewrite Ea;split;[reflexivity|]. split;[exact Ha|].
    intros other Excluded;apply Frame;intro E;apply Excluded;cbn;auto.
  - assert (Args:lookup_bindings first operands=lookup_bindings second operands).
    { apply readset_lookup_bindings;intros id Hin;apply Agree,in_or_app;left;exact Hin. }
    rewrite <-Args.
    destruct (lookup_bindings first operands) as [args|reason| |reason|reason];
      cbn [bind_execution] in Execute|-*;try discriminate.
    destruct (eval_floating_in _ iw operation args) as [value|reason| |reason|reason];
      cbn [bind_execution] in Execute|-*;try discriminate.
    destruct (bind_fresh first result value) as [next|reason| |reason|reason] eqn:Bind;
      cbn [bind_execution] in Execute;try discriminate.
    inversion Execute;subst local final;split;[reflexivity|].
    destruct (readset_bind_fresh _ _ _ _ _ _ AgreeRest IsFresh Bind) as [after [Ea [Ha Frame]]].
    exists after;rewrite Ea;split;[reflexivity|]. split;[exact Ha|].
    intros other Excluded;apply Frame;intro E;apply Excluded;cbn;auto.
Qed.

Lemma nodup_append_right : forall (first second:list nat),
  NoDup (first++second) -> NoDup second.
Proof. induction first as [|id first IH];intros second Distinct;[exact Distinct|]. inversion Distinct;apply IH;assumption. Qed.
Lemma nodup_append_disjoint : forall (first second:list nat),
  NoDup (first++second) -> forall id,In id first -> ~In id second.
Proof.
  induction first as [|head first IH];intros second Distinct id Hin;[contradiction|].
  inversion Distinct as [|? ? Excluded Tail];subst.
  destruct Hin as [<-|Hin];[intro H;apply Excluded,in_or_app;right;exact H|].
  eapply IH;[exact Tail|exact Hin].
Qed.

(** No equality is required at dead identifiers, speculative carries, or fresh
    guard bindings. Only original source result identifiers must remain fresh. *)
Theorem readonly_prefix_readset_transport_core : forall instructions fuel iw cfg context
    first second source target observations remaining local final,
  forallb readonly_prefix_primitiveb instructions=true ->
  NoDup (readonly_prefix_results instructions) ->
  (forall id,In id (readonly_prefix_views instructions) -> ~In id (readonly_prefix_results instructions)) ->
  environments_agree_on (readonly_prefix_required_ids instructions observations) first second ->
  prefix_results_fresh instructions second ->
  memory_headers_equal source target ->
  prefix_load_memory_agreement iw cfg (execution_access_context context) instructions first source target ->
  eval_instruction_prefix fuel iw cfg context instructions first source=Returned(remaining,(local,final)) ->
  final=source /\ exists after,
    eval_instruction_prefix fuel iw cfg context instructions second target=Returned(remaining,(after,target)) /\
    environments_agree_on observations local after.
Proof.
  induction instructions as [|instruction following IH];
    intros fuel iw cfg context first second source target observations remaining local final
      Supported Distinct Separate Agree Fresh Headers Reads Execute.
  - cbn [eval_instruction_prefix] in Execute;inversion Execute;subst.
    split;[reflexivity|]. exists second;split;[reflexivity|exact Agree].
  - apply Bool.andb_true_iff in Supported as [Head Tail].
    cbn [eval_instruction_prefix] in Execute|-*.
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];
      cbn [bind_execution] in Execute|-*;try discriminate.
    destruct fuel as [|rest];[discriminate|].
    destruct (eval_instruction_in_context iw cfg context rest (eval_region_in_context rest iw cfg context)
      instruction first source) as [[next state]|reason| |reason|reason] eqn:Step;
      cbn [bind_execution] in Execute;try discriminate.
    assert (HeadFresh:forall id,In id (readonly_prefix_result_ids instruction) -> second id=None).
    { intros id Hin;apply Fresh. unfold readonly_prefix_results;cbn;apply in_or_app;left;exact Hin. }
    assert (HeadReads:prefix_load_memory_agreement iw cfg (execution_access_context context) [instruction] first source target).
    { intros id binding args value event Hin Known Recorded.
      eapply Reads;[|exact Known|exact Recorded].
      unfold readonly_prefix_views in *;cbn in *;apply in_or_app;left;apply in_app_or in Hin as [Hin|Hin];[exact Hin|contradiction]. }
    destruct (readonly_readset_instruction_transport instruction iw cfg context rest
      (eval_region_in_context rest iw cfg context) first second source target
      (readonly_prefix_required_ids following observations) next state
      Head Agree HeadFresh Headers HeadReads Step) as [State [mapped [Mapped [Agreed Frame]]]].
    subst state.
    assert (TailDistinct:NoDup (readonly_prefix_results following)).
    { apply nodup_append_right with (first:=readonly_prefix_result_ids instruction);exact Distinct. }
    assert (TailSeparate:forall id,In id (readonly_prefix_views following) -> ~In id (readonly_prefix_results following)).
    { intros id Hin Hresult;apply (Separate id).
      - unfold readonly_prefix_views;cbn;apply in_or_app;right;exact Hin.
      - unfold readonly_prefix_results;cbn;apply in_or_app;right;exact Hresult. }
    assert (TailFresh:prefix_results_fresh following mapped).
    { intros id Hin. assert (Outside:~In id (readonly_prefix_result_ids instruction)).
      { intro InHead;apply (nodup_append_disjoint _ _ Distinct id InHead Hin). }
      rewrite (proj2 (Frame id Outside));apply Fresh.
      unfold readonly_prefix_results;cbn;apply in_or_app;right;exact Hin. }
    assert (TailReads:prefix_load_memory_agreement iw cfg (execution_access_context context) following next source target).
    { intros id binding args value event Hin Known Recorded.
      assert (Outside:~In id (readonly_prefix_result_ids instruction)).
      { intro InHead;apply (Separate id).
        - unfold readonly_prefix_views;cbn;apply in_or_app;right;exact Hin.
        - unfold readonly_prefix_results;cbn;apply in_or_app;left;exact InHead. }
      rewrite (proj1 (Frame id Outside)) in Known.
      eapply Reads;[|exact Known|exact Recorded].
      unfold readonly_prefix_views;cbn;apply in_or_app;right;exact Hin. }
    destruct (IH rest iw cfg context next mapped source target observations remaining local final
      Tail TailDistinct TailSeparate Agreed TailFresh Headers TailReads Execute) as [Final [after [Executed Agreement]]].
    split;[exact Final|]. exists after;rewrite Mapped;cbn [bind_execution];auto.
Qed.

Theorem checked_readonly_prefix_readset_transport : forall instructions fuel iw cfg context
    first second source target observations remaining local final,
  readonly_prefix_checkb instructions=true ->
  environments_agree_on (readonly_prefix_required_ids instructions observations) first second ->
  prefix_results_fresh instructions second ->
  memory_headers_equal source target ->
  prefix_load_memory_agreement iw cfg (execution_access_context context) instructions first source target ->
  eval_instruction_prefix fuel iw cfg context instructions first source=Returned(remaining,(local,final)) ->
  final=source /\ exists after,
    eval_instruction_prefix fuel iw cfg context instructions second target=Returned(remaining,(after,target)) /\
    environments_agree_on observations local after.
Proof.
  intros;destruct (readonly_prefix_checkb_sound _ H) as [Supported [Distinct Separate]].
  eapply readonly_prefix_readset_transport_core;eassumption.
Qed.

Theorem checked_readonly_prefix_ordered_operands : forall instructions fuel iw cfg context
    first second source target remaining local final left right lhs rhs,
  readonly_prefix_checkb instructions=true ->
  environments_agree_on (readonly_prefix_required_ids instructions [left;right]) first second ->
  prefix_results_fresh instructions second ->
  memory_headers_equal source target ->
  prefix_load_memory_agreement iw cfg (execution_access_context context) instructions first source target ->
  eval_instruction_prefix fuel iw cfg context instructions first source=Returned(remaining,(local,final)) ->
  local left=Some lhs -> local right=Some rhs ->
  final=source /\ exists after,
    eval_instruction_prefix fuel iw cfg context instructions second target=Returned(remaining,(after,target)) /\
    after left=Some lhs /\ after right=Some rhs /\
    (forall id value,second id=Some value -> after id=Some value).
Proof.
  intros instructions fuel iw cfg context first second source target remaining local final left right lhs rhs
    Checked Agree Fresh Headers Reads Execute Lhs Rhs.
  destruct (checked_readonly_prefix_readset_transport _ _ _ _ _ _ _ _ _ _ _ _ _
    Checked Agree Fresh Headers Reads Execute) as [Final [after [Executed Agreement]]].
  split;[exact Final|]. exists after;split;[exact Executed|].
  split;[rewrite <-(Agreement left ltac:(cbn;auto));exact Lhs|].
  split;[rewrite <-(Agreement right ltac:(cbn;auto));exact Rhs|].
  intros id value Known;eapply instruction_prefix_preserves_existing;[exact Executed|exact Known].
Qed.

(** Concrete byte-range evidence for the memory premise. Cells outside recorded
    source read ranges may differ, including cells in the same allocation. *)
Definition read_range_cells_agree (first second:Z -> option Z) offset count :=
  forall i,(i<count)%nat -> first (offset+Z.of_nat i)=second (offset+Z.of_nat i).
Lemma read_bytes_read_range_agree : forall count first second offset,
  read_range_cells_agree first second offset count ->
  read_bytes first offset count=read_bytes second offset count.
Proof.
  induction count as [|count IH];intros first second offset Agree;[reflexivity|].
  assert (Head:first offset=second offset).
  { specialize (Agree 0%nat ltac:(lia));cbn in Agree;rewrite !Z.add_0_r in Agree;exact Agree. }
  assert (Tail:read_range_cells_agree first second (offset+1) count).
  { intros i Hin;specialize (Agree (S i) ltac:(lia)).
    replace ((offset+1)+Z.of_nat i)%Z with (offset+Z.of_nat(S i))%Z by lia;exact Agree. }
  cbn [read_bytes];rewrite Head,(IH first second (offset+1)%Z Tail);reflexivity.
Qed.
Definition prefix_recorded_read_cells_agree iw cfg context instructions
    (environment:runtime_environment) source target :=
  forall id binding args value event,
    In id (readonly_prefix_views instructions) -> environment id=Some binding ->
    traced_runtime_memref_load iw cfg context source binding args=Returned(value,event) ->
    exists original changed,
      source (event_allocation event)=Some original /\
      target (event_allocation event)=Some changed /\
      read_range_cells_agree (allocation_cells original) (allocation_cells changed)
        (event_offset event) (storage_bytes (event_width event)).
Lemma read_event_effect_cell_transport : forall iw cfg source target event original changed,
  read_event_effect iw cfg source event ->
  source(event_allocation event)=Some original -> target(event_allocation event)=Some changed ->
  read_range_cells_agree (allocation_cells original) (allocation_cells changed)
    (event_offset event) (storage_bytes(event_width event)) ->
  read_event_effect iw cfg target event.
Proof.
  intros iw cfg source target event original changed [Mode [known [Present [Bytes Value]]]]
    Original Changed Agree.
  rewrite Original in Present;inversion Present;subst known.
  split;[exact Mode|]. exists changed;split;[exact Changed|]. split;[|exact Value].
  rewrite <-(read_bytes_read_range_agree _ _ _ _ Agree);exact Bytes.
Qed.
Theorem prefix_load_memory_from_recorded_cells : forall iw cfg context instructions environment source target,
  prefix_recorded_read_cells_agree iw cfg context instructions environment source target ->
  prefix_load_memory_agreement iw cfg context instructions environment source target.
Proof.
  intros iw cfg context instructions environment source target Cells id binding args value event Hin Known Recorded.
  destruct (Cells _ _ _ _ _ Hin Known Recorded) as [original [changed [Original [Changed Agree]]]].
  destruct (traced_runtime_load_faithful _ _ _ _ _ _ _ _ Recorded) as [_ [Read _]].
  eapply read_event_effect_cell_transport;eassumption.
Qed.
Lemma prefix_load_memory_agreement_refl : forall iw cfg context instructions environment source,
  prefix_load_memory_agreement iw cfg context instructions environment source source.
Proof.
  intros iw cfg context instructions environment source id binding args value event Hin Known Recorded.
  exact (proj1 (proj2 (traced_runtime_load_faithful _ _ _ _ _ _ _ _ Recorded))).
Qed.

(** Existing nonconflicting-write framing discharges read-set transport without
    requiring whole-allocation equality. Source event order is unchanged. *)
Theorem prefix_load_memory_from_reference_trace : forall iw cfg context instructions environment source trace target,
  reference_trace iw cfg source trace target ->
  (forall id binding args value event,
    In id (readonly_prefix_views instructions) -> environment id=Some binding ->
    traced_runtime_memref_load iw cfg context source binding args=Returned(value,event) ->
    trace_preserves_read trace event) ->
  memory_headers_equal source target /\
  prefix_load_memory_agreement iw cfg context instructions environment source target.
Proof.
  intros iw cfg context instructions environment source trace target Trace Safe.
  split;[eapply reference_trace_headers_equal;exact Trace|].
  intros id binding args value event Hin Known Recorded.
  destruct (traced_runtime_load_faithful _ _ _ _ _ _ _ _ Recorded) as [Valid [Read _]].
  eapply (proj2 (reference_trace_preserves_read iw cfg trace source target event Trace Valid Read
    (Safe _ _ _ _ _ Hin Known Recorded))).
Qed.

Lemma bind_fresh_outside_ids : forall environment result value after id,
  bind_fresh environment result value=Returned after -> id<>result -> after id=environment id.
Proof.
  intros environment result value after id Bind Different;unfold bind_fresh in Bind.
  destruct(environment result);[discriminate|]. inversion Bind;subst.
  rewrite (proj2 (Nat.eqb_neq _ _) Different);reflexivity.
Qed.
Lemma bind_runtime_values_outside_ids : forall ids values environment after,
  bind_runtime_values environment ids values=Returned after ->
  forall id,~In id ids -> after id=environment id.
Proof.
  induction ids as [|result following IH];intros [|value values] environment after Bind id Excluded;
    cbn [bind_runtime_values] in Bind;try discriminate.
  - inversion Bind;reflexivity.
  - destruct(bind_fresh environment result value) as [next|reason| |reason|reason] eqn:Fresh;
      cbn [bind_execution] in Bind;try discriminate.
    rewrite(IH values next after Bind id ltac:(intro H;apply Excluded;cbn;auto)).
    eapply bind_fresh_outside_ids;[exact Fresh|intro E;apply Excluded;cbn;auto].
Qed.

(** Fresh additions preserve the exact predicates consumed by prefix transport.
    Different accumulator bindings can be installed before these additions. *)
Theorem readonly_prefix_fresh_additions : forall instructions observations first second
    added_ids added_values expanded,
  environments_agree_on (readonly_prefix_required_ids instructions observations) first second ->
  prefix_results_fresh instructions second ->
  (forall id,In id (readonly_prefix_required_ids instructions observations) -> ~In id added_ids) ->
  (forall id,In id (readonly_prefix_results instructions) -> ~In id added_ids) ->
  bind_runtime_values second added_ids added_values=Returned expanded ->
  environments_agree_on (readonly_prefix_required_ids instructions observations) first expanded /\
  prefix_results_fresh instructions expanded.
Proof.
  intros instructions observations first second added_ids added_values expanded Agree Fresh ReadFresh ResultFresh Added.
  split.
  - intros id Hin;rewrite(bind_runtime_values_outside_ids _ _ _ _ Added id (ReadFresh id Hin));apply Agree,Hin.
  - intros id Hin;rewrite(bind_runtime_values_outside_ids _ _ _ _ Added id (ResultFresh id Hin));apply Fresh,Hin.
Qed.

Theorem prefix_load_memory_from_nonconflicting_write : forall iw cfg context instructions environment source target write,
  event_valid iw cfg source write -> write_event_effect cfg source target write ->
  (forall id binding args value event,
    In id (readonly_prefix_views instructions) -> environment id=Some binding ->
    traced_runtime_memref_load iw cfg context source binding args=Returned(value,event) ->
    ~byte_conflict write event) ->
  memory_headers_equal source target /\
  prefix_load_memory_agreement iw cfg context instructions environment source target.
Proof.
  intros iw cfg context instructions environment source target write ValidWrite Write Safe.
  split;[eapply write_event_headers_equal;exact Write|].
  intros id binding args value event Hin Known Recorded.
  destruct (traced_runtime_load_faithful _ _ _ _ _ _ _ _ Recorded) as [Valid [Read _]].
  exact (proj2 (nonconflicting_write_preserves_read iw cfg source target write event ValidWrite Valid Write Read
    (Safe _ _ _ _ _ Hin Known Recorded))).
Qed.
