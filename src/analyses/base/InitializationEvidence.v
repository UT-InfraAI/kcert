(** * Caller-bound initialization checkers and shared contract validation.
    An evidence checker must justify bytes in the exact allocation table.
    Compact sources supply this proof without enumerating represented bytes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import RuntimeBinding RuntimeTypes.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref AddressBinding FiniteMemory CompactMemory.
From Kcert.Spec.problem Require Import InputContract.
Import ListNotations.
Open Scope Z_scope.

Record initialization_evidence entries := {
  evidence_initialized:nat->Z->Z->bool;
  evidence_initialized_sound:forall identity allocation start count,
    listed_memory entries identity=Some allocation -> evidence_initialized identity start count=true ->
    initialized_bytes allocation start count;
}.
Definition compact_initialization_evidence entries : initialization_evidence (compact_entries entries) :=
  {|evidence_initialized:=compact_initialization_check entries;
    evidence_initialized_sound:=compact_initialization_check_sound entries|}.
Definition check_region_evidence iw values entries (evidence:initialization_evidence entries) identity allocation region :=
  match contract_expression_value iw values (initialized_start region),contract_expression_value iw values (initialized_length region) with
  | Some start,Some count=>(0<=?start) && (0<=?count) && (start+count<=?allocation_size allocation) &&
      evidence_initialized _ evidence identity start count
  | _,_=>false end.
Theorem checked_region_evidence : forall iw values entries evidence identity allocation region,
  listed_memory entries identity=Some allocation ->
  check_region_evidence iw values entries evidence identity allocation region=true ->
  initialized_region_valid iw values allocation region.
Proof.
  intros iw values entries evidence identity allocation region E H;unfold check_region_evidence in H.
  destruct (contract_expression_value _ _ (initialized_start _)) as [start|] eqn:Es;[|discriminate].
  destruct (contract_expression_value _ _ (initialized_length _)) as [count|] eqn:Ec;[|discriminate].
  repeat rewrite Bool.andb_true_iff in H;destruct H as [[[Hs Hc] Hb] Hi];apply Z.leb_le in Hs,Hc,Hb.
  exists start,count;repeat split;try assumption;try reflexivity.
  eapply evidence_initialized_sound;eassumption.
Qed.
Definition check_buffer_evidence iw values entries evidence requirement :=
  match argument_view values (buffer_argument requirement) with
  | Some view=>match listed_memory entries (view_allocation view) with
    | Some allocation=>guarded_check ((0<?buffer_alignment requirement) &&
        ((allocation_base allocation+Z.of_nat (storage_bytes (view_element view))*view_offset view) mod buffer_alignment requirement =? 0) &&
        check_view_mapping_alignment (listed_bindings entries) view (buffer_alignment requirement) &&
        permission_requirement (buffer_readable requirement) (allocation_readable allocation) &&
        permission_requirement (buffer_writable requirement) (allocation_writable allocation))
        (fun _=>forallb (check_region_evidence iw values entries evidence (view_allocation view) allocation)
          (buffer_initialized requirement))
    | None=>false end
  | None=>false end.
Theorem checked_buffer_evidence : forall iw values entries evidence requirement,
  check_buffer_evidence iw values entries evidence requirement=true ->
  buffer_requirement_valid iw values (listed_memory entries) (listed_bindings entries) requirement.
Proof.
  intros iw values entries evidence requirement H;unfold check_buffer_evidence in H.
  destruct (argument_view _ _) as [view|] eqn:Ev;[|discriminate].
  destruct (listed_memory _ _) as [allocation|] eqn:Ea;[|discriminate].
  rewrite guarded_check_spec,!Bool.andb_true_iff,Z.ltb_lt,Z.eqb_eq,check_view_mapping_alignment_spec,
    !permission_requirement_spec,forallb_forall in H.
  destruct H as [[[[[Hp Ha] Hmapping] Hr] Hw] Hi].
  exists view,allocation;split;[exact Ev|];split;[exact Ea|];repeat split;try assumption.
  apply Forall_forall;intros region Hin;eapply checked_region_evidence;[exact Ea|apply Hi;exact Hin].
Qed.
Definition check_input_contract_evidence iw cfg signature schema values entries evidence :=
  guarded_check (runtime_arguments_check iw signature values && check_finite_memory cfg entries &&
    forallb (check_caller_binding iw cfg (listed_memory entries)) values &&
    forallb (check_scalar_requirement iw values) (contract_scalars schema)) (fun _=>
    forallb (check_buffer_evidence iw values entries evidence) (contract_buffers schema) &&
    forallb (check_argument_separation values) (contract_separations schema)).
Theorem checked_input_contract_evidence : forall iw cfg signature schema values entries evidence,
  check_input_contract_evidence iw cfg signature schema values entries evidence=true ->
  input_contract_valid iw cfg signature schema values entries.
Proof.
  intros iw cfg signature schema values entries evidence H.
  unfold check_input_contract_evidence,check_finite_memory in H.
  rewrite guarded_check_spec,!Bool.andb_true_iff,runtime_arguments_check_spec,entry_ids_distinctb_spec,
    check_canonical_bindings_spec,!forallb_forall in H.
  setoid_rewrite check_caller_binding_spec in H;setoid_rewrite check_scalar_requirement_spec in H;
    setoid_rewrite check_argument_separation_spec in H.
  destruct H as [[[ [Ht [Hd Hm]] Hvalues] Hscalar] [Hbuffer Hseparation]].
  unfold input_contract_valid;split;[exact Ht|];split;[exact Hd|];split;[exact Hm|];
    split;[apply Forall_forall;exact Hvalues|];split;[apply Forall_forall;exact Hscalar|];
    split;[|apply Forall_forall;exact Hseparation].
  apply Forall_forall;intros requirement Hin;apply checked_buffer_evidence with evidence;apply Hbuffer;exact Hin.
Qed.
Definition validate_input_contract_evidence iw cfg signature schema (values:list runtime_binding)
  (entries:list allocation_entry) (evidence:initialization_evidence entries)
  : option (inhabited_input_contract iw cfg signature schema).
Proof.
  destruct (check_input_contract_evidence iw cfg signature schema values entries evidence) eqn:E;[|exact None].
  exact (Some {|contract_witness_values:=values;contract_witness_entries:=entries;
    contract_witness_valid:=checked_input_contract_evidence _ _ _ _ _ _ _ E|}).
Defined.
