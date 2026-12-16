(** * Data-only caller conditions for source-relative problems.
    Signatures come from the source decoder. No execution result, safety flag,
    independence assertion, GPU name, or kernel name occurs in the schema. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeTypes.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding FiniteMemory.
Import ListNotations.
Open Scope Z_scope.

(** The thunk avoids scanning bytes after an earlier condition has failed,
    including after extraction into an eager implementation language. *)
Definition guarded_check (condition:bool) (body:unit->bool) := if condition then body tt else false.
Lemma guarded_check_spec : forall condition body,
  guarded_check condition body=true <-> condition=true /\ body tt=true.
Proof. intros [] body;cbn [guarded_check];intuition congruence. Qed.

Definition argument_view (values:list runtime_binding) position : option memref_descriptor :=
  match nth_error values position with
  | Some (MemrefBinding view) | Some (FloatingMemrefBinding _ view)=>Some view
  | _=>None end.
Definition argument_integer iw (values:list runtime_binding) position : option Z :=
  match nth_error values position with
  | Some (ScalarBinding (Bits ty bits))=>
      if value_wfb iw (Bits ty bits) then Some (signed_bits iw ty bits) else None
  | _=>None end.

(** Expressions denote mathematical integers. Their successful evaluation
    does not establish representability of a source instruction's arithmetic. *)
Inductive contract_expression :=
  | ContractConstant (value:Z)
  | ContractArgument (position:nat)
  | ContractViewOffset (position:nat)
  | ContractAdd (left right:contract_expression)
  | ContractScale (factor:Z) (value:contract_expression).
Fixpoint contract_expression_value iw values expression : option Z :=
  match expression with
  | ContractConstant value=>Some value
  | ContractArgument position=>argument_integer iw values position
  | ContractViewOffset position=>match argument_view values position with
      | Some view=>Some (Z.of_nat (storage_bytes (view_element view))*view_offset view)
      | None=>None end
  | ContractAdd lhs rhs=>match contract_expression_value iw values lhs,contract_expression_value iw values rhs with
      | Some x,Some y=>Some (x+y) | _,_=>None end
  | ContractScale factor value=>match contract_expression_value iw values value with
      | Some x=>Some (factor*x) | None=>None end
  end.

Record scalar_requirement := {
  scalar_argument:nat; scalar_lower:Z; scalar_upper:Z;
}.
Definition scalar_requirement_valid iw values requirement : Prop :=
  exists value,argument_integer iw values (scalar_argument requirement)=Some value /\
    scalar_lower requirement<=value<=scalar_upper requirement.
Definition check_scalar_requirement iw values requirement :=
  match argument_integer iw values (scalar_argument requirement) with
  | Some value=>(scalar_lower requirement<=?value) && (value<=?scalar_upper requirement)
  | None=>false end.
Lemma check_scalar_requirement_spec : forall iw values requirement,
  check_scalar_requirement iw values requirement=true <-> scalar_requirement_valid iw values requirement.
Proof.
  intros;unfold check_scalar_requirement,scalar_requirement_valid.
  destruct (argument_integer _ _ _) as [value|] eqn:E.
  - rewrite Bool.andb_true_iff,!Z.leb_le;split.
    + intros H;exists value;auto.
    + intros [other [Eq H]];inversion Eq;subst;exact H.
  - split;[discriminate|intros [value [Eq _]];discriminate].
Qed.

(** Regions use allocation-relative byte offsets and half-open intervals.
    ContractViewOffset makes a region relative to the argument's first element. *)
Record initialized_region := {
  initialized_start:contract_expression; initialized_length:contract_expression;
}.
Definition initialized_bytes (allocation:byte_allocation) start count : Prop :=
  forall displacement,0<=displacement<count ->
    exists byte,allocation_cells allocation (start+displacement)=Some byte /\ byte_valid byte.
Definition check_initialized_bytes (allocation:byte_allocation) start count :=
  forallb (fun displacement=>match allocation_cells allocation (start+Z.of_nat displacement) with
    | Some byte=>byte_validb byte | None=>false end) (seq 0 (Z.to_nat count)).
Lemma check_initialized_bytes_spec : forall allocation start count,
  0<=count -> (check_initialized_bytes allocation start count=true <-> initialized_bytes allocation start count).
Proof.
  intros allocation start count Hcount;unfold check_initialized_bytes,initialized_bytes;rewrite forallb_forall;split.
  - intros H displacement Hd.
    assert (Hin:In (Z.to_nat displacement) (seq 0 (Z.to_nat count))) by (apply in_seq;lia).
    specialize (H _ Hin);rewrite Z2Nat.id in H by lia.
    destruct (allocation_cells _ _) as [byte|] eqn:E;[|discriminate].
    exists byte;split;[reflexivity|apply byte_validb_spec;exact H].
  - intros H displacement Hin;apply in_seq in Hin.
    destruct (H (Z.of_nat displacement) ltac:(lia)) as [byte [E Hb]].
    rewrite E;apply byte_validb_spec;exact Hb.
Qed.
Definition initialized_region_valid iw values allocation region : Prop :=
  exists start count,contract_expression_value iw values (initialized_start region)=Some start /\
    contract_expression_value iw values (initialized_length region)=Some count /\
    0<=start /\ 0<=count /\ start+count<=allocation_size allocation /\ initialized_bytes allocation start count.
Definition check_initialized_region iw values allocation region :=
  match contract_expression_value iw values (initialized_start region),contract_expression_value iw values (initialized_length region) with
  | Some start,Some count=>guarded_check ((0<=?start) && (0<=?count) && (start+count<=?allocation_size allocation))
      (fun _=>check_initialized_bytes allocation start count)
  | _,_=>false end.
Lemma check_initialized_region_spec : forall iw values allocation region,
  check_initialized_region iw values allocation region=true <-> initialized_region_valid iw values allocation region.
Proof.
  intros;unfold check_initialized_region,initialized_region_valid.
  destruct (contract_expression_value _ _ (initialized_start _)) as [start|] eqn:Es;
    destruct (contract_expression_value _ _ (initialized_length _)) as [count|] eqn:Ec;
    try (split;[discriminate|intros [s [c [Hs [Hc _]]]];discriminate]).
  rewrite guarded_check_spec,!Bool.andb_true_iff,!Z.leb_le;split.
  - intros [[[Hs Hc] Hb] Hi];exists start,count;repeat split;try assumption;try reflexivity.
    apply check_initialized_bytes_spec;assumption.
  - intros [s [c [Hs [Hc [Hstart [Hcount [Hbound Hi]]]]]]];inversion Hs;inversion Hc;subst s c.
    repeat split;try assumption;apply check_initialized_bytes_spec;assumption.
Qed.

Record buffer_requirement := {
  buffer_argument:nat; buffer_alignment:Z;
  buffer_readable:bool; buffer_writable:bool;
  buffer_initialized:list initialized_region;
}.
Definition view_mapping_aligned bindings view alignment : Prop :=
  exists mapping,lookup_mapping (view_allocation view) bindings=Some mapping /\
    (mapping_virtual_base mapping+Z.of_nat (storage_bytes (view_element view))*view_offset view) mod alignment=0.
Definition check_view_mapping_alignment bindings view alignment :=
  match lookup_mapping (view_allocation view) bindings with
  | Some mapping=>(mapping_virtual_base mapping+Z.of_nat (storage_bytes (view_element view))*view_offset view) mod alignment =? 0
  | None=>false end.
Lemma check_view_mapping_alignment_spec : forall bindings view alignment,
  check_view_mapping_alignment bindings view alignment=true <-> view_mapping_aligned bindings view alignment.
Proof.
  intros;unfold check_view_mapping_alignment,view_mapping_aligned.
  destruct (lookup_mapping _ _) as [mapping|] eqn:E.
  - rewrite Z.eqb_eq;split;[intros H;exists mapping;auto|intros [other [Eq H]];inversion Eq;subst;exact H].
  - split;[discriminate|intros [mapping [Eq _]];discriminate].
Qed.
Definition buffer_requirement_valid iw values memory bindings requirement : Prop :=
  exists view allocation,argument_view values (buffer_argument requirement)=Some view /\
    memory (view_allocation view)=Some allocation /\
    0<buffer_alignment requirement /\
    (allocation_base allocation+Z.of_nat (storage_bytes (view_element view))*view_offset view) mod buffer_alignment requirement=0 /\
    view_mapping_aligned bindings view (buffer_alignment requirement) /\
    (buffer_readable requirement=true -> allocation_readable allocation=true) /\
    (buffer_writable requirement=true -> allocation_writable allocation=true) /\
    Forall (initialized_region_valid iw values allocation) (buffer_initialized requirement).
Definition permission_requirement required actual := negb required || actual.
Lemma permission_requirement_spec : forall required actual,
  permission_requirement required actual=true <-> (required=true -> actual=true).
Proof. intros [] [];cbn;tauto || congruence. Qed.
Definition check_buffer_requirement iw values (memory:byte_memory) bindings requirement :=
  match argument_view values (buffer_argument requirement) with
  | Some view=>match memory (view_allocation view) with
    | Some allocation=>guarded_check ((0<?buffer_alignment requirement) &&
        ((allocation_base allocation+Z.of_nat (storage_bytes (view_element view))*view_offset view) mod buffer_alignment requirement =? 0) &&
        check_view_mapping_alignment bindings view (buffer_alignment requirement) &&
        permission_requirement (buffer_readable requirement) (allocation_readable allocation) &&
        permission_requirement (buffer_writable requirement) (allocation_writable allocation))
        (fun _=>forallb (check_initialized_region iw values allocation) (buffer_initialized requirement))
    | None=>false end
  | None=>false end.
Lemma check_buffer_requirement_spec : forall iw values memory bindings requirement,
  check_buffer_requirement iw values memory bindings requirement=true <-> buffer_requirement_valid iw values memory bindings requirement.
Proof.
  intros;unfold check_buffer_requirement,buffer_requirement_valid.
  destruct (argument_view _ _) as [view|] eqn:Ev.
  - destruct (memory (view_allocation view)) as [allocation|] eqn:Ea.
    + rewrite guarded_check_spec,!Bool.andb_true_iff,Z.ltb_lt,Z.eqb_eq,check_view_mapping_alignment_spec,!permission_requirement_spec,forallb_forall.
      setoid_rewrite check_initialized_region_spec;rewrite <- Forall_forall;split.
      * intros [[[[[Hp Halign] Hmapping] Hr] Hw] Hi];exists view,allocation;tauto.
      * intros [v [a [Hv [Ha Hrest]]]];inversion Hv;subst v;rewrite Ea in Ha;inversion Ha;subst a;tauto.
    + split;[discriminate|].
      intros [v [a [Hv [Ha _]]]];inversion Hv;subst v;rewrite Ea in Ha;discriminate.
  - split;[discriminate|intros [v [a [Hv _]]];discriminate].
Qed.

Definition argument_separation values (pair:nat*nat) : Prop :=
  exists left right,argument_view values (fst pair)=Some left /\ argument_view values (snd pair)=Some right /\
    view_allocation left<>view_allocation right.
Definition check_argument_separation values (pair:nat*nat) :=
  match argument_view values (fst pair),argument_view values (snd pair) with
  | Some lhs,Some rhs=>negb (Nat.eqb (view_allocation lhs) (view_allocation rhs))
  | _,_=>false end.
Lemma check_argument_separation_spec : forall values pair,
  check_argument_separation values pair=true <-> argument_separation values pair.
Proof.
  intros;unfold check_argument_separation,argument_separation.
  destruct (argument_view _ (fst _)) as [left|] eqn:El;
    destruct (argument_view _ (snd _)) as [right|] eqn:Er;
    try (split;[discriminate|intros [l [r [Hl [Hr _]]]];discriminate]).
  rewrite Bool.negb_true_iff,Nat.eqb_neq;split.
  - intros H;exists left,right;auto.
  - intros [l [r [Hl [Hr H]]]];inversion Hl;inversion Hr;subst;exact H.
Qed.

Definition caller_view_valid iw cfg memory view : Prop :=
  view_space view=GlobalSpace /\ admit_descriptor iw cfg memory view=Returned tt /\
  exists allocation,memory (view_allocation view)=Some allocation /\ allocation_live allocation=true.
Definition check_caller_view iw cfg (memory:byte_memory) view :=
  space_eqb (view_space view) GlobalSpace &&
  match admit_descriptor iw cfg memory view,memory (view_allocation view) with
  | Returned _,Some allocation=>allocation_live allocation | _,_=>false end.
Lemma check_caller_view_spec : forall iw cfg memory view,
  check_caller_view iw cfg memory view=true <-> caller_view_valid iw cfg memory view.
Proof.
  intros;unfold check_caller_view,caller_view_valid;rewrite Bool.andb_true_iff,space_eqb_spec.
  destruct (admit_descriptor _ _ _ _) as [[]|r| |r|r] eqn:Ed;
    destruct (memory (view_allocation view)) as [allocation|] eqn:Ea;
    try (split;[intros [_ H];discriminate|intros [_ [H _]];discriminate]);
    try (split;[intros [_ H];discriminate|intros [_ [_ [a [H _]]]];discriminate]).
  split;[intros [Hs Hl];split;[exact Hs|];split;[reflexivity|exists allocation;auto]|].
  intros [Hs [_ [a [Ha Hl]]]];inversion Ha;subst;auto.
Qed.
Definition caller_binding_valid iw cfg memory binding : Prop := match binding with
  | ScalarBinding (Bits ty bits)=>value_well_formed iw (Bits ty bits)
  | ScalarBinding (Poison _)=>False
  | MemrefBinding view | FloatingMemrefBinding _ view=>caller_view_valid iw cfg memory view
  | FloatingBinding (FloatBits format raw)=>floating_raw_valid format raw
  | FloatingBinding (FloatPoison _)=>False end.
Definition check_caller_binding iw cfg memory binding := match binding with
  | ScalarBinding (Bits ty bits)=>value_wfb iw (Bits ty bits)
  | ScalarBinding (Poison _)=>false
  | MemrefBinding view | FloatingMemrefBinding _ view=>check_caller_view iw cfg memory view
  | FloatingBinding (FloatBits format raw)=>floating_raw_validb format raw
  | FloatingBinding (FloatPoison _)=>false end.
Lemma check_caller_binding_spec : forall iw cfg memory binding,
  check_caller_binding iw cfg memory binding=true <-> caller_binding_valid iw cfg memory binding.
Proof.
  intros iw cfg memory [ [ty bits|ty] |view|[format raw|format]|format view];cbn [check_caller_binding caller_binding_valid].
  - apply value_wfb_spec.
  - split;[discriminate|contradiction].
  - apply check_caller_view_spec.
  - apply floating_raw_validb_spec.
  - split;[discriminate|contradiction].
  - apply check_caller_view_spec.
Qed.

Record input_contract_schema := {
  contract_scalars:list scalar_requirement;
  contract_buffers:list buffer_requirement;
  contract_separations:list (nat*nat);
}.
Definition input_contract_valid iw cfg signature schema values entries : Prop :=
  runtime_arguments_valid iw signature values /\
  NoDup (map entry_identity entries) /\ canonical_bindings_valid cfg (listed_memory entries) (listed_bindings entries) /\
  Forall (caller_binding_valid iw cfg (listed_memory entries)) values /\
  Forall (scalar_requirement_valid iw values) (contract_scalars schema) /\
  Forall (buffer_requirement_valid iw values (listed_memory entries) (listed_bindings entries)) (contract_buffers schema) /\
  Forall (argument_separation values) (contract_separations schema).
Definition check_input_contract iw cfg signature schema values entries :=
  guarded_check (runtime_arguments_check iw signature values && check_finite_memory cfg entries &&
  forallb (check_caller_binding iw cfg (listed_memory entries)) values &&
  forallb (check_scalar_requirement iw values) (contract_scalars schema)) (fun _=>
  forallb (check_buffer_requirement iw values (listed_memory entries) (listed_bindings entries)) (contract_buffers schema) &&
  forallb (check_argument_separation values) (contract_separations schema)).
Theorem check_input_contract_spec : forall iw cfg signature schema values entries,
  check_input_contract iw cfg signature schema values entries=true <-> input_contract_valid iw cfg signature schema values entries.
Proof.
  intros;unfold check_input_contract,input_contract_valid,check_finite_memory.
  rewrite guarded_check_spec,!Bool.andb_true_iff,runtime_arguments_check_spec,entry_ids_distinctb_spec,check_canonical_bindings_spec,!forallb_forall.
  setoid_rewrite check_caller_binding_spec;setoid_rewrite check_scalar_requirement_spec;
    setoid_rewrite check_buffer_requirement_spec;setoid_rewrite check_argument_separation_spec.
  rewrite !Forall_forall;tauto.
Qed.
Theorem input_contract_memory_disjoint : forall iw cfg signature schema values entries,
  input_contract_valid iw cfg signature schema values entries -> allocations_disjoint (listed_memory entries).
Proof.
  intros iw cfg signature schema values entries [_ [_ [Hbindings _]]].
  eapply canonical_bindings_allocations_disjoint;[exact Hbindings|apply listed_memory_bindings_cover].
Qed.

(** A checked witness establishes satisfiability only. It is not a kernel
    execution sample and does not supply source admission for other inputs. *)
Record inhabited_input_contract iw cfg signature schema := {
  contract_witness_values:list runtime_binding;
  contract_witness_entries:list allocation_entry;
  contract_witness_valid:input_contract_valid iw cfg signature schema contract_witness_values contract_witness_entries;
}.
Definition validate_input_contract iw cfg signature schema (values:list runtime_binding) (entries:list allocation_entry)
  : option (inhabited_input_contract iw cfg signature schema).
Proof.
  destruct (check_input_contract iw cfg signature schema values entries) eqn:E.
  - exact (Some {|contract_witness_values:=values;contract_witness_entries:=entries;
      contract_witness_valid:=proj1 (check_input_contract_spec _ _ _ _ _ _) E|}).
  - exact None.
Defined.
Theorem validated_input_contract_nonempty : forall iw cfg signature schema (validated:inhabited_input_contract iw cfg signature schema),
  exists values entries,input_contract_valid iw cfg signature schema values entries.
Proof. intros;exists (contract_witness_values _ _ _ _ validated),(contract_witness_entries _ _ _ _ validated);apply contract_witness_valid. Qed.
