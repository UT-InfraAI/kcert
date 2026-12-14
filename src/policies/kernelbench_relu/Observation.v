(** * Independent caller result and exact observation for ReLU source families. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline Resources.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory MemoryEquivalence Interleaving Barrier Trace
  Progress CollectiveRank OperationalConfluence PhaseAdmission PhaseSchedule StaticScratch AttributedInvocation NormalizedInvocation.
From Kcert.Spec.problem Require Import BaselineSource BaselinePass.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier Baseline.
From Kcert.Policies.kernelbench_relu Require Import Program Specification Plans Model Normalized Initialization Execution.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.

Definition relu_result_cells storage raw address :=
  if (0<=?address)&&(address<?4*relu_count) then relu_input_cells (fun index=>relu_raw (raw index)) address
  else relu_output_initial_cells storage address.
Definition relu_result_memory storage raw := replace_allocation (relu_memory storage raw) 1
  (with_cells (relu_output_allocation storage) (relu_result_cells storage raw)).
Definition relu_observed_result storage raw memory := byte_memory_equiv (relu_result_memory storage raw) memory.
Definition relu_family_contract program input : Prop := exists storage raw,
  relu_storage_valid storage /\ relu_raw_input_valid raw /\ input=relu_invocation_input program storage raw.
Definition relu_output_spec program input memory : Prop := forall storage raw,
  relu_storage_valid storage -> relu_raw_input_valid raw -> input=relu_invocation_input program storage raw ->
    relu_observed_result storage raw memory.
Definition relu_problem_for program : baseline_problem :=
  {|problem_input_contract:=relu_family_contract program;problem_output_spec:=relu_output_spec program;
    problem_output_stable:=fun input first second He Hresult storage raw Hs Hr Ei=>
      byte_memory_equiv_trans _ _ _ (Hresult storage raw Hs Hr Ei) He|}.
Definition relu_baseline_problem := relu_problem_for relu_baseline.
Lemma relu_family_nonempty : forall program,exists input,relu_family_contract program input.
Proof.
  intros;exists (relu_invocation_input program relu_default_storage (fun _=>0)),relu_default_storage,(fun _=>0).
  split;[apply relu_default_storage_valid|];split;[|reflexivity].
  intros index Hi;unfold floating_raw_valid;cbn;lia.
Qed.
Lemma relu_result_memory_frame : forall storage raw id,id<>1%nat -> relu_result_memory storage raw id=relu_memory storage raw id.
Proof. intros;unfold relu_result_memory;apply replace_allocation_other;assumption. Qed.
Lemma relu_result_memory_output : forall storage raw,
  relu_result_memory storage raw 1%nat=Some (with_cells (relu_output_allocation storage) (relu_result_cells storage raw)).
Proof. intros;unfold relu_result_memory;apply replace_allocation_same. Qed.
Lemma relu_result_cells_at : forall storage raw index byte,
  0<=index<relu_count -> (byte<4)%nat -> relu_result_cells storage raw (4*index+Z.of_nat byte)=
    nth_error (encode_integer LittleEndian Store32 (relu_raw (raw index))) byte.
Proof.
  intros storage raw index byte Hi Hb;unfold relu_result_cells.
  assert (Eb:(0<=?4*index+Z.of_nat byte)&&(4*index+Z.of_nat byte<?4*relu_count)=true)
    by (apply Bool.andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia).
  rewrite Eb;exact (relu_input_byte_lookup (fun i=>relu_raw (raw i)) index byte Hi Hb).
Qed.
Lemma relu_result_cells_outside : forall storage raw address,address<0 \/4*relu_count<=address ->
  relu_result_cells storage raw address=relu_output_initial_cells storage address.
Proof.
  intros storage raw address H;unfold relu_result_cells.
  destruct ((0<=?address)&&(address<?4*relu_count)) eqn:E;[|reflexivity].
  apply Bool.andb_true_iff in E as [El Eu];apply Z.leb_le in El;apply Z.ltb_lt in Eu;destruct H;lia.
Qed.
Definition relu_output_complete raw cells := forall index byte,
  0<=index<relu_count -> (byte<4)%nat -> cells (4*index+Z.of_nat byte)=
    nth_error (encode_integer LittleEndian Store32 (relu_raw (raw index))) byte.
Definition relu_output_framed storage (cells:Z->option Z) := forall address,address<0 \/4*relu_count<=address ->cells address=relu_output_initial_cells storage address.
Lemma relu_output_cells_exact : forall storage raw cells,
  relu_output_complete raw cells -> relu_output_framed storage cells -> forall address,cells address=relu_result_cells storage raw address.
Proof.
  intros storage raw cells Hresult Hframe address.
  destruct (Z_lt_ge_dec address 0) as [Hnegative|Hnonnegative].
  - rewrite Hframe,relu_result_cells_outside by (left;exact Hnegative);reflexivity.
  - destruct (Z_le_gt_dec (4*relu_count) address) as [Htail|Hactive].
    + rewrite Hframe,relu_result_cells_outside by (right;exact Htail);reflexivity.
    + pose proof (Z.div_mod address 4 ltac:(lia)) as Eaddress.
      pose proof (Z.mod_pos_bound address 4 ltac:(lia)) as Hmod.
      assert (Hi:0<=address/4<relu_count) by lia.
      assert (Hk:(Z.to_nat (address mod 4)<4)%nat) by (apply Nat2Z.inj_lt;rewrite Z2Nat.id by lia;cbn;lia).
      assert (Eoffset:address=4*(address/4)+Z.of_nat (Z.to_nat (address mod 4))) by (rewrite Z2Nat.id by lia;lia).
      rewrite Eoffset,Hresult,relu_result_cells_at by assumption;reflexivity.
Qed.
Lemma relu_memory_complete_observed : forall storage raw memory cells,
  relu_model_state storage raw memory -> memory 1%nat=Some (with_cells (relu_output_allocation storage) cells) ->
  relu_output_complete raw cells -> relu_output_framed storage cells -> relu_observed_result storage raw memory.
Proof.
  intros storage raw memory cells [Hi [Ho Hother]] Eoutput Hresult Hframe [|[|id]].
  - unfold relu_observed_result,relu_result_memory;rewrite replace_allocation_other by lia;rewrite Hi.
    apply allocation_equiv_refl.
  - unfold relu_observed_result;rewrite relu_result_memory_output,Eoutput;split;[reflexivity|].
    intros address;symmetry;apply relu_output_cells_exact;assumption.
  - unfold relu_observed_result;rewrite relu_result_memory_frame by lia;rewrite Hother by lia;exact I.
Qed.
Lemma relu_observed_caller_projection : forall program storage raw memory,
  relu_observed_result storage raw memory -> relu_observed_result storage raw (caller_result (relu_invocation_input program storage raw) memory).
Proof.
  intros program storage raw memory H [|[|id]];
    cbn [caller_result relu_invocation_input input_caller relu_entries existsb entry_identity Nat.eqb].
  - exact (H 0%nat).
  - exact (H 1%nat).
  - unfold relu_result_memory;rewrite replace_allocation_other by lia;exact I.
Qed.
