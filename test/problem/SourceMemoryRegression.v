(** Generic memory analyses and source API execution regressions. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding SequenceAdmission.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents Trace TraceFraming.
From Kcert.Analyses Require Import base.AnalysisInterface memory.MemoryQueries.
From Kcert.Framework Require Import SourceApi.
From Kcert.Tests Require Import InputContractRegression SourceAdmissionRegression.
Import ListNotations.
Open Scope Z_scope.
Definition read_facts:admission_facts:=[(0%nat,AdmissionView Store32 4 true false);(7%nat,AdmissionIndex 0 4)].
Definition read_query:={|read_query_view:=0;read_query_index:=7|}.
Example source_facts_establish_initialized_reads : analysis_check _ initialized_reads_analysis read_facts read_query tt=WitnessProved.
Proof. reflexivity. Qed.
Example oversized_index_is_a_violated_read_condition : analysis_check _ initialized_reads_analysis
  [(0%nat,AdmissionView Store32 4 true false);(7%nat,AdmissionIndex 0 5)] read_query tt=WitnessViolated.
Proof. reflexivity. Qed.
Example a_write_permission_is_not_a_read_initialization_fact : analysis_check _ initialized_reads_analysis
  [(0%nat,AdmissionView Store32 4 false true);(7%nat,AdmissionIndex 0 4)] read_query tt=WitnessUnproved.
Proof. reflexivity. Qed.
Definition write_access : byte_access_event := {|event_owner:={|context_block:=0;context_thread:=0|};event_mode:=WriteAccess;
  event_allocation:=1;event_domain:=GlobalDomain;event_base:=512;event_offset:=4;event_width:=Store32;
  event_value:=Bits (Integer W32) 0;event_bytes:=[0;0;0;0]|}.
Definition byte_query id offset:={|footprint_allocation:=id;footprint_offset:=offset|}.
Definition footprint_result id offset:=analysis_check _ byte_footprints_analysis [MemoryEvent write_access] (byte_query id offset) tt.
Example prefix_byte_is_outside_the_actual_write : footprint_result 1 3=WitnessProved.
Proof. reflexivity. Qed.
Example first_written_byte_is_not_framed : footprint_result 1 4=WitnessViolated.
Proof. reflexivity. Qed.
Example last_written_byte_is_not_framed : footprint_result 1 7=WitnessViolated.
Proof. reflexivity. Qed.
Example tail_byte_is_framed : footprint_result 1 8=WitnessProved.
Proof. reflexivity. Qed.
Example another_allocation_is_framed : footprint_result 0 4=WitnessProved.
Proof. reflexivity. Qed.
Example empty_trace_frames_all_bytes : analysis_check _ byte_footprints_analysis [] (byte_query 1 4) tt=WitnessProved.
Proof. reflexivity. Qed.
Definition source_byte n id offset := match source_api_intake target (source false) selector full_schema (values 2) (entries 16) with
  | Some (existT _ session handle)=>match source_api_execute _ session handle (values n) (entries 16) with
      | Returned ([],memory)=>memory_cell memory id offset | _=>None end
  | None=>None end.
Example generic_api_uses_actual_integer_execution : source_byte 2 1 0=Some 249.
Proof. vm_compute;reflexivity. Qed.
Example generic_api_retains_unwritten_tail_bytes : source_byte 2 1 8=None.
Proof. vm_compute;reflexivity. Qed.
Example generic_api_retains_input_bytes : source_byte 2 0 0=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example empty_loop_has_no_output_write : source_byte 0 1 0=None.
Proof. vm_compute;reflexivity. Qed.
