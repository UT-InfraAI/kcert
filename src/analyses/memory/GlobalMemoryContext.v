(** * Exact global-memory execution across physical access contexts.
    No value or storage representation changes when the owner changes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence AddressBinding FiniteMemory Invocation MemoryTotality.

Definition memory_global_domains (memory:byte_memory) :=
  forall id allocation,memory id=Some allocation -> allocation_domain allocation=GlobalDomain.
Theorem caller_memory_global_domains : forall entries,
  caller_globalsb entries=true -> memory_global_domains (listed_memory entries).
Proof. intros entries H id allocation E;eapply checked_caller_global;eassumption. Qed.
Theorem headers_preserve_global_domains : forall original memory,
  memory_headers_equal original memory -> memory_global_domains original -> memory_global_domains memory.
Proof.
  intros original memory Hheaders Hglobal id allocation E;specialize (Hheaders id);rewrite E in Hheaders.
  destruct (original id) as [before|] eqn:Ebefore;cbn in Hheaders;[|discriminate].
  injection Hheaders as Hheader.
  assert (Hd:allocation_domain before=allocation_domain allocation) by (unfold allocation_header in Hheader;congruence).
  rewrite <-Hd;eapply Hglobal;exact Ebefore.
Qed.
Lemma global_byte_access_context : forall cfg first second mode allocation offset width,
  allocation_domain allocation=GlobalDomain ->
  byte_access_check cfg first mode allocation offset width=byte_access_check cfg second mode allocation offset width.
Proof. intros;unfold byte_access_check;rewrite H;reflexivity. Qed.
Theorem global_byte_load_context : forall iw cfg first second memory id offset width,
  memory_global_domains memory -> eval_byte_load iw cfg first memory id offset width=eval_byte_load iw cfg second memory id offset width.
Proof.
  intros iw cfg first second memory id offset width Hglobal;unfold eval_byte_load.
  destruct (memory id) as [allocation|] eqn:E;[|reflexivity].
  rewrite (global_byte_access_context cfg first second ReadAccess allocation offset width (Hglobal _ _ E));reflexivity.
Qed.
Theorem global_byte_store_context : forall iw cfg first second memory id offset width value,
  memory_global_domains memory -> eval_byte_store iw cfg first memory id offset width value=eval_byte_store iw cfg second memory id offset width value.
Proof.
  intros iw cfg first second memory id offset width value Hglobal;unfold eval_byte_store;destruct value;[|reflexivity].
  destruct (memory id) as [allocation|] eqn:E;[|reflexivity].
  rewrite (global_byte_access_context cfg first second WriteAccess allocation offset width (Hglobal _ _ E));reflexivity.
Qed.
Theorem global_memref_load_context : forall iw cfg first second memory view args,
  memory_global_domains memory -> eval_memref_load iw cfg first memory view args=eval_memref_load iw cfg second memory view args.
Proof. intros;unfold eval_memref_load.
  destruct (admit_descriptor iw cfg memory view) as [[]|r| |r|r];cbn [bind_execution];try reflexivity.
  destruct (resolve_memref_access iw view args) as [offset|r| |r|r];cbn [bind_execution];try reflexivity.
  apply global_byte_load_context;exact H. Qed.
Theorem global_memref_store_context : forall iw cfg first second memory view args value,
  memory_global_domains memory -> eval_memref_store iw cfg first memory view args value=eval_memref_store iw cfg second memory view args value.
Proof. intros;unfold eval_memref_store.
  destruct (admit_descriptor iw cfg memory view) as [[]|r| |r|r];cbn [bind_execution];try reflexivity.
  destruct (resolve_memref_access iw view args) as [offset|r| |r|r];cbn [bind_execution];try reflexivity.
  apply global_byte_store_context;exact H. Qed.
Theorem global_runtime_load_context : forall iw cfg first second memory source args,
  memory_global_domains memory -> eval_runtime_memref_load iw cfg first memory source args=eval_runtime_memref_load iw cfg second memory source args.
Proof.
  intros;rewrite !runtime_load_erasure_equation;destruct (runtime_view_check source);[|reflexivity].
  destruct (runtime_view_layout source) as [view|];[|reflexivity].
  rewrite (global_memref_load_context iw cfg first second memory view args H);reflexivity.
Qed.
Theorem global_runtime_store_context : forall iw cfg first second memory source args value,
  memory_global_domains memory -> eval_runtime_memref_store iw cfg first memory source args value=eval_runtime_memref_store iw cfg second memory source args value.
Proof.
  intros;rewrite !runtime_store_erasure_equation;destruct (runtime_view_check source);[|reflexivity].
  destruct (runtime_view_layout source) as [view|];[|reflexivity].
  destruct (runtime_store_value source value) as [container|r| |r|r];cbn [bind_execution];try reflexivity.
  apply global_memref_store_context;exact H.
Qed.

Theorem runtime_store_global_domains : forall iw cfg context memory source args value final,
  memory_global_domains memory -> eval_runtime_memref_store iw cfg context memory source args value=Returned final ->
  memory_global_domains final.
Proof.
  intros iw cfg context memory source args value final Hglobal E;rewrite runtime_store_erasure_equation in E.
  destruct (runtime_view_check source);[|discriminate].
  destruct (runtime_view_layout source) as [view|];[|discriminate].
  destruct (runtime_store_value source value) as [container|r| |r|r];cbn [bind_execution] in E;try discriminate.
  pose proof (memref_store_initialized_extension _ _ _ _ _ _ _ _ E) as Hextension.
  intros id allocation Efinal;specialize (Hextension id);rewrite Efinal in Hextension.
  destruct (memory id) as [before|] eqn:Ebefore;[|contradiction].
  destruct Hextension as [Hheader Hcells].
  assert (Hd:allocation_domain before=allocation_domain allocation) by (unfold allocation_header in Hheader;congruence).
  rewrite <-Hd;eapply Hglobal;exact Ebefore.
Qed.
