(** Global and workgroup accesses retain their exact values when the
    physical thread changes inside one block. Private allocations are excluded. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence AddressBinding FiniteMemory Invocation MemoryTotality.

Definition memory_nonprivate_domains (memory:byte_memory) :=
  forall id allocation,memory id=Some allocation ->
  match allocation_domain allocation with PrivateDomain _ _=>False|_=>True end.
Theorem headers_preserve_nonprivate_domains : forall original memory,
  memory_headers_equal original memory -> memory_nonprivate_domains original -> memory_nonprivate_domains memory.
Proof.
  intros original memory Hheaders Hglobal id allocation E;specialize (Hheaders id);rewrite E in Hheaders.
  destruct (original id) as [before|] eqn:Ebefore;cbn in Hheaders;[|discriminate].
  injection Hheaders as Hheader.
  assert (Hd:allocation_domain before=allocation_domain allocation) by (unfold allocation_header in Hheader;congruence).
  rewrite <-Hd;eapply Hglobal;exact Ebefore.
Qed.
Lemma workgroup_byte_access_context : forall cfg first second mode allocation offset width,
  context_block first=context_block second ->
  (match allocation_domain allocation with PrivateDomain _ _=>False|_=>True end) ->
  byte_access_check cfg first mode allocation offset width=byte_access_check cfg second mode allocation offset width.
Proof.
 intros cfg first second mode allocation offset width Block Domain;unfold byte_access_check,domain_visibleb.
 destruct(allocation_domain allocation);[reflexivity|rewrite Block;reflexivity|contradiction].
Qed.
Theorem workgroup_byte_load_context : forall iw cfg first second memory id offset width,
  memory_nonprivate_domains memory -> context_block first=context_block second -> eval_byte_load iw cfg first memory id offset width=eval_byte_load iw cfg second memory id offset width.
Proof.
  intros iw cfg first second memory id offset width Hglobal Block;unfold eval_byte_load.
  destruct (memory id) as [allocation|] eqn:E;[|reflexivity].
  rewrite (workgroup_byte_access_context cfg first second ReadAccess allocation offset width Block (Hglobal _ _ E));reflexivity.
Qed.
Theorem workgroup_byte_store_context : forall iw cfg first second memory id offset width value,
  memory_nonprivate_domains memory -> context_block first=context_block second -> eval_byte_store iw cfg first memory id offset width value=eval_byte_store iw cfg second memory id offset width value.
Proof.
  intros iw cfg first second memory id offset width value Hglobal Block;unfold eval_byte_store;destruct value;[|reflexivity].
  destruct (memory id) as [allocation|] eqn:E;[|reflexivity].
  rewrite (workgroup_byte_access_context cfg first second WriteAccess allocation offset width Block (Hglobal _ _ E));reflexivity.
Qed.
Theorem workgroup_memref_load_context : forall iw cfg first second memory view args,
  memory_nonprivate_domains memory -> context_block first=context_block second -> eval_memref_load iw cfg first memory view args=eval_memref_load iw cfg second memory view args.
Proof. intros;unfold eval_memref_load.
  destruct (admit_descriptor iw cfg memory view) as [[]|r| |r|r];cbn [bind_execution];try reflexivity.
  destruct (resolve_memref_access iw view args) as [offset|r| |r|r];cbn [bind_execution];try reflexivity.
  apply workgroup_byte_load_context;assumption. Qed.
Theorem workgroup_memref_store_context : forall iw cfg first second memory view args value,
  memory_nonprivate_domains memory -> context_block first=context_block second -> eval_memref_store iw cfg first memory view args value=eval_memref_store iw cfg second memory view args value.
Proof. intros;unfold eval_memref_store.
  destruct (admit_descriptor iw cfg memory view) as [[]|r| |r|r];cbn [bind_execution];try reflexivity.
  destruct (resolve_memref_access iw view args) as [offset|r| |r|r];cbn [bind_execution];try reflexivity.
  apply workgroup_byte_store_context;assumption. Qed.
Theorem workgroup_runtime_load_context : forall iw cfg first second memory source args,
  memory_nonprivate_domains memory -> context_block first=context_block second -> eval_runtime_memref_load iw cfg first memory source args=eval_runtime_memref_load iw cfg second memory source args.
Proof.
  intros;rewrite !runtime_load_erasure_equation;destruct (runtime_view_check source);[|reflexivity].
  destruct (runtime_view_layout source) as [view|];[|reflexivity].
  rewrite (workgroup_memref_load_context iw cfg first second memory view args H H0);reflexivity.
Qed.
Theorem workgroup_runtime_store_context : forall iw cfg first second memory source args value,
  memory_nonprivate_domains memory -> context_block first=context_block second -> eval_runtime_memref_store iw cfg first memory source args value=eval_runtime_memref_store iw cfg second memory source args value.
Proof.
  intros;rewrite !runtime_store_erasure_equation;destruct (runtime_view_check source);[|reflexivity].
  destruct (runtime_view_layout source) as [view|];[|reflexivity].
  destruct (runtime_store_value source value) as [container|r| |r|r];cbn [bind_execution];try reflexivity.
  apply workgroup_memref_store_context;assumption.
Qed.

Theorem runtime_store_nonprivate_domains : forall iw cfg context memory source args value final,
  memory_nonprivate_domains memory -> eval_runtime_memref_store iw cfg context memory source args value=Returned final ->
  memory_nonprivate_domains final.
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
