(** Postprojection norm guard for the captured GPT head layout.
    All per-vector words are loaded from the caller's current allocation,
    with depth-major physical K and row-major Q. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import RuntimeBinding RuntimeTypes.
From Kcert.Spec.machine Require Import Memref ByteMemory FiniteMemory LaunchContext.
From Kcert.Spec.problem Require Import ValuePremise InputContract.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Analyses.attention Require Import SdpaNormGuard.
From Kcert.Framework Require Import SourceApi SourceSubgroupAdmission.
Import ListNotations.
Open Scope Z_scope.

Definition sdpa_norm_gptb p l d scale :=
 (p=?1024) && (l=?512) && (d=?96) && (scale=?1037108716).
Definition sdpa_norm_caller target pairs len depth (q k:nat) values entries :=
 let read id packed cap := match argument_view values id with
 | Some v=>sdpa_norm_matrixb packed pairs len depth cap
     (premise_word (source_contract_index target) (source_contract_memory target)
       (execution_access_context (source_subgroup_context target)) (listed_memory entries) v)
 | None=>false end in
 read q false 128 && read k true 128.


Theorem sdpa_norm_caller_rows : forall target pairs len depth q k values entries,
 sdpa_norm_caller target pairs len depth q k values entries=true ->
 exists qview kview, argument_view values q=Some qview /\ argument_view values k=Some kview /\
 forall r,(r<Z.to_nat(pairs*len))%nat ->
 let read v:=premise_word (source_contract_index target) (source_contract_memory target)
       (execution_access_context (source_subgroup_context target)) (listed_memory entries) v in
 sdpa_norm_rowb (Z.to_nat depth) (fun i=>read qview (sdpa_norm_index false len depth (Z.of_nat r)(Z.of_nat i))) 128=true /\
 sdpa_norm_rowb (Z.to_nat depth) (fun i=>read kview (sdpa_norm_index true len depth (Z.of_nat r)(Z.of_nat i))) 128=true.
Proof.
 intros target pairs len depth q k values entries;unfold sdpa_norm_caller.
 destruct(argument_view values q)as[qv|]eqn:Q;[|discriminate].
 destruct(argument_view values k)as[kv|]eqn:K;[|rewrite Bool.andb_false_r;discriminate].
 rewrite Bool.andb_true_iff;intros [A B];exists qv,kv;split;[reflexivity|split;[reflexivity|]].
 intros r R;cbn zeta;split;eapply sdpa_norm_matrix_row;eauto.
Qed.
