(** * Sharded Multi-GPU Pipeline Program IR (Layer 0 Spec)

    Extends [Kcert.Spec.ir.PipelineProgram] with explicit per-buffer multi-GPU
    distribution annotations ([buffer_distribution]) and typed collective stages
    ([CollectiveStage]) interleaved with single-GPU [LocalComputeStage] calls.

    Provides:
    - Decidable distribution & collective-stage transition checker
      ([sharded_pipeline_ok])
    - Soundness theorems ([sharded_pipeline_ok_world_pos],
      [sharded_pipeline_ok_collective_dist_sound])
    - Faithful single-GPU embedding ([single_gpu_pipeline_embeds])
    - Concrete verified example [gemm_allreduce_rmsnorm_sharded_pipeline]

    Zero custom axioms. Zero Admitted. *)

From Stdlib Require Import Strings.String Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import PipelineProgram.
From Kcert.Spec.machine Require Import ByteEncoding.
From Kcert.Spec.problem Require Import InputContract.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Buffer Distributions & Collective Stage Types *)

Inductive buffer_distribution :=
  | DistReplicated
  | DistSharded (axis : nat) (shard_elems : Z)
  | DistPartialSum
  | DistSymmetricScratch (elem_bytes : Z).

Inductive collective_stage_kind :=
  | CollAllReduce
  | CollReduceScatter
  | CollAllGather
  | CollAllToAll
  | CollRingAttentionKV.

Record collective_stage_call := {
  csc_id : string;
  csc_kind : collective_stage_kind;
  csc_input_buf : nat;
  csc_output_buf : nat;
  csc_scratch_buf : nat;
}.

Inductive sharded_stage :=
  | LocalComputeStage (stage : pipeline_stage_call)
  | CollectiveStage (cstage : collective_stage_call).

Record sharded_pipeline_program := {
  spp_world_size : nat;
  spp_base : pipeline_program;
  spp_dists : list buffer_distribution;
  spp_stages : list sharded_stage;
}.

(** ** 2. Distribution Well-Formedness & Legal Collective Transitions *)

Definition buffer_dist_wfb (d : buffer_distribution) : bool :=
  match d with
  | DistReplicated => true
  | DistSharded _ shard_elems => 0 <? shard_elems
  | DistPartialSum => true
  | DistSymmetricScratch elem_bytes => 0 <? elem_bytes
  end.

Definition collective_transition_valid (kind : collective_stage_kind)
    (d_in d_out : buffer_distribution) : Prop :=
  match kind, d_in, d_out with
  | CollAllReduce, DistPartialSum, DistReplicated => True
  | CollReduceScatter, DistPartialSum, DistSharded _ _ => True
  | CollAllGather, DistSharded _ _, DistReplicated => True
  | CollAllToAll, DistSharded _ _, DistSharded _ _ => True
  | CollRingAttentionKV, DistSharded _ _, DistSharded _ _ => True
  | _, _, _ => False
  end.

Definition collective_transition_validb (kind : collective_stage_kind)
    (d_in d_out : buffer_distribution) : bool :=
  match kind, d_in, d_out with
  | CollAllReduce, DistPartialSum, DistReplicated => true
  | CollReduceScatter, DistPartialSum, DistSharded _ _ => true
  | CollAllGather, DistSharded _ _, DistReplicated => true
  | CollAllToAll, DistSharded _ _, DistSharded _ _ => true
  | CollRingAttentionKV, DistSharded _ _, DistSharded _ _ => true
  | _, _, _ => false
  end.

Lemma collective_transition_validb_spec : forall kind d_in d_out,
  collective_transition_validb kind d_in d_out = true <->
  collective_transition_valid kind d_in d_out.
Proof.
  intros [] [] []; cbn; split; intro H; try exact I; try reflexivity; try discriminate; try contradiction.
Qed.

Definition is_symmetric_scratchb (d : buffer_distribution) : bool :=
  match d with
  | DistSymmetricScratch elem_bytes => 0 <? elem_bytes
  | _ => false
  end.

Definition collective_stage_okb (dists : list buffer_distribution)
    (cs : collective_stage_call) : bool :=
  match nth_error dists (csc_input_buf cs),
        nth_error dists (csc_output_buf cs),
        nth_error dists (csc_scratch_buf cs) with
  | Some d_in, Some d_out, Some d_scr =>
      collective_transition_validb (csc_kind cs) d_in d_out &&
      is_symmetric_scratchb d_scr &&
      negb (Nat.eqb (csc_scratch_buf cs) (csc_input_buf cs)) &&
      negb (Nat.eqb (csc_scratch_buf cs) (csc_output_buf cs))
  | _, _, _ => false
  end.

Definition sharded_stage_okb (dists : list buffer_distribution) (st : sharded_stage) : bool :=
  match st with
  | LocalComputeStage _ => true
  | CollectiveStage cs => collective_stage_okb dists cs
  end.

Definition sharded_pipeline_ok (spp : sharded_pipeline_program) : bool :=
  (1 <=? spp_world_size spp)%nat &&
  (length (spp_dists spp) =? length (pp_buffers (spp_base spp)))%nat &&
  forallb buffer_dist_wfb (spp_dists spp) &&
  forallb (sharded_stage_okb (spp_dists spp)) (spp_stages spp).

(** ** 3. Soundness Theorems *)

Theorem sharded_pipeline_ok_world_pos : forall spp,
  sharded_pipeline_ok spp = true ->
  (1 <= spp_world_size spp)%nat.
Proof.
  intros spp Hok.
  unfold sharded_pipeline_ok in Hok.
  repeat rewrite Bool.andb_true_iff in Hok.
  destruct Hok as [[[Hw _] _] _].
  apply Nat.leb_le. exact Hw.
Qed.

Theorem sharded_pipeline_ok_dists_length : forall spp,
  sharded_pipeline_ok spp = true ->
  length (spp_dists spp) = length (pp_buffers (spp_base spp)).
Proof.
  intros spp Hok.
  unfold sharded_pipeline_ok in Hok.
  repeat rewrite Bool.andb_true_iff in Hok.
  destruct Hok as [[[_ Hlen] _] _].
  apply Nat.eqb_eq. exact Hlen.
Qed.

Theorem sharded_pipeline_ok_collective_dist_sound : forall spp cs,
  sharded_pipeline_ok spp = true ->
  In (CollectiveStage cs) (spp_stages spp) ->
  exists d_in d_out elem_bytes,
    nth_error (spp_dists spp) (csc_input_buf cs) = Some d_in /\
    nth_error (spp_dists spp) (csc_output_buf cs) = Some d_out /\
    nth_error (spp_dists spp) (csc_scratch_buf cs) = Some (DistSymmetricScratch elem_bytes) /\
    0 < elem_bytes /\
    collective_transition_valid (csc_kind cs) d_in d_out /\
    csc_scratch_buf cs <> csc_input_buf cs /\
    csc_scratch_buf cs <> csc_output_buf cs /\
    (csc_input_buf cs < length (pp_buffers (spp_base spp)))%nat /\
    (csc_output_buf cs < length (pp_buffers (spp_base spp)))%nat /\
    (csc_scratch_buf cs < length (pp_buffers (spp_base spp)))%nat.
Proof.
  intros spp cs Hok Hin.
  assert (Hlen := sharded_pipeline_ok_dists_length spp Hok).
  unfold sharded_pipeline_ok in Hok.
  repeat rewrite Bool.andb_true_iff in Hok.
  destruct Hok as [[[_ _] _] Hstages].
  rewrite forallb_forall in Hstages.
  specialize (Hstages (CollectiveStage cs) Hin).
  cbn [sharded_stage_okb] in Hstages.
  unfold collective_stage_okb in Hstages.
  destruct (nth_error (spp_dists spp) (csc_input_buf cs)) as [d_in|] eqn:Ein; [| discriminate].
  destruct (nth_error (spp_dists spp) (csc_output_buf cs)) as [d_out|] eqn:Eout; [| discriminate].
  destruct (nth_error (spp_dists spp) (csc_scratch_buf cs)) as [d_scr|] eqn:Escr; [| discriminate].
  repeat rewrite Bool.andb_true_iff in Hstages.
  destruct Hstages as [[[Htr Hscr] Hneq_in] Hneq_out].
  destruct d_scr as [|ax se| |eb]; cbn [is_symmetric_scratchb] in Hscr; try discriminate.
  apply Z.ltb_lt in Hscr.
  apply collective_transition_validb_spec in Htr.
  apply Bool.negb_true_iff, Nat.eqb_neq in Hneq_in.
  apply Bool.negb_true_iff, Nat.eqb_neq in Hneq_out.
  assert (Hin_lt : (csc_input_buf cs < length (spp_dists spp))%nat)
    by (apply nth_error_Some; rewrite Ein; discriminate).
  assert (Hout_lt : (csc_output_buf cs < length (spp_dists spp))%nat)
    by (apply nth_error_Some; rewrite Eout; discriminate).
  assert (Hscr_lt : (csc_scratch_buf cs < length (spp_dists spp))%nat)
    by (apply nth_error_Some; rewrite Escr; discriminate).
  exists d_in, d_out, eb.
  rewrite <- Hlen.
  repeat split; assumption.
Qed.

(** ** 4. Faithful Single-GPU Embedding *)

Definition embed_single_gpu_pipeline (p : pipeline_program) : sharded_pipeline_program :=
  {| spp_world_size := 1%nat;
     spp_base := p;
     spp_dists := repeat DistReplicated (length (pp_buffers p));
     spp_stages := map LocalComputeStage (pp_stages p) |}.

Theorem single_gpu_pipeline_embeds : forall p,
  spp_world_size (embed_single_gpu_pipeline p) = 1%nat /\
  spp_base (embed_single_gpu_pipeline p) = p /\
  (forall i d,
     nth_error (spp_dists (embed_single_gpu_pipeline p)) i = Some d ->
     d = DistReplicated) /\
  sharded_pipeline_ok (embed_single_gpu_pipeline p) = true.
Proof.
  intro p. repeat split.
  - intros i d Hnth. cbn [spp_dists embed_single_gpu_pipeline] in Hnth.
    apply nth_error_In, repeat_spec in Hnth. exact Hnth.
  - unfold sharded_pipeline_ok, embed_single_gpu_pipeline; cbn.
    rewrite repeat_length, Nat.eqb_refl. cbn [andb].
    apply Bool.andb_true_iff; split.
    + apply forallb_forall. intros d Hin.
      apply repeat_spec in Hin. subst. reflexivity.
    + apply forallb_forall. intros st Hin.
      apply in_map_iff in Hin as [call [<- _]]. reflexivity.
Qed.

(** ** 5. Concrete Verified Example: GEMM [DistPartialSum] -> AllReduce -> RMSNorm [DistReplicated] *)

Definition gemm_allreduce_rmsnorm_base : pipeline_program :=
  {| pp_public_arity := 5%nat;
     pp_buffers := [
       PublicBuffer 0%nat Store32 4096;  (* buf 0: A shard *)
       PublicBuffer 1%nat Store32 4096;  (* buf 1: B shard *)
       InternalAlloc 0%nat Store32 4096; (* buf 2: GEMM partial sum *)
       InternalAlloc 1%nat Store32 4096; (* buf 3: AllReduce replicated sum *)
       PublicBuffer 2%nat Store32 64;    (* buf 4: RMSNorm weight *)
       PublicBuffer 3%nat Store32 4096;  (* buf 5: RMSNorm output *)
       PublicBuffer 4%nat Store32 4096   (* buf 6: symmetric collective scratch *)
     ];
     pp_public_buffers := [];
     pp_scalars := [];
     pp_separations := [];
     pp_stages := [
       {| psc_id := "gemm_partial"%string;
          psc_symbol := "tp_gemm_f32"%string;
          psc_args := [StageBufferArg 0%nat; StageBufferArg 1%nat; StageBufferArg 2%nat];
          psc_reads := [0%nat; 1%nat];
          psc_writes := [2%nat] |};
       {| psc_id := "rmsnorm_out"%string;
          psc_symbol := "rmsnorm_f32"%string;
          psc_args := [StageBufferArg 3%nat; StageBufferArg 4%nat; StageBufferArg 5%nat];
          psc_reads := [0%nat; 1%nat];
          psc_writes := [2%nat] |}
     ] |}.

Definition gemm_allreduce_rmsnorm_sharded_pipeline : sharded_pipeline_program :=
  {| spp_world_size := 8%nat;
     spp_base := gemm_allreduce_rmsnorm_base;
     spp_dists := [
       DistSharded 1%nat 4096;     (* buf 0: A shard *)
       DistSharded 0%nat 4096;     (* buf 1: B shard *)
       DistPartialSum;             (* buf 2: GEMM partial sum *)
       DistReplicated;             (* buf 3: AllReduce replicated output *)
       DistReplicated;             (* buf 4: RMSNorm weight *)
       DistReplicated;             (* buf 5: RMSNorm output *)
       DistSymmetricScratch 4      (* buf 6: symmetric NVLink scratch (FP32) *)
     ];
     spp_stages := [
       LocalComputeStage
         {| psc_id := "gemm_partial"%string;
            psc_symbol := "tp_gemm_f32"%string;
            psc_args := [StageBufferArg 0%nat; StageBufferArg 1%nat; StageBufferArg 2%nat];
            psc_reads := [0%nat; 1%nat];
            psc_writes := [2%nat] |};
       CollectiveStage
         {| csc_id := "allreduce_gemm"%string;
            csc_kind := CollAllReduce;
            csc_input_buf := 2%nat;
            csc_output_buf := 3%nat;
            csc_scratch_buf := 6%nat |};
       LocalComputeStage
         {| psc_id := "rmsnorm_out"%string;
            psc_symbol := "rmsnorm_f32"%string;
            psc_args := [StageBufferArg 3%nat; StageBufferArg 4%nat; StageBufferArg 5%nat];
            psc_reads := [0%nat; 1%nat];
            psc_writes := [2%nat] |}
     ] |}.

Theorem gemm_allreduce_rmsnorm_sharded_pipeline_ok :
  sharded_pipeline_ok gemm_allreduce_rmsnorm_sharded_pipeline = true.
Proof.
  reflexivity.
Qed.
