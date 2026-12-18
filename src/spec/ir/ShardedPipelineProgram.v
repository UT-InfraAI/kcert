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
  | CollRingAttentionKV
  | CollBroadcast
  | CollReduce
  | CollScatter
  | CollGather
  | CollP2PExchange.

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
  | CollBroadcast, DistReplicated, DistReplicated => True
  | CollBroadcast, DistSharded _ _, DistReplicated => True
  | CollBroadcast, DistPartialSum, DistReplicated => True
  | CollReduce, DistPartialSum, DistReplicated => True
  | CollReduce, DistReplicated, DistReplicated => True
  | CollReduce, DistSharded _ _, DistReplicated => True
  | CollScatter, DistReplicated, DistSharded _ _ => True
  | CollGather, DistSharded _ _, DistReplicated => True
  | CollP2PExchange, DistSharded _ _, DistSharded _ _ => True
  | CollP2PExchange, DistReplicated, DistReplicated => True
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
  | CollBroadcast, DistReplicated, DistReplicated => true
  | CollBroadcast, DistSharded _ _, DistReplicated => true
  | CollBroadcast, DistPartialSum, DistReplicated => true
  | CollReduce, DistPartialSum, DistReplicated => true
  | CollReduce, DistReplicated, DistReplicated => true
  | CollReduce, DistSharded _ _, DistReplicated => true
  | CollScatter, DistReplicated, DistSharded _ _ => true
  | CollGather, DistSharded _ _, DistReplicated => true
  | CollP2PExchange, DistSharded _ _, DistSharded _ _ => true
  | CollP2PExchange, DistReplicated, DistReplicated => true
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

Definition is_non_scratch_distb (d : buffer_distribution) : bool :=
  match d with
  | DistSymmetricScratch _ => false
  | _ => true
  end.

Definition local_buf_okb (dists : list buffer_distribution) (buf : nat) : bool :=
  match nth_error dists buf with
  | Some d => is_non_scratch_distb d
  | None => false
  end.

Definition stage_arg_okb (dists : list buffer_distribution) (arg : pipeline_stage_arg) : bool :=
  match arg with
  | StageBufferArg buf => local_buf_okb dists buf
  | StageIndexArg _ | StageFloatArg _ => true
  end.

Definition local_compute_stage_okb (dists : list buffer_distribution)
    (stage : pipeline_stage_call) : bool :=
  forallb (local_buf_okb dists) (psc_reads stage) &&
  forallb (local_buf_okb dists) (psc_writes stage) &&
  forallb (stage_arg_okb dists) (psc_args stage).

Definition sharded_stage_okb (dists : list buffer_distribution) (st : sharded_stage) : bool :=
  match st with
  | LocalComputeStage stage => local_compute_stage_okb dists stage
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

Lemma local_buf_okb_sound : forall dists b,
  local_buf_okb dists b = true ->
  exists d,
    nth_error dists b = Some d /\
    (b < length dists)%nat /\
    (forall eb, d <> DistSymmetricScratch eb).
Proof.
  intros dists b H.
  unfold local_buf_okb in H.
  destruct (nth_error dists b) as [d|] eqn:Ed; [| discriminate].
  assert (Hlt : (b < length dists)%nat) by (apply nth_error_Some; rewrite Ed; discriminate).
  exists d. split; [reflexivity | split; [exact Hlt |]].
  destruct d; cbn [is_non_scratch_distb] in H; intros eb Heq; discriminate.
Qed.

Theorem sharded_pipeline_ok_local_stage_sound : forall spp stage,
  sharded_pipeline_ok spp = true ->
  In (LocalComputeStage stage) (spp_stages spp) ->
  (forall b, In b (psc_reads stage) ->
     exists d, nth_error (spp_dists spp) b = Some d /\
       (b < length (pp_buffers (spp_base spp)))%nat /\
       (forall eb, d <> DistSymmetricScratch eb)) /\
  (forall b, In b (psc_writes stage) ->
     exists d, nth_error (spp_dists spp) b = Some d /\
       (b < length (pp_buffers (spp_base spp)))%nat /\
       (forall eb, d <> DistSymmetricScratch eb)) /\
  (forall b, In (StageBufferArg b) (psc_args stage) ->
     exists d, nth_error (spp_dists spp) b = Some d /\
       (b < length (pp_buffers (spp_base spp)))%nat /\
       (forall eb, d <> DistSymmetricScratch eb)).
Proof.
  intros spp stage Hok Hin.
  assert (Hlen := sharded_pipeline_ok_dists_length spp Hok).
  unfold sharded_pipeline_ok in Hok.
  repeat rewrite Bool.andb_true_iff in Hok.
  destruct Hok as [[[_ _] _] Hstages].
  rewrite forallb_forall in Hstages.
  specialize (Hstages (LocalComputeStage stage) Hin).
  cbn [sharded_stage_okb] in Hstages.
  unfold local_compute_stage_okb in Hstages.
  repeat rewrite Bool.andb_true_iff in Hstages.
  destruct Hstages as [[Hreads Hwrites] Hargs].
  rewrite forallb_forall in Hreads, Hwrites, Hargs.
  rewrite <- Hlen.
  repeat split.
  - intros b Hb. apply local_buf_okb_sound, Hreads, Hb.
  - intros b Hb. apply local_buf_okb_sound, Hwrites, Hb.
  - intros b Hb. apply local_buf_okb_sound. exact (Hargs (StageBufferArg b) Hb).
Qed.

(** ** 4. Faithful Single-GPU Embedding *)

Definition pipeline_stage_bufs_in_boundsb (num_bufs : nat) (stage : pipeline_stage_call) : bool :=
  forallb (fun b => (b <? num_bufs)%nat) (psc_reads stage) &&
  forallb (fun b => (b <? num_bufs)%nat) (psc_writes stage) &&
  forallb (fun arg => match arg with
                      | StageBufferArg b => (b <? num_bufs)%nat
                      | StageIndexArg _ | StageFloatArg _ => true
                      end) (psc_args stage).

Definition pipeline_stages_in_boundsb (p : pipeline_program) : bool :=
  forallb (pipeline_stage_bufs_in_boundsb (length (pp_buffers p))) (pp_stages p).

Definition embed_single_gpu_pipeline (p : pipeline_program) : sharded_pipeline_program :=
  {| spp_world_size := 1%nat;
     spp_base := p;
     spp_dists := repeat DistReplicated (length (pp_buffers p));
     spp_stages := map LocalComputeStage (pp_stages p) |}.

Lemma nth_error_repeat_lt : forall (A : Type) (x : A) n i,
  (i < n)%nat ->
  nth_error (repeat x n) i = Some x.
Proof.
  intros A x n. induction n as [|n IH]; intros [|i] Hlt; cbn; try lia; try reflexivity.
  apply IH. lia.
Qed.

Theorem single_gpu_pipeline_embeds : forall p,
  pipeline_stages_in_boundsb p = true ->
  spp_world_size (embed_single_gpu_pipeline p) = 1%nat /\
  spp_base (embed_single_gpu_pipeline p) = p /\
  (forall i d,
     nth_error (spp_dists (embed_single_gpu_pipeline p)) i = Some d ->
     d = DistReplicated) /\
  sharded_pipeline_ok (embed_single_gpu_pipeline p) = true.
Proof.
  intros p Hbounds. repeat split.
  - intros i d Hnth. cbn [spp_dists embed_single_gpu_pipeline] in Hnth.
    apply nth_error_In, repeat_spec in Hnth. exact Hnth.
  - unfold sharded_pipeline_ok, embed_single_gpu_pipeline; cbn.
    rewrite repeat_length, Nat.eqb_refl. cbn [andb].
    apply Bool.andb_true_iff; split.
    + apply forallb_forall. intros d Hin.
      apply repeat_spec in Hin. subst. reflexivity.
    + unfold pipeline_stages_in_boundsb in Hbounds.
      rewrite forallb_forall in Hbounds.
      apply forallb_forall. intros st Hin.
      apply in_map_iff in Hin as [call [<- Hcall]].
      specialize (Hbounds call Hcall).
      unfold pipeline_stage_bufs_in_boundsb in Hbounds.
      repeat rewrite Bool.andb_true_iff in Hbounds.
      destruct Hbounds as [[Hr Hw] Ha].
      rewrite forallb_forall in Hr, Hw, Ha.
      cbn [sharded_stage_okb]. unfold local_compute_stage_okb.
      repeat rewrite Bool.andb_true_iff. repeat split; apply forallb_forall.
      * intros b Hb. specialize (Hr b Hb). apply Nat.ltb_lt in Hr.
        unfold local_buf_okb. rewrite nth_error_repeat_lt by exact Hr. reflexivity.
      * intros b Hb. specialize (Hw b Hb). apply Nat.ltb_lt in Hw.
        unfold local_buf_okb. rewrite nth_error_repeat_lt by exact Hw. reflexivity.
      * intros arg Harg. specialize (Ha arg Harg).
        destruct arg as [b|idx|fp]; [| reflexivity | reflexivity].
        apply Nat.ltb_lt in Ha.
        cbn [stage_arg_okb]. unfold local_buf_okb.
        rewrite nth_error_repeat_lt by exact Ha. reflexivity.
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
          psc_reads := [3%nat; 4%nat];
          psc_writes := [5%nat] |}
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
            psc_reads := [3%nat; 4%nat];
            psc_writes := [5%nat] |}
     ] |}.

Theorem gemm_allreduce_rmsnorm_sharded_pipeline_ok :
  sharded_pipeline_ok gemm_allreduce_rmsnorm_sharded_pipeline = true.
Proof.
  reflexivity.
Qed.

(** Negative controls: local compute stages touching a [DistSymmetricScratch] buffer
    or an out-of-bounds buffer index are rejected by [sharded_pipeline_ok]. *)
Definition bad_local_touches_scratch_pipeline : sharded_pipeline_program :=
  {| spp_world_size := 8%nat;
     spp_base := gemm_allreduce_rmsnorm_base;
     spp_dists := spp_dists gemm_allreduce_rmsnorm_sharded_pipeline;
     spp_stages := [
       LocalComputeStage
         {| psc_id := "bad_scratch_write"%string;
            psc_symbol := "tp_gemm_f32"%string;
            psc_args := [StageBufferArg 0%nat; StageBufferArg 1%nat; StageBufferArg 6%nat];
            psc_reads := [0%nat; 1%nat];
            psc_writes := [6%nat] |}
     ] |}.

Theorem neg_local_touches_scratch_rejected :
  sharded_pipeline_ok bad_local_touches_scratch_pipeline = false.
Proof.
  reflexivity.
Qed.

Definition bad_local_oob_buffer_pipeline : sharded_pipeline_program :=
  {| spp_world_size := 8%nat;
     spp_base := gemm_allreduce_rmsnorm_base;
     spp_dists := spp_dists gemm_allreduce_rmsnorm_sharded_pipeline;
     spp_stages := [
       LocalComputeStage
         {| psc_id := "bad_oob_read"%string;
            psc_symbol := "rmsnorm_f32"%string;
            psc_args := [StageBufferArg 3%nat; StageBufferArg 4%nat; StageBufferArg 5%nat];
            psc_reads := [99%nat; 4%nat];
            psc_writes := [5%nat] |}
     ] |}.

Theorem neg_local_oob_buffer_rejected :
  sharded_pipeline_ok bad_local_oob_buffer_pipeline = false.
Proof.
  reflexivity.
Qed.
