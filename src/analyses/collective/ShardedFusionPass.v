(** * Certified Sharded Compute + Collective Fusion Pass (Layer 1 — 0 TCB)

    Implements a decidable peephole fusion pass over
    [Kcert.Spec.ir.ShardedPipelineProgram] with strict semantic guards and
    machine-checked soundness proofs:
    - [FsFusedGemmRS]: Row-parallel GEMM [DistPartialSum] + ReduceScatter [DistSharded]
      (restricted to FP32/BF16 dtypes).
    - [FsFusedAllGatherGemm]: AllGather [DistSharded -> DistReplicated] + Column-parallel
      GEMM (strictly requiring [sa_gather_axis = 0], rejecting K-dimension gathers).
    - [FsFusedGemmAllReduceRMSNorm]: Row-parallel GEMM + AllReduce + RMSNorm
      ([DistPartialSum -> DistReplicated]).
    - [FsFusedReduceScatterRMSNorm]: ReduceScatter + RMSNorm with explicit
      [inv_w_scale] flag preservation (tracking post-reduce-scatter [1 / W] scaling).

    Provides:
    - [fuse_unfuse_roundtrip]: exact structural roundtrip
      [unfuse_pipeline (fuse_sharded_stages dists anns stages) = stages]
      (Closed under the global context).
    - [fuse_preserves_sharded_pipeline_ok]: every emitted [fused_sharded_stage]
      satisfies [fused_stage_valid] whenever [sharded_pipeline_ok spp = true]
      (Closed under the global context).
    - [fuse_preserves_value_semantics]: links fused stages directly to the
      end-to-end value-preservation theorems in [ShardedValuePreservation].
    - Concrete positive and negative control theorems ([ex_gemm_ar_rmsnorm_fuses],
      [ex_allgather_gemm_dim1_refuses_fusion], [ex_rs_rmsnorm_scaled_fuses_with_flag]).

    Strictly Layer 1 ([Kcert.Analyses], 0 TCB). Zero imports from [Kcert.Emit].
    Zero references to hardware hypotheses. Zero custom axioms. Zero Admitted. *)

From Stdlib Require Import Strings.String Lists.List Bool.Bool Arith.PeanoNat
  ZArith.ZArith Lia Reals.Reals.
From Kcert.Spec.ir Require Import PipelineProgram ShardedPipelineProgram.
From Kcert.Spec.machine Require Import ByteEncoding.
From Kcert.Analyses.collective Require Import
  CollectiveFloatBounds CollectiveMultiPrecBounds ShardedValuePreservation.
Import ListNotations.

(** ** 1. Layer 1 Fusion Descriptors & Stage Annotations *)

Inductive stage_compute_kind : Type :=
  | SckGemmRowParallel
  | SckGemmColParallel
  | SckRmsNorm
  | SckRmsNormScaledInvW
  | SckOther.

Inductive stage_dtype_tag : Type :=
  | SdtF32
  | SdtBF16
  | SdtF16
  | SdtFP8
  | SdtOther.

Definition stage_dtype_tag_eqb (a b : stage_dtype_tag) : bool :=
  match a, b with
  | SdtF32, SdtF32 => true
  | SdtBF16, SdtBF16 => true
  | SdtF16, SdtF16 => true
  | SdtFP8, SdtFP8 => true
  | SdtOther, SdtOther => true
  | _, _ => false
  end.

Lemma stage_dtype_tag_eqb_spec : forall a b,
  stage_dtype_tag_eqb a b = true <-> a = b.
Proof.
  intros [] []; cbn; split; intro H; try reflexivity; try discriminate.
Qed.

Definition dtype_is_f32_or_bf16 (dt : stage_dtype_tag) : bool :=
  match dt with
  | SdtF32 | SdtBF16 => true
  | _ => false
  end.

Lemma dtype_is_f32_or_bf16_spec : forall dt,
  dtype_is_f32_or_bf16 dt = true <-> (dt = SdtF32 \/ dt = SdtBF16).
Proof.
  intros []; cbn; split; intro H.
  - left; reflexivity.
  - reflexivity.
  - right; reflexivity.
  - reflexivity.
  - discriminate.
  - destruct H; discriminate.
  - discriminate.
  - destruct H; discriminate.
  - discriminate.
  - destruct H; discriminate.
Qed.

Definition is_scaled_rmsnorm_kind (k : stage_compute_kind) : bool :=
  match k with
  | SckRmsNormScaledInvW => true
  | _ => false
  end.

Definition is_rmsnorm_kind (k : stage_compute_kind) : bool :=
  match k with
  | SckRmsNorm | SckRmsNormScaledInvW => true
  | _ => false
  end.

Record stage_annotation : Type := {
  sa_stage_id : string;
  sa_compute_kind : stage_compute_kind;
  sa_dtype : stage_dtype_tag;
  sa_gather_axis : nat;
  sa_has_inv_w_scale : bool;
  sa_is_sum : bool;
  sa_in_buf : nat;
  sa_out_buf : nat;
}.

Inductive fused_sharded_stage : Type :=
  | FsLocal (stage : pipeline_stage_call)
  | FsCollective (cstage : collective_stage_call)
  | FsFusedGemmRS (gemm : pipeline_stage_call) (rs : collective_stage_call)
      (dt : stage_dtype_tag)
  | FsFusedAllGatherGemm (ag : collective_stage_call) (gemm : pipeline_stage_call)
      (dt : stage_dtype_tag)
  | FsFusedGemmAllReduceRMSNorm (gemm : pipeline_stage_call)
      (ar : collective_stage_call) (rms : pipeline_stage_call)
      (dt : stage_dtype_tag)
  | FsFusedReduceScatterRMSNorm (rs : collective_stage_call)
      (rms : pipeline_stage_call) (inv_w_scale : bool)
      (dt : stage_dtype_tag).

(** ** 2. Decidable Lookup & Semantic Guard Predicates *)

Fixpoint find_stage_annotation (anns : list stage_annotation) (sid : string)
    : option stage_annotation :=
  match anns with
  | [] => None
  | a :: rest =>
      if String.eqb (sa_stage_id a) sid then Some a
      else find_stage_annotation rest sid
  end.

Definition nat_inb (x : nat) (xs : list nat) : bool :=
  existsb (Nat.eqb x) xs.

Lemma nat_inb_true_iff : forall x xs,
  nat_inb x xs = true <-> In x xs.
Proof.
  intros x xs. unfold nat_inb. rewrite existsb_exists. split.
  - intros [y [Hin Heq]]. apply Nat.eqb_eq in Heq. subst y. exact Hin.
  - intro Hin. exists x. split; [exact Hin | apply Nat.eqb_refl].
Qed.

Definition dist_is_partial_sumb (dists : list buffer_distribution) (b : nat) : bool :=
  match nth_error dists b with
  | Some DistPartialSum => true
  | _ => false
  end.

Definition dist_is_replicatedb (dists : list buffer_distribution) (b : nat) : bool :=
  match nth_error dists b with
  | Some DistReplicated => true
  | _ => false
  end.

Definition dist_is_shardedb (dists : list buffer_distribution) (b : nat) : bool :=
  match nth_error dists b with
  | Some (DistSharded _ se) => (0 <? se)%Z
  | _ => false
  end.

Definition dist_is_sharded_axis0b (dists : list buffer_distribution) (b : nat) : bool :=
  match nth_error dists b with
  | Some (DistSharded O se) => (0 <? se)%Z
  | _ => false
  end.

Lemma dist_is_partial_sumb_spec : forall dists b,
  dist_is_partial_sumb dists b = true ->
  nth_error dists b = Some DistPartialSum.
Proof.
  intros dists b H. unfold dist_is_partial_sumb in H.
  destruct (nth_error dists b) as [[|ax se| |eb]|]; try discriminate.
  reflexivity.
Qed.

Lemma dist_is_replicatedb_spec : forall dists b,
  dist_is_replicatedb dists b = true ->
  nth_error dists b = Some DistReplicated.
Proof.
  intros dists b H. unfold dist_is_replicatedb in H.
  destruct (nth_error dists b) as [[|ax se| |eb]|]; try discriminate.
  reflexivity.
Qed.

Lemma dist_is_shardedb_spec : forall dists b,
  dist_is_shardedb dists b = true ->
  exists ax se, nth_error dists b = Some (DistSharded ax se) /\ (0 < se)%Z.
Proof.
  intros dists b H. unfold dist_is_shardedb in H.
  destruct (nth_error dists b) as [[|ax se| |eb]|]; try discriminate.
  apply Z.ltb_lt in H. exists ax, se. split; [reflexivity | exact H].
Qed.

Lemma dist_is_sharded_axis0b_spec : forall dists b,
  dist_is_sharded_axis0b dists b = true ->
  exists se, nth_error dists b = Some (DistSharded 0%nat se) /\ (0 < se)%Z.
Proof.
  intros dists b H. unfold dist_is_sharded_axis0b in H.
  destruct (nth_error dists b) as [[|[|ax] se| |eb]|]; try discriminate.
  apply Z.ltb_lt in H. exists se. split; [reflexivity | exact H].
Qed.

(** *** Per-Pattern Decidable Fusion Matchers *)

(** Pattern 1: [GEMM(RowParallel) -> AllReduce(SUM) -> RMSNorm].
    Requires clean buffer chaining ([gemm.out = ar.in], [ar.out = rms.in]),
    [ar.in] in [DistPartialSum], [ar.out] in [DistReplicated], [sa_is_sum = true]
    on the AllReduce annotation, matching dtypes, and unscaled [SckRmsNorm]. *)
Definition try_fuse_gemm_ar_rmsnorm
    (dists : list buffer_distribution)
    (anns : list stage_annotation)
    (gemm : pipeline_stage_call)
    (ar : collective_stage_call)
    (rms : pipeline_stage_call) : option stage_dtype_tag :=
  match csc_kind ar with
  | CollAllReduce =>
      match find_stage_annotation anns (psc_id gemm),
            find_stage_annotation anns (csc_id ar),
            find_stage_annotation anns (psc_id rms) with
      | Some ga, Some ara, Some ra =>
          match sa_compute_kind ga, sa_compute_kind ra with
          | SckGemmRowParallel, SckRmsNorm =>
              if sa_is_sum ara &&
                 stage_dtype_tag_eqb (sa_dtype ga) (sa_dtype ra) &&
                 negb (sa_has_inv_w_scale ra) &&
                 Nat.eqb (sa_out_buf ga) (csc_input_buf ar) &&
                 nat_inb (csc_input_buf ar) (psc_writes gemm) &&
                 Nat.eqb (csc_output_buf ar) (sa_in_buf ra) &&
                 nat_inb (csc_output_buf ar) (psc_reads rms) &&
                 dist_is_partial_sumb dists (csc_input_buf ar) &&
                 dist_is_replicatedb dists (csc_output_buf ar)
              then Some (sa_dtype ga)
              else None
          | _, _ => None
          end
      | _, _, _ => None
      end
  | _ => None
  end.

(** Pattern 2: [GEMM(RowParallel) -> ReduceScatter(SUM)].
    Requires [gemm.out = rs.in], [rs.in] in [DistPartialSum], [rs.out] in
    [DistSharded], [sa_is_sum = true] on the ReduceScatter annotation,
    and [dt in {SdtF32, SdtBF16}]. *)
Definition try_fuse_gemm_rs
    (dists : list buffer_distribution)
    (anns : list stage_annotation)
    (gemm : pipeline_stage_call)
    (rs : collective_stage_call) : option stage_dtype_tag :=
  match csc_kind rs with
  | CollReduceScatter =>
      match find_stage_annotation anns (psc_id gemm),
            find_stage_annotation anns (csc_id rs) with
      | Some ga, Some rsa =>
          match sa_compute_kind ga with
          | SckGemmRowParallel =>
              if sa_is_sum rsa &&
                 dtype_is_f32_or_bf16 (sa_dtype ga) &&
                 Nat.eqb (sa_out_buf ga) (csc_input_buf rs) &&
                 nat_inb (csc_input_buf rs) (psc_writes gemm) &&
                 dist_is_partial_sumb dists (csc_input_buf rs) &&
                 dist_is_shardedb dists (csc_output_buf rs)
              then Some (sa_dtype ga)
              else None
          | _ => None
          end
      | _, _ => None
      end
  | _ => None
  end.

(** Pattern 3: [AllGather -> GEMM(ColParallel)].
    Requires [ag.out = gemm.in], [sa_gather_axis = 0] (explicitly refusing
    [dim = 1] K-dimension gathers), [ag.in] in [DistSharded 0 _], and
    [ag.out] in [DistReplicated]. *)
Definition try_fuse_allgather_gemm
    (dists : list buffer_distribution)
    (anns : list stage_annotation)
    (ag : collective_stage_call)
    (gemm : pipeline_stage_call) : option stage_dtype_tag :=
  match csc_kind ag with
  | CollAllGather =>
      match find_stage_annotation anns (csc_id ag),
            find_stage_annotation anns (psc_id gemm) with
      | Some aga, Some ga =>
          match sa_compute_kind ga with
          | SckGemmColParallel =>
              if Nat.eqb (sa_gather_axis aga) 0%nat &&
                 stage_dtype_tag_eqb (sa_dtype aga) (sa_dtype ga) &&
                 Nat.eqb (csc_output_buf ag) (sa_in_buf ga) &&
                 nat_inb (csc_output_buf ag) (psc_reads gemm) &&
                 dist_is_sharded_axis0b dists (csc_input_buf ag) &&
                 dist_is_replicatedb dists (csc_output_buf ag)
              then Some (sa_dtype ga)
              else None
          | _ => None
          end
      | _, _ => None
      end
  | _ => None
  end.

(** Pattern 4: [ReduceScatter(SUM) -> RMSNorm].
    Requires [rs.out = rms.in], [rs.in] in [DistPartialSum], [rs.out] in
    [DistSharded], [sa_is_sum = true] on the ReduceScatter annotation,
    and explicitly records [inv_w_scale] for scaled RMSNorm. *)
Definition try_fuse_rs_rmsnorm
    (dists : list buffer_distribution)
    (anns : list stage_annotation)
    (rs : collective_stage_call)
    (rms : pipeline_stage_call) : option (bool * stage_dtype_tag) :=
  match csc_kind rs with
  | CollReduceScatter =>
      match find_stage_annotation anns (csc_id rs),
            find_stage_annotation anns (psc_id rms) with
      | Some rsa, Some ra =>
          if sa_is_sum rsa &&
             is_rmsnorm_kind (sa_compute_kind ra) &&
             Nat.eqb (csc_output_buf rs) (sa_in_buf ra) &&
             nat_inb (csc_output_buf rs) (psc_reads rms) &&
             dist_is_partial_sumb dists (csc_input_buf rs) &&
             dist_is_shardedb dists (csc_output_buf rs)
          then
            let inv_w := orb (sa_has_inv_w_scale ra)
                             (is_scaled_rmsnorm_kind (sa_compute_kind ra)) in
            Some (inv_w, sa_dtype ra)
          else None
      | _, _ => None
      end
  | _ => None
  end.

(** ** 3. Decidable Peephole Fusion Pass & Exact Unfusing *)

Fixpoint fuse_sharded_stages
    (dists : list buffer_distribution)
    (anns : list stage_annotation)
    (stages : list sharded_stage) : list fused_sharded_stage :=
  match stages with
  | [] => []
  | s1 :: rest1 =>
      match s1, rest1 with
      | LocalComputeStage gemm, CollectiveStage cs :: rest2 =>
          match rest2 with
          | LocalComputeStage rms :: rest3 =>
              match try_fuse_gemm_ar_rmsnorm dists anns gemm cs rms with
              | Some dt =>
                  FsFusedGemmAllReduceRMSNorm gemm cs rms dt
                    :: fuse_sharded_stages dists anns rest3
              | None =>
                  match try_fuse_gemm_rs dists anns gemm cs with
                  | Some dt =>
                      FsFusedGemmRS gemm cs dt
                        :: fuse_sharded_stages dists anns rest2
                  | None =>
                      FsLocal gemm :: fuse_sharded_stages dists anns rest1
                  end
              end
          | _ =>
              match try_fuse_gemm_rs dists anns gemm cs with
              | Some dt =>
                  FsFusedGemmRS gemm cs dt
                    :: fuse_sharded_stages dists anns rest2
              | None =>
                  FsLocal gemm :: fuse_sharded_stages dists anns rest1
              end
          end
      | CollectiveStage cs, LocalComputeStage loc :: rest2 =>
          match try_fuse_allgather_gemm dists anns cs loc with
          | Some dt =>
              FsFusedAllGatherGemm cs loc dt
                :: fuse_sharded_stages dists anns rest2
          | None =>
              match try_fuse_rs_rmsnorm dists anns cs loc with
              | Some (inv_w, dt) =>
                  FsFusedReduceScatterRMSNorm cs loc inv_w dt
                    :: fuse_sharded_stages dists anns rest2
              | None =>
                  FsCollective cs :: fuse_sharded_stages dists anns rest1
              end
          end
      | LocalComputeStage loc, _ =>
          FsLocal loc :: fuse_sharded_stages dists anns rest1
      | CollectiveStage cs, _ =>
          FsCollective cs :: fuse_sharded_stages dists anns rest1
      end
  end.

Definition fuse_sharded_pipeline
    (spp : sharded_pipeline_program)
    (anns : list stage_annotation) : list fused_sharded_stage :=
  fuse_sharded_stages (spp_dists spp) anns (spp_stages spp).

Definition unfuse_stage (fs : fused_sharded_stage) : list sharded_stage :=
  match fs with
  | FsLocal st => [LocalComputeStage st]
  | FsCollective cs => [CollectiveStage cs]
  | FsFusedGemmRS gemm rs _ =>
      [LocalComputeStage gemm; CollectiveStage rs]
  | FsFusedAllGatherGemm ag gemm _ =>
      [CollectiveStage ag; LocalComputeStage gemm]
  | FsFusedGemmAllReduceRMSNorm gemm ar rms _ =>
      [LocalComputeStage gemm; CollectiveStage ar; LocalComputeStage rms]
  | FsFusedReduceScatterRMSNorm rs rms _ _ =>
      [CollectiveStage rs; LocalComputeStage rms]
  end.

Definition unfuse_pipeline (fstages : list fused_sharded_stage)
    : list sharded_stage :=
  flat_map unfuse_stage fstages.

(** ** 4. Structural Roundtrip Equivalence (0 Axioms) *)

Lemma fuse_sharded_stages_unfold : forall dists anns stages,
  fuse_sharded_stages dists anns stages =
  match stages with
  | [] => []
  | s1 :: rest1 =>
      match s1, rest1 with
      | LocalComputeStage gemm, CollectiveStage cs :: rest2 =>
          match rest2 with
          | LocalComputeStage rms :: rest3 =>
              match try_fuse_gemm_ar_rmsnorm dists anns gemm cs rms with
              | Some dt =>
                  FsFusedGemmAllReduceRMSNorm gemm cs rms dt
                    :: fuse_sharded_stages dists anns rest3
              | None =>
                  match try_fuse_gemm_rs dists anns gemm cs with
                  | Some dt =>
                      FsFusedGemmRS gemm cs dt
                        :: fuse_sharded_stages dists anns rest2
                  | None =>
                      FsLocal gemm :: fuse_sharded_stages dists anns rest1
                  end
              end
          | _ =>
              match try_fuse_gemm_rs dists anns gemm cs with
              | Some dt =>
                  FsFusedGemmRS gemm cs dt
                    :: fuse_sharded_stages dists anns rest2
              | None =>
                  FsLocal gemm :: fuse_sharded_stages dists anns rest1
              end
          end
      | CollectiveStage cs, LocalComputeStage loc :: rest2 =>
          match try_fuse_allgather_gemm dists anns cs loc with
          | Some dt =>
              FsFusedAllGatherGemm cs loc dt
                :: fuse_sharded_stages dists anns rest2
          | None =>
              match try_fuse_rs_rmsnorm dists anns cs loc with
              | Some (inv_w, dt) =>
                  FsFusedReduceScatterRMSNorm cs loc inv_w dt
                    :: fuse_sharded_stages dists anns rest2
              | None =>
                  FsCollective cs :: fuse_sharded_stages dists anns rest1
              end
          end
      | LocalComputeStage loc, _ =>
          FsLocal loc :: fuse_sharded_stages dists anns rest1
      | CollectiveStage cs, _ =>
          FsCollective cs :: fuse_sharded_stages dists anns rest1
      end
  end.
Proof.
  intros dists anns [|s1 rest1]; reflexivity.
Qed.

Lemma unfuse_pipeline_cons : forall fs rest,
  unfuse_pipeline (fs :: rest) = unfuse_stage fs ++ unfuse_pipeline rest.
Proof.
  intros fs rest. reflexivity.
Qed.

Theorem fuse_unfuse_roundtrip : forall dists anns stages,
  unfuse_pipeline (fuse_sharded_stages dists anns stages) = stages.
Proof.
  intros dists anns stages.
  remember (length stages) as n eqn:Hlen.
  revert stages Hlen.
  induction n as [n IH] using lt_wf_ind.
  intros [|s1 rest1] Hlen.
  - reflexivity.
  - rewrite fuse_sharded_stages_unfold.
    destruct s1 as [loc1 | cs1].
    + destruct rest1 as [|s2 rest2].
      * reflexivity.
      * destruct s2 as [loc2 | cs2].
        -- rewrite unfuse_pipeline_cons. cbn [unfuse_stage app]. f_equal.
           apply (IH (length (LocalComputeStage loc2 :: rest2)));
             [rewrite Hlen; cbn; lia | reflexivity].
        -- destruct rest2 as [|s3 rest3].
           ++ destruct (try_fuse_gemm_rs dists anns loc1 cs2) as [dt|]; reflexivity.
           ++ destruct s3 as [loc3 | cs3].
              ** destruct (try_fuse_gemm_ar_rmsnorm dists anns loc1 cs2 loc3) as [dt|].
                 --- rewrite unfuse_pipeline_cons. cbn [unfuse_stage app]. do 3 f_equal.
                     apply (IH (length rest3)); [rewrite Hlen; cbn; lia | reflexivity].
                 --- destruct (try_fuse_gemm_rs dists anns loc1 cs2) as [dt|].
                     +++ rewrite unfuse_pipeline_cons. cbn [unfuse_stage app]. do 2 f_equal.
                         apply (IH (length (LocalComputeStage loc3 :: rest3)));
                           [rewrite Hlen; cbn; lia | reflexivity].
                     +++ rewrite unfuse_pipeline_cons. cbn [unfuse_stage app]. f_equal.
                         apply (IH (length (CollectiveStage cs2 :: LocalComputeStage loc3 :: rest3)));
                           [rewrite Hlen; cbn; lia | reflexivity].
              ** destruct (try_fuse_gemm_rs dists anns loc1 cs2) as [dt|].
                 --- rewrite unfuse_pipeline_cons. cbn [unfuse_stage app]. do 2 f_equal.
                     apply (IH (length (CollectiveStage cs3 :: rest3)));
                       [rewrite Hlen; cbn; lia | reflexivity].
                 --- rewrite unfuse_pipeline_cons. cbn [unfuse_stage app]. f_equal.
                     apply (IH (length (CollectiveStage cs2 :: CollectiveStage cs3 :: rest3)));
                       [rewrite Hlen; cbn; lia | reflexivity].
    + destruct rest1 as [|s2 rest2].
      * reflexivity.
      * destruct s2 as [loc2 | cs2].
        -- destruct (try_fuse_allgather_gemm dists anns cs1 loc2) as [dt|].
           ++ rewrite unfuse_pipeline_cons. cbn [unfuse_stage app]. do 2 f_equal.
              apply (IH (length rest2)); [rewrite Hlen; cbn; lia | reflexivity].
           ++ destruct (try_fuse_rs_rmsnorm dists anns cs1 loc2) as [[inv_w dt]|].
              ** rewrite unfuse_pipeline_cons. cbn [unfuse_stage app]. do 2 f_equal.
                 apply (IH (length rest2)); [rewrite Hlen; cbn; lia | reflexivity].
              ** rewrite unfuse_pipeline_cons. cbn [unfuse_stage app]. f_equal.
                 apply (IH (length (LocalComputeStage loc2 :: rest2)));
                   [rewrite Hlen; cbn; lia | reflexivity].
        -- rewrite unfuse_pipeline_cons. cbn [unfuse_stage app]. f_equal.
           apply (IH (length (CollectiveStage cs2 :: rest2)));
             [rewrite Hlen; cbn; lia | reflexivity].
Qed.

Corollary fuse_pipeline_unfuse_roundtrip : forall spp anns,
  unfuse_pipeline (fuse_sharded_pipeline spp anns) = spp_stages spp.
Proof.
  intros spp anns.
  apply fuse_unfuse_roundtrip.
Qed.

(** ** 5. Preservation of [sharded_pipeline_ok] and Fusion-Specific Invariants (0 Axioms) *)

Definition local_stage_valid_in (spp : sharded_pipeline_program)
    (st : pipeline_stage_call) : Prop :=
  local_compute_stage_okb (spp_dists spp) st = true /\
  (forall b, In b (psc_reads st) ->
     exists d, nth_error (spp_dists spp) b = Some d /\
       (b < length (pp_buffers (spp_base spp)))%nat /\
       (forall eb, d <> DistSymmetricScratch eb)) /\
  (forall b, In b (psc_writes st) ->
     exists d, nth_error (spp_dists spp) b = Some d /\
       (b < length (pp_buffers (spp_base spp)))%nat /\
       (forall eb, d <> DistSymmetricScratch eb)) /\
  (forall b, In (StageBufferArg b) (psc_args st) ->
     exists d, nth_error (spp_dists spp) b = Some d /\
       (b < length (pp_buffers (spp_base spp)))%nat /\
       (forall eb, d <> DistSymmetricScratch eb)).

Definition collective_stage_valid_in (spp : sharded_pipeline_program)
    (cs : collective_stage_call) : Prop :=
  collective_stage_okb (spp_dists spp) cs = true /\
  exists d_in d_out elem_bytes,
    nth_error (spp_dists spp) (csc_input_buf cs) = Some d_in /\
    nth_error (spp_dists spp) (csc_output_buf cs) = Some d_out /\
    nth_error (spp_dists spp) (csc_scratch_buf cs) = Some (DistSymmetricScratch elem_bytes) /\
    (0 < elem_bytes)%Z /\
    collective_transition_valid (csc_kind cs) d_in d_out /\
    csc_scratch_buf cs <> csc_input_buf cs /\
    csc_scratch_buf cs <> csc_output_buf cs /\
    (csc_input_buf cs < length (pp_buffers (spp_base spp)))%nat /\
    (csc_output_buf cs < length (pp_buffers (spp_base spp)))%nat /\
    (csc_scratch_buf cs < length (pp_buffers (spp_base spp)))%nat.

Definition fused_stage_valid (spp : sharded_pipeline_program)
    (anns : list stage_annotation) (fs : fused_sharded_stage) : Prop :=
  match fs with
  | FsLocal st =>
      local_stage_valid_in spp st
  | FsCollective cs =>
      collective_stage_valid_in spp cs
  | FsFusedGemmRS gemm rs dt =>
      local_stage_valid_in spp gemm /\
      collective_stage_valid_in spp rs /\
      csc_kind rs = CollReduceScatter /\
      In (csc_input_buf rs) (psc_writes gemm) /\
      nth_error (spp_dists spp) (csc_input_buf rs) = Some DistPartialSum /\
      (exists ax se,
         nth_error (spp_dists spp) (csc_output_buf rs) = Some (DistSharded ax se) /\
         (0 < se)%Z /\
         collective_transition_valid CollReduceScatter DistPartialSum (DistSharded ax se)) /\
      (dt = SdtF32 \/ dt = SdtBF16) /\
      (exists rsa,
         find_stage_annotation anns (csc_id rs) = Some rsa /\
         sa_is_sum rsa = true)
  | FsFusedAllGatherGemm ag gemm dt =>
      collective_stage_valid_in spp ag /\
      local_stage_valid_in spp gemm /\
      csc_kind ag = CollAllGather /\
      In (csc_output_buf ag) (psc_reads gemm) /\
      (exists aga,
         find_stage_annotation anns (csc_id ag) = Some aga /\
         sa_gather_axis aga = 0%nat /\
         sa_dtype aga = dt) /\
      (exists se,
         nth_error (spp_dists spp) (csc_input_buf ag) = Some (DistSharded 0%nat se) /\
         (0 < se)%Z /\
         collective_transition_valid CollAllGather (DistSharded 0%nat se) DistReplicated) /\
      nth_error (spp_dists spp) (csc_output_buf ag) = Some DistReplicated
  | FsFusedGemmAllReduceRMSNorm gemm ar rms dt =>
      local_stage_valid_in spp gemm /\
      collective_stage_valid_in spp ar /\
      local_stage_valid_in spp rms /\
      csc_kind ar = CollAllReduce /\
      In (csc_input_buf ar) (psc_writes gemm) /\
      In (csc_output_buf ar) (psc_reads rms) /\
      nth_error (spp_dists spp) (csc_input_buf ar) = Some DistPartialSum /\
      nth_error (spp_dists spp) (csc_output_buf ar) = Some DistReplicated /\
      collective_transition_valid CollAllReduce DistPartialSum DistReplicated /\
      (exists ga ara ra,
         find_stage_annotation anns (psc_id gemm) = Some ga /\
         find_stage_annotation anns (csc_id ar) = Some ara /\
         find_stage_annotation anns (psc_id rms) = Some ra /\
         sa_is_sum ara = true /\
         sa_dtype ga = dt /\ sa_dtype ra = dt /\
         sa_has_inv_w_scale ra = false)
  | FsFusedReduceScatterRMSNorm rs rms inv_w_scale dt =>
      collective_stage_valid_in spp rs /\
      local_stage_valid_in spp rms /\
      csc_kind rs = CollReduceScatter /\
      In (csc_output_buf rs) (psc_reads rms) /\
      nth_error (spp_dists spp) (csc_input_buf rs) = Some DistPartialSum /\
      (exists ax se,
         nth_error (spp_dists spp) (csc_output_buf rs) = Some (DistSharded ax se) /\
         (0 < se)%Z /\
         collective_transition_valid CollReduceScatter DistPartialSum (DistSharded ax se)) /\
      (exists rsa ra,
         find_stage_annotation anns (csc_id rs) = Some rsa /\
         find_stage_annotation anns (psc_id rms) = Some ra /\
         sa_is_sum rsa = true /\
         sa_dtype ra = dt /\
         inv_w_scale = orb (sa_has_inv_w_scale ra)
                           (is_scaled_rmsnorm_kind (sa_compute_kind ra)))
  end.

Lemma local_stage_valid_from_ok : forall spp st,
  sharded_pipeline_ok spp = true ->
  local_compute_stage_okb (spp_dists spp) st = true ->
  local_stage_valid_in spp st.
Proof.
  intros spp st Hok Hst.
  assert (Hlen := sharded_pipeline_ok_dists_length spp Hok).
  unfold local_stage_valid_in. split; [exact Hst |].
  unfold local_compute_stage_okb in Hst.
  repeat rewrite Bool.andb_true_iff in Hst.
  destruct Hst as [[Hreads Hwrites] Hargs].
  rewrite forallb_forall in Hreads, Hwrites, Hargs.
  rewrite <- Hlen.
  repeat split.
  - intros b Hb. apply local_buf_okb_sound, Hreads, Hb.
  - intros b Hb. apply local_buf_okb_sound, Hwrites, Hb.
  - intros b Hb. apply local_buf_okb_sound. exact (Hargs (StageBufferArg b) Hb).
Qed.

Lemma collective_stage_valid_from_ok : forall spp cs,
  sharded_pipeline_ok spp = true ->
  collective_stage_okb (spp_dists spp) cs = true ->
  collective_stage_valid_in spp cs.
Proof.
  intros spp cs Hok Hcs.
  assert (Hlen := sharded_pipeline_ok_dists_length spp Hok).
  unfold collective_stage_valid_in. split; [exact Hcs |].
  unfold collective_stage_okb in Hcs.
  destruct (nth_error (spp_dists spp) (csc_input_buf cs)) as [d_in|] eqn:Ein; [| discriminate].
  destruct (nth_error (spp_dists spp) (csc_output_buf cs)) as [d_out|] eqn:Eout; [| discriminate].
  destruct (nth_error (spp_dists spp) (csc_scratch_buf cs)) as [d_scr|] eqn:Escr; [| discriminate].
  repeat rewrite Bool.andb_true_iff in Hcs.
  destruct Hcs as [[[Htr Hscr] Hneq_in] Hneq_out].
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

Lemma try_fuse_gemm_ar_rmsnorm_sound : forall spp anns gemm ar rms dt,
  sharded_pipeline_ok spp = true ->
  local_compute_stage_okb (spp_dists spp) gemm = true ->
  collective_stage_okb (spp_dists spp) ar = true ->
  local_compute_stage_okb (spp_dists spp) rms = true ->
  try_fuse_gemm_ar_rmsnorm (spp_dists spp) anns gemm ar rms = Some dt ->
  fused_stage_valid spp anns (FsFusedGemmAllReduceRMSNorm gemm ar rms dt).
Proof.
  intros spp anns gemm ar rms dt Hok Hgemm Har Hrms Htry.
  unfold try_fuse_gemm_ar_rmsnorm in Htry.
  destruct (csc_kind ar) eqn:Ekind; try discriminate.
  destruct (find_stage_annotation anns (psc_id gemm)) as [ga|] eqn:Ega; [| discriminate].
  destruct (find_stage_annotation anns (csc_id ar)) as [ara|] eqn:Eara; [| discriminate].
  destruct (find_stage_annotation anns (psc_id rms)) as [ra|] eqn:Era; [| discriminate].
  destruct (sa_compute_kind ga) eqn:Egak; try discriminate.
  destruct (sa_compute_kind ra) eqn:Erak; try discriminate.
  destruct (sa_is_sum ara &&
            stage_dtype_tag_eqb (sa_dtype ga) (sa_dtype ra) &&
            negb (sa_has_inv_w_scale ra) &&
            Nat.eqb (sa_out_buf ga) (csc_input_buf ar) &&
            nat_inb (csc_input_buf ar) (psc_writes gemm) &&
            Nat.eqb (csc_output_buf ar) (sa_in_buf ra) &&
            nat_inb (csc_output_buf ar) (psc_reads rms) &&
            dist_is_partial_sumb (spp_dists spp) (csc_input_buf ar) &&
            dist_is_replicatedb (spp_dists spp) (csc_output_buf ar)) eqn:Hcond;
    [| discriminate].
  inversion Htry; subst dt; clear Htry.
  repeat rewrite Bool.andb_true_iff in Hcond.
  destruct Hcond as [[[[[[[[Hsum Hdt] Hnsc] _] Hw] _] Hr] Hps] Hrep].
  apply stage_dtype_tag_eqb_spec in Hdt.
  apply Bool.negb_true_iff in Hnsc.
  apply nat_inb_true_iff in Hw.
  apply nat_inb_true_iff in Hr.
  apply dist_is_partial_sumb_spec in Hps.
  apply dist_is_replicatedb_spec in Hrep.
  cbn [fused_stage_valid].
  split; [apply local_stage_valid_from_ok; assumption |].
  split; [apply collective_stage_valid_from_ok; assumption |].
  split; [apply local_stage_valid_from_ok; assumption |].
  split; [exact Ekind |].
  split; [exact Hw |].
  split; [exact Hr |].
  split; [exact Hps |].
  split; [exact Hrep |].
  split; [exact I |].
  exists ga, ara, ra. repeat split; try assumption; try reflexivity. symmetry; exact Hdt.
Qed.

Lemma try_fuse_gemm_rs_sound : forall spp anns gemm rs dt,
  sharded_pipeline_ok spp = true ->
  local_compute_stage_okb (spp_dists spp) gemm = true ->
  collective_stage_okb (spp_dists spp) rs = true ->
  try_fuse_gemm_rs (spp_dists spp) anns gemm rs = Some dt ->
  fused_stage_valid spp anns (FsFusedGemmRS gemm rs dt).
Proof.
  intros spp anns gemm rs dt Hok Hgemm Hrs Htry.
  unfold try_fuse_gemm_rs in Htry.
  destruct (csc_kind rs) eqn:Ekind; try discriminate.
  destruct (find_stage_annotation anns (psc_id gemm)) as [ga|] eqn:Ega; [| discriminate].
  destruct (find_stage_annotation anns (csc_id rs)) as [rsa|] eqn:Ersa; [| discriminate].
  destruct (sa_compute_kind ga) eqn:Egak; try discriminate.
  destruct (sa_is_sum rsa &&
            dtype_is_f32_or_bf16 (sa_dtype ga) &&
            Nat.eqb (sa_out_buf ga) (csc_input_buf rs) &&
            nat_inb (csc_input_buf rs) (psc_writes gemm) &&
            dist_is_partial_sumb (spp_dists spp) (csc_input_buf rs) &&
            dist_is_shardedb (spp_dists spp) (csc_output_buf rs)) eqn:Hcond;
    [| discriminate].
  inversion Htry; subst dt; clear Htry.
  repeat rewrite Bool.andb_true_iff in Hcond.
  destruct Hcond as [[[[[Hsum Hdt] _] Hw] Hps] Hsh].
  apply dtype_is_f32_or_bf16_spec in Hdt.
  apply nat_inb_true_iff in Hw.
  apply dist_is_partial_sumb_spec in Hps.
  apply dist_is_shardedb_spec in Hsh as [ax [se [Esh Hse]]].
  cbn [fused_stage_valid].
  split; [apply local_stage_valid_from_ok; assumption |].
  split; [apply collective_stage_valid_from_ok; assumption |].
  split; [exact Ekind |].
  split; [exact Hw |].
  split; [exact Hps |].
  split; [exists ax, se; repeat split; try assumption; exact I |].
  split; [exact Hdt |].
  exists rsa. split; assumption.
Qed.

Lemma try_fuse_allgather_gemm_sound : forall spp anns ag gemm dt,
  sharded_pipeline_ok spp = true ->
  collective_stage_okb (spp_dists spp) ag = true ->
  local_compute_stage_okb (spp_dists spp) gemm = true ->
  try_fuse_allgather_gemm (spp_dists spp) anns ag gemm = Some dt ->
  fused_stage_valid spp anns (FsFusedAllGatherGemm ag gemm dt).
Proof.
  intros spp anns ag gemm dt Hok Hag Hgemm Htry.
  unfold try_fuse_allgather_gemm in Htry.
  destruct (csc_kind ag) eqn:Ekind; try discriminate.
  destruct (find_stage_annotation anns (csc_id ag)) as [aga|] eqn:Eaga; [| discriminate].
  destruct (find_stage_annotation anns (psc_id gemm)) as [ga|] eqn:Ega; [| discriminate].
  destruct (sa_compute_kind ga) eqn:Egak; try discriminate.
  destruct (Nat.eqb (sa_gather_axis aga) 0%nat &&
            stage_dtype_tag_eqb (sa_dtype aga) (sa_dtype ga) &&
            Nat.eqb (csc_output_buf ag) (sa_in_buf ga) &&
            nat_inb (csc_output_buf ag) (psc_reads gemm) &&
            dist_is_sharded_axis0b (spp_dists spp) (csc_input_buf ag) &&
            dist_is_replicatedb (spp_dists spp) (csc_output_buf ag)) eqn:Hcond;
    [| discriminate].
  inversion Htry; subst dt; clear Htry.
  repeat rewrite Bool.andb_true_iff in Hcond.
  destruct Hcond as [[[[[Hax Hdt] _] Hr] Hsh0] Hrep].
  apply Nat.eqb_eq in Hax.
  apply stage_dtype_tag_eqb_spec in Hdt.
  apply nat_inb_true_iff in Hr.
  apply dist_is_sharded_axis0b_spec in Hsh0 as [se [Esh Hse]].
  apply dist_is_replicatedb_spec in Hrep.
  cbn [fused_stage_valid].
  split; [apply collective_stage_valid_from_ok; assumption |].
  split; [apply local_stage_valid_from_ok; assumption |].
  split; [exact Ekind |].
  split; [exact Hr |].
  split; [exists aga; repeat split; assumption |].
  split; [exists se; repeat split; try assumption; exact I |].
  exact Hrep.
Qed.

Lemma try_fuse_rs_rmsnorm_sound : forall spp anns rs rms inv_w dt,
  sharded_pipeline_ok spp = true ->
  collective_stage_okb (spp_dists spp) rs = true ->
  local_compute_stage_okb (spp_dists spp) rms = true ->
  try_fuse_rs_rmsnorm (spp_dists spp) anns rs rms = Some (inv_w, dt) ->
  fused_stage_valid spp anns (FsFusedReduceScatterRMSNorm rs rms inv_w dt).
Proof.
  intros spp anns rs rms inv_w dt Hok Hrs Hrms Htry.
  unfold try_fuse_rs_rmsnorm in Htry.
  destruct (csc_kind rs) eqn:Ekind; try discriminate.
  destruct (find_stage_annotation anns (csc_id rs)) as [rsa|] eqn:Ersa; [| discriminate].
  destruct (find_stage_annotation anns (psc_id rms)) as [ra|] eqn:Era; [| discriminate].
  destruct (sa_is_sum rsa &&
            is_rmsnorm_kind (sa_compute_kind ra) &&
            Nat.eqb (csc_output_buf rs) (sa_in_buf ra) &&
            nat_inb (csc_output_buf rs) (psc_reads rms) &&
            dist_is_partial_sumb (spp_dists spp) (csc_input_buf rs) &&
            dist_is_shardedb (spp_dists spp) (csc_output_buf rs)) eqn:Hcond;
    [| discriminate].
  inversion Htry; subst inv_w dt; clear Htry.
  repeat rewrite Bool.andb_true_iff in Hcond.
  destruct Hcond as [[[[[Hsum _] _] Hr] Hps] Hsh].
  apply nat_inb_true_iff in Hr.
  apply dist_is_partial_sumb_spec in Hps.
  apply dist_is_shardedb_spec in Hsh as [ax [se [Esh Hse]]].
  cbn [fused_stage_valid].
  split; [apply collective_stage_valid_from_ok; assumption |].
  split; [apply local_stage_valid_from_ok; assumption |].
  split; [exact Ekind |].
  split; [exact Hr |].
  split; [exact Hps |].
  split; [exists ax, se; repeat split; try assumption; exact I |].
  exists rsa, ra. repeat split; assumption.
Qed.

Lemma fuse_stages_preserves_valid : forall spp anns stages,
  sharded_pipeline_ok spp = true ->
  forallb (sharded_stage_okb (spp_dists spp)) stages = true ->
  Forall (fused_stage_valid spp anns)
    (fuse_sharded_stages (spp_dists spp) anns stages).
Proof.
  intros spp anns stages Hok.
  remember (length stages) as n eqn:Hlen.
  revert stages Hlen.
  induction n as [n IH] using lt_wf_ind.
  intros [|s1 rest1] Hlen Hall.
  - constructor.
  - rewrite fuse_sharded_stages_unfold.
    cbn [forallb] in Hall.
    apply Bool.andb_true_iff in Hall as [Hs1 Hrest1].
    destruct s1 as [loc1 | cs1].
    + cbn [sharded_stage_okb] in Hs1.
      destruct rest1 as [|s2 rest2].
      * constructor; [apply local_stage_valid_from_ok; assumption | constructor].
      * cbn [forallb] in Hrest1.
        apply Bool.andb_true_iff in Hrest1 as [Hs2 Hrest2].
        destruct s2 as [loc2 | cs2].
        -- constructor.
           ++ apply local_stage_valid_from_ok; assumption.
           ++ apply (IH (length (LocalComputeStage loc2 :: rest2)));
                [rewrite Hlen; cbn; lia | reflexivity |].
              cbn [forallb]. apply Bool.andb_true_iff. exact (conj Hs2 Hrest2).
        -- cbn [sharded_stage_okb] in Hs2.
           destruct rest2 as [|s3 rest3].
           ++ destruct (try_fuse_gemm_rs (spp_dists spp) anns loc1 cs2) as [dt|] eqn:Ers.
              ** constructor.
                 --- eapply try_fuse_gemm_rs_sound; eassumption.
                 --- constructor.
              ** constructor.
                 --- apply local_stage_valid_from_ok; assumption.
                 --- constructor; [apply collective_stage_valid_from_ok; assumption | constructor].
           ++ cbn [forallb] in Hrest2.
              apply Bool.andb_true_iff in Hrest2 as [Hs3 Hrest3].
              destruct s3 as [loc3 | cs3].
              ** cbn [sharded_stage_okb] in Hs3.
                 destruct (try_fuse_gemm_ar_rmsnorm (spp_dists spp) anns loc1 cs2 loc3) as [dt|] eqn:Ear.
                 --- constructor.
                     +++ eapply try_fuse_gemm_ar_rmsnorm_sound; eassumption.
                     +++ apply (IH (length rest3)); [rewrite Hlen; cbn; lia | reflexivity | exact Hrest3].
                 --- destruct (try_fuse_gemm_rs (spp_dists spp) anns loc1 cs2) as [dt|] eqn:Ers.
                     +++ constructor.
                         *** eapply try_fuse_gemm_rs_sound; eassumption.
                         *** apply (IH (length (LocalComputeStage loc3 :: rest3)));
                               [rewrite Hlen; cbn; lia | reflexivity |].
                             cbn [forallb]. apply Bool.andb_true_iff. exact (conj Hs3 Hrest3).
                     +++ constructor.
                         *** apply local_stage_valid_from_ok; assumption.
                         *** apply (IH (length (CollectiveStage cs2 :: LocalComputeStage loc3 :: rest3)));
                               [rewrite Hlen; cbn; lia | reflexivity |].
                             cbn [forallb].
                             rewrite Bool.andb_true_iff. split; [exact Hs2 |].
                             rewrite Bool.andb_true_iff. exact (conj Hs3 Hrest3).
              ** destruct (try_fuse_gemm_rs (spp_dists spp) anns loc1 cs2) as [dt|] eqn:Ers.
                 --- constructor.
                     +++ eapply try_fuse_gemm_rs_sound; eassumption.
                     +++ apply (IH (length (CollectiveStage cs3 :: rest3)));
                           [rewrite Hlen; cbn; lia | reflexivity |].
                         cbn [forallb]. apply Bool.andb_true_iff. exact (conj Hs3 Hrest3).
                 --- constructor.
                     +++ apply local_stage_valid_from_ok; assumption.
                     +++ apply (IH (length (CollectiveStage cs2 :: CollectiveStage cs3 :: rest3)));
                           [rewrite Hlen; cbn; lia | reflexivity |].
                         cbn [forallb].
                         rewrite Bool.andb_true_iff. split; [exact Hs2 |].
                         rewrite Bool.andb_true_iff. exact (conj Hs3 Hrest3).
    + cbn [sharded_stage_okb] in Hs1.
      destruct rest1 as [|s2 rest2].
      * constructor; [apply collective_stage_valid_from_ok; assumption | constructor].
      * cbn [forallb] in Hrest1.
        apply Bool.andb_true_iff in Hrest1 as [Hs2 Hrest2].
        destruct s2 as [loc2 | cs2].
        -- cbn [sharded_stage_okb] in Hs2.
           destruct (try_fuse_allgather_gemm (spp_dists spp) anns cs1 loc2) as [dt|] eqn:Eag.
           ++ constructor.
              ** eapply try_fuse_allgather_gemm_sound; eassumption.
              ** apply (IH (length rest2)); [rewrite Hlen; cbn; lia | reflexivity | exact Hrest2].
           ++ destruct (try_fuse_rs_rmsnorm (spp_dists spp) anns cs1 loc2) as [[inv_w dt]|] eqn:Ersn.
              ** constructor.
                 --- eapply try_fuse_rs_rmsnorm_sound; eassumption.
                 --- apply (IH (length rest2)); [rewrite Hlen; cbn; lia | reflexivity | exact Hrest2].
              ** constructor.
                 --- apply collective_stage_valid_from_ok; assumption.
                 --- apply (IH (length (LocalComputeStage loc2 :: rest2)));
                       [rewrite Hlen; cbn; lia | reflexivity |].
                     cbn [forallb]. apply Bool.andb_true_iff. exact (conj Hs2 Hrest2).
        -- constructor.
           ++ apply collective_stage_valid_from_ok; assumption.
           ++ apply (IH (length (CollectiveStage cs2 :: rest2)));
                [rewrite Hlen; cbn; lia | reflexivity |].
              cbn [forallb]. apply Bool.andb_true_iff. exact (conj Hs2 Hrest2).
Qed.

Theorem fuse_preserves_sharded_pipeline_ok : forall spp anns,
  sharded_pipeline_ok spp = true ->
  Forall (fused_stage_valid spp anns) (fuse_sharded_pipeline spp anns).
Proof.
  intros spp anns Hok.
  unfold fuse_sharded_pipeline.
  apply fuse_stages_preserves_valid; [exact Hok |].
  unfold sharded_pipeline_ok in Hok.
  repeat rewrite Bool.andb_true_iff in Hok.
  exact (proj2 Hok).
Qed.

(** ** 6. End-to-End Value Preservation Link to [ShardedValuePreservation] *)

Open Scope R_scope.

(** Fused [GEMM(RowParallel) -> ReduceScatter] inherits the exact unsharded
    value-preservation envelope of [tp_gemm_reducescatter_value_preservation]
    using the validated pipeline world size and output shard metadata. *)
Theorem fused_gemm_rs_preserves_value :
  forall (spp : sharded_pipeline_program)
         (anns : list stage_annotation)
         (gemm : pipeline_stage_call)
         (rs : collective_stage_call)
         (dt : stage_dtype_tag)
         (ax : nat) (se : Z)
         (X_shards : list (list R))
         (B_cols_shards : list (list (list R)))
         (comp_partials rs_out : list (list R))
         (eps_gemm eps_coll delta_coll : R),
    let W := spp_world_size spp in
    let shard_len := Z.to_nat se in
    let D := (W * shard_len)%nat in
    let x_full := reconstruct_sharded X_shards in
    let B_cols_full := map reconstruct_sharded B_cols_shards in
    let exact_partials := exact_row_parallel_partials W D X_shards B_cols_shards in
    let exact_ref := eval_unsharded_ref (RefRowVecMatMul B_cols_full) x_full in
    sharded_pipeline_ok spp = true ->
    In (FsFusedGemmRS gemm rs dt) (fuse_sharded_pipeline spp anns) ->
    nth_error (spp_dists spp) (csc_output_buf rs) = Some (DistSharded ax se) ->
    0 <= eps_gemm ->
    0 <= eps_coll ->
    0 <= delta_coll ->
    length X_shards = W ->
    length B_cols_shards = D ->
    (forall j, (j < D)%nat ->
       Forall2 (fun x b => length x = length b) X_shards (nth j B_cols_shards [])) ->
    length comp_partials = W ->
    Forall (fun v => length v = D) comp_partials ->
    (forall r j, (r < W)%nat -> (j < D)%nat ->
       Rabs (nth j (nth r comp_partials []) 0 -
             dot_R (nth r X_shards []) (nth r (nth j B_cols_shards []) [])) <= eps_gemm) ->
    length rs_out = W ->
    Forall (fun v => length v = shard_len) rs_out ->
    (forall r k, (r < W)%nat -> (k < shard_len)%nat ->
       let j := (r * shard_len + k)%nat in
       Rabs (nth k (nth r rs_out []) 0 - sum_list_R (rank_slice_at 0 comp_partials j)) <=
         eps_coll * sum_list_R_abs (rank_slice_at 0 comp_partials j) + delta_coll) ->
    collective_transition_valid CollReduceScatter DistPartialSum
      (DistSharded ax (Z.of_nat shard_len)) /\
    dist_buf_typed W D (DistSharded ax (Z.of_nat shard_len)) rs_out /\
    (forall r k, (r < W)%nat -> (k < shard_len)%nat ->
       let j := (r * shard_len + k)%nat in
       let S_exact_j := sum_list_R_abs (rank_slice_at 0 exact_partials j) in
       Rabs (nth k (nth r rs_out []) 0 - nth j exact_ref 0) <=
         (1 + eps_coll) * (INR W * eps_gemm) + eps_coll * S_exact_j + delta_coll) /\
    (forall j, (j < D)%nat ->
       let S_exact_j := sum_list_R_abs (rank_slice_at 0 exact_partials j) in
       Rabs (nth j (reconstruct_sharded rs_out) 0 - nth j exact_ref 0) <=
         (1 + eps_coll) * (INR W * eps_gemm) + eps_coll * S_exact_j + delta_coll).
Proof.
  intros spp anns gemm rs dt ax se X_shards B_cols_shards comp_partials rs_out
         eps_gemm eps_coll delta_coll W shard_len D x_full B_cols_full exact_partials exact_ref
         Hok Hin Eout Heg Hec Hdc HlenX HlenB Hsh_lens HlenC HlenCD Hgemm HrsW HrsS Hrs_err.
  assert (HW : (1 <= W)%nat) by (apply sharded_pipeline_ok_world_pos; exact Hok).
  pose proof (fuse_preserves_sharded_pipeline_ok spp anns Hok) as Hvalid_all.
  rewrite Forall_forall in Hvalid_all.
  specialize (Hvalid_all _ Hin).
  cbn [fused_stage_valid] in Hvalid_all.
  destruct Hvalid_all as (_ & _ & _ & _ & _ & [ax' [se' [Eout' [Hse' _]]]] & _ & _).
  rewrite Eout in Eout'. inversion Eout'; subst ax' se'.
  assert (Hsh_pos : (1 <= shard_len)%nat) by (unfold shard_len; lia).
  apply (tp_gemm_reducescatter_value_preservation
           W ax shard_len X_shards B_cols_shards comp_partials rs_out
           eps_gemm eps_coll delta_coll
           HW Hsh_pos Heg Hec Hdc HlenX HlenB Hsh_lens HlenC HlenCD Hgemm HrsW HrsS Hrs_err).
Qed.

(** Fused [AllGather -> GEMM(ColParallel)] (with proved [gather_axis = 0])
    inherits exact 0-collective-error preservation via
    [tp_allgather_gemm_value_preservation]. *)
Theorem fused_allgather_gemm_preserves_value :
  forall (spp : sharded_pipeline_program)
         (anns : list stage_annotation)
         (ag : collective_stage_call)
         (gemm : pipeline_stage_call)
         (dt : stage_dtype_tag)
         (se_in : Z)
         (axis_out out_shard_len : nat)
         (X_shards : list (list R))
         (W_col_shards : list (list (list R)))
         (comp_out_shards : list (list R))
         (eps_gemm : R),
    let W := spp_world_size spp in
    let in_shard_len := Z.to_nat se_in in
    let D_in := (W * in_shard_len)%nat in
    let D_out := (W * out_shard_len)%nat in
    let ag_X := allgather_exec X_shards in
    let x_full := reconstruct_sharded X_shards in
    let W_cols_full := reconstruct_sharded W_col_shards in
    let exact_ref := eval_unsharded_ref (RefRowVecMatMul W_cols_full) x_full in
    sharded_pipeline_ok spp = true ->
    In (FsFusedAllGatherGemm ag gemm dt) (fuse_sharded_pipeline spp anns) ->
    nth_error (spp_dists spp) (csc_input_buf ag) = Some (DistSharded 0%nat se_in) ->
    (1 <= out_shard_len)%nat ->
    length X_shards = W ->
    Forall (fun s => length s = in_shard_len) X_shards ->
    length W_col_shards = W ->
    Forall (fun cols => length cols = out_shard_len) W_col_shards ->
    length comp_out_shards = W ->
    Forall (fun v => length v = out_shard_len) comp_out_shards ->
    (forall r k, (r < W)%nat -> (k < out_shard_len)%nat ->
       Rabs (nth k (nth r comp_out_shards []) 0 -
             dot_R (nth r ag_X []) (nth k (nth r W_col_shards []) [])) <= eps_gemm) ->
    collective_transition_valid CollAllGather (DistSharded 0%nat (Z.of_nat in_shard_len)) DistReplicated /\
    dist_buf_typed W D_in DistReplicated ag_X /\
    dist_buf_typed W D_out (DistSharded axis_out (Z.of_nat out_shard_len)) comp_out_shards /\
    (forall r k, (r < W)%nat -> (k < out_shard_len)%nat ->
       let j := (r * out_shard_len + k)%nat in
       Rabs (nth k (nth r comp_out_shards []) 0 - nth j exact_ref 0) <= eps_gemm) /\
    (forall j, (j < D_out)%nat ->
       Rabs (nth j (reconstruct_sharded comp_out_shards) 0 - nth j exact_ref 0) <= eps_gemm).
Proof.
  intros spp anns ag gemm dt se_in axis_out out_shard_len
         X_shards W_col_shards comp_out_shards eps_gemm
         W in_shard_len D_in D_out ag_X x_full W_cols_full exact_ref
         Hok Hin Ein HoutS HlenX HX_sh HlenW HW_sh HlenC HC_sh Hgemm_ag.
  assert (HW : (1 <= W)%nat) by (apply sharded_pipeline_ok_world_pos; exact Hok).
  pose proof (fuse_preserves_sharded_pipeline_ok spp anns Hok) as Hvalid_all.
  rewrite Forall_forall in Hvalid_all.
  specialize (Hvalid_all _ Hin).
  cbn [fused_stage_valid] in Hvalid_all.
  destruct Hvalid_all as (_ & _ & _ & _ & _ & [se' [Ein' [Hse' _]]] & _).
  rewrite Ein in Ein'. inversion Ein'; subst se'.
  assert (HinS : (1 <= in_shard_len)%nat) by (unfold in_shard_len; lia).
  apply (tp_allgather_gemm_value_preservation
           W 0%nat in_shard_len axis_out out_shard_len
           X_shards W_col_shards comp_out_shards eps_gemm
           HW HinS HoutS HlenX HX_sh HlenW HW_sh HlenC HC_sh Hgemm_ag).
Qed.

(** Fused [GEMM(RowParallel) -> AllReduce -> RMSNorm] inherits the end-to-end
    Lipschitz-composed bound of [tp_gemm_allreduce_rmsnorm_value_preservation]. *)
Theorem fused_gemm_allreduce_rmsnorm_preserves_value :
  forall (spp : sharded_pipeline_program)
         (anns : list stage_annotation)
         (gemm : pipeline_stage_call)
         (ar : collective_stage_call)
         (rms : pipeline_stage_call)
         (dt : stage_dtype_tag)
         (D : nat)
         (X_shards : list (list R))
         (B_cols_shards : list (list (list R)))
         (comp_partials ar_out y_hat_ranks : list (list R))
         (w : list R)
         (S_exact_max eps_gemm eps_coll delta_coll eps_rms W_max eps_norm_op : R),
    let W := spp_world_size spp in
    let x_full := reconstruct_sharded X_shards in
    let B_cols_full := map reconstruct_sharded B_cols_shards in
    let exact_partials := exact_row_parallel_partials W D X_shards B_cols_shards in
    let exact_ref := eval_unsharded_ref
                       (RefSeq (RefRowVecMatMul B_cols_full) (RefRMSNormWeighted w eps_rms))
                       x_full in
    let L_rms := W_max * ((1 + sqrt (INR D)) / sqrt eps_rms) in
    let delta_ga := (1 + eps_coll) * (INR W * eps_gemm) +
                    eps_coll * S_exact_max + delta_coll in
    sharded_pipeline_ok spp = true ->
    In (FsFusedGemmAllReduceRMSNorm gemm ar rms dt) (fuse_sharded_pipeline spp anns) ->
    (1 <= D)%nat ->
    0 <= S_exact_max ->
    0 <= eps_gemm ->
    0 <= eps_coll ->
    0 <= delta_coll ->
    0 < eps_rms ->
    0 <= W_max ->
    0 <= eps_norm_op ->
    length X_shards = W ->
    length B_cols_shards = D ->
    (forall j, (j < D)%nat ->
       Forall2 (fun x b => length x = length b) X_shards (nth j B_cols_shards [])) ->
    (forall j, (j < D)%nat ->
       sum_list_R_abs (rank_slice_at 0 exact_partials j) <= S_exact_max) ->
    length comp_partials = W ->
    Forall (fun v => length v = D) comp_partials ->
    (forall r j, (r < W)%nat -> (j < D)%nat ->
       Rabs (nth j (nth r comp_partials []) 0 -
             dot_R (nth r X_shards []) (nth r (nth j B_cols_shards []) [])) <= eps_gemm) ->
    length ar_out = W ->
    Forall (fun v => length v = D) ar_out ->
    (forall r j, (r < W)%nat -> (j < D)%nat ->
       Rabs (nth j (nth r ar_out []) 0 - sum_list_R (rank_slice_at 0 comp_partials j)) <=
         eps_coll * sum_list_R_abs (rank_slice_at 0 comp_partials j) + delta_coll) ->
    (forall i, (i < D)%nat -> Rabs (nth i w 0) <= W_max) ->
    length y_hat_ranks = W ->
    Forall (fun v => length v = D) y_hat_ranks ->
    (forall r i, (r < W)%nat -> (i < D)%nat ->
       Rabs (nth i (nth r y_hat_ranks []) 0 -
             rmsnorm_weighted_coord w (nth r ar_out []) eps_rms i) <= eps_norm_op) ->
    fused_stage_valid spp anns (FsFusedGemmAllReduceRMSNorm gemm ar rms dt) /\
    collective_transition_valid (csc_kind ar) DistPartialSum DistReplicated /\
    dist_buf_typed W D DistReplicated ar_out /\
    dist_buf_typed W D DistReplicated y_hat_ranks /\
    (forall r i, (r < W)%nat -> (i < D)%nat ->
       Rabs (nth i (nth r y_hat_ranks []) 0 - nth i exact_ref 0) <=
         L_rms * delta_ga + eps_norm_op).
Proof.
  intros spp anns gemm ar rms dt D X_shards B_cols_shards comp_partials ar_out y_hat_ranks w
         S_exact_max eps_gemm eps_coll delta_coll eps_rms W_max eps_norm_op
         W x_full B_cols_full exact_partials exact_ref L_rms delta_ga
         Hok Hin HD HS Heg Hec Hdc Herms HWmax Henop
         HlenX HlenB Hsh_lens Hmass HlenC HlenCD Hgemm HarW HarD Har_err
         Hw_bd HyW HyD Hy_err.
  assert (HW : (1 <= W)%nat) by (apply sharded_pipeline_ok_world_pos; exact Hok).
  pose proof (fuse_preserves_sharded_pipeline_ok spp anns Hok) as Hvalid_all.
  rewrite Forall_forall in Hvalid_all.
  specialize (Hvalid_all _ Hin).
  assert (Hkind : csc_kind ar = CollAllReduce).
  { cbn [fused_stage_valid] in Hvalid_all.
    destruct Hvalid_all as (_ & _ & _ & Hk & _). exact Hk. }
  split; [exact Hvalid_all |].
  rewrite Hkind.
  apply (tp_gemm_allreduce_rmsnorm_value_preservation
           W D X_shards B_cols_shards comp_partials ar_out y_hat_ranks w
           S_exact_max eps_gemm eps_coll delta_coll eps_rms W_max eps_norm_op
           HW HD HS Heg Hec Hdc Herms HWmax Henop
           HlenX HlenB Hsh_lens Hmass HlenC HlenCD Hgemm HarW HarD Har_err
           Hw_bd HyW HyD Hy_err).
Qed.

(** Unified Value-Preservation Theorem for [fuse_sharded_pipeline]:
    Packages exact unfuse equivalence, [fused_stage_valid], and the three
    end-to-end value-preservation theorems from [ShardedValuePreservation]. *)
Theorem fuse_preserves_value_semantics :
  forall (spp : sharded_pipeline_program) (anns : list stage_annotation),
    sharded_pipeline_ok spp = true ->
    unfuse_pipeline (fuse_sharded_pipeline spp anns) = spp_stages spp /\
    Forall (fused_stage_valid spp anns) (fuse_sharded_pipeline spp anns) /\
    (* 1. Fused GEMM + ReduceScatter *)
    (forall gemm rs dt ax se X_shards B_cols_shards comp_partials rs_out
            eps_gemm eps_coll delta_coll,
       let W := spp_world_size spp in
       let shard_len := Z.to_nat se in
       let D := (W * shard_len)%nat in
       let x_full := reconstruct_sharded X_shards in
       let B_cols_full := map reconstruct_sharded B_cols_shards in
       let exact_partials := exact_row_parallel_partials W D X_shards B_cols_shards in
       let exact_ref := eval_unsharded_ref (RefRowVecMatMul B_cols_full) x_full in
       In (FsFusedGemmRS gemm rs dt) (fuse_sharded_pipeline spp anns) ->
       nth_error (spp_dists spp) (csc_output_buf rs) = Some (DistSharded ax se) ->
       0 <= eps_gemm -> 0 <= eps_coll -> 0 <= delta_coll ->
       length X_shards = W ->
       length B_cols_shards = D ->
       (forall j, (j < D)%nat ->
          Forall2 (fun x b => length x = length b) X_shards (nth j B_cols_shards [])) ->
       length comp_partials = W ->
       Forall (fun v => length v = D) comp_partials ->
       (forall r j, (r < W)%nat -> (j < D)%nat ->
          Rabs (nth j (nth r comp_partials []) 0 -
                dot_R (nth r X_shards []) (nth r (nth j B_cols_shards []) [])) <= eps_gemm) ->
       length rs_out = W ->
       Forall (fun v => length v = shard_len) rs_out ->
       (forall r k, (r < W)%nat -> (k < shard_len)%nat ->
          let j := (r * shard_len + k)%nat in
          Rabs (nth k (nth r rs_out []) 0 - sum_list_R (rank_slice_at 0 comp_partials j)) <=
            eps_coll * sum_list_R_abs (rank_slice_at 0 comp_partials j) + delta_coll) ->
       forall j, (j < D)%nat ->
         let S_exact_j := sum_list_R_abs (rank_slice_at 0 exact_partials j) in
         Rabs (nth j (reconstruct_sharded rs_out) 0 - nth j exact_ref 0) <=
           (1 + eps_coll) * (INR W * eps_gemm) + eps_coll * S_exact_j + delta_coll) /\
    (* 2. Fused AllGather + Col-Parallel GEMM *)
    (forall ag gemm dt se_in (axis_out out_shard_len : nat)
            X_shards W_col_shards comp_out_shards eps_gemm,
       let W := spp_world_size spp in
       let in_shard_len := Z.to_nat se_in in
       let D_out := (W * out_shard_len)%nat in
       let ag_X := allgather_exec X_shards in
       let x_full := reconstruct_sharded X_shards in
       let W_cols_full := reconstruct_sharded W_col_shards in
       let exact_ref := eval_unsharded_ref (RefRowVecMatMul W_cols_full) x_full in
       In (FsFusedAllGatherGemm ag gemm dt) (fuse_sharded_pipeline spp anns) ->
       nth_error (spp_dists spp) (csc_input_buf ag) = Some (DistSharded 0%nat se_in) ->
       (1 <= out_shard_len)%nat ->
       length X_shards = W ->
       Forall (fun s => length s = in_shard_len) X_shards ->
       length W_col_shards = W ->
       Forall (fun cols => length cols = out_shard_len) W_col_shards ->
       length comp_out_shards = W ->
       Forall (fun v => length v = out_shard_len) comp_out_shards ->
       (forall r k, (r < W)%nat -> (k < out_shard_len)%nat ->
          Rabs (nth k (nth r comp_out_shards []) 0 -
                dot_R (nth r ag_X []) (nth k (nth r W_col_shards []) [])) <= eps_gemm) ->
       forall j, (j < D_out)%nat ->
         Rabs (nth j (reconstruct_sharded comp_out_shards) 0 - nth j exact_ref 0) <= eps_gemm) /\
    (* 3. Fused GEMM + AllReduce + RMSNorm *)
    (forall gemm ar rms dt D X_shards B_cols_shards comp_partials ar_out y_hat_ranks w
            S_exact_max eps_gemm eps_coll delta_coll eps_rms W_max eps_norm_op,
       let W := spp_world_size spp in
       let x_full := reconstruct_sharded X_shards in
       let B_cols_full := map reconstruct_sharded B_cols_shards in
       let exact_partials := exact_row_parallel_partials W D X_shards B_cols_shards in
       let exact_ref := eval_unsharded_ref
                          (RefSeq (RefRowVecMatMul B_cols_full) (RefRMSNormWeighted w eps_rms))
                          x_full in
       let L_rms := W_max * ((1 + sqrt (INR D)) / sqrt eps_rms) in
       let delta_ga := (1 + eps_coll) * (INR W * eps_gemm) +
                       eps_coll * S_exact_max + delta_coll in
       In (FsFusedGemmAllReduceRMSNorm gemm ar rms dt) (fuse_sharded_pipeline spp anns) ->
       (1 <= D)%nat ->
       0 <= S_exact_max -> 0 <= eps_gemm -> 0 <= eps_coll -> 0 <= delta_coll ->
       0 < eps_rms -> 0 <= W_max -> 0 <= eps_norm_op ->
       length X_shards = W ->
       length B_cols_shards = D ->
       (forall j, (j < D)%nat ->
          Forall2 (fun x b => length x = length b) X_shards (nth j B_cols_shards [])) ->
       (forall j, (j < D)%nat ->
          sum_list_R_abs (rank_slice_at 0 exact_partials j) <= S_exact_max) ->
       length comp_partials = W ->
       Forall (fun v => length v = D) comp_partials ->
       (forall r j, (r < W)%nat -> (j < D)%nat ->
          Rabs (nth j (nth r comp_partials []) 0 -
                dot_R (nth r X_shards []) (nth r (nth j B_cols_shards []) [])) <= eps_gemm) ->
       length ar_out = W ->
       Forall (fun v => length v = D) ar_out ->
       (forall r j, (r < W)%nat -> (j < D)%nat ->
          Rabs (nth j (nth r ar_out []) 0 - sum_list_R (rank_slice_at 0 comp_partials j)) <=
            eps_coll * sum_list_R_abs (rank_slice_at 0 comp_partials j) + delta_coll) ->
       (forall i, (i < D)%nat -> Rabs (nth i w 0) <= W_max) ->
       length y_hat_ranks = W ->
       Forall (fun v => length v = D) y_hat_ranks ->
       (forall r i, (r < W)%nat -> (i < D)%nat ->
          Rabs (nth i (nth r y_hat_ranks []) 0 -
                rmsnorm_weighted_coord w (nth r ar_out []) eps_rms i) <= eps_norm_op) ->
       forall r i, (r < W)%nat -> (i < D)%nat ->
         Rabs (nth i (nth r y_hat_ranks []) 0 - nth i exact_ref 0) <=
           L_rms * delta_ga + eps_norm_op).
Proof.
  intros spp anns Hok.
  split; [apply fuse_pipeline_unfuse_roundtrip |].
  split; [apply fuse_preserves_sharded_pipeline_ok; exact Hok |].
  split.
  - intros gemm rs dt ax se X_shards B_cols_shards comp_partials rs_out
           eps_gemm eps_coll delta_coll W shard_len D x_full B_cols_full exact_partials exact_ref
           Hin Eout Heg Hec Hdc HlenX HlenB Hsh_lens HlenC HlenCD Hgemm HrsW HrsS Hrs_err.
    destruct (fused_gemm_rs_preserves_value spp anns gemm rs dt ax se
                X_shards B_cols_shards comp_partials rs_out eps_gemm eps_coll delta_coll
                Hok Hin Eout Heg Hec Hdc HlenX HlenB Hsh_lens HlenC HlenCD Hgemm HrsW HrsS Hrs_err)
      as (_ & _ & _ & Hglob).
    exact Hglob.
  - split.
    + intros ag gemm dt se_in axis_out out_shard_len X_shards W_col_shards comp_out_shards eps_gemm
             W in_shard_len D_out ag_X x_full W_cols_full exact_ref
             Hin Ein HoutS HlenX HX_sh HlenW HW_sh HlenC HC_sh Hgemm_ag.
      destruct (fused_allgather_gemm_preserves_value spp anns ag gemm dt se_in axis_out out_shard_len
                  X_shards W_col_shards comp_out_shards eps_gemm
                  Hok Hin Ein HoutS HlenX HX_sh HlenW HW_sh HlenC HC_sh Hgemm_ag)
        as (_ & _ & _ & _ & Hglob).
      exact Hglob.
    + intros gemm ar rms dt D X_shards B_cols_shards comp_partials ar_out y_hat_ranks w
             S_exact_max eps_gemm eps_coll delta_coll eps_rms W_max eps_norm_op
             W x_full B_cols_full exact_partials exact_ref L_rms delta_ga
             Hin HD HS Heg Hec Hdc Herms HWmax Henop
             HlenX HlenB Hsh_lens Hmass HlenC HlenCD Hgemm HarW HarD Har_err
             Hw_bd HyW HyD Hy_err.
      destruct (fused_gemm_allreduce_rmsnorm_preserves_value spp anns gemm ar rms dt D
                  X_shards B_cols_shards comp_partials ar_out y_hat_ranks w
                  S_exact_max eps_gemm eps_coll delta_coll eps_rms W_max eps_norm_op
                  Hok Hin HD HS Heg Hec Hdc Herms HWmax Henop
                  HlenX HlenB Hsh_lens Hmass HlenC HlenCD Hgemm HarW HarD Har_err
                  Hw_bd HyW HyD Hy_err)
        as (_ & _ & _ & _ & Hend).
      exact Hend.
Qed.

Close Scope R_scope.

(** ** 7. Concrete Positive & Negative Fusion Control Tests (0 Axioms) *)

(** *** 7.1 Positive Control: [gemm_allreduce_rmsnorm_sharded_pipeline] fuses into 1 stage *)

Definition ex_gemm_ar_rmsnorm_anns : list stage_annotation :=
  [ {| sa_stage_id := "gemm_partial"%string;
       sa_compute_kind := SckGemmRowParallel;
       sa_dtype := SdtF32;
       sa_gather_axis := 0%nat;
       sa_has_inv_w_scale := false;
       sa_is_sum := true;
       sa_in_buf := 0%nat;
       sa_out_buf := 2%nat |};
    {| sa_stage_id := "allreduce_gemm"%string;
       sa_compute_kind := SckOther;
       sa_dtype := SdtF32;
       sa_gather_axis := 0%nat;
       sa_has_inv_w_scale := false;
       sa_is_sum := true;
       sa_in_buf := 2%nat;
       sa_out_buf := 3%nat |};
    {| sa_stage_id := "rmsnorm_out"%string;
       sa_compute_kind := SckRmsNorm;
       sa_dtype := SdtF32;
       sa_gather_axis := 0%nat;
       sa_has_inv_w_scale := false;
       sa_is_sum := true;
       sa_in_buf := 3%nat;
       sa_out_buf := 5%nat |} ].

Theorem ex_gemm_ar_rmsnorm_fuses :
  fuse_sharded_pipeline gemm_allreduce_rmsnorm_sharded_pipeline ex_gemm_ar_rmsnorm_anns =
  [ FsFusedGemmAllReduceRMSNorm
      {| psc_id := "gemm_partial"%string;
         psc_symbol := "tp_gemm_f32"%string;
         psc_args := [StageBufferArg 0%nat; StageBufferArg 1%nat; StageBufferArg 2%nat];
         psc_reads := [0%nat; 1%nat];
         psc_writes := [2%nat] |}
      {| csc_id := "allreduce_gemm"%string;
         csc_kind := CollAllReduce;
         csc_input_buf := 2%nat;
         csc_output_buf := 3%nat;
         csc_scratch_buf := 6%nat |}
      {| psc_id := "rmsnorm_out"%string;
         psc_symbol := "rmsnorm_f32"%string;
         psc_args := [StageBufferArg 3%nat; StageBufferArg 4%nat; StageBufferArg 5%nat];
         psc_reads := [3%nat; 4%nat];
         psc_writes := [5%nat] |}
      SdtF32 ].
Proof.
  reflexivity.
Qed.

(** *** 7.2 Negative Control: [AllGather(dim=1) -> GEMM] refuses fusion (PKB #12 K-gather) *)

Definition ex_allgather_gemm_base : pipeline_program :=
  {| pp_public_arity := 4%nat;
     pp_buffers := [
       PublicBuffer 0%nat Store32 2048;   (* buf 0: X shard *)
       InternalAlloc 0%nat Store32 4096;  (* buf 1: gathered X *)
       PublicBuffer 1%nat Store32 4096;   (* buf 2: W col shard *)
       PublicBuffer 2%nat Store32 2048;   (* buf 3: Y col shard *)
       PublicBuffer 3%nat Store32 4096    (* buf 4: symmetric scratch *)
     ];
     pp_public_buffers := [];
     pp_scalars := [];
     pp_separations := [];
     pp_stages := [
       {| psc_id := "col_gemm"%string;
          psc_symbol := "tp_col_gemm_f32"%string;
          psc_args := [StageBufferArg 1%nat; StageBufferArg 2%nat; StageBufferArg 3%nat];
          psc_reads := [1%nat; 2%nat];
          psc_writes := [3%nat] |}
     ] |}.

Definition ex_allgather_stage : collective_stage_call :=
  {| csc_id := "ag_x"%string;
     csc_kind := CollAllGather;
     csc_input_buf := 0%nat;
     csc_output_buf := 1%nat;
     csc_scratch_buf := 4%nat |}.

Definition ex_col_gemm_stage : pipeline_stage_call :=
  {| psc_id := "col_gemm"%string;
     psc_symbol := "tp_col_gemm_f32"%string;
     psc_args := [StageBufferArg 1%nat; StageBufferArg 2%nat; StageBufferArg 3%nat];
     psc_reads := [1%nat; 2%nat];
     psc_writes := [3%nat] |}.

Definition ex_allgather_gemm_dim1_pipeline : sharded_pipeline_program :=
  {| spp_world_size := 2%nat;
     spp_base := ex_allgather_gemm_base;
     spp_dists := [
       DistSharded 1%nat 2048%Z;
       DistReplicated;
       DistSharded 1%nat 4096%Z;
       DistSharded 1%nat 2048%Z;
       DistSymmetricScratch 4%Z
     ];
     spp_stages := [
       CollectiveStage ex_allgather_stage;
       LocalComputeStage ex_col_gemm_stage
     ] |}.

Definition ex_allgather_gemm_dim1_anns : list stage_annotation :=
  [ {| sa_stage_id := "ag_x"%string;
       sa_compute_kind := SckOther;
       sa_dtype := SdtF32;
       sa_gather_axis := 1%nat;
       sa_has_inv_w_scale := false;
       sa_is_sum := true;
       sa_in_buf := 0%nat;
       sa_out_buf := 1%nat |};
    {| sa_stage_id := "col_gemm"%string;
       sa_compute_kind := SckGemmColParallel;
       sa_dtype := SdtF32;
       sa_gather_axis := 0%nat;
       sa_has_inv_w_scale := false;
       sa_is_sum := true;
       sa_in_buf := 1%nat;
       sa_out_buf := 3%nat |} ].

Theorem ex_allgather_gemm_dim1_pipeline_ok :
  sharded_pipeline_ok ex_allgather_gemm_dim1_pipeline = true.
Proof.
  reflexivity.
Qed.

Theorem ex_allgather_gemm_dim1_refuses_fusion :
  fuse_sharded_pipeline ex_allgather_gemm_dim1_pipeline ex_allgather_gemm_dim1_anns =
  [ FsCollective ex_allgather_stage; FsLocal ex_col_gemm_stage ].
Proof.
  reflexivity.
Qed.

(** Positive companion: [AllGather(dim=0) -> GEMM(ColParallel)] fuses cleanly. *)
Definition ex_allgather_gemm_dim0_pipeline : sharded_pipeline_program :=
  {| spp_world_size := 2%nat;
     spp_base := ex_allgather_gemm_base;
     spp_dists := [
       DistSharded 0%nat 2048%Z;
       DistReplicated;
       DistSharded 1%nat 4096%Z;
       DistSharded 1%nat 2048%Z;
       DistSymmetricScratch 4%Z
     ];
     spp_stages := [
       CollectiveStage ex_allgather_stage;
       LocalComputeStage ex_col_gemm_stage
     ] |}.

Definition ex_allgather_gemm_dim0_anns : list stage_annotation :=
  [ {| sa_stage_id := "ag_x"%string;
       sa_compute_kind := SckOther;
       sa_dtype := SdtF32;
       sa_gather_axis := 0%nat;
       sa_has_inv_w_scale := false;
       sa_is_sum := true;
       sa_in_buf := 0%nat;
       sa_out_buf := 1%nat |};
    {| sa_stage_id := "col_gemm"%string;
       sa_compute_kind := SckGemmColParallel;
       sa_dtype := SdtF32;
       sa_gather_axis := 0%nat;
       sa_has_inv_w_scale := false;
       sa_is_sum := true;
       sa_in_buf := 1%nat;
       sa_out_buf := 3%nat |} ].

Theorem ex_allgather_gemm_dim0_fuses :
  fuse_sharded_pipeline ex_allgather_gemm_dim0_pipeline ex_allgather_gemm_dim0_anns =
  [ FsFusedAllGatherGemm ex_allgather_stage ex_col_gemm_stage SdtF32 ].
Proof.
  reflexivity.
Qed.

(** *** 7.3 Positive Control: [ReduceScatter -> RMSNorm(inv_w_scale=true)] (PKB #45) *)

Definition ex_rs_rmsnorm_base : pipeline_program :=
  {| pp_public_arity := 4%nat;
     pp_buffers := [
       PublicBuffer 0%nat Store32 4096;   (* buf 0: partial sum *)
       InternalAlloc 0%nat Store32 2048;  (* buf 1: reduced shard *)
       PublicBuffer 1%nat Store32 64;     (* buf 2: RMSNorm weight *)
       PublicBuffer 2%nat Store32 2048;   (* buf 3: RMSNorm output shard *)
       PublicBuffer 3%nat Store32 4096    (* buf 4: symmetric scratch *)
     ];
     pp_public_buffers := [];
     pp_scalars := [];
     pp_separations := [];
     pp_stages := [
       {| psc_id := "rmsnorm_scaled"%string;
          psc_symbol := "rmsnorm_inv_w_f32"%string;
          psc_args := [StageBufferArg 1%nat; StageBufferArg 2%nat; StageBufferArg 3%nat];
          psc_reads := [1%nat; 2%nat];
          psc_writes := [3%nat] |}
     ] |}.

Definition ex_rs_stage : collective_stage_call :=
  {| csc_id := "rs_partial"%string;
     csc_kind := CollReduceScatter;
     csc_input_buf := 0%nat;
     csc_output_buf := 1%nat;
     csc_scratch_buf := 4%nat |}.

Definition ex_rmsnorm_scaled_stage : pipeline_stage_call :=
  {| psc_id := "rmsnorm_scaled"%string;
     psc_symbol := "rmsnorm_inv_w_f32"%string;
     psc_args := [StageBufferArg 1%nat; StageBufferArg 2%nat; StageBufferArg 3%nat];
     psc_reads := [1%nat; 2%nat];
     psc_writes := [3%nat] |}.

Definition ex_rs_rmsnorm_scaled_pipeline : sharded_pipeline_program :=
  {| spp_world_size := 2%nat;
     spp_base := ex_rs_rmsnorm_base;
     spp_dists := [
       DistPartialSum;
       DistSharded 0%nat 2048%Z;
       DistReplicated;
       DistSharded 0%nat 2048%Z;
       DistSymmetricScratch 4%Z
     ];
     spp_stages := [
       CollectiveStage ex_rs_stage;
       LocalComputeStage ex_rmsnorm_scaled_stage
     ] |}.

Definition ex_rs_rmsnorm_scaled_anns : list stage_annotation :=
  [ {| sa_stage_id := "rs_partial"%string;
       sa_compute_kind := SckOther;
       sa_dtype := SdtBF16;
       sa_gather_axis := 0%nat;
       sa_has_inv_w_scale := false;
       sa_is_sum := true;
       sa_in_buf := 0%nat;
       sa_out_buf := 1%nat |};
    {| sa_stage_id := "rmsnorm_scaled"%string;
       sa_compute_kind := SckRmsNormScaledInvW;
       sa_dtype := SdtBF16;
       sa_gather_axis := 0%nat;
       sa_has_inv_w_scale := true;
       sa_is_sum := true;
       sa_in_buf := 1%nat;
       sa_out_buf := 3%nat |} ].

Theorem ex_rs_rmsnorm_scaled_pipeline_ok :
  sharded_pipeline_ok ex_rs_rmsnorm_scaled_pipeline = true.
Proof.
  reflexivity.
Qed.

Theorem ex_rs_rmsnorm_scaled_fuses_with_flag :
  fuse_sharded_pipeline ex_rs_rmsnorm_scaled_pipeline ex_rs_rmsnorm_scaled_anns =
  [ FsFusedReduceScatterRMSNorm ex_rs_stage ex_rmsnorm_scaled_stage true SdtBF16 ].
Proof.
  reflexivity.
Qed.

(** *** 7.4 Negative Controls: Non-SUM Reductions ([sa_is_sum = false], e.g. MAX/MIN) Refuse Fusion *)

Definition ex_row_gemm_stage : pipeline_stage_call :=
  {| psc_id := "row_gemm"%string;
     psc_symbol := "tp_row_gemm_f32"%string;
     psc_args := [StageBufferArg 0%nat; StageBufferArg 1%nat; StageBufferArg 2%nat];
     psc_reads := [0%nat; 1%nat];
     psc_writes := [2%nat] |}.

Definition ex_gemm_rs_coll_stage : collective_stage_call :=
  {| csc_id := "rs_gemm"%string;
     csc_kind := CollReduceScatter;
     csc_input_buf := 2%nat;
     csc_output_buf := 3%nat;
     csc_scratch_buf := 4%nat |}.

Definition ex_gemm_rs_base : pipeline_program :=
  {| pp_public_arity := 4%nat;
     pp_buffers := [
       PublicBuffer 0%nat Store32 4096;
       PublicBuffer 1%nat Store32 4096;
       InternalAlloc 0%nat Store32 4096;
       PublicBuffer 2%nat Store32 2048;
       PublicBuffer 3%nat Store32 4096
     ];
     pp_public_buffers := [];
     pp_scalars := [];
     pp_separations := [];
     pp_stages := [ex_row_gemm_stage] |}.

Definition ex_gemm_rs_pipeline : sharded_pipeline_program :=
  {| spp_world_size := 2%nat;
     spp_base := ex_gemm_rs_base;
     spp_dists := [
       DistSharded 1%nat 4096%Z;
       DistSharded 0%nat 4096%Z;
       DistPartialSum;
       DistSharded 0%nat 2048%Z;
       DistSymmetricScratch 4%Z
     ];
     spp_stages := [
       LocalComputeStage ex_row_gemm_stage;
       CollectiveStage ex_gemm_rs_coll_stage
     ] |}.

Definition ex_gemm_rs_max_anns : list stage_annotation :=
  [ {| sa_stage_id := "row_gemm"%string;
       sa_compute_kind := SckGemmRowParallel;
       sa_dtype := SdtF32;
       sa_gather_axis := 0%nat;
       sa_has_inv_w_scale := false;
       sa_is_sum := true;
       sa_in_buf := 0%nat;
       sa_out_buf := 2%nat |};
    {| sa_stage_id := "rs_gemm"%string;
       sa_compute_kind := SckOther;
       sa_dtype := SdtF32;
       sa_gather_axis := 0%nat;
       sa_has_inv_w_scale := false;
       sa_is_sum := false;
       sa_in_buf := 2%nat;
       sa_out_buf := 3%nat |} ].

Definition ex_gemm_rs_sum_anns : list stage_annotation :=
  [ {| sa_stage_id := "row_gemm"%string;
       sa_compute_kind := SckGemmRowParallel;
       sa_dtype := SdtF32;
       sa_gather_axis := 0%nat;
       sa_has_inv_w_scale := false;
       sa_is_sum := true;
       sa_in_buf := 0%nat;
       sa_out_buf := 2%nat |};
    {| sa_stage_id := "rs_gemm"%string;
       sa_compute_kind := SckOther;
       sa_dtype := SdtF32;
       sa_gather_axis := 0%nat;
       sa_has_inv_w_scale := false;
       sa_is_sum := true;
       sa_in_buf := 2%nat;
       sa_out_buf := 3%nat |} ].

Theorem ex_gemm_rs_pipeline_ok :
  sharded_pipeline_ok ex_gemm_rs_pipeline = true.
Proof.
  reflexivity.
Qed.

Theorem ex_gemm_rs_max_refuses_fusion :
  fuse_sharded_stages (spp_dists ex_gemm_rs_pipeline) ex_gemm_rs_max_anns (spp_stages ex_gemm_rs_pipeline) =
  [ FsLocal ex_row_gemm_stage; FsCollective ex_gemm_rs_coll_stage ].
Proof.
  reflexivity.
Qed.

Theorem ex_gemm_rs_sum_fuses :
  fuse_sharded_pipeline ex_gemm_rs_pipeline ex_gemm_rs_sum_anns =
  [ FsFusedGemmRS ex_row_gemm_stage ex_gemm_rs_coll_stage SdtF32 ].
Proof.
  reflexivity.
Qed.

Definition ex_gemm_ar_rmsnorm_max_anns : list stage_annotation :=
  [ {| sa_stage_id := "gemm_partial"%string;
       sa_compute_kind := SckGemmRowParallel;
       sa_dtype := SdtF32;
       sa_gather_axis := 0%nat;
       sa_has_inv_w_scale := false;
       sa_is_sum := true;
       sa_in_buf := 0%nat;
       sa_out_buf := 2%nat |};
    {| sa_stage_id := "allreduce_gemm"%string;
       sa_compute_kind := SckOther;
       sa_dtype := SdtF32;
       sa_gather_axis := 0%nat;
       sa_has_inv_w_scale := false;
       sa_is_sum := false;
       sa_in_buf := 2%nat;
       sa_out_buf := 3%nat |};
    {| sa_stage_id := "rmsnorm_out"%string;
       sa_compute_kind := SckRmsNorm;
       sa_dtype := SdtF32;
       sa_gather_axis := 0%nat;
       sa_has_inv_w_scale := false;
       sa_is_sum := true;
       sa_in_buf := 3%nat;
       sa_out_buf := 5%nat |} ].

Theorem ex_gemm_ar_rmsnorm_max_refuses_fusion :
  fuse_sharded_pipeline gemm_allreduce_rmsnorm_sharded_pipeline ex_gemm_ar_rmsnorm_max_anns =
  [ FsLocal
      {| psc_id := "gemm_partial"%string;
         psc_symbol := "tp_gemm_f32"%string;
         psc_args := [StageBufferArg 0%nat; StageBufferArg 1%nat; StageBufferArg 2%nat];
         psc_reads := [0%nat; 1%nat];
         psc_writes := [2%nat] |};
    FsCollective
      {| csc_id := "allreduce_gemm"%string;
         csc_kind := CollAllReduce;
         csc_input_buf := 2%nat;
         csc_output_buf := 3%nat;
         csc_scratch_buf := 6%nat |};
    FsLocal
      {| psc_id := "rmsnorm_out"%string;
         psc_symbol := "rmsnorm_f32"%string;
         psc_args := [StageBufferArg 3%nat; StageBufferArg 4%nat; StageBufferArg 5%nat];
         psc_reads := [3%nat; 4%nat];
         psc_writes := [5%nat] |} ].
Proof.
  reflexivity.
Qed.

Definition ex_rs_rmsnorm_max_anns : list stage_annotation :=
  [ {| sa_stage_id := "rs_partial"%string;
       sa_compute_kind := SckOther;
       sa_dtype := SdtBF16;
       sa_gather_axis := 0%nat;
       sa_has_inv_w_scale := false;
       sa_is_sum := false;
       sa_in_buf := 0%nat;
       sa_out_buf := 1%nat |};
    {| sa_stage_id := "rmsnorm_scaled"%string;
       sa_compute_kind := SckRmsNormScaledInvW;
       sa_dtype := SdtBF16;
       sa_gather_axis := 0%nat;
       sa_has_inv_w_scale := true;
       sa_is_sum := true;
       sa_in_buf := 1%nat;
       sa_out_buf := 3%nat |} ].

Theorem ex_rs_rmsnorm_max_refuses_fusion :
  fuse_sharded_pipeline ex_rs_rmsnorm_scaled_pipeline ex_rs_rmsnorm_max_anns =
  [ FsCollective ex_rs_stage; FsLocal ex_rmsnorm_scaled_stage ].
Proof.
  reflexivity.
Qed.
