(** Regression for PR 3 proved pipeline tile fusion, signed online attention,
    and causal domain narrowing:
    - [StrictPassCatalog] & [PipelinePassCatalog] registration and identity checks
    - [pipeline.online_attention]: [online_attention_validate] positive cases
      (SDPA 1K/2K/4K, Qwen3 GQA causal/non-causal, approx & software exp) and
      all 7 reachable refusal branches, plus causal [-inf]-masked theorem checks
    - [loop.narrow_causal_domain]: void and carried [scf.for], all 4 signed
      predicates ([SLt]/[SLe]/[SGe]/[SGt]) + mirrored operand orders, clamped
      mode 0 and direct mode 1 (both strict and inclusive), and fail-closed
      negative controls (non-identity noop, unproved direct bound, [cond] leak)
    - [pipeline.fuse_tile_stages] & [TileStageFusion]: 1D and tiled 2D row-major
      producer-consumer fusion, sibling horizontal fusion, Pattern 3 multi-dim
      ([TvMultiDim]), overlapping-SSA 2-kernel [tile_stage_kernel_check] and
      3-kernel [tile_stage_sibling_kernel_check], constructive scratchpad
      demotion [check_scratchpad_body] (1D + 2D tiled + read-before-write refusal),
      and fail-closed negative controls. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Strings.String.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeTypes
  FloatingCompute FloatingOps StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteEncoding Memref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.LaunchAdmission admission.AdmissionRegistry
  admission.PreciseContextualAdmission contextual.ContextualValueAdmission
  base.ContractArguments fusion.TileStageFusion.
From Kcert.Forms.loop_tile_serial Require Import Extension.
From Kcert.Forms.loop_narrow_causal_domain Require Import Rewrite Checked Extension.
From Kcert.Forms.pipeline_fuse_stages Require Import Rewrite Checked Extension.
From Kcert.Framework Require Import SourcePipelineTileFusion.
From Kcert.Core Require Import PassRecord StrictPassCatalog PipelineTileFusion.
From Kcert.Numerics.online Require Import ExpContract RescaledSum RescaledSignedSum OnlineAttention.
From Kcert.Numerics.registry Require Import OnlineSoftmaxRegisteredPass
  OnlineAttentionRegisteredPass PipelinePassCatalog.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Strict and pipeline numerical catalog registration *)

Example strict_catalog_identities_ok : exact_identities_agree kdsl_strict_passes.
Proof. exact kdsl_strict_identities. Qed.

Example pipeline_numerical_catalog_names_ok :
  map pipeline_pass_name kdsl_pipeline_numerical_passes =
  ["loop.online_softmax"%string; "pipeline.online_attention"%string].
Proof. exact kdsl_pipeline_numerical_pass_names. Qed.

(** ** 2. [pipeline.online_attention]: validator accept & all 7 reachable refusal branches *)

Definition oa_is_accepted (v : online_attention_verdict) : bool :=
  match v with OAAccepted _ => true | OARefused _ => false end.

Definition oa_refusal_eq (v : online_attention_verdict) (r : online_attention_refusal) : bool :=
  match v with
  | OARefused got => String.eqb (online_attention_refusal_name got) (online_attention_refusal_name r)
  | OAAccepted _ => false
  end.

Definition req_sdpa_1k : online_attention_request :=
  {| oa_req_exp := DeclaredExpApprox; oa_req_q_rows := 1024; oa_req_kv_len := 1024;
     oa_req_tile_kv := 128; oa_req_head_dim := 128; oa_req_q_heads := 8;
     oa_req_kv_heads := 8; oa_req_causal := false; oa_req_value_radius := 4 |}.

Definition req_sdpa_4k_causal : online_attention_request :=
  {| oa_req_exp := DeclaredExpApprox; oa_req_q_rows := 4096; oa_req_kv_len := 4096;
     oa_req_tile_kv := 512; oa_req_head_dim := 128; oa_req_q_heads := 8;
     oa_req_kv_heads := 8; oa_req_causal := true; oa_req_value_radius := 4 |}.

Definition req_qwen3_gqa_causal_sw : online_attention_request :=
  {| oa_req_exp := DeclaredExpSoftware; oa_req_q_rows := 2048; oa_req_kv_len := 2048;
     oa_req_tile_kv := 512; oa_req_head_dim := 128; oa_req_q_heads := 32;
     oa_req_kv_heads := 8; oa_req_causal := true; oa_req_value_radius := 8 |}.

Example oa_validate_accepts_sdpa_and_gqa :
  [oa_is_accepted (online_attention_validate req_sdpa_1k);
   oa_is_accepted (online_attention_validate req_sdpa_4k_causal);
   oa_is_accepted (online_attention_validate req_qwen3_gqa_causal_sw)] = [true; true; true].
Proof. vm_compute; reflexivity. Qed.

Example oa_validate_refuses_all_7_branches :
  [oa_refusal_eq (online_attention_validate
      {| oa_req_exp := DeclaredExpApprox; oa_req_q_rows := 0; oa_req_kv_len := 128;
         oa_req_tile_kv := 64; oa_req_head_dim := 64; oa_req_q_heads := 4;
         oa_req_kv_heads := 4; oa_req_causal := false; oa_req_value_radius := 1 |}) OARefusedDims;
   oa_refusal_eq (online_attention_validate
      {| oa_req_exp := DeclaredExpApprox; oa_req_q_rows := 128; oa_req_kv_len := 128;
         oa_req_tile_kv := 64; oa_req_head_dim := 64; oa_req_q_heads := 10;
         oa_req_kv_heads := 4; oa_req_causal := false; oa_req_value_radius := 1 |}) OARefusedHeads;
   oa_refusal_eq (online_attention_validate
      {| oa_req_exp := DeclaredExpApprox; oa_req_q_rows := 128; oa_req_kv_len := 128;
         oa_req_tile_kv := 0; oa_req_head_dim := 64; oa_req_q_heads := 4;
         oa_req_kv_heads := 4; oa_req_causal := false; oa_req_value_radius := 1 |}) OARefusedTileKv;
   oa_refusal_eq (online_attention_validate
      {| oa_req_exp := DeclaredExpApprox; oa_req_q_rows := 128; oa_req_kv_len := 128;
         oa_req_tile_kv := 64; oa_req_head_dim := 64; oa_req_q_heads := 4;
         oa_req_kv_heads := 4; oa_req_causal := false; oa_req_value_radius := 0 |}) OARefusedValueRadius;
   oa_refusal_eq (online_attention_validate
      {| oa_req_exp := DeclaredExpApprox; oa_req_q_rows := 128; oa_req_kv_len := 1000000000000000000;
         oa_req_tile_kv := 1000000000000000000; oa_req_head_dim := 64; oa_req_q_heads := 4;
         oa_req_kv_heads := 4; oa_req_causal := false; oa_req_value_radius := 1 |}) OARefusedWidthBound;
   oa_refusal_eq (online_attention_validate
      {| oa_req_exp := DeclaredExpSoftware; oa_req_q_rows := 128; oa_req_kv_len := 2000;
         oa_req_tile_kv := 1; oa_req_head_dim := 64; oa_req_q_heads := 4;
         oa_req_kv_heads := 4; oa_req_causal := false; oa_req_value_radius := 1 |}) OARefusedOnlineLoad;
   oa_refusal_eq (online_attention_validate
      {| oa_req_exp := DeclaredExpApprox; oa_req_q_rows := 128; oa_req_kv_len := 128;
         oa_req_tile_kv := 64; oa_req_head_dim := 64; oa_req_q_heads := 4;
         oa_req_kv_heads := 4; oa_req_causal := false; oa_req_value_radius := oa_overflow_limit |}) OARefusedOverflow] =
  [true; true; true; true; true; true; true].
Proof. vm_compute; reflexivity. Qed.

(** ** 3. [loop.narrow_causal_domain]: all 4 predicates, mirrored orders, modes 0/1, refusals *)

Definition causal_facts : admission_facts :=
  [(0%nat, AdmissionFloatingView Binary32 16 true false);
   (1%nat, AdmissionFloatingView Binary32 16 true true);
   (2%nat, AdmissionIndex 0 1);    (* c0 = 0 *)
   (3%nat, AdmissionIndex 1 2);    (* c1 = 1 *)
   (4%nat, AdmissionIndex 8 9);    (* hi = 8 *)
   (5%nat, AdmissionIndex 0 6);    (* bound in [0, 6) <= 8 *)
   (6%nat, AdmissionIndex 0 12);   (* bound_wide in [0, 12) *)
   (7%nat, AdmissionFloating Binary32)]. (* init f32 *)

Definition cmp_idx_op (p : integer_predicate) : scalar_operation :=
  {| scalar_instruction := Compare p; scalar_operands := [Index; Index];
     scalar_result := Integer W1; scalar_properties := [] |}.

Definition sel_idx_op : scalar_operation :=
  {| scalar_instruction := Select; scalar_operands := [Integer W1; Index; Index];
     scalar_result := Index; scalar_properties := [] |}.

Definition add_idx_op : scalar_operation :=
  {| scalar_instruction := Binary Add; scalar_operands := [Index; Index];
     scalar_result := Index; scalar_properties := [] |}.

Definition mul_idx_op : scalar_operation :=
  {| scalar_instruction := Binary Mul; scalar_operands := [Index; Index];
     scalar_result := Index; scalar_properties := [] |}.

Definition const_idx_op (v : Z) : scalar_operation :=
  {| scalar_instruction := Constant v; scalar_operands := [];
     scalar_result := Index; scalar_properties := [] |}.

Definition fadd_op : floating_operation := FloatBinary Binary32 NearestEven ComputeAdd.

(* Void causal loop: SLt (iv < bound_wide) and mirrored SGt (bound_wide > iv) in clamped mode 0 *)
Definition causal_void_active : structured_region :=
  RegionDo (LoadInstruction 30%nat 0%nat [20%nat])
    (RegionDo (StoreInstruction 1%nat 30%nat [20%nat])
      (RegionEnd YieldExit [])).

Definition causal_void_slt_src : structured_region :=
  RegionDo (ForInstruction 2%nat 4%nat 3%nat 20%nat [] [] [] []
    (RegionDo (ScalarInstruction 21%nat (cmp_idx_op SLt) [20%nat; 6%nat])
      (RegionDo (IfInstruction 21%nat [] [] causal_void_active (RegionEnd YieldExit []))
        (RegionEnd YieldExit []))))
    (RegionEnd ReturnExit []).

Definition causal_void_mirrored_sgt_src : structured_region :=
  RegionDo (ForInstruction 2%nat 4%nat 3%nat 20%nat [] [] [] []
    (RegionDo (ScalarInstruction 21%nat (cmp_idx_op SGt) [6%nat; 20%nat])
      (RegionDo (IfInstruction 21%nat [] [] causal_void_active (RegionEnd YieldExit []))
        (RegionEnd YieldExit []))))
    (RegionEnd ReturnExit []).

Definition causal_void_slt_cand : structured_region :=
  RegionDo (ScalarInstruction 50%nat (cmp_idx_op SLt) [4%nat; 6%nat])
    (RegionDo (ScalarInstruction 51%nat sel_idx_op [50%nat; 4%nat; 6%nat])
      (RegionDo (ForInstruction 2%nat 51%nat 3%nat 20%nat [] [] [] [] causal_void_active)
        (RegionEnd ReturnExit []))).

Example narrow_causal_accepts_void_slt_and_mirrored :
  [match certify_narrow_causal_domain Index64 ReturnExit causal_facts [] [0%nat]
     causal_void_slt_src causal_void_slt_cand with Some _ => true | None => false end;
   match certify_narrow_causal_domain Index64 ReturnExit causal_facts [] [0%nat]
     causal_void_mirrored_sgt_src causal_void_slt_cand with Some _ => true | None => false end] =
  [true; true].
Proof. vm_compute; reflexivity. Qed.

(* Carried causal loop: SLe (iv <= bound_wide), SGt else-active (iv > bound_wide),
   and mirrored SGe (bound_wide >= iv) / mirrored SLt else-active (bound_wide < iv) *)
Definition causal_carried_active : structured_region :=
  RegionDo (LoadInstruction 30%nat 0%nat [20%nat])
    (RegionDo (FloatingInstruction 31%nat fadd_op [25%nat; 30%nat])
      (RegionEnd YieldExit [31%nat])).

Definition causal_carried_cmp_src (p : integer_predicate) (lhs rhs : nat) (then_active : bool)
    : structured_region :=
  RegionDo (ForInstruction 2%nat 4%nat 3%nat 20%nat [25%nat] [7%nat] [26%nat] [FloatingType Binary32]
    (RegionDo (ScalarInstruction 21%nat (cmp_idx_op p) [lhs; rhs])
      (RegionDo (IfInstruction 21%nat [27%nat] [FloatingType Binary32]
        (if then_active then causal_carried_active else RegionEnd YieldExit [25%nat])
        (if then_active then RegionEnd YieldExit [25%nat] else causal_carried_active))
        (RegionEnd YieldExit [27%nat]))))
    (RegionDo (StoreInstruction 1%nat 26%nat [2%nat])
      (RegionEnd ReturnExit [])).

Definition causal_carried_sle_cand : structured_region :=
  RegionDo (ScalarInstruction 50%nat (const_idx_op 1) [])
    (RegionDo (ScalarInstruction 51%nat add_idx_op [6%nat; 50%nat])
      (RegionDo (ScalarInstruction 52%nat (cmp_idx_op SLt) [4%nat; 51%nat])
        (RegionDo (ScalarInstruction 53%nat sel_idx_op [52%nat; 4%nat; 51%nat])
          (RegionDo (ForInstruction 2%nat 53%nat 3%nat 20%nat [25%nat] [7%nat] [26%nat] [FloatingType Binary32]
            causal_carried_active)
            (RegionDo (StoreInstruction 1%nat 26%nat [2%nat])
              (RegionEnd ReturnExit [])))))).

Example narrow_causal_accepts_carried_sle_sgt_and_mirrored :
  [match certify_narrow_causal_domain Index64 ReturnExit causal_facts [] [0%nat]
     (causal_carried_cmp_src SLe 20%nat 6%nat true) causal_carried_sle_cand with Some _ => true | None => false end;
   match certify_narrow_causal_domain Index64 ReturnExit causal_facts [] [0%nat]
     (causal_carried_cmp_src SGt 20%nat 6%nat false) causal_carried_sle_cand with Some _ => true | None => false end;
   match certify_narrow_causal_domain Index64 ReturnExit causal_facts [] [0%nat]
     (causal_carried_cmp_src SGe 6%nat 20%nat true) causal_carried_sle_cand with Some _ => true | None => false end;
   match certify_narrow_causal_domain Index64 ReturnExit causal_facts [] [0%nat]
     (causal_carried_cmp_src SLt 6%nat 20%nat false) causal_carried_sle_cand with Some _ => true | None => false end] =
  [true; true; true; true].
Proof. vm_compute; reflexivity. Qed.

(* Direct mode 1: SGe else-active strict (bound 5 in [0,6) <= hi=8) AND SLe inclusive (bound 5 + 1 <= 8) *)
Definition causal_carried_sge_direct_cand : structured_region :=
  RegionDo (ForInstruction 2%nat 5%nat 3%nat 20%nat [25%nat] [7%nat] [26%nat] [FloatingType Binary32]
    causal_carried_active)
    (RegionDo (StoreInstruction 1%nat 26%nat [2%nat])
      (RegionEnd ReturnExit [])).

Definition causal_carried_sle_direct_cand : structured_region :=
  RegionDo (ScalarInstruction 50%nat (const_idx_op 1) [])
    (RegionDo (ScalarInstruction 51%nat add_idx_op [5%nat; 50%nat])
      (RegionDo (ForInstruction 2%nat 51%nat 3%nat 20%nat [25%nat] [7%nat] [26%nat] [FloatingType Binary32]
        causal_carried_active)
        (RegionDo (StoreInstruction 1%nat 26%nat [2%nat])
          (RegionEnd ReturnExit [])))).

Example narrow_causal_accepts_direct_strict_and_inclusive :
  [match certify_narrow_causal_domain Index64 ReturnExit causal_facts [] [0%nat]
     (causal_carried_cmp_src SGe 20%nat 5%nat false) causal_carried_sge_direct_cand with Some _ => true | None => false end;
   match certify_narrow_causal_domain Index64 ReturnExit causal_facts [] [0%nat]
     (causal_carried_cmp_src SLe 5%nat 20%nat false) causal_carried_sge_direct_cand with Some _ => true | None => false end;
   match certify_narrow_causal_domain Index64 ReturnExit causal_facts [] [0%nat]
     (causal_carried_cmp_src SLe 20%nat 5%nat true) causal_carried_sle_direct_cand with Some _ => true | None => false end] =
  [true; true; true].
Proof. vm_compute; reflexivity. Qed.

(* Negative controls: non-identity noop, unproved direct bound, and cond leaking into active_body *)
Definition causal_bad_noop_src : structured_region :=
  RegionDo (ForInstruction 2%nat 4%nat 3%nat 20%nat [25%nat] [7%nat] [26%nat] [FloatingType Binary32]
    (RegionDo (ScalarInstruction 21%nat (cmp_idx_op SLt) [20%nat; 5%nat])
      (RegionDo (IfInstruction 21%nat [27%nat] [FloatingType Binary32]
        causal_carried_active (RegionEnd YieldExit [7%nat]))
        (RegionEnd YieldExit [27%nat]))))
    (RegionDo (StoreInstruction 1%nat 26%nat [2%nat])
      (RegionEnd ReturnExit [])).

Definition causal_bad_direct_cand : structured_region :=
  RegionDo (ForInstruction 2%nat 6%nat 3%nat 20%nat [25%nat] [7%nat] [26%nat] [FloatingType Binary32]
    causal_carried_active)
    (RegionDo (StoreInstruction 1%nat 26%nat [2%nat])
      (RegionEnd ReturnExit [])).

Definition causal_cond_leak_active : structured_region :=
  RegionDo (ScalarInstruction 32%nat sel_idx_op [21%nat; 20%nat; 2%nat])
    (RegionDo (LoadInstruction 30%nat 0%nat [32%nat])
      (RegionDo (StoreInstruction 1%nat 30%nat [20%nat])
        (RegionEnd YieldExit []))).

Definition causal_cond_leak_src : structured_region :=
  RegionDo (ForInstruction 2%nat 4%nat 3%nat 20%nat [] [] [] []
    (RegionDo (ScalarInstruction 21%nat (cmp_idx_op SLt) [20%nat; 5%nat])
      (RegionDo (IfInstruction 21%nat [] [] causal_cond_leak_active (RegionEnd YieldExit []))
        (RegionEnd YieldExit []))))
    (RegionEnd ReturnExit []).

Definition causal_cond_leak_cand : structured_region :=
  RegionDo (ForInstruction 2%nat 5%nat 3%nat 20%nat [] [] [] [] causal_cond_leak_active)
    (RegionEnd ReturnExit []).

Example narrow_causal_refuses_invalid_cases :
  [match certify_narrow_causal_domain Index64 ReturnExit causal_facts [] [0%nat]
     causal_bad_noop_src causal_carried_sge_direct_cand with Some _ => true | None => false end;
   match certify_narrow_causal_domain Index64 ReturnExit causal_facts [] [0%nat]
     (causal_carried_cmp_src SLt 20%nat 6%nat true) causal_bad_direct_cand with Some _ => true | None => false end;
   match certify_narrow_causal_domain Index64 ReturnExit causal_facts [] [0%nat]
     causal_cond_leak_src causal_cond_leak_cand with Some _ => true | None => false end] =
  [false; false; false].
Proof. vm_compute; reflexivity. Qed.

(** ** 4. [pipeline.fuse_tile_stages]: producer-consumer, sibling, multi-dim, kernel checks, scratchpad *)

Definition fuse_f32_16_type : runtime_type :=
  FloatingMemrefType Binary32
    {| constraint_element := Store32; constraint_space := GlobalSpace;
       constraint_offset := Some 0; constraint_extents := [Some 16];
       constraint_strides := [Some 1]; constraint_identity := true |}.

Definition fuse_f32_4x4_type : runtime_type :=
  FloatingMemrefType Binary32
    {| constraint_element := Store32; constraint_space := GlobalSpace;
       constraint_offset := Some 0; constraint_extents := [Some 4; Some 4];
       constraint_strides := [Some 4; Some 1]; constraint_identity := true |}.

Definition fuse_params : list (nat * runtime_type) :=
  [(0%nat, fuse_f32_16_type);
   (1%nat, fuse_f32_16_type);
   (2%nat, fuse_f32_16_type)].

Definition fuse_schema_sep : input_contract_schema :=
  {| contract_scalars := [];
     contract_buffers := [
       {| buffer_argument := 0%nat; buffer_alignment := 16; buffer_readable := true; buffer_writable := false; buffer_initialized := [] |};
       {| buffer_argument := 1%nat; buffer_alignment := 16; buffer_readable := true; buffer_writable := true; buffer_initialized := [] |};
       {| buffer_argument := 2%nat; buffer_alignment := 16; buffer_readable := false; buffer_writable := true; buffer_initialized := [] |}];
     contract_separations := [(0%nat, 1%nat); (0%nat, 2%nat); (1%nat, 2%nat)] |}.

Definition fuse_schema_missing_sep : input_contract_schema :=
  {| contract_scalars := [];
     contract_buffers := contract_buffers fuse_schema_sep;
     contract_separations := [(0%nat, 1%nat); (0%nat, 2%nat)] |}.

Definition fuse_facts : admission_facts :=
  [(0%nat, AdmissionFloatingView Binary32 16 true false);
   (1%nat, AdmissionFloatingView Binary32 16 true true);
   (2%nat, AdmissionFloatingView Binary32 16 true true);
   (3%nat, AdmissionIndex 0 1);   (* c0 *)
   (4%nat, AdmissionIndex 1 2);   (* c1 *)
   (5%nat, AdmissionIndex 4 5);   (* c4 *)
   (6%nat, AdmissionIndex 2 3)].  (* c2 *)

(* Producer-consumer 1D *)
Definition fuse_pc_src : structured_region :=
  RegionDo (ForInstruction 3%nat 5%nat 4%nat 20%nat [] [] [] []
    (RegionDo (LoadInstruction 21%nat 0%nat [20%nat])
      (RegionDo (StoreInstruction 1%nat 21%nat [20%nat])
        (RegionEnd YieldExit []))))
  (RegionDo (ForInstruction 3%nat 5%nat 4%nat 30%nat [] [] [] []
    (RegionDo (LoadInstruction 31%nat 1%nat [30%nat])
      (RegionDo (StoreInstruction 2%nat 31%nat [30%nat])
        (RegionEnd YieldExit []))))
    (RegionEnd ReturnExit [])).

Definition fuse_pc_cand : structured_region :=
  RegionDo (ForInstruction 3%nat 5%nat 4%nat 20%nat [] [] [] []
    (RegionDo (LoadInstruction 21%nat 0%nat [20%nat])
      (RegionDo (StoreInstruction 1%nat 21%nat [20%nat])
        (RegionDo (LoadInstruction 41%nat 1%nat [20%nat])
          (RegionDo (StoreInstruction 2%nat 41%nat [20%nat])
            (RegionEnd YieldExit []))))))
    (RegionEnd ReturnExit []).

(* Sibling horizontal tile fusion (SwiGLU / LoRA pattern) *)
Definition fuse_sibling_src : structured_region :=
  RegionDo (ForInstruction 3%nat 5%nat 6%nat 20%nat [] [] [] []
    (RegionDo (ForInstruction 3%nat 6%nat 4%nat 21%nat [] [] [] []
      (RegionDo (ScalarInstruction 22%nat add_idx_op [20%nat; 21%nat])
        (RegionDo (LoadInstruction 23%nat 0%nat [22%nat])
          (RegionDo (StoreInstruction 1%nat 23%nat [22%nat])
            (RegionEnd YieldExit [])))))
      (RegionEnd YieldExit [])))
  (RegionDo (ForInstruction 3%nat 5%nat 6%nat 30%nat [] [] [] []
    (RegionDo (ForInstruction 3%nat 6%nat 4%nat 31%nat [] [] [] []
      (RegionDo (ScalarInstruction 32%nat add_idx_op [30%nat; 31%nat])
        (RegionDo (LoadInstruction 33%nat 0%nat [32%nat])
          (RegionDo (StoreInstruction 2%nat 33%nat [32%nat])
            (RegionEnd YieldExit [])))))
      (RegionEnd YieldExit [])))
    (RegionEnd ReturnExit [])).

Definition fuse_sibling_cand : structured_region :=
  RegionDo (ForInstruction 3%nat 5%nat 6%nat 20%nat [] [] [] []
    (RegionDo (ForInstruction 3%nat 6%nat 4%nat 21%nat [] [] [] []
      (RegionDo (ScalarInstruction 22%nat add_idx_op [20%nat; 21%nat])
        (RegionDo (LoadInstruction 23%nat 0%nat [22%nat])
          (RegionDo (StoreInstruction 1%nat 23%nat [22%nat])
            (RegionEnd YieldExit [])))))
    (RegionDo (ForInstruction 3%nat 6%nat 4%nat 41%nat [] [] [] []
      (RegionDo (ScalarInstruction 42%nat add_idx_op [20%nat; 41%nat])
        (RegionDo (LoadInstruction 43%nat 0%nat [42%nat])
          (RegionDo (StoreInstruction 2%nat 43%nat [42%nat])
            (RegionEnd YieldExit [])))))
      (RegionEnd YieldExit []))))
    (RegionEnd ReturnExit []).

(* Negative control: cross-iteration dependency T[iv + 1] *)
Definition fuse_cross_iter_src : structured_region :=
  RegionDo (ForInstruction 3%nat 5%nat 4%nat 20%nat [] [] [] []
    (RegionDo (LoadInstruction 21%nat 0%nat [20%nat])
      (RegionDo (StoreInstruction 1%nat 21%nat [20%nat])
        (RegionEnd YieldExit []))))
  (RegionDo (ForInstruction 3%nat 5%nat 4%nat 30%nat [] [] [] []
    (RegionDo (ScalarInstruction 31%nat add_idx_op [30%nat; 4%nat])
      (RegionDo (LoadInstruction 32%nat 1%nat [31%nat])
        (RegionDo (StoreInstruction 2%nat 32%nat [30%nat])
          (RegionEnd YieldExit [])))))
    (RegionEnd ReturnExit [])).

Definition fuse_cross_iter_cand : structured_region :=
  RegionDo (ForInstruction 3%nat 5%nat 4%nat 20%nat [] [] [] []
    (RegionDo (LoadInstruction 21%nat 0%nat [20%nat])
      (RegionDo (StoreInstruction 1%nat 21%nat [20%nat])
        (RegionDo (ScalarInstruction 41%nat add_idx_op [20%nat; 4%nat])
          (RegionDo (LoadInstruction 42%nat 1%nat [41%nat])
            (RegionDo (StoreInstruction 2%nat 42%nat [20%nat])
              (RegionEnd YieldExit [])))))))
    (RegionEnd ReturnExit []).

Example fuse_tile_stages_certifier_cases :
  [match certify_fuse_tile_stages_path Index64 (fun _ => True) fuse_params fuse_schema_sep
     (serial_tile_primitive_checker Index64) ReturnExit fuse_facts [0%nat; 1%nat; 2%nat; 3%nat; 4%nat; 5%nat; 6%nat]
     [] [0%nat] fuse_pc_src fuse_pc_cand with Some _ => true | None => false end;
   match certify_fuse_tile_stages_path Index64 (fun _ => True) fuse_params fuse_schema_sep
     (serial_tile_primitive_checker Index64) ReturnExit fuse_facts [0%nat; 1%nat; 2%nat; 3%nat; 4%nat; 5%nat; 6%nat]
     [] [0%nat] fuse_sibling_src fuse_sibling_cand with Some _ => true | None => false end;
   match certify_fuse_tile_stages_path Index64 (fun _ => True) fuse_params fuse_schema_missing_sep
     (serial_tile_primitive_checker Index64) ReturnExit fuse_facts [0%nat; 1%nat; 2%nat; 3%nat; 4%nat; 5%nat; 6%nat]
     [] [0%nat] fuse_pc_src fuse_pc_cand with Some _ => true | None => false end;
   match certify_fuse_tile_stages_path Index64 (fun _ => True) fuse_params fuse_schema_sep
     (serial_tile_primitive_checker Index64) ReturnExit fuse_facts [0%nat; 1%nat; 2%nat; 3%nat; 4%nat; 5%nat; 6%nat]
     [] [0%nat] fuse_cross_iter_src fuse_cross_iter_cand with Some _ => true | None => false end] =
  [true; true; false; false].
Proof. vm_compute; reflexivity. Qed.

(* Pattern 3 (TvMultiDim): 2D multi-dim footprint check on T[row, col] *)
Definition md_body : structured_region :=
  RegionDo (ForInstruction 3%nat 5%nat 4%nat 21%nat [] [] [] []
    (RegionDo (LoadInstruction 22%nat 0%nat [20%nat; 21%nat])
      (RegionDo (StoreInstruction 1%nat 22%nat [20%nat; 21%nat])
        (RegionEnd YieldExit []))))
    (RegionEnd YieldExit []).

Example tile_footprint_accepts_multidim_pattern3 :
  check_region_tile_footprint Index64 1 3 [(1%nat, TvMultiDim 4)]
    [(20%nat, TiOuterOff 0 0); (3%nat, TiConst 0); (4%nat, TiConst 1); (5%nat, TiConst 4)]
    md_body = true.
Proof. vm_compute; reflexivity. Qed.

(* Ordinary [0 to 4 step 2] tiled 2D row-major producer-consumer AND sibling fusion
   on exact [memref<16xf32>] (4x4): tests BOTH [source_region_admission] and
   [certify_fuse_tile_stages_path] without any [N - T + 1] upper-bound workaround! *)
Definition tiled2d_4x4_stage (iv dr r row c idx val src_v dst_v : nat) : structured_region :=
  RegionDo (ForInstruction 3%nat 6%nat 4%nat dr [] [] [] []
    (RegionDo (ScalarInstruction r add_idx_op [iv; dr])
      (RegionDo (ScalarInstruction row mul_idx_op [r; 5%nat])
        (RegionDo (ForInstruction 3%nat 5%nat 4%nat c [] [] [] []
          (RegionDo (ScalarInstruction idx add_idx_op [row; c])
            (RegionDo (LoadInstruction val src_v [idx])
              (RegionDo (StoreInstruction dst_v val [idx])
                (RegionEnd YieldExit [])))))
          (RegionEnd YieldExit [])))))
    (RegionEnd YieldExit []).

Definition fuse_pc_0_to_4_step_2_src : structured_region :=
  RegionDo (ForInstruction 3%nat 5%nat 6%nat 20%nat [] [] [] []
    (tiled2d_4x4_stage 20%nat 21%nat 22%nat 23%nat 24%nat 25%nat 26%nat 0%nat 1%nat))
  (RegionDo (ForInstruction 3%nat 5%nat 6%nat 30%nat [] [] [] []
    (tiled2d_4x4_stage 30%nat 31%nat 32%nat 33%nat 34%nat 35%nat 36%nat 1%nat 2%nat))
    (RegionEnd ReturnExit [])).

Definition fuse_pc_0_to_4_step_2_cand : structured_region :=
  RegionDo (ForInstruction 3%nat 5%nat 6%nat 20%nat [] [] [] []
    (append_yield_region
      (tiled2d_4x4_stage 20%nat 21%nat 22%nat 23%nat 24%nat 25%nat 26%nat 0%nat 1%nat)
      (tiled2d_4x4_stage 20%nat 41%nat 42%nat 43%nat 44%nat 45%nat 46%nat 1%nat 2%nat)))
    (RegionEnd ReturnExit []).

Definition fuse_sib_0_to_4_step_2_src : structured_region :=
  RegionDo (ForInstruction 3%nat 5%nat 6%nat 20%nat [] [] [] []
    (tiled2d_4x4_stage 20%nat 21%nat 22%nat 23%nat 24%nat 25%nat 26%nat 0%nat 1%nat))
  (RegionDo (ForInstruction 3%nat 5%nat 6%nat 30%nat [] [] [] []
    (tiled2d_4x4_stage 30%nat 31%nat 32%nat 33%nat 34%nat 35%nat 36%nat 0%nat 2%nat))
    (RegionEnd ReturnExit [])).

Definition fuse_sib_0_to_4_step_2_cand : structured_region :=
  RegionDo (ForInstruction 3%nat 5%nat 6%nat 20%nat [] [] [] []
    (append_yield_region
      (tiled2d_4x4_stage 20%nat 21%nat 22%nat 23%nat 24%nat 25%nat 26%nat 0%nat 1%nat)
      (tiled2d_4x4_stage 20%nat 41%nat 42%nat 43%nat 44%nat 45%nat 46%nat 0%nat 2%nat)))
    (RegionEnd ReturnExit []).

(* Ordinary [0 to 8 step 4] tiled 1D producer-consumer AND sibling fusion on exact
   [memref<8xf32>] (tile width 4): exercises [lo + ((8 - 1 - 0) / 4) * 4 + 1 = 5]. *)
Definition fuse_f32_8_type : runtime_type :=
  FloatingMemrefType Binary32
    {| constraint_element := Store32; constraint_space := GlobalSpace;
       constraint_offset := Some 0; constraint_extents := [Some 8];
       constraint_strides := [Some 1]; constraint_identity := true |}.

Definition fuse_params_8 : list (nat * runtime_type) :=
  [(0%nat, fuse_f32_8_type); (1%nat, fuse_f32_8_type); (2%nat, fuse_f32_8_type)].

Definition fuse_facts_8 : admission_facts :=
  [(0%nat, AdmissionFloatingView Binary32 8 true false);
   (1%nat, AdmissionFloatingView Binary32 8 true true);
   (2%nat, AdmissionFloatingView Binary32 8 true true);
   (3%nat, AdmissionIndex 0 1);   (* c0 *)
   (4%nat, AdmissionIndex 1 2);   (* c1 *)
   (5%nat, AdmissionIndex 4 5);   (* c4 *)
   (7%nat, AdmissionIndex 8 9)].  (* c8 *)

Definition tiled1d_8_step4_stage (iv dm idx val src_v dst_v : nat) : structured_region :=
  RegionDo (ForInstruction 3%nat 5%nat 4%nat dm [] [] [] []
    (RegionDo (ScalarInstruction idx add_idx_op [iv; dm])
      (RegionDo (LoadInstruction val src_v [idx])
        (RegionDo (StoreInstruction dst_v val [idx])
          (RegionEnd YieldExit [])))))
    (RegionEnd YieldExit []).

Definition fuse_pc_0_to_8_step_4_src : structured_region :=
  RegionDo (ForInstruction 3%nat 7%nat 5%nat 20%nat [] [] [] []
    (tiled1d_8_step4_stage 20%nat 21%nat 22%nat 23%nat 0%nat 1%nat))
  (RegionDo (ForInstruction 3%nat 7%nat 5%nat 30%nat [] [] [] []
    (tiled1d_8_step4_stage 30%nat 31%nat 32%nat 33%nat 1%nat 2%nat))
    (RegionEnd ReturnExit [])).

Definition fuse_pc_0_to_8_step_4_cand : structured_region :=
  RegionDo (ForInstruction 3%nat 7%nat 5%nat 20%nat [] [] [] []
    (append_yield_region
      (tiled1d_8_step4_stage 20%nat 21%nat 22%nat 23%nat 0%nat 1%nat)
      (tiled1d_8_step4_stage 20%nat 41%nat 42%nat 43%nat 1%nat 2%nat)))
    (RegionEnd ReturnExit []).

Definition fuse_sib_0_to_8_step_4_src : structured_region :=
  RegionDo (ForInstruction 3%nat 7%nat 5%nat 20%nat [] [] [] []
    (tiled1d_8_step4_stage 20%nat 21%nat 22%nat 23%nat 0%nat 1%nat))
  (RegionDo (ForInstruction 3%nat 7%nat 5%nat 30%nat [] [] [] []
    (tiled1d_8_step4_stage 30%nat 31%nat 32%nat 33%nat 0%nat 2%nat))
    (RegionEnd ReturnExit [])).

Definition fuse_sib_0_to_8_step_4_cand : structured_region :=
  RegionDo (ForInstruction 3%nat 7%nat 5%nat 20%nat [] [] [] []
    (append_yield_region
      (tiled1d_8_step4_stage 20%nat 21%nat 22%nat 23%nat 0%nat 1%nat)
      (tiled1d_8_step4_stage 20%nat 41%nat 42%nat 43%nat 0%nat 2%nat)))
    (RegionEnd ReturnExit []).

Definition region_admittedb (facts : admission_facts) (r : structured_region) : bool :=
  match source_region_admission Index64 ReturnExit facts r with
  | AdmissionAccepted _ => true
  | AdmissionRejected _ => false
  end.

Example ordinary_stepped_loops_admitted_and_fused :
  [region_admittedb fuse_facts fuse_pc_0_to_4_step_2_src;
   region_admittedb fuse_facts fuse_pc_0_to_4_step_2_cand;
   match certify_fuse_tile_stages_path Index64 (fun _ => True) fuse_params fuse_schema_sep
     (serial_tile_primitive_checker Index64) ReturnExit fuse_facts [0%nat; 1%nat; 2%nat; 3%nat; 4%nat; 5%nat; 6%nat]
     [] [0%nat] fuse_pc_0_to_4_step_2_src fuse_pc_0_to_4_step_2_cand with Some _ => true | None => false end;
   region_admittedb fuse_facts fuse_sib_0_to_4_step_2_src;
   region_admittedb fuse_facts fuse_sib_0_to_4_step_2_cand;
   match certify_fuse_tile_stages_path Index64 (fun _ => True) fuse_params fuse_schema_sep
     (serial_tile_primitive_checker Index64) ReturnExit fuse_facts [0%nat; 1%nat; 2%nat; 3%nat; 4%nat; 5%nat; 6%nat]
     [] [0%nat] fuse_sib_0_to_4_step_2_src fuse_sib_0_to_4_step_2_cand with Some _ => true | None => false end;
   region_admittedb fuse_facts_8 fuse_pc_0_to_8_step_4_src;
   region_admittedb fuse_facts_8 fuse_pc_0_to_8_step_4_cand;
   match certify_fuse_tile_stages_path Index64 (fun _ => True) fuse_params_8 fuse_schema_sep
     (serial_tile_primitive_checker Index64) ReturnExit fuse_facts_8 [0%nat; 1%nat; 2%nat; 3%nat; 4%nat; 5%nat; 7%nat]
     [] [0%nat] fuse_pc_0_to_8_step_4_src fuse_pc_0_to_8_step_4_cand with Some _ => true | None => false end;
   region_admittedb fuse_facts_8 fuse_sib_0_to_8_step_4_src;
   region_admittedb fuse_facts_8 fuse_sib_0_to_8_step_4_cand;
   match certify_fuse_tile_stages_path Index64 (fun _ => True) fuse_params_8 fuse_schema_sep
     (serial_tile_primitive_checker Index64) ReturnExit fuse_facts_8 [0%nat; 1%nat; 2%nat; 3%nat; 4%nat; 5%nat; 7%nat]
     [] [0%nat] fuse_sib_0_to_8_step_4_src fuse_sib_0_to_8_step_4_cand with Some _ => true | None => false end] =
  [true; true; true; true; true; true; true; true; true; true; true; true].
Proof. vm_compute; reflexivity. Qed.

(* Nested stepped inner column tile loop [c0 = 0 to 4 step 2; dc = 0 to 2 step 1] inside
   outer row tile [r0 = 0 to 4 step 2]: exercises stepped [inner_loop_iv_info]. *)
Definition nested_2d_stepped_body : structured_region :=
  RegionDo (ForInstruction 3%nat 6%nat 4%nat 21%nat [] [] [] []
    (RegionDo (ScalarInstruction 22%nat add_idx_op [20%nat; 21%nat])
      (RegionDo (ScalarInstruction 23%nat mul_idx_op [22%nat; 5%nat])
        (RegionDo (ForInstruction 3%nat 5%nat 6%nat 24%nat [] [] [] []
          (RegionDo (ForInstruction 3%nat 6%nat 4%nat 25%nat [] [] [] []
            (RegionDo (ScalarInstruction 26%nat add_idx_op [24%nat; 25%nat])
              (RegionDo (ScalarInstruction 27%nat add_idx_op [23%nat; 26%nat])
                (RegionDo (LoadInstruction 28%nat 0%nat [27%nat])
                  (RegionDo (StoreInstruction 1%nat 28%nat [27%nat])
                    (RegionEnd YieldExit []))))))
            (RegionEnd YieldExit [])))
          (RegionEnd YieldExit [])))))
    (RegionEnd YieldExit []).

Example tile_footprint_accepts_nested_stepped_inner_loop :
  check_region_tile_footprint Index64 3 2 [(1%nat, TvFlat 4)]
    [(20%nat, TiOuterOff 0 0); (3%nat, TiConst 0); (4%nat, TiConst 1); (5%nat, TiConst 4); (6%nat, TiConst 2)]
    nested_2d_stepped_body = true.
Proof. vm_compute; reflexivity. Qed.

(* Concrete 2-kernel [tile_stage_kernel_check] with OVERLAPPING local SSA IDs 0, 1, 2, 3, 4, 5 *)
Definition k2_paramsA : list (nat * runtime_type) :=
  [(0%nat, fuse_f32_16_type); (1%nat, fuse_f32_16_type)].
Definition k2_bodyA : structured_region :=
  RegionDo (ScalarInstruction 2%nat (const_idx_op 0) [])
  (RegionDo (ScalarInstruction 3%nat (const_idx_op 4) [])
  (RegionDo (ScalarInstruction 4%nat (const_idx_op 1) [])
  (RegionDo (ForInstruction 2%nat 3%nat 4%nat 5%nat [] [] [] []
    (RegionDo (LoadInstruction 6%nat 0%nat [5%nat])
      (RegionDo (StoreInstruction 1%nat 6%nat [5%nat])
        (RegionEnd YieldExit []))))
    (RegionEnd ReturnExit [])))).

Definition k2_paramsB : list (nat * runtime_type) :=
  [(0%nat, fuse_f32_16_type); (1%nat, fuse_f32_16_type)].
Definition k2_bodyB : structured_region :=
  RegionDo (ScalarInstruction 2%nat (const_idx_op 0) [])
  (RegionDo (ScalarInstruction 3%nat (const_idx_op 4) [])
  (RegionDo (ScalarInstruction 4%nat (const_idx_op 1) [])
  (RegionDo (ForInstruction 2%nat 3%nat 4%nat 5%nat [] [] [] []
    (RegionDo (LoadInstruction 6%nat 0%nat [5%nat])
      (RegionDo (StoreInstruction 1%nat 6%nat [5%nat])
        (RegionEnd YieldExit []))))
    (RegionEnd ReturnExit [])))).

Definition k2_paramsF : list (nat * runtime_type) :=
  [(0%nat, fuse_f32_16_type); (1%nat, fuse_f32_16_type);
   (2%nat, fuse_f32_16_type); (3%nat, fuse_f32_16_type)].
Definition k2_bodyF : structured_region :=
  RegionDo (ScalarInstruction 4%nat (const_idx_op 0) [])
  (RegionDo (ScalarInstruction 5%nat (const_idx_op 4) [])
  (RegionDo (ScalarInstruction 6%nat (const_idx_op 1) [])
  (RegionDo (ScalarInstruction 7%nat (const_idx_op 0) [])
  (RegionDo (ScalarInstruction 8%nat (const_idx_op 4) [])
  (RegionDo (ScalarInstruction 9%nat (const_idx_op 1) [])
  (RegionDo (ForInstruction 4%nat 5%nat 6%nat 10%nat [] [] [] []
    (RegionDo (LoadInstruction 11%nat 0%nat [10%nat])
      (RegionDo (StoreInstruction 1%nat 11%nat [10%nat])
        (RegionDo (LoadInstruction 12%nat 2%nat [10%nat])
          (RegionDo (StoreInstruction 3%nat 12%nat [10%nat])
            (RegionEnd YieldExit []))))))
    (RegionEnd ReturnExit []))))))).

Definition k2_linked (pA pB : nat) : bool := Nat.eqb pA 1%nat && Nat.eqb pB 0%nat.
Definition k2_seps : list (nat * nat) :=
  [(0%nat, 1%nat); (0%nat, 2%nat); (0%nat, 3%nat); (1%nat, 3%nat); (2%nat, 3%nat)].

Example tile_stage_kernel_check_overlapping_ssa_ok :
  match tile_stage_kernel_check Index64 k2_paramsA k2_bodyA k2_paramsB k2_bodyB
    k2_paramsF k2_bodyF k2_seps k2_linked with
  | Some _ => true | None => false end = true.
Proof. vm_compute; reflexivity. Qed.

(* Concrete 3-kernel sibling+consumer [tile_stage_sibling_kernel_check] with overlapping SSA IDs *)
Definition k3_paramsB : list (nat * runtime_type) :=
  [(0%nat, fuse_f32_16_type); (1%nat, fuse_f32_16_type); (2%nat, fuse_f32_16_type)].
Definition k3_bodyB : structured_region :=
  RegionDo (ScalarInstruction 3%nat (const_idx_op 0) [])
  (RegionDo (ScalarInstruction 4%nat (const_idx_op 4) [])
  (RegionDo (ScalarInstruction 5%nat (const_idx_op 1) [])
  (RegionDo (ForInstruction 3%nat 4%nat 5%nat 6%nat [] [] [] []
    (RegionDo (LoadInstruction 7%nat 0%nat [6%nat])
      (RegionDo (LoadInstruction 8%nat 1%nat [6%nat])
        (RegionDo (FloatingInstruction 9%nat fadd_op [7%nat; 8%nat])
          (RegionDo (StoreInstruction 2%nat 9%nat [6%nat])
            (RegionEnd YieldExit []))))))
    (RegionEnd ReturnExit [])))).

Definition k3_paramsF : list (nat * runtime_type) :=
  [(0%nat, fuse_f32_16_type); (1%nat, fuse_f32_16_type);
   (2%nat, fuse_f32_16_type); (3%nat, fuse_f32_16_type);
   (4%nat, fuse_f32_16_type); (5%nat, fuse_f32_16_type); (6%nat, fuse_f32_16_type)].
Definition k3_bodyF : structured_region :=
  RegionDo (ScalarInstruction 7%nat (const_idx_op 0) [])
  (RegionDo (ScalarInstruction 8%nat (const_idx_op 4) [])
  (RegionDo (ScalarInstruction 9%nat (const_idx_op 1) [])
  (RegionDo (ScalarInstruction 10%nat (const_idx_op 0) [])
  (RegionDo (ScalarInstruction 11%nat (const_idx_op 4) [])
  (RegionDo (ScalarInstruction 12%nat (const_idx_op 1) [])
  (RegionDo (ScalarInstruction 13%nat (const_idx_op 0) [])
  (RegionDo (ScalarInstruction 14%nat (const_idx_op 4) [])
  (RegionDo (ScalarInstruction 15%nat (const_idx_op 1) [])
  (RegionDo (ForInstruction 7%nat 8%nat 9%nat 16%nat [] [] [] []
    (RegionDo (LoadInstruction 17%nat 0%nat [16%nat])
      (RegionDo (StoreInstruction 1%nat 17%nat [16%nat])
        (RegionDo (LoadInstruction 18%nat 2%nat [16%nat])
          (RegionDo (StoreInstruction 3%nat 18%nat [16%nat])
            (RegionDo (LoadInstruction 19%nat 4%nat [16%nat])
              (RegionDo (LoadInstruction 20%nat 5%nat [16%nat])
                (RegionDo (FloatingInstruction 21%nat fadd_op [19%nat; 20%nat])
                  (RegionDo (StoreInstruction 6%nat 21%nat [16%nat])
                    (RegionEnd YieldExit []))))))))))
    (RegionEnd ReturnExit [])))))))))).

Definition k3_l12 (p1 p2 : nat) : bool := Nat.eqb p1 0%nat && Nat.eqb p2 0%nat.
Definition k3_l1B (p1 pB : nat) : bool := Nat.eqb p1 1%nat && Nat.eqb pB 0%nat.
Definition k3_l2B (p2 pB : nat) : bool := Nat.eqb p2 1%nat && Nat.eqb pB 1%nat.
Definition k3_seps : list (nat * nat) :=
  [(0%nat, 1%nat); (0%nat, 3%nat); (0%nat, 4%nat); (0%nat, 5%nat); (0%nat, 6%nat);
   (1%nat, 2%nat); (1%nat, 3%nat); (1%nat, 5%nat); (1%nat, 6%nat);
   (2%nat, 3%nat); (2%nat, 4%nat); (2%nat, 5%nat); (2%nat, 6%nat);
   (3%nat, 4%nat); (3%nat, 6%nat); (4%nat, 5%nat); (4%nat, 6%nat); (5%nat, 6%nat)].

Example tile_stage_sibling_kernel_check_overlapping_ssa_ok :
  match tile_stage_sibling_kernel_check Index64 k2_paramsA k2_bodyA k2_paramsA k2_bodyA
    k3_paramsB k3_bodyB k3_paramsF k3_bodyF k3_seps k3_l12 k3_l1B k3_l2B with
  | Some _ => true | None => false end = true.
Proof. vm_compute; reflexivity. Qed.

(* Constructive scratchpad demotion checker [check_scratchpad_body]:
   1D direct T[t] -> S[0], 2D tiled T[(t+r)*4 + c] -> S[r*4 + c], and read-before-write refusal *)
Definition sp_1d_spec : scratchpad_view_spec :=
  {| svs_views_H := [1%nat]; svs_view_S := 10%nat;
     svs_kind := TvFlat 1; svs_offset_S := 0; svs_strides_S := [1] |}.

Definition sp_1d_bodyH : structured_region :=
  RegionDo (LoadInstruction 21%nat 0%nat [20%nat])
    (RegionDo (StoreInstruction 1%nat 21%nat [20%nat])
      (RegionDo (LoadInstruction 22%nat 1%nat [20%nat])
        (RegionDo (StoreInstruction 2%nat 22%nat [20%nat])
          (RegionEnd YieldExit [])))).

Definition sp_1d_bodyS : structured_region :=
  RegionDo (LoadInstruction 21%nat 0%nat [20%nat])
    (RegionDo (StoreInstruction 10%nat 21%nat [3%nat])
      (RegionDo (LoadInstruction 22%nat 10%nat [3%nat])
        (RegionDo (StoreInstruction 2%nat 22%nat [20%nat])
          (RegionEnd YieldExit [])))).

Definition sp_1d_bad_rbw_H : structured_region :=
  RegionDo (LoadInstruction 22%nat 1%nat [20%nat])
    (RegionDo (StoreInstruction 2%nat 22%nat [20%nat])
      (RegionEnd YieldExit [])).

Definition sp_1d_bad_rbw_S : structured_region :=
  RegionDo (LoadInstruction 22%nat 10%nat [3%nat])
    (RegionDo (StoreInstruction 2%nat 22%nat [20%nat])
      (RegionEnd YieldExit [])).

Definition sp_2d_spec : scratchpad_view_spec :=
  {| svs_views_H := [1%nat]; svs_view_S := 10%nat;
     svs_kind := TvFlat 4; svs_offset_S := 0; svs_strides_S := [1] |}.

Definition sp_2d_bodyH : structured_region :=
  RegionDo (ForInstruction 3%nat 6%nat 4%nat 21%nat [] [] [] []
    (RegionDo (ScalarInstruction 22%nat add_idx_op [20%nat; 21%nat])
      (RegionDo (ScalarInstruction 23%nat mul_idx_op [22%nat; 5%nat])
        (RegionDo (ForInstruction 3%nat 5%nat 4%nat 24%nat [] [] [] []
          (RegionDo (ScalarInstruction 25%nat add_idx_op [23%nat; 24%nat])
            (RegionDo (LoadInstruction 26%nat 0%nat [25%nat])
              (RegionDo (StoreInstruction 1%nat 26%nat [25%nat])
                (RegionEnd YieldExit [])))))
          (RegionEnd YieldExit [])))))
  (RegionDo (ForInstruction 3%nat 6%nat 4%nat 31%nat [] [] [] []
    (RegionDo (ScalarInstruction 32%nat add_idx_op [20%nat; 31%nat])
      (RegionDo (ScalarInstruction 33%nat mul_idx_op [32%nat; 5%nat])
        (RegionDo (ForInstruction 3%nat 5%nat 4%nat 34%nat [] [] [] []
          (RegionDo (ScalarInstruction 35%nat add_idx_op [33%nat; 34%nat])
            (RegionDo (LoadInstruction 36%nat 1%nat [35%nat])
              (RegionDo (StoreInstruction 2%nat 36%nat [35%nat])
                (RegionEnd YieldExit [])))))
          (RegionEnd YieldExit [])))))
    (RegionEnd YieldExit [])).

Definition sp_2d_bodyS : structured_region :=
  RegionDo (ForInstruction 3%nat 6%nat 4%nat 21%nat [] [] [] []
    (RegionDo (ScalarInstruction 23%nat mul_idx_op [21%nat; 5%nat])
      (RegionDo (ForInstruction 3%nat 5%nat 4%nat 24%nat [] [] [] []
        (RegionDo (ScalarInstruction 25%nat add_idx_op [23%nat; 24%nat])
          (RegionDo (ScalarInstruction 27%nat add_idx_op [20%nat; 21%nat])
            (RegionDo (ScalarInstruction 28%nat mul_idx_op [27%nat; 5%nat])
              (RegionDo (ScalarInstruction 29%nat add_idx_op [28%nat; 24%nat])
                (RegionDo (LoadInstruction 26%nat 0%nat [29%nat])
                  (RegionDo (StoreInstruction 10%nat 26%nat [25%nat])
                    (RegionEnd YieldExit []))))))))
        (RegionEnd YieldExit []))))
  (RegionDo (ForInstruction 3%nat 6%nat 4%nat 31%nat [] [] [] []
    (RegionDo (ScalarInstruction 33%nat mul_idx_op [31%nat; 5%nat])
      (RegionDo (ForInstruction 3%nat 5%nat 4%nat 34%nat [] [] [] []
        (RegionDo (ScalarInstruction 35%nat add_idx_op [33%nat; 34%nat])
          (RegionDo (ScalarInstruction 37%nat add_idx_op [20%nat; 31%nat])
            (RegionDo (ScalarInstruction 38%nat mul_idx_op [37%nat; 5%nat])
              (RegionDo (ScalarInstruction 39%nat add_idx_op [38%nat; 34%nat])
                (RegionDo (LoadInstruction 36%nat 10%nat [35%nat])
                  (RegionDo (StoreInstruction 2%nat 36%nat [39%nat])
                    (RegionEnd YieldExit []))))))))
        (RegionEnd YieldExit []))))
    (RegionEnd YieldExit [])).

Definition sp_init_eq : list (nat * nat) :=
  [(0%nat, 0%nat); (2%nat, 2%nat); (3%nat, 3%nat); (4%nat, 4%nat); (5%nat, 5%nat); (6%nat, 6%nat)].
Definition sp_init_aff : aff_env :=
  [(3%nat, aff_const_expr 0); (4%nat, aff_const_expr 1); (5%nat, aff_const_expr 4); (6%nat, aff_const_expr 2)].

Example check_scratchpad_body_1d_2d_and_rbw_refusal :
  [check_scratchpad_body Index64 3 [sp_1d_spec] sp_init_eq sp_init_aff sp_init_aff 20%nat 20%nat sp_1d_bodyH sp_1d_bodyS;
   check_scratchpad_body Index64 3 [sp_2d_spec] sp_init_eq sp_init_aff sp_init_aff 20%nat 20%nat sp_2d_bodyH sp_2d_bodyS;
   check_scratchpad_body Index64 3 [sp_1d_spec] sp_init_eq sp_init_aff sp_init_aff 20%nat 20%nat sp_1d_bad_rbw_H sp_1d_bad_rbw_S] =
  [true; true; false].
Proof. vm_compute; reflexivity. Qed.

(** ** 5. Top-level theorem availability checks (multi-stage, scratchpad & numerical) *)

Check tile_stage_loop_fusion_sound.
Check tile_scratchpad_checked_demotion_sound.
Check tile_scratchpad_checked_demotion_pair_sound.
Check tile_stage_pipeline_fusion_refines.
Check tile_stage_scratchpad_pipeline_fusion_refines.
Check tile_stage_sibling_pipeline_fusion_refines.
Check tile_stage_sibling_scratchpad_pipeline_fusion_refines.
Check pipeline_tile_stage_check_sound.
Check pipeline_tile_stage_scratchpad_check_sound.
Check pipeline_tile_sibling_check_sound.
Check pipeline_tile_sibling_scratchpad_check_sound.
Check signed_rescaled_mul_add_step.
Check signed_rescaled_normalize.
Check oa_causal_masked_vs_three_stage.
Check online_attention_pass_refines.
Check online_attention_causal_masked_pass_refines.
Check narrow_causal_domain_extension.
Check fuse_tile_stages_extension.

Print Assumptions contextual_stepped_typed_bounded_loop.
Print Assumptions source_region_admission.
Print Assumptions certify_precise_contextual_instruction.
Print Assumptions fuse_tile_stages_extension.
Print Assumptions narrow_causal_domain_extension.
