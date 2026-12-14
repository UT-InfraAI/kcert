(** Exact loop-path checks retain source definitions, fuel, and failure paths. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingOps FloatingCompute StaticTypes StructuredIR ExecutionOutcome
  NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotFmaExecution.
From Kcert.Domains.halfdot Require Import HalfDotFmaPath.
From Kcert.Forms.half_dot_fma Require Import Rewrite Extension.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Definition fma_tail : half_dot_tail := {|half_dot_carry:=0;half_dot_left:=3;half_dot_right:=4;
  half_dot_left_extended:=5;half_dot_right_extended:=6;half_dot_product:=7;half_dot_next:=8;
  half_dot_multiply_operands:=[6%nat;5%nat];half_dot_add_operands:=[0%nat;7%nat]|}.
Definition fma_prefix := [FloatingInstruction 3 (FloatConstant Binary16 15360) [];
  FloatingInstruction 4 (FloatConstant Binary16 16384) []].
Definition fma_form := {|half_dot_prefix:=fma_prefix;half_dot_suffix:=fma_tail|}.
Definition original_body := half_dot_form_region fma_form.
Definition fused_body := half_dot_fma_form_region fma_form.
Definition original_loop := ForInstruction 9 10 11 12 [0%nat] [13%nat] [14%nat] [FloatingType Binary32] original_body.
Definition fused_loop := ForInstruction 9 10 11 12 [0%nat] [13%nat] [14%nat] [FloatingType Binary32] fused_body.
Definition source_region := RegionDo original_loop (RegionEnd ReturnExit []).
Definition candidate_region := RegionDo fused_loop (RegionEnd ReturnExit []).
Example exact_fma_loop_checked : half_dot_fma_path_check [0%nat] source_region candidate_region=true.
Proof. vm_compute;reflexivity. Qed.
Example exact_fma_reverse_rejected : half_dot_fma_path_check [0%nat] candidate_region source_region=false.
Proof. vm_compute;reflexivity. Qed.
Example exact_fma_empty_path_rejected : half_dot_fma_path_check [] source_region candidate_region=false.
Proof. vm_compute;reflexivity. Qed.
Example exact_fma_wrong_site_rejected : half_dot_fma_path_check [1%nat] source_region candidate_region=false.
Proof. vm_compute;reflexivity. Qed.
Definition outer body := RegionDo (ForInstruction 19 20 21 22 [] [] [] [] body) (RegionEnd ReturnExit []).
Example exact_fma_nested_checked : half_dot_fma_path_check [0%nat;0%nat] (outer source_region) (outer candidate_region)=true.
Proof. vm_compute;reflexivity. Qed.
Definition before := FloatingInstruction 23 (FloatConstant Binary32 0) [].
Example exact_fma_suffix_path_checked : half_dot_fma_path_check [1%nat] (RegionDo before source_region)
  (RegionDo before candidate_region)=true.
Proof. vm_compute;reflexivity. Qed.
Example exact_fma_wrong_bounds_rejected : half_dot_fma_path_check [0%nat] source_region
  (RegionDo (ForInstruction 9 15 11 12 [0%nat] [13%nat] [14%nat] [FloatingType Binary32] fused_body)
    (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example exact_fma_wrong_result_rejected : half_dot_fma_path_check [0%nat] source_region
  (RegionDo (ForInstruction 9 10 11 12 [0%nat] [13%nat] [15%nat] [FloatingType Binary32] fused_body)
    (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example exact_fma_missing_product_rejected : half_dot_fma_body_check 0 original_body
  (fold_right RegionDo (RegionDo (half_dot_fma_last fma_tail) (RegionEnd YieldExit [8%nat])) fma_prefix)=false.
Proof. vm_compute;reflexivity. Qed.
Example exact_fma_changed_prefix_rejected : half_dot_fma_body_check 0 original_body
  (RegionDo (FloatingInstruction 3 (FloatConstant Binary16 16384) [])
    (RegionDo (FloatingInstruction 4 (FloatConstant Binary16 16384) []) (half_dot_fma_region fma_tail)))=false.
Proof. vm_compute;reflexivity. Qed.
Example exact_fma_changed_continuation_rejected : half_dot_fma_path_check [0%nat] source_region
  (RegionDo fused_loop (RegionEnd YieldExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example exact_fma_all_outcomes : forall iw fuel cfg context env memory,
  half_dot_fma_operation_law iw ->
  eval_region_in_context fuel iw cfg context ReturnExit [] source_region env memory=
  eval_region_in_context fuel iw cfg context ReturnExit [] candidate_region env memory.
Proof. intros;eapply half_dot_fma_path_check_outcomes;[exact exact_fma_loop_checked|exact H]. Qed.
Example exact_fma_nested_all_outcomes : forall iw fuel cfg context env memory,
  half_dot_fma_operation_law iw ->
  eval_region_in_context fuel iw cfg context ReturnExit [] (outer source_region) env memory=
  eval_region_in_context fuel iw cfg context ReturnExit [] (outer candidate_region) env memory.
Proof. intros;eapply half_dot_fma_path_check_outcomes;[exact exact_fma_nested_checked|exact H]. Qed.
Definition fma_cfg : byte_memory_config := {|config_byte_order:=LittleEndian;
  config_address_width:=fun _=>Index64;config_alignment:=fun width=>Z.of_nat (storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition fma_context := LogicalContext {|context_block:=0;context_thread:=0|}.
Definition fma_memory : byte_memory := fun _=>None.
Definition fma_env : runtime_environment := fun id=>if Nat.eqb id 0 then Some (FloatingBinding (FloatBits Binary32 0)) else None.
Example exact_fma_finite_body_execution : eval_region_in_context 7 Index64 fma_cfg fma_context YieldExit
  [FloatingType Binary32] fused_body fma_env fma_memory=Returned ([FloatingBinding (FloatBits Binary32 1073741824)],fma_memory).
Proof. vm_compute;reflexivity. Qed.
Example exact_fma_body_exhaustion : eval_region_in_context 6 Index64 fma_cfg fma_context YieldExit
  [FloatingType Binary32] fused_body fma_env fma_memory=Exhausted.
Proof. vm_compute;reflexivity. Qed.
Definition norm_primitive name operands results : normalized_primitive :=
  {|primitive_name:=name;primitive_operands:=operands;primitive_results:=results;primitive_attributes:=[];
    primitive_region_count:=0;primitive_static_site:=0|}.
Definition norm_tail := NormalizedDo (NormalizedPrimitiveInstruction
  (norm_primitive "arith.extf" [(3%nat,NormalizedFloating Binary16)] [(5%nat,NormalizedFloating Binary32)]))
  (NormalizedDo (NormalizedPrimitiveInstruction
    (norm_primitive "arith.extf" [(4%nat,NormalizedFloating Binary16)] [(6%nat,NormalizedFloating Binary32)]))
  (NormalizedDo (NormalizedPrimitiveInstruction
    (norm_primitive "arith.mulf" [(6%nat,NormalizedFloating Binary32);(5%nat,NormalizedFloating Binary32)] [(7%nat,NormalizedFloating Binary32)]))
  (NormalizedDo (NormalizedPrimitiveInstruction
    (norm_primitive "arith.addf" [(0%nat,NormalizedFloating Binary32);(7%nat,NormalizedFloating Binary32)] [(8%nat,NormalizedFloating Binary32)]))
  (NormalizedEnd (norm_primitive "scf.yield" [(8%nat,NormalizedFloating Binary32)] []))))).
Definition norm_fused_tail := NormalizedDo (NormalizedPrimitiveInstruction
  (norm_primitive "arith.extf" [(3%nat,NormalizedFloating Binary16)] [(5%nat,NormalizedFloating Binary32)]))
  (NormalizedDo (NormalizedPrimitiveInstruction
    (norm_primitive "arith.extf" [(4%nat,NormalizedFloating Binary16)] [(6%nat,NormalizedFloating Binary32)]))
  (NormalizedDo (NormalizedPrimitiveInstruction
    (norm_primitive "arith.mulf" [(6%nat,NormalizedFloating Binary32);(5%nat,NormalizedFloating Binary32)] [(7%nat,NormalizedFloating Binary32)]))
  (NormalizedDo (NormalizedPrimitiveInstruction
    (norm_primitive "math.fma" [(6%nat,NormalizedFloating Binary32);(5%nat,NormalizedFloating Binary32);(0%nat,NormalizedFloating Binary32)] [(8%nat,NormalizedFloating Binary32)]))
  (NormalizedEnd (norm_primitive "scf.yield" [(8%nat,NormalizedFloating Binary32)] []))))).
Example exact_fma_normalized_suffix : half_dot_fma_body 0 norm_tail=Some norm_fused_tail.
Proof. vm_compute;reflexivity. Qed.
Definition norm_header := {|normalized_block_count:=1;normalized_block_arguments:=[(12%nat,NormalizedIndex);(0%nat,NormalizedFloating Binary32)];
  normalized_region_attributes:=[]|}.
Definition norm_loop body := NormalizedDo (NormalizedForInstruction
  (norm_primitive "scf.for" [(9%nat,NormalizedIndex);(10%nat,NormalizedIndex);(11%nat,NormalizedIndex);(13%nat,NormalizedFloating Binary32)] [(14%nat,NormalizedFloating Binary32)])
  (NormalizedRegion norm_header body)) (NormalizedEnd (norm_primitive "gpu.return" [] [])).
Example exact_fma_normalized_loop_path : half_dot_fma_rewrite_body [0%nat] (norm_loop norm_tail)=Some (norm_loop norm_fused_tail).
Proof. vm_compute;reflexivity. Qed.
Example exact_fma_normalized_empty_path_rejected : half_dot_fma_rewrite_body [] (norm_loop norm_tail)=None.
Proof. vm_compute;reflexivity. Qed.
Example exact_fma_normalized_nontail_rejected : half_dot_fma_body 0 (NormalizedEnd (norm_primitive "gpu.return" [] []))=None.
Proof. vm_compute;reflexivity. Qed.
Definition norm_tail_env : type_environment := fun id=>match id with
  | 0%nat=>Some (FloatingType Binary32) | 3%nat | 4%nat=>Some (FloatingType Binary16) | _=>None end.
Example exact_fma_original_normalized_decodes :
  decode_normalized_body Index64 norm_tail_env YieldTerminator [FloatingType Binary32] norm_tail=
    Some (half_dot_tail_region fma_tail).
Proof. vm_compute;reflexivity. Qed.
Example exact_fma_candidate_normalized_decodes :
  decode_normalized_body Index64 norm_tail_env YieldTerminator [FloatingType Binary32] norm_fused_tail=
    Some (half_dot_fma_region fma_tail).
Proof. vm_compute;reflexivity. Qed.
Example exact_fma_candidate_wrong_carry_type_rejected :
  decode_normalized_body Index64 (fun id=>match id with
    | 0%nat | 3%nat | 4%nat=>Some (FloatingType Binary16) | _=>None end)
    YieldTerminator [FloatingType Binary32] norm_fused_tail=None.
Proof. vm_compute;reflexivity. Qed.
Example exact_fma_freshness_failure_preserved : forall fuel,
  half_dot_fma_operation_law Index64 ->
  eval_region_in_context fuel Index64 fma_cfg fma_context YieldExit [FloatingType Binary32] original_body
    (fun id=>if Nat.eqb id 3 then Some (FloatingBinding (FloatBits Binary16 0)) else fma_env id) fma_memory=
  eval_region_in_context fuel Index64 fma_cfg fma_context YieldExit [FloatingType Binary32] fused_body
    (fun id=>if Nat.eqb id 3 then Some (FloatingBinding (FloatBits Binary16 0)) else fma_env id) fma_memory.
Proof. intros;apply half_dot_fma_form_outcomes;[vm_compute;reflexivity|exact H]. Qed.
