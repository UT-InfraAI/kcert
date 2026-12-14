From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar StructuredIR StaticTypes RuntimeBinding FloatingMode FloatingOps
  NormalizedTypes NormalizedPrimitive NormalizedStructured.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.GuardedHalfDotSyntax halfdot.GuardedHalfDotOutput rewrite.NormalizedSourceRewrite.
From Kcert.Forms.guarded_half_dot Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope nat_scope.

Definition primitive name inputs outputs regions := proposal_primitive 0 name inputs outputs [] regions.
Definition original_tail := NormalizedDo (NormalizedPrimitiveInstruction
  (primitive "arith.extf" [(1,NormalizedFloating Binary16)] [(3,NormalizedFloating Binary32)] 0))
  (NormalizedDo (NormalizedPrimitiveInstruction
    (primitive "arith.extf" [(2,NormalizedFloating Binary16)] [(4,NormalizedFloating Binary32)] 0))
  (NormalizedDo (NormalizedPrimitiveInstruction
    (primitive "arith.mulf" [(3,NormalizedFloating Binary32);(4,NormalizedFloating Binary32)] [(5,NormalizedFloating Binary32)] 0))
  (NormalizedDo (NormalizedPrimitiveInstruction
    (primitive "arith.addf" [(0,NormalizedFloating Binary32);(5,NormalizedFloating Binary32)] [(6,NormalizedFloating Binary32)] 0))
  (NormalizedEnd (proposal_yield 0 [(6,NormalizedFloating Binary32)]))))).
Definition original_header := {|normalized_block_count:=1;normalized_block_arguments:=
  [(14,NormalizedIndex);(0,NormalizedFloating Binary32)];normalized_region_attributes:=[]|}.
Definition original_operation := primitive "scf.for"
  [(16,NormalizedIndex);(17,NormalizedIndex);(18,NormalizedIndex);(19,NormalizedFloating Binary32)]
  [(20,NormalizedFloating Binary32)] 1.
Definition original_truncate := primitive "arith.truncf" [(20,NormalizedFloating Binary32)]
  [(29,NormalizedFloating Binary16)] 0.
Definition original_normalized := NormalizedDo (NormalizedForInstruction original_operation
  (NormalizedRegion original_header original_tail))
  (NormalizedDo (NormalizedPrimitiveInstruction original_truncate)
    (NormalizedEnd (primitive "func.return" [(29,NormalizedFloating Binary16)] [] 0))).
Definition parent_types : type_environment := fun id=>match id with
  | 1%nat|2%nat=>Some (FloatingType Binary16)
  | 16%nat|17%nat|18%nat=>Some (ScalarType Index)
  | 19%nat=>Some (FloatingType Binary32)
  | _=>None end.
Definition decoded_tail : half_dot_tail := {|half_dot_carry:=0;half_dot_left:=1;half_dot_right:=2;
  half_dot_left_extended:=3;half_dot_right_extended:=4;half_dot_product:=5;half_dot_next:=6;
  half_dot_multiply_operands:=[3;4];half_dot_add_operands:=[0;5]|}.
Definition decoded_shape : guarded_half_dot_loop_shape := {|guarded_loop_lower:=16;guarded_loop_upper:=17;
  guarded_loop_step:=18;guarded_loop_induction:=14;guarded_loop_original_seed:=19;
  guarded_loop_original_result:=20;guarded_loop_form:={|half_dot_prefix:=[];half_dot_suffix:=decoded_tail|}|}.
Definition decoded_source := RegionDo (guarded_half_dot_source_loop decoded_shape)
  (RegionDo (FloatingInstruction 29 (FloatTruncate NearestEven) [20]) (RegionEnd ReturnExit [29])).
Definition decoded_candidate := guarded_half_dot_output_region decoded_shape (proposal_guard_ids 100)
  (proposal_output_ids 100) 29 (RegionEnd ReturnExit [29]).

Example normalized_original_decodes : decode_normalized_body Index64 parent_types FunctionTerminator
  [FloatingType Binary16] original_normalized=Some decoded_source.
Proof. vm_compute;reflexivity. Qed.
Example normalized_candidate_decodes_to_canonical_builder :
  match proposal_guarded_output 100 original_normalized with
  | Some body=>decode_normalized_body Index64 parent_types FunctionTerminator [FloatingType Binary16] body
  | None=>None end=Some decoded_candidate.
Proof. vm_compute;reflexivity. Qed.
Example empty_path_refuses : proposal_guarded_path 100 [] original_normalized=None.
Proof. vm_compute;reflexivity. Qed.
Example wrong_site_refuses : proposal_guarded_path 100 [1] original_normalized=None.
Proof. vm_compute;reflexivity. Qed.
Example canonical_site_proposes : proposal_guarded_path 100 [0] original_normalized=
  proposal_guarded_output 100 original_normalized.
Proof. reflexivity. Qed.
Example colliding_carry_fails_reintake : match proposal_guarded_output 100 original_normalized with
  | Some body=>decode_normalized_body Index64
      (fun id=>if Nat.eqb id 100 then Some (ScalarType (Integer W32)) else parent_types id)
      FunctionTerminator [FloatingType Binary16] body
  | None=>None end=None.
Proof. vm_compute;reflexivity. Qed.

Example wrong_accumulator_refuses :
  proposal_add_yield_check 99 5 6
    (primitive "arith.addf" [(0,NormalizedFloating Binary32);(5,NormalizedFloating Binary32)] [(6,NormalizedFloating Binary32)] 0)
    (proposal_yield 0 [(6,NormalizedFloating Binary32)])=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_yield_refuses :
  proposal_add_yield_check 0 5 6
    (primitive "arith.addf" [(0,NormalizedFloating Binary32);(5,NormalizedFloating Binary32)] [(6,NormalizedFloating Binary32)] 0)
    (proposal_yield 0 [(5,NormalizedFloating Binary32)])=false.
Proof. vm_compute;reflexivity. Qed.
Example swapped_add_operands_accept :
  proposal_add_yield_check 0 5 6
    (primitive "arith.addf" [(5,NormalizedFloating Binary32);(0,NormalizedFloating Binary32)] [(6,NormalizedFloating Binary32)] 0)
    (proposal_yield 0 [(6,NormalizedFloating Binary32)])=true.
Proof. vm_compute;reflexivity. Qed.
Example complete_generated_range : proposal_generated_id_list 100=
  [100;101;102;103;104;105;106;107;108;109;110;111;112;113;114].
Proof. vm_compute;reflexivity. Qed.
Example generated_range_unique : NoDup (proposal_generated_id_list 100).
Proof. apply proposal_generated_ids_unique. Qed.
Example complete_source_scan_prevents_collisions : forall function id,
  In id (proposal_generated_id_list (normalized_rewrite_fresh_base function)) ->
  ~In id (normalized_rewrite_function_ids function).
Proof. apply proposal_generated_ids_fresh. Qed.

Print Assumptions normalized_original_decodes.
Print Assumptions normalized_candidate_decodes_to_canonical_builder.
Print Assumptions empty_path_refuses.
Print Assumptions wrong_site_refuses.
Print Assumptions canonical_site_proposes.
Print Assumptions colliding_carry_fails_reintake.
Print Assumptions wrong_accumulator_refuses.
Print Assumptions wrong_yield_refuses.
Print Assumptions swapped_add_operands_accept.
Print Assumptions complete_generated_range.
Print Assumptions generated_range_unique.
Print Assumptions complete_source_scan_prevents_collisions.
