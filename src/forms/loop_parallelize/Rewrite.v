(** * Proposed grid-stride AST rewrite, without candidate acceptance.
    The public name remains unavailable until collective proofs are complete. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive NormalizedVector NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.

Definition parallel_shape grid block : launch_shape :=
  {|launch_grid:={|dim_x:=grid;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=block;dim_y:=1;dim_z:=1|}|}.
Definition parallel_parameter_schema parameters :=
  match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
  | [site],[grid;block],[]=>if known_dimensions_validb (launch_grid (parallel_shape grid block)) &&
      known_dimensions_validb (launch_block (parallel_shape grid block)) then Some (site,parallel_shape grid block)
    else None
  | _,_,_=>None end.

Theorem parallel_parameter_schema_exact : forall parameters site shape,
  parallel_parameter_schema parameters=Some (site,shape) ->
  exists grid block,parameter_sites parameters=[site] /\ parameter_integers parameters=[grid;block] /\
    parameter_strings parameters=[] /\ shape=parallel_shape grid block /\
    known_dimensions_valid (launch_grid shape) /\ known_dimensions_valid (launch_block shape).
Proof.
  intros [sites integers strings] site shape H;unfold parallel_parameter_schema in H;cbn in H.
  destruct sites as [|selected [|extra sites]];try discriminate.
  destruct integers as [|grid [|block [|extra integers]]];try discriminate.
  destruct strings;try discriminate.
  destruct (_ && _)%bool eqn:E;[|discriminate];inversion H;subst.
  apply Bool.andb_true_iff in E as [Eg Eb];apply known_dimensions_validb_spec in Eg,Eb.
  exists grid,block;split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|].
  split;assumption.
Qed.

Definition parallel_primitive_ids := normalized_rewrite_primitive_ids.
Definition parallel_region_ids := normalized_rewrite_region_ids.
Definition parallel_body_ids := normalized_rewrite_body_ids.
Definition parallel_instruction_ids := normalized_rewrite_instruction_ids.

Definition parallel_function_ids function := map fst (function_parameters function) ++
  map fst (function_workgroup function) ++ map fst (function_private function) ++
  function_operands function ++ function_results function ++ parallel_region_ids (function_body function).
Definition parallel_fresh_base function := S (fold_right Nat.max O (parallel_function_ids function)).
Definition parallel_generated_ids function := seq (parallel_fresh_base function) 7.

Lemma parallel_fold_max_bound : forall ids id,In id ids -> (id <= fold_right Nat.max O ids)%nat.
Proof.
  induction ids as [|head tail IH];intros id Hin;[contradiction|];cbn in *;destruct Hin as [<-|Hin].
  - apply Nat.le_max_l.
  - eapply Nat.le_trans;[apply IH;exact Hin|apply Nat.le_max_r].
Qed.
Theorem parallel_generated_ids_fresh : forall function id,
  In id (parallel_generated_ids function) -> ~In id (parallel_function_ids function).
Proof.
  intros function id Hgenerated Hexisting;unfold parallel_generated_ids in Hgenerated;apply in_seq in Hgenerated.
  pose proof (parallel_fold_max_bound _ _ Hexisting);unfold parallel_fresh_base in Hgenerated;lia.
Qed.
Theorem parallel_generated_ids_unique : forall function,NoDup (parallel_generated_ids function).
Proof. intros;apply seq_NoDup. Qed.

Definition parallel_gpu_query := normalized_rewrite_gpu_query.
Definition parallel_index_binary := normalized_rewrite_index_binary.
Definition parallel_loop_header := normalized_rewrite_loop_header.

Definition parallel_mapped_loop base original body tail :=
  match parallel_loop_header original (base+5)%nat (base+6)%nat with
  | Some header=>Some
      (NormalizedDo (parallel_gpu_query "gpu.block_id" base)
      (NormalizedDo (parallel_gpu_query "gpu.thread_id" (base+1)%nat)
      (NormalizedDo (parallel_gpu_query "gpu.block_dim" (base+2)%nat)
      (NormalizedDo (parallel_gpu_query "gpu.grid_dim" (base+3)%nat)
      (NormalizedDo (parallel_index_binary "arith.muli" (base+4)%nat base (base+2)%nat)
      (NormalizedDo (parallel_index_binary "arith.addi" (base+5)%nat (base+4)%nat (base+1)%nat)
      (NormalizedDo (parallel_index_binary "arith.muli" (base+6)%nat (base+3)%nat (base+2)%nat)
      (NormalizedDo (NormalizedForInstruction header body) tail))))))))
  | None=>None end.

Fixpoint parallel_body_instruction_at index body := match body,index with
  | NormalizedDo instruction tail,O=>Some instruction
  | NormalizedDo instruction tail,S rest=>parallel_body_instruction_at rest tail
  | _,_=>None end.
Theorem parallel_mapped_loop_body_preserved : forall base original body tail rewritten,
  parallel_mapped_loop base original body tail=Some rewritten ->
  exists header,parallel_loop_header original (base+5)%nat (base+6)%nat=Some header /\
    parallel_body_instruction_at 7 rewritten=Some (NormalizedForInstruction header body).
Proof.
  intros base original body tail rewritten E;unfold parallel_mapped_loop in E.
  destruct (parallel_loop_header original (base+5)%nat (base+6)%nat) as [header|] eqn:Eheader;[|discriminate].
  inversion E;subst;exists header;split;[reflexivity|reflexivity].
Qed.

Definition parallel_index_constant := normalized_rewrite_index_constant.
Definition parallel_prefix_constant := normalized_rewrite_prefix_constant.
Definition parallel_has_constant := normalized_rewrite_has_constant.
Definition parallel_empty_end := normalized_rewrite_empty_end.
Definition parallel_straight_body := normalized_rewrite_straight_body.

Definition parallel_loop_supported constants operation region tail :=
  match primitive_operands operation,region,tail with
  | [(lower,NormalizedIndex);(_,NormalizedIndex);(step,NormalizedIndex)],NormalizedRegion header body,NormalizedEnd final=>
      String.eqb (primitive_name operation) "scf.for" && Nat.eqb (primitive_region_count operation) 1 &&
      Nat.eqb (List.length (primitive_results operation)) 0 && Nat.eqb (List.length (primitive_attributes operation)) 0 &&
      Nat.eqb (normalized_block_count header) 1 &&
      (match normalized_block_arguments header with [(_,NormalizedIndex)]=>true | _=>false end) &&
      Nat.eqb (List.length (normalized_region_attributes header)) 0 && parallel_straight_body body &&
      parallel_has_constant constants lower 0 && parallel_has_constant constants step 1 &&
      parallel_empty_end "gpu.return" final
  | _,_,_=>false end.
Fixpoint parallel_rewrite_body base site constants body := match body,site with
  | NormalizedDo (NormalizedForInstruction operation region) tail,O=>
      if parallel_loop_supported constants operation region tail then parallel_mapped_loop base operation region tail else None
  | NormalizedDo (NormalizedPrimitiveInstruction operation) tail,S rest=>
      if parallel_prefix_constant operation then
        let next_constants:=match parallel_index_constant operation with Some binding=>binding::constants | None=>constants end in
        match parallel_rewrite_body base rest next_constants tail with
        | Some next=>Some (NormalizedDo (NormalizedPrimitiveInstruction operation) next) | None=>None end
      else None
  | _,_=>None end.
Definition parallel_launch_attributes := normalized_rewrite_launch_attributes.
Definition parallel_replace_function := normalized_rewrite_replace_function.

Definition parallel_rewrite_source parameters source :=
  match parallel_parameter_schema parameters,module_items source with
  | Some (site,shape),[GpuModuleItem gpu]=>match gpu_module_functions gpu with
    | [function]=>match function_body function with NormalizedRegion header body=>
      match parallel_rewrite_body (parallel_fresh_base function) site [] body with
      | Some next=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
          module_attributes:=module_attributes source;module_items:=[GpuModuleItem
            {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
              gpu_module_attributes:=gpu_module_attributes gpu;
              gpu_module_functions:=[parallel_replace_function function shape (NormalizedRegion header next)]|}]|}
      | None=>None end end
    | _=>None end
  | _,_=>None end.

Theorem parallel_function_signature_preserved : forall function shape body,
  function_parameters (parallel_replace_function function shape body)=function_parameters function /\
  function_returns (parallel_replace_function function shape body)=function_returns function /\
  function_symbol (parallel_replace_function function shape body)=function_symbol function.
Proof. intros;repeat split;reflexivity. Qed.
