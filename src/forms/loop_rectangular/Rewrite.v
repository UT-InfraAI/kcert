(** * Structural normalized rewrite for rectangular loop mapping.
    The original prefix, row setup, and element body remain in the candidate.
    Decoded source checks and collective evidence govern candidate acceptance. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite mapping.RectangularLaunchGroups.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Definition rectangular_parameter_schema parameters :=
  match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
  | [site],[grid;block],[]=>if known_dimensions_validb (launch_grid (rectangular_launch grid block)) &&
      known_dimensions_validb (launch_block (rectangular_launch grid block)) then Some (site,grid,block) else None
  | _,_,_=>None end.
Theorem rectangular_parameter_schema_exact : forall parameters site grid block,
  rectangular_parameter_schema parameters=Some (site,grid,block) ->
  parameter_sites parameters=[site] /\ parameter_integers parameters=[grid;block] /\ parameter_strings parameters=[] /\
  known_dimensions_valid (launch_grid (rectangular_launch grid block)) /\ known_dimensions_valid (launch_block (rectangular_launch grid block)).
Proof.
  intros [sites integers strings] site grid block H;unfold rectangular_parameter_schema in H;cbn in H.
  destruct sites as [|selected [|extra sites]];try discriminate.
  destruct integers as [|rows [|columns [|extra integers]]];try discriminate.
  destruct strings;try discriminate;destruct (_ && _)%bool eqn:E;[|discriminate];inversion H;subst.
  apply Bool.andb_true_iff in E as [Eg Eb];apply known_dimensions_validb_spec in Eg,Eb.
  split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;assumption.
Qed.
Definition rectangular_void_loopb lower step operation region :=
  match primitive_operands operation,region with
  | [(first,NormalizedIndex);(_,NormalizedIndex);(stride,NormalizedIndex)],NormalizedRegion header _=>
      String.eqb (primitive_name operation) "scf.for" && Nat.eqb (primitive_region_count operation) 1 &&
      Nat.eqb (List.length (primitive_results operation)) 0 && Nat.eqb (List.length (primitive_attributes operation)) 0 &&
      Nat.eqb (normalized_block_count header) 1 &&
      (match normalized_block_arguments header with [(_,NormalizedIndex)]=>true | _=>false end) &&
      Nat.eqb (List.length (normalized_region_attributes header)) 0 && Nat.eqb first lower && Nat.eqb stride step
  | _,_=>false end.
Fixpoint rectangular_rewrite_row base lower step body := match body with
  | NormalizedDo (NormalizedPrimitiveInstruction operation) following=>
      match rectangular_rewrite_row base lower step following with
      | Some next=>Some (NormalizedDo (NormalizedPrimitiveInstruction operation) next) | None=>None end
  | NormalizedDo (NormalizedForInstruction operation (NormalizedRegion header elements)) (NormalizedEnd final)=>
      if rectangular_void_loopb lower step operation (NormalizedRegion header elements) &&
        normalized_rewrite_straight_body elements && normalized_rewrite_empty_end "scf.yield" final then
        match normalized_rewrite_loop_header operation (base+2)%nat (base+3)%nat with
        | Some mapped=>Some (NormalizedDo (NormalizedForInstruction mapped (NormalizedRegion header elements)) (NormalizedEnd final))
        | None=>None end
      else None
  | _=>None end.
Definition rectangular_prepend_gpu base body :=
  NormalizedDo (normalized_rewrite_gpu_query "gpu.block_id" base)
    (NormalizedDo (normalized_rewrite_gpu_query "gpu.grid_dim" (base+1)%nat)
      (NormalizedDo (normalized_rewrite_gpu_query "gpu.thread_id" (base+2)%nat)
        (NormalizedDo (normalized_rewrite_gpu_query "gpu.block_dim" (base+3)%nat) body))).
Definition rectangular_rewrite_outer base constants operation region tail :=
  match primitive_operands operation,region,tail with
  | [(lower,NormalizedIndex);(_,NormalizedIndex);(step,NormalizedIndex)],NormalizedRegion header row,NormalizedEnd final=>
      if rectangular_void_loopb lower step operation region &&
        normalized_rewrite_has_constant constants lower 0 && normalized_rewrite_has_constant constants step 1 &&
        normalized_rewrite_empty_end "gpu.return" final then
        match rectangular_rewrite_row base lower step row,normalized_rewrite_loop_header operation base (base+1)%nat with
        | Some mapped_row,Some mapped_outer=>Some (rectangular_prepend_gpu base
            (NormalizedDo (NormalizedForInstruction mapped_outer (NormalizedRegion header mapped_row)) tail))
        | _,_=>None end
      else None
  | _,_,_=>None end.
Fixpoint rectangular_rewrite_body base site constants body := match body,site with
  | NormalizedDo (NormalizedForInstruction operation region) following,O=>rectangular_rewrite_outer base constants operation region following
  | NormalizedDo (NormalizedPrimitiveInstruction operation) following,S rest=>
      let next_constants:=match normalized_rewrite_index_constant operation with Some binding=>binding::constants | None=>constants end in
      match rectangular_rewrite_body base rest next_constants following with
      | Some next=>Some (NormalizedDo (NormalizedPrimitiveInstruction operation) next) | None=>None end
  | _,_=>None end.
Definition rectangular_source_fresh_base source := match module_items source with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>Some (normalized_rewrite_fresh_base function) | _=>None end
  | _=>None end.
Definition rectangular_rewrite_source parameters source :=
  match rectangular_parameter_schema parameters,module_items source with
  | Some (site,grid,block),[GpuModuleItem gpu]=>match gpu_module_functions gpu with
    | [function]=>match function_body function with NormalizedRegion header body=>
      match rectangular_rewrite_body (normalized_rewrite_fresh_base function) site [] body with
      | Some next=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
          module_attributes:=module_attributes source;module_items:=[GpuModuleItem
            {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;gpu_module_attributes:=gpu_module_attributes gpu;
              gpu_module_functions:=[normalized_rewrite_replace_function function (rectangular_launch grid block) (NormalizedRegion header next)]|}]|}
      | None=>None end end
    | _=>None end
  | _,_=>None end.
Fixpoint rectangular_primitive_at index body := match index,body with
  | O,NormalizedDo instruction _=>Some instruction
  | S rest,NormalizedDo _ following=>rectangular_primitive_at rest following
  | _,_=>None end.
Theorem rectangular_generated_queries_exact : forall base following,
  rectangular_primitive_at 0 (rectangular_prepend_gpu base following)=Some (normalized_rewrite_gpu_query "gpu.block_id" base) /\
  rectangular_primitive_at 1 (rectangular_prepend_gpu base following)=Some (normalized_rewrite_gpu_query "gpu.grid_dim" (base+1)%nat) /\
  rectangular_primitive_at 2 (rectangular_prepend_gpu base following)=Some (normalized_rewrite_gpu_query "gpu.thread_id" (base+2)%nat) /\
  rectangular_primitive_at 3 (rectangular_prepend_gpu base following)=Some (normalized_rewrite_gpu_query "gpu.block_dim" (base+3)%nat).
Proof. intros;repeat split;reflexivity. Qed.
