(** * Structural normalized rewrite for rectangular loop mapping.
    The original prefix, row setup, and element body remain in the candidate.
    Decoded source checks and collective evidence govern candidate acceptance. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite mapping.RectangularLaunchGroups.
From Kcert.Forms.loop_output_fold_tiled Require Import TiledOutputFoldLaunch.
From Kcert.Forms.loop_output_fold Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Definition tiled_output_fold_launch_mode strings := match strings with
  | []=>Some (false,false)
  | [mode]=>if String.eqb mode "static_launch" then Some (true,true) else
      if String.eqb mode "static_grid" then Some (true,false) else
      if String.eqb mode "static_block" then Some (false,true) else None
  | _=>None end.
Definition tiled_output_fold_parameter_schema parameters :=
  match parameter_sites parameters,parameter_integers parameters,tiled_output_fold_launch_mode (parameter_strings parameters) with
  | [site],[grid;block;tiles],Some static=>if (0<?grid) && (0<?block) && (0<?tiles) &&
      known_dimensions_validb (launch_grid (tiled_output_fold_launch grid block tiles)) &&
      known_dimensions_validb (launch_block (tiled_output_fold_launch grid block tiles)) then Some (site,grid,block,tiles,static) else None
  | _,_,_=>None end.
Definition tiled_output_fold_index_literal id value : normalized_instruction :=
  NormalizedPrimitiveInstruction {|primitive_name:="arith.constant";primitive_operands:=[];
    primitive_results:=[(id,NormalizedIndex)];primitive_attributes:=[("value",IntegerLiteral value NormalizedIndex)];
    primitive_region_count:=0;primitive_static_site:=N.of_nat id|}.
(** Share the exact bounded annotation schema with ordinary output mapping.
    The mapping consumer still checks decoded shape/admission/refinement. *)
Definition tiled_output_fold_void_loopb := output_fold_void_loopb.
Theorem tiled_output_fold_void_loop_attributes : forall lower step operation region,
  tiled_output_fold_void_loopb lower step operation region=true ->
  primitive_attributes operation=[] \/ (exists count,
    primitive_attributes operation=[("loop_annotation",LoopUnrollCount count)] /\ (2<=count<=64)%Z) \/
    primitive_attributes operation=[("kcert.phase_staging",IntegerLiteral 1 (NormalizedInteger 32 Signless))] \/
    primitive_attributes operation=[("kcert.row_packed",IntegerLiteral 1 (NormalizedInteger 32 Signless))] \/
    primitive_attributes operation=[("kcert.window_narrow",IntegerLiteral 1 (NormalizedInteger 32 Signless))] \/
    (exists mode,primitive_attributes operation=[("kcert.wgmma_tma",IntegerLiteral mode (NormalizedInteger 32 Signless))] /\ (1<=mode<=6)%Z) \/
    primitive_attributes operation=[("kcert.wgmma_split",IntegerLiteral 1 (NormalizedInteger 32 Signless))] \/
    (exists mode,primitive_attributes operation=[("kcert.window_prerounded",IntegerLiteral mode (NormalizedInteger 32 Signless))] /\ (mode=1 \/ mode=2)%Z) \/
    (exists slots,primitive_attributes operation=[("kcert.split_tf32_conv",IntegerLiteral slots (NormalizedInteger 32 Signless))] /\
      (slots=128 \/ slots=256)%Z).
Proof. intros;eapply output_fold_void_loop_attributes;exact H. Qed.
Theorem tiled_output_fold_mapping_header_retains_attributes : forall operation start stride mapped,
  normalized_rewrite_loop_header operation start stride=Some mapped ->
  primitive_attributes mapped=primitive_attributes operation.
Proof. intros;eapply output_fold_mapping_header_retains_attributes;exact H. Qed.
Fixpoint tiled_output_fold_rewrite_row base lower step body := match body with
  | NormalizedDo (NormalizedPrimitiveInstruction operation) following=>
      match tiled_output_fold_rewrite_row base lower step following with
      | Some next=>Some (NormalizedDo (NormalizedPrimitiveInstruction operation) next) | None=>None end
  | NormalizedDo (NormalizedForInstruction operation (NormalizedRegion header elements)) (NormalizedEnd final)=>
      if tiled_output_fold_void_loopb lower step operation (NormalizedRegion header elements) &&
        normalized_rewrite_empty_end "scf.yield" final then
        match normalized_rewrite_loop_header operation (base+2)%nat (base+3)%nat with
        | Some mapped=>Some (NormalizedDo (NormalizedForInstruction mapped (NormalizedRegion header elements)) (NormalizedEnd final))
        | None=>None end
      else None
  | _=>None end.
Definition tiled_output_fold_prepend_gpu base grid block tiles (static:(bool*bool)%type) body :=
  fold_right NormalizedDo body
    [normalized_rewrite_gpu_query "gpu.block_id" (base+4)%nat;
     (if fst static then tiled_output_fold_index_literal (base+5)%nat (grid*tiles) else normalized_rewrite_gpu_query "gpu.grid_dim" (base+5)%nat);
     normalized_rewrite_gpu_query "gpu.thread_id" (base+6)%nat;
     (if snd static then tiled_output_fold_index_literal (base+7)%nat block else normalized_rewrite_gpu_query "gpu.block_dim" (base+7)%nat);
     tiled_output_fold_index_literal (base+8)%nat tiles;
     normalized_rewrite_index_binary "arith.divui" base (base+4)%nat (base+8)%nat;
     normalized_rewrite_index_binary "arith.divui" (base+1)%nat (base+5)%nat (base+8)%nat;
     normalized_rewrite_index_binary "arith.remui" (base+9)%nat (base+4)%nat (base+8)%nat;
     normalized_rewrite_index_binary "arith.muli" (base+10)%nat (base+9)%nat (base+7)%nat;
     normalized_rewrite_index_binary "arith.addi" (base+2)%nat (base+10)%nat (base+6)%nat;
     normalized_rewrite_index_binary "arith.muli" (base+3)%nat (base+7)%nat (base+8)%nat].
Definition tiled_output_fold_rewrite_outer base grid block tiles static constants operation region tail :=
  match primitive_operands operation,region,tail with
  | [(lower,NormalizedIndex);(_,NormalizedIndex);(step,NormalizedIndex)],NormalizedRegion header row,NormalizedEnd final=>
      if tiled_output_fold_void_loopb lower step operation region &&
        normalized_rewrite_has_constant constants lower 0 && normalized_rewrite_has_constant constants step 1 &&
        normalized_rewrite_empty_end "gpu.return" final then
        match tiled_output_fold_rewrite_row base lower step row,normalized_rewrite_loop_header operation base (base+1)%nat with
        | Some mapped_row,Some mapped_outer=>Some (tiled_output_fold_prepend_gpu base grid block tiles static
            (NormalizedDo (NormalizedForInstruction mapped_outer (NormalizedRegion header mapped_row)) tail))
        | _,_=>None end
      else None
  | _,_,_=>None end.
Fixpoint tiled_output_fold_rewrite_body base grid block tiles static site constants body := match body,site with
  | NormalizedDo (NormalizedForInstruction operation region) following,O=>tiled_output_fold_rewrite_outer base grid block tiles static constants operation region following
  | NormalizedDo (NormalizedPrimitiveInstruction operation) following,S rest=>
      let next_constants:=match normalized_rewrite_index_constant operation with Some binding=>binding::constants | None=>constants end in
      match tiled_output_fold_rewrite_body base grid block tiles static rest next_constants following with
      | Some next=>Some (NormalizedDo (NormalizedPrimitiveInstruction operation) next) | None=>None end
  | _,_=>None end.
Definition tiled_output_fold_source_fresh_base source := match module_items source with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>Some (normalized_rewrite_fresh_base function) | _=>None end
  | _=>None end.
Definition tiled_output_fold_rewrite_source parameters source :=
  match tiled_output_fold_parameter_schema parameters,module_items source with
  | Some (site,grid,block,tiles,static),[GpuModuleItem gpu]=>match gpu_module_functions gpu with
    | [function]=>match function_body function with NormalizedRegion header body=>
      match tiled_output_fold_rewrite_body (normalized_rewrite_fresh_base function) grid block tiles static site [] body with
      | Some next=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
          module_attributes:=module_attributes source;module_items:=[GpuModuleItem
            {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;gpu_module_attributes:=gpu_module_attributes gpu;
              gpu_module_functions:=[normalized_rewrite_replace_function function (tiled_output_fold_launch grid block tiles) (NormalizedRegion header next)]|}]|}
      | None=>None end end
    | _=>None end
  | _,_=>None end.
Fixpoint tiled_output_fold_primitive_at index body := match index,body with
  | O,NormalizedDo instruction _=>Some instruction
  | S rest,NormalizedDo _ following=>tiled_output_fold_primitive_at rest following
  | _,_=>None end.
