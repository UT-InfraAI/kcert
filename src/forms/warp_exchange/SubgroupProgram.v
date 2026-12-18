(** * The warp program of [loop.reduce_i32_subgroup] (#1701)

    [wsg_program] builds the program from the checked native plan. Unlike the
    legacy text, the five exchanges are at the top level: a warp whose output
    is out of range exchanges zeros and stores nothing.

    SubgroupRefinement.v proves it. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding StructuredIR RuntimeStructured ExecutionOutcome NormalizedTypes
  NormalizedPrimitive NormalizedStructured NormalizedDeclarations NormalizedTernaryDot NormalizedMacro WarpProgram.
From Kcert.Spec.target Require Import Launch Baseline PtxShflSync PtxReduxSync.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments Memref MemoryEquivalence LaunchContext SerialInvocation
  NormalizedInvocation Barrier Trace Progress PhaseAdmission WarpExchange.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation integer.NormalizedI32Subgroup
  integer.SubgroupNativeRecipe integer.SubgroupNativeOrigin rewrite.NormalizedSourceRewrite.
From Kcert.Analyses.integer Require Import SubgroupNativePlan.
From Kcert.Emit Require Import SubgroupNativeAdmission ContractBoundsPrinter WarpProgramPrinter.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi.
Import ListNotations.
Open Scope string_scope.
Open Scope nat_scope.

(** ** The program *)
Definition wsg_i1 := NormalizedInteger 1 Signless.
Definition wsg_do operation := WpInstruction (NormalizedPrimitiveInstruction operation).
(** Instructions taken from the source, without the empty overflow and fast-math flags that MLIR adds. *)
Definition wsg_keep operation := wsg_do (subgroup_primitive_shape operation).
Fixpoint wsg_shape_body body := match body with
  | NormalizedEnd operation=>NormalizedEnd (subgroup_primitive_shape operation)
  | NormalizedDo (NormalizedPrimitiveInstruction operation) next=>
    NormalizedDo (NormalizedPrimitiveInstruction (subgroup_primitive_shape operation)) (wsg_shape_body next)
  | NormalizedMacroDo (NormalizedTernaryDotMacro dot) next=>
    NormalizedMacroDo (NormalizedTernaryDotMacro (subgroup_canonical_dot dot)) (wsg_shape_body next)
  | _=>body end.
Definition wsg_shape_region region := match region with NormalizedRegion header body=>NormalizedRegion header (wsg_shape_body body) end.
Definition wsg_binary name ty result left right := wsg_do (wp_primitive name [(left,ty);(right,ty)] [(result,ty)] [] 0).
Definition wsg_index name := wsg_binary name NormalizedIndex.
Definition wsg_compare predicate result left right := wsg_do (wp_primitive "arith.cmpi"
  [(left,NormalizedIndex);(right,NormalizedIndex)] [(result,wsg_i1)] [("predicate",ComparisonPredicate predicate)] 0).
Definition wsg_query name result := wsg_do (wp_primitive name [] [(result,NormalizedIndex)] [("dimension",DimensionAttribute AxisX)] 0).
Definition wsg_region items values : normalized_region := NormalizedRegion
  {|normalized_block_count:=1;normalized_block_arguments:=[];normalized_region_attributes:=[]|}
  (fold_right wp_item_do (NormalizedEnd (wp_primitive "scf.yield" values [] [] 0)) items).

Definition wsg_program source function plan : warp_program :=
  let base:=normalized_rewrite_fresh_base function in let id k:=(base+k)%nat in
  let c32:=id 0 in let c4:=id 1 in let zero32:=id 2 in let bid:=id 3 in let tid:=id 4 in let warp:=id 5 in
  let lane:=id 6 in let blockbase:=id 7 in let output:=id 8 in let active:=id 9 in let inbounds:=id 10 in
  let partial:=id 11 in let folded:=id 12 in let writer:=id 13 in let go:=id 14 in
  let peer k:=id (15+k) in let sum k:=match k with O=>partial | S earlier=>id (20+earlier) end in
  let word:=subgroup_fold plan in
  let fold:=WpInstruction (NormalizedForInstruction (subgroup_loop_header
    [(lane,NormalizedIndex);(subgroup_count plan,NormalizedIndex);(c32,NormalizedIndex);(zero32,wp_i32)] [(folded,wp_i32)])
    (wsg_shape_region (subgroup_word_region word))) in
  let add k:=wsg_binary "arith.addi" wp_i32 (sum (S k)) (sum k) (peer k) in
  let exchange k delta:={|wpx_result:=peer k;wpx_word:=sum k;wpx_delta:=delta|} in
  {|wp_shell:=source;
    wp_segments:=[
      ((map wsg_keep (filter subgroup_root_constantb (subgroup_root plan)) ++
        [wsg_do (dot_constant c32 NormalizedIndex 32);wsg_do (dot_constant c4 NormalizedIndex 4);
         wsg_do (dot_constant zero32 wp_i32 0);wsg_query "gpu.block_id" bid;wsg_query "gpu.thread_id" tid;
         wsg_index "arith.divui" warp tid c32;wsg_index "arith.remui" lane tid c32;
         wsg_index "arith.muli" blockbase bid c4;wsg_index "arith.addi" output blockbase warp;
         wsg_index "arith.muli" active (subgroup_groups plan) (subgroup_columns plan);
         wsg_compare ULt inbounds output active;
         wsg_index "arith.divui" (subgroup_group plan) output (subgroup_columns plan);
         wsg_index "arith.remui" (subgroup_column plan) output (subgroup_columns plan)] ++
        map wsg_keep (subgroup_row_setup plan) ++ map wsg_keep (subgroup_column_setup plan) ++
        [WpInstruction (NormalizedIfInstruction (wp_primitive "scf.if" [(inbounds,wsg_i1)] [(partial,wp_i32)] [] 2)
          (wsg_region [fold] [(folded,wp_i32)]) (wsg_region [] [(zero32,wp_i32)]))])%list,exchange 0 16%nat);
      ([add 0%nat],exchange 1%nat 8%nat);([add 1%nat],exchange 2%nat 4%nat);
      ([add 2%nat],exchange 3%nat 2%nat);([add 3%nat],exchange 4%nat 1%nat)];
    wp_tail:=[add 4%nat;wsg_compare ScalarOps.Eq writer lane (subgroup_zero plan);wsg_binary "arith.andi" wsg_i1 go inbounds writer;
      WpInstruction (NormalizedIfInstruction (wp_primitive "scf.if" [(go,wsg_i1)] [] [] 2)
        (wsg_region (wsg_binary "arith.addi" wp_i32 (subgroup_word_result word) (sum 5%nat) (subgroup_word_initial word)::
          map wsg_keep (subgroup_epilogue plan)) []) (wsg_region [] []))]|}.

(** Full-warp [redux.sync.add.s32] lowering of [loop.reduce_i32_subgroup] ([strings=["redux"]]). *)
Definition wsg_redux_program source function plan : warp_redux_program :=
  let base:=normalized_rewrite_fresh_base function in let id k:=(base+k)%nat in
  let c32:=id 0 in let c4:=id 1 in let zero32:=id 2 in let bid:=id 3 in let tid:=id 4 in let warp:=id 5 in
  let lane:=id 6 in let blockbase:=id 7 in let output:=id 8 in let active:=id 9 in let inbounds:=id 10 in
  let partial:=id 11 in let folded:=id 12 in let writer:=id 13 in let go:=id 14 in
  let total:=id 24 in
  let word:=subgroup_fold plan in
  let fold:=WpInstruction (NormalizedForInstruction (subgroup_loop_header
    [(lane,NormalizedIndex);(subgroup_count plan,NormalizedIndex);(c32,NormalizedIndex);(zero32,wp_i32)] [(folded,wp_i32)])
    (wsg_shape_region (subgroup_word_region word))) in
  {|wrp_shell:=source;
    wrp_segments:=[
      ((map wsg_keep (filter subgroup_root_constantb (subgroup_root plan)) ++
        [wsg_do (dot_constant c32 NormalizedIndex 32);wsg_do (dot_constant c4 NormalizedIndex 4);
         wsg_do (dot_constant zero32 wp_i32 0);wsg_query "gpu.block_id" bid;wsg_query "gpu.thread_id" tid;
         wsg_index "arith.divui" warp tid c32;wsg_index "arith.remui" lane tid c32;
         wsg_index "arith.muli" blockbase bid c4;wsg_index "arith.addi" output blockbase warp;
         wsg_index "arith.muli" active (subgroup_groups plan) (subgroup_columns plan);
         wsg_compare ULt inbounds output active;
         wsg_index "arith.divui" (subgroup_group plan) output (subgroup_columns plan);
         wsg_index "arith.remui" (subgroup_column plan) output (subgroup_columns plan)] ++
        map wsg_keep (subgroup_row_setup plan) ++ map wsg_keep (subgroup_column_setup plan) ++
        [WpInstruction (NormalizedIfInstruction (wp_primitive "scf.if" [(inbounds,wsg_i1)] [(partial,wp_i32)] [] 2)
          (wsg_region [fold] [(folded,wp_i32)]) (wsg_region [] [(zero32,wp_i32)]))])%list,
       {|wpr_result:=total;wpr_word:=partial;wpr_op:=ReduxAdd|})];
    wrp_tail:=[wsg_compare ScalarOps.Eq writer lane (subgroup_zero plan);wsg_binary "arith.andi" wsg_i1 go inbounds writer;
      WpInstruction (NormalizedIfInstruction (wp_primitive "scf.if" [(go,wsg_i1)] [] [] 2)
        (wsg_region (wsg_binary "arith.addi" wp_i32 (subgroup_word_result word) total (subgroup_word_initial word)::
          map wsg_keep (subgroup_epilogue plan)) []) (wsg_region [] []))]|}.
