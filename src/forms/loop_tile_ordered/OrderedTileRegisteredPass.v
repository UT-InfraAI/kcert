(** Registered exact ordered tiling over the actual current owned program. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite.
From Kcert.Framework Require Import SourceApi.
From Kcert.Framework Require Import SourceCatalog.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourceInputContract OwnedStageRepresentation NumericalExecutionHandle.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization.
From Kcert.Forms.loop_tile_ordered Require Import OrderedTileOwnedCheck.
From Kcert.Framework Require Import TrackedExecutionHistory TrackedExecutionCatalog.
From Kcert.Forms.loop_tile_ordered Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Definition ordered_tile_entry_name:string:="loop.tile_ordered".
Definition ordered_tile_entry_description:=
 {|catalog_entry_name:=ordered_tile_entry_name;catalog_entry_version:=1;catalog_entry_stage:=NormalizedGpuStage|}.
Definition ordered_tile_source_fresh_base source:option nat:=match module_items source with
 |[GpuModuleItem gpu]=>match gpu_module_functions gpu with
 |[function]=>Some(normalized_rewrite_fresh_base function)|_=>None end|_=>None end.
Definition prepare_ordered_tile_exact_step target(session:source_session target)bound
 (initialized:compiled_halfdot_initialization target session bound)source
 (checked:checked_execution_stage target source(session_selector _ session)(session_schema _ session))parameters:
 option(@exact_execution_step target session source checked):=
 match parameter_integers parameters,ordered_tile_source parameters source,ordered_tile_source_fresh_base source with
 |[width;stride],Some next,Some fresh=>
 match checked as current return option(@exact_execution_step target session source current)with
 |ExistingExecutionStage _=>None
 |OwnedExecutionStage original original_selector previous shape owned=>
 certify_owned_ordered_tile_step target session bound initialized(dim_x(launch_block shape))source
 (OwnedExecutionStage original original_selector previous shape owned)next fresh(Z.to_nat width)stride end
 |_,_,_=>None end.
