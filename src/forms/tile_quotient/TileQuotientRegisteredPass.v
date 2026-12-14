(** Register exact quotient factoring over the current owned program. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite contextual.ContextualAdmission.
From Kcert.Framework Require Import SourceApi.
From Kcert.Framework Require Import SourceCatalog.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourceInputContract OwnedStageRepresentation NumericalExecutionHandle.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization OriginalParallelCandidate OwnedLocalCheck.
From Kcert.Framework Require Import TrackedExecutionHistory TrackedExecutionCatalog.
From Kcert.Forms.tile_quotient Require Import Rewrite Checked.
Import ListNotations.
Open Scope string_scope.
Definition tile_quotient_entry_name:string:="index.factor_tiled_quotient".
Definition tile_quotient_entry_description:=
 {|catalog_entry_name:=tile_quotient_entry_name;catalog_entry_version:=1;catalog_entry_stage:=NormalizedGpuStage|}.
Definition prepare_tile_quotient_exact_step target(session:source_session target)bound
 (initialized:compiled_halfdot_initialization target session bound)source
 (checked:checked_execution_stage target source(session_selector _ session)(session_schema _ session))parameters:
 option(@exact_execution_step target session source checked):=
 match parameter_integers parameters,tile_quotient_source parameters source with
 |[width;stride;divisor],Some next=>
 match checked as current return option(@exact_execution_step target session source current)with
 |ExistingExecutionStage _=>None
 |OwnedExecutionStage original original_selector previous shape owned=>
 certify_owned_local_step target session bound initialized(dim_x(launch_block shape))source
 (OwnedExecutionStage original original_selector previous shape owned)next
 (fun facts old candidate=>certify_tile_quotient_local(source_contract_index target)(launch_context_scope(original_parallel_shape target session bound initialized(dim_x(launch_block shape))))facts
 (Z.to_nat width)stride(Z.to_nat divisor)(certify_contextual_launch_instruction(source_contract_index target)(original_parallel_shape target session bound initialized(dim_x(launch_block shape))))old candidate)end
 |_,_=>None end.
