(** The pass name of [contraction.tf32_mma_gemm_epilogue]. Its stages print the composite of
    core/Tf32MmaEpilogueCompositeEmission.v; the legacy emission entries of the retired
    emit/Tf32MmaGemmEpiloguePrinter.v are gone (#1706 Wave 1). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory Memref.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass SourceApi SourceNumericalPolicy
 SourceNumericalContext NumericalExecutionHandle.
From Kcert.Framework Require Import TrackedExecutionHistory.
From Kcert.Core Require Import TrackedExecutionFacade ExecutionNativeMetadata.
Import ListNotations.
Open Scope string_scope.

Definition source_tf32_mma_gemm_epilogue_pass_name : string := "contraction.tf32_mma_gemm_epilogue".
