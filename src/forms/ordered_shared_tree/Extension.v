(** A collective requires an owned complete launch. Legacy stages refuse. *)
From Stdlib Require Import Strings.String.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourcePass.
Open Scope string_scope.
Definition ordered_shared_tree_extension target selector schema:source_extension target selector schema:={|
 source_extension_name:="floating.ordered_shared_tree";source_extension_version:=1;
 source_extension_stage:=NormalizedGpuStage;source_extension_apply:=fun _ _ _=>None|}.
