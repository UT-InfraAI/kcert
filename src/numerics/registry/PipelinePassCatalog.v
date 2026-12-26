(** * Registered pipeline numerical source passes (#1061).
    A pipeline numerical source pass rewrites a pipeline of sources into another one before its stages are
    compiled, under a named numerical policy; every candidate stage is then an ordinary exact stage of the
    stage catalog ([PassCatalog.v]). Each entry names the pass, its version, its policy, its source and candidate
    algorithms, and is backed by a decision procedure and a refinement theorem in its own module. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Numerics.registry Require Import OnlineSoftmaxRegisteredPass OnlineAttentionRegisteredPass.
Import ListNotations.
Open Scope string_scope.

Record pipeline_numerical_pass := {
  pipeline_pass_name:string; pipeline_pass_version:nat; pipeline_pass_policy:string;
  pipeline_pass_source:string; pipeline_pass_candidate:string }.

(** [loop.online_softmax]: [online_softmax_validate], [online_softmax_validate_sound] and
    [online_softmax_pass_refines] (OnlineSoftmaxRegisteredPass.v). *)
Definition online_softmax_pipeline_pass : pipeline_numerical_pass :=
  {|pipeline_pass_name:=online_softmax_entry_name;pipeline_pass_version:=online_softmax_entry_version;
    pipeline_pass_policy:=online_softmax_policy_name;pipeline_pass_source:=online_softmax_source_algorithm;
    pipeline_pass_candidate:=online_softmax_candidate_algorithm|}.

(** [pipeline.online_attention]: [online_attention_validate], [online_attention_validate_sound] and
    [online_attention_pass_refines] (OnlineAttentionRegisteredPass.v). *)
Definition online_attention_pipeline_pass : pipeline_numerical_pass :=
  {|pipeline_pass_name:=online_attention_entry_name;pipeline_pass_version:=online_attention_entry_version;
    pipeline_pass_policy:=online_attention_policy_name;pipeline_pass_source:=online_attention_source_algorithm;
    pipeline_pass_candidate:=online_attention_candidate_algorithm|}.

Definition kdsl_pipeline_numerical_passes := [online_softmax_pipeline_pass; online_attention_pipeline_pass].

Theorem kdsl_pipeline_numerical_pass_names :
  map pipeline_pass_name kdsl_pipeline_numerical_passes=["loop.online_softmax"; "pipeline.online_attention"].
Proof. reflexivity. Qed.
