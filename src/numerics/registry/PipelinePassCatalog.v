(** * Rocq-side catalog of pipeline numerical source passes (#1061).
    A pipeline numerical source pass specifies a numerical rewrite over a pipeline under a
    named numerical policy; each entry names the pass, its version, its policy, its source and
    candidate algorithms, and is backed by a decision procedure and refinement theorem in its
    own module.

    Extraction / callability boundary: [PipelinePassCatalog.v] itself is a Rocq-side metadata
    catalog (not extracted in [Export.v] and not part of [StrictPassCatalog.v]).
    - [loop.online_softmax]: its validator [online_softmax_validate] is extracted in [Export.v]
      and called in [source_core] via the separate Layer-7 GPU kernel emitter
      [OnlineSoftmaxKernel.v] under the subgraph lowering [attention.online_softmax].
    - [pipeline.online_attention]: currently a Rocq-only numerical validator and refinement
      proof library ([OnlineAttentionRegisteredPass.v]), not extracted in [Export.v] or
      callable from [source_core] / [kcert] (runtime attention lowering is handled by
      [attention.fused_online_sdpa] on GPU and [tile.compile] on Trainium/TPU). *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Numerics.registry Require Import OnlineSoftmaxRegisteredPass OnlineAttentionRegisteredPass.
Import ListNotations.
Open Scope string_scope.

Record pipeline_numerical_pass := {
  pipeline_pass_name:string; pipeline_pass_version:nat; pipeline_pass_policy:string;
  pipeline_pass_source:string; pipeline_pass_candidate:string }.

(** [loop.online_softmax]: [online_softmax_validate], [online_softmax_validate_sound] and
    [online_softmax_pass_refines] (OnlineSoftmaxRegisteredPass.v); wired into [source_core]
    through [OnlineSoftmaxKernel.v] as the [attention.online_softmax] GPU subgraph lowering. *)
Definition online_softmax_pipeline_pass : pipeline_numerical_pass :=
  {|pipeline_pass_name:=online_softmax_entry_name;pipeline_pass_version:=online_softmax_entry_version;
    pipeline_pass_policy:=online_softmax_policy_name;pipeline_pass_source:=online_softmax_source_algorithm;
    pipeline_pass_candidate:=online_softmax_candidate_algorithm|}.

(** [pipeline.online_attention]: [online_attention_validate], [online_attention_validate_sound],
    [online_attention_pass_refines] and [online_attention_causal_masked_pass_refines]
    (OnlineAttentionRegisteredPass.v); Rocq-side validator/refinement proof entry only (not
    yet wired into [Export.v] / [source_core]). *)
Definition online_attention_pipeline_pass : pipeline_numerical_pass :=
  {|pipeline_pass_name:=online_attention_entry_name;pipeline_pass_version:=online_attention_entry_version;
    pipeline_pass_policy:=online_attention_policy_name;pipeline_pass_source:=online_attention_source_algorithm;
    pipeline_pass_candidate:=online_attention_candidate_algorithm|}.

Definition kdsl_pipeline_numerical_passes := [online_softmax_pipeline_pass; online_attention_pipeline_pass].

Theorem kdsl_pipeline_numerical_pass_names :
  map pipeline_pass_name kdsl_pipeline_numerical_passes=["loop.online_softmax"; "pipeline.online_attention"].
Proof. reflexivity. Qed.
