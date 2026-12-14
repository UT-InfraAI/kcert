(** * The checked [round_tf32_rna] candidate of an admitted FP32 GEMM stage (#1618).

    [rna_prepare] rewrites the admitted original at the requested FMA path ([round_tf32_rna_source]), re-admits the
    result with the original's contract ([reintake_serial_source]) and checks every fact of [rna_pair_facts]: the
    original is the GEMM template with the [GtFma] body; the rewrite is the same template (same form, dimensions,
    positions and mask) with the [GtTf32] body; the parameters are unchanged; the output is apart from the inputs;
    the contract bounds [rows] and [kact] ([kact <= 2^16]) and the sizes stay inside the template's range at those
    bounds; and the caller's value premises cover A and B with power at most [54]. A candidate carries
    [rna_stage_refinement] (Refinement.v). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar StaticTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Spec.problem Require Import PassInterface ValuePremise.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Analyses Require Import base.NativeArgumentSeparation memory.NativeIndexBounds execution.RegionComparison.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmSourceKernel GemmRecipe.
From Kcert.Analyses.split_tf32 Require Import Tf32MmaGemmPremiseRange.
From Kcert.Framework Require Import SourceAdmission SourceFamily SourceLaunch SourcePass SourceSignature SourceStepCheck SerialSourceReintake.
From Kcert.Forms.round_tf32_rna Require Import Rewrite Refinement.
Import ListNotations.
Open Scope Z_scope.

Inductive rna_failure :=
  | RnaRewrite        (* the request or the selected instruction is not a strict FP32 FMA *)
  | RnaAdmission      (* the rewritten module is not admitted with the original contract *)
  | RnaSignature      (* the parameters changed *)
  | RnaIndex          (* 32-bit indices *)
  | RnaOriginal       (* the original is not the FP32 GEMM template *)
  | RnaRounded        (* the rewrite is not the same template with the TF32 body *)
  | RnaBounds         (* no contract bound on rows or kact, kact above 2^16, sizes or output aliasing *)
  | RnaPremise.       (* no value premise of power at most 54 on A or B *)

Definition gm_form_eqb (x y:gm_form) :=
  Bool.eqb (gf_at x) (gf_at y) && Bool.eqb (gf_bt x) (gf_bt y) && Bool.eqb (gf_batched x) (gf_batched y) &&
  Bool.eqb (gf_ab x) (gf_ab y).
Lemma gm_form_eqb_spec : forall x y,gm_form_eqb x y=true -> x=y.
Proof.
  intros [a b c e] [a' b' c' e'] H;unfold gm_form_eqb in H;cbn in H.
  repeat rewrite Bool.andb_true_iff in H;destruct H as [[[A B] C] E].
  apply Bool.eqb_prop in A,B,C,E;subst;reflexivity.
Qed.
Definition gt_mask_eq_dec (x y:gt_mask_kind) : {x=y}+{x<>y}.
Proof. decide equality. Defined.
Definition gm_dims_eq_dec (x y:gm_dims) : {x=y}+{x<>y}.
Proof. decide equality;apply Nat.eq_dec. Defined.
Definition gm_positions_eq_dec (x y:gm_positions) : {x=y}+{x<>y}.
Proof. decide equality;apply Nat.eq_dec. Defined.
Definition gm_sizes_dec f d rows kact : {gm_source_sizes f d rows kact}+{~gm_source_sizes f d rows kact}.
Proof. unfold gm_source_sizes;apply Z_lt_dec. Defined.

Section Prepare.
Context (target:baseline_target) (original:normalized_module) selector schema
  (initial:checked_serial_source target original selector schema).

Definition rna_request sites : pass_parameters := {|parameter_sites:=sites;parameter_integers:=[];parameter_strings:=[]|}.

Record rna_candidate premises := {
  rc_source:normalized_module;
  rc_serial:checked_serial_source target rc_source selector schema;
  rc_facts:rna_pair_facts target original rc_source selector schema initial rc_serial premises
}.

(** The facts of a given rounded module: re-admit it with the original's contract and decide every field of
    [rna_pair_facts]. The module need not come from [round_tf32_rna_source]; the stage theorem needs only the facts. *)
Definition rna_check (next:normalized_module) (premises:list value_premise)
  : {after:checked_serial_source target next selector schema &
     rna_pair_facts target original next selector schema initial after premises} + rna_failure.
Proof.
  destruct (reintake_serial_source _ _ next _ _ initial) as [after|];[|exact (inr RnaAdmission)].
  destruct (list_equalb parameter_pair_eqb (decoded_function_parameters (rna_kernel target initial))
    (decoded_function_parameters (rna_kernel target after))) eqn:Sig;[|exact (inr RnaSignature)].
  apply (list_equalb_spec _ _ parameter_pair_eqb_spec) in Sig.
  destruct (source_contract_index target) eqn:Index;[exact (inr RnaIndex)|].
  destruct (gm_source_recipe (rna_kernel target initial)) as [[[[[syntax ids] arith] d] positions]|] eqn:Before;
    [|exact (inr RnaOriginal)].
  destruct arith;[|exact (inr RnaOriginal)|exact (inr RnaOriginal)|exact (inr RnaOriginal)].
  destruct (gm_source_recipe (rna_kernel target after)) as [[[[[syntax' ids'] arith'] d'] positions']|] eqn:After;
    [|exact (inr RnaRounded)].
  destruct arith';[exact (inr RnaRounded)|exact (inr RnaRounded)|exact (inr RnaRounded)|].
  destruct (gm_dims_eq_dec d d') as [<-|];[|exact (inr RnaRounded)].
  destruct (gm_positions_eq_dec positions positions') as [<-|];[|exact (inr RnaRounded)].
  destruct (gm_form_eqb (gm_form_of syntax') (gm_form_of syntax)) eqn:Form;[|exact (inr RnaRounded)].
  apply gm_form_eqb_spec in Form.
  destruct (gt_mask_eq_dec (gm_mask_of syntax') (gm_mask_of syntax)) as [Mask|];[|exact (inr RnaRounded)].
  destruct (native_argument_noaliasb (map snd (decoded_function_parameters (rna_kernel target initial))) schema
    (gpos_c positions)) eqn:Noalias;[|exact (inr RnaBounds)].
  destruct (native_index_upper Index64 (map snd (decoded_function_parameters (rna_kernel target initial))) schema
    (gpos_rows positions)) as [ru|] eqn:Rows;[|exact (inr RnaBounds)].
  destruct (native_index_upper Index64 (map snd (decoded_function_parameters (rna_kernel target initial))) schema
    (gpos_count positions)) as [cu|] eqn:Count;[|exact (inr RnaBounds)].
  destruct (cu-1<=?65536) eqn:Limit;[|exact (inr RnaBounds)].
  apply Z.leb_le in Limit.
  destruct (gm_sizes_dec (gm_form_of syntax) d (ru-1) (cu-1)) as [Sizes|];[|exact (inr RnaBounds)].
  destruct (tm_premise_coversb premises (gpos_a positions)) eqn:PremiseA;[|exact (inr RnaPremise)].
  destruct (tm_premise_coversb premises (gpos_b positions)) eqn:PremiseB;[|exact (inr RnaPremise)].
  exact (inl (existT _ after {|rp_syntax:=syntax;rp_ids:=ids;rp_syntax':=syntax';rp_ids':=ids';rp_dims:=d;
      rp_positions:=positions;rp_rows_upper:=ru;rp_count_upper:=cu;rp_index:=Index;rp_parameters:=Sig;
      rp_before:=Before;rp_after:=After;rp_form:=Form;rp_mask:=Mask;rp_noalias:=Noalias;rp_rows:=Rows;rp_count:=Count;
      rp_count_limit:=Limit;rp_sizes:=Sizes;rp_premise_a:=PremiseA;rp_premise_b:=PremiseB|})).
Defined.

(** Synthesis: rewrite at the given FMA path, then [rna_check]. *)
Definition rna_prepare (sites:list nat) (premises:list value_premise) : rna_candidate premises + rna_failure :=
  match round_tf32_rna_source (rna_request sites) original with
  | Some next=>match rna_check next premises with
    | inl (existT _ after facts)=>inl {|rc_source:=next;rc_serial:=after;rc_facts:=facts|}
    | inr failure=>inr failure end
  | None=>inr RnaRewrite end.

(** The first FMA path of the original at which the rewrite is a checked candidate. *)
Fixpoint rna_prepare_first (paths:list (list nat)) premises : rna_candidate premises + rna_failure :=
  match paths with
  | []=>inr RnaRewrite
  | path::rest=>match rna_prepare path premises with inl c=>inl c | inr _=>rna_prepare_first rest premises end end.
Definition rna_prepare_auto premises := rna_prepare_first (rt_source_paths original) premises.

(** The boolean check exported to the program rewrite. *)
Definition rna_prepare_checkb sites premises :=
  match rna_prepare sites premises with inl _=>true | inr _=>false end.
Definition rna_prepare_source sites premises :=
  match rna_prepare sites premises with inl c=>Some (rc_source _ c) | inr _=>None end.

(** A successful check yields a candidate whose source is the printed one and which carries the stage theorem. *)
Theorem rna_prepare_sound : forall sites premises next,rna_prepare_source sites premises=Some next ->
  exists c:rna_candidate premises,rc_source _ c=next.
Proof.
  intros sites premises next H;unfold rna_prepare_source in H.
  destruct (rna_prepare sites premises) as [c|];[|discriminate].
  injection H as <-;exists c;reflexivity.
Qed.
End Prepare.
