(** * Copy-extent check for [loop.map_group_pipeline] (#1639, STATUS step 3b).
    The kernel's staging copy reads the whole slice [[base, base + SZ)] of the staged input [z], with
    [base = CR*r + CD*d], while the source only reads the words it needs. Every copy load is in bounds when
    [z]'s declared type is a flat rank-one FP32 view of static extent [E] ([gp_flat_type]: element [Store32],
    offset [0], unit stride) and [CR*(Rm-1) + CD*(D-1) + SZ <= E] ([gp_copy_extentb]), for rows [r < Rm] and
    group columns [d < D]. On the real L2_3 stage ([z : memref<268435456xf32>], CR 131072, CD 8192, SZ 8192,
    Rm 2048, D 16) the bound holds with equality. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory StaticTypes.
From Kcert.Spec.machine Require Import ByteEncoding Memref RankedLayout KernelArguments.
From Kcert.Analyses.phases Require Import ViewAccess.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.loop_map_group_pipeline Require Import Contract Layout Form.
Import ListNotations.
Open Scope Z_scope.

Definition gp_flat_constraint (c:memref_constraints) : option Z :=
  match constraint_extents c, constraint_offset c with
  | [Some n], Some o =>
      if storage_eqb (constraint_element c) Store32 && Z.eqb o 0 && gp_unit_constraintb c then Some n else None
  | _, _ => None end.

Definition gp_flat_type (ty:runtime_type) : option Z :=
  match ty with
  | MemrefType c | FloatingMemrefType _ c => gp_flat_constraint c
  | _ => None end.

Lemma gp_flat_cast : forall iw d c result E, eval_memref_cast iw d c = Returned result ->
  gp_flat_constraint c = Some E -> flat_view d E.
Proof.
  intros iw d c result E Cast F.
  pose proof Cast as Cast'.
  destruct (memref_cast_type_guarantee _ _ _ _ Cast) as [-> [_ [El [_ [Off [Ext _]]]]]].
  unfold gp_flat_constraint in F.
  destruct (constraint_extents c) as [|[n|] [|? ?]] eqn:Ce; try discriminate.
  destruct (constraint_offset c) as [o|] eqn:Co; try discriminate.
  destruct (storage_eqb (constraint_element c) Store32 && Z.eqb o 0 && gp_unit_constraintb c) eqn:B; [|discriminate].
  injection F as <-.
  repeat rewrite andb_true_iff in B; destruct B as [[St O] U].
  apply storage_eqb_spec in St; apply Z.eqb_eq in O; subst o.
  split; [rewrite El; exact St|].
  split; [exact Off|].
  split; [|exact (gp_unit_cast _ _ _ _ Cast' U)].
  inversion Ext as [|x y xs ys K Rest]; subst.
  inversion Rest; subst; cbn in K; subst; reflexivity.
Qed.

Lemma gp_flat_binding : forall iw ty b E, runtime_binding_check iw ty b = true -> gp_flat_type ty = Some E ->
  exists dv, runtime_view_layout b = Some dv /\ flat_view dv E.
Proof.
  intros iw ty b E Check F.
  destruct ty as [s|c|f|f c]; cbn in F; try discriminate;
  destruct b as [v|d|v|f' d]; cbn in Check; try discriminate.
  - destruct (eval_memref_cast iw d c) as [res|x| |x|x] eqn:Cast; try discriminate.
    exists d; split; [reflexivity|exact (gp_flat_cast _ _ _ _ _ Cast F)].
  - destruct (eval_memref_cast iw d c) as [res|x| |x|x] eqn:Cast; rewrite ?andb_false_r in Check; try discriminate.
    exists d; split; [reflexivity|exact (gp_flat_cast _ _ _ _ _ Cast F)].
Qed.

Definition gp_param_flat (params:list (nat * runtime_type)) (v:nat) : option Z :=
  match gp_position params v with
  | Some p => match nth_error params p with Some (_, ty) => gp_flat_type ty | None => None end
  | None => None end.

(** A parameter with a flat declared type is bound, in every well-typed invocation, to a flat view of that extent. *)
Theorem gp_flat_environment : forall iw params values arguments v b E,
  runtime_arguments_valid iw (map snd params) values ->
  attach_arguments params values = Returned arguments -> gp_param_flat params v = Some E ->
  argument_environment arguments v = Some b ->
  exists dv, runtime_view_layout b = Some dv /\ flat_view dv E.
Proof.
  intros iw params values arguments v b E Valid Attach F Env; unfold gp_param_flat in F.
  destruct (gp_position params v) as [p|] eqn:Pos; [|discriminate].
  destruct (nth_error params p) as [[id ty]|] eqn:Np; [|discriminate].
  rewrite (gp_argument_lookup _ _ _ _ _ Attach Pos) in Env.
  assert (Nt : nth_error (map snd params) p = Some ty) by (rewrite nth_error_map, Np; reflexivity).
  exact (gp_flat_binding iw ty b E (forall2_nth _ _ _ _ _ _ _ _ Valid Nt Env) F).
Qed.

(** The staged entry is the head of [gpp_entriesB]; its slice, at every row [r < Rm] and group column [d < D],
    lies inside the declared extent. *)
Definition gp_copy_extentb (params:list (nat * runtime_type)) (plan:group_pipeline_plan) (Rm:Z) : bool :=
  match gpp_entriesB plan with
  | ez :: _ =>
      match gp_param_flat params (ge_view ez) with
      | Some E => (0 <=? ge_cr ez) && (0 <=? ge_cd ez) && (0 <? ge_sz ez) && (0 <? gpp_D plan) &&
                  (ge_cr ez * (Rm - 1) + ge_cd ez * (gpp_D plan - 1) + ge_sz ez <=? E)
      | None => false end
  | [] => false end.

Theorem gp_copy_extent_sound : forall params plan Rm ez rest, gp_copy_extentb params plan Rm = true ->
  gpp_entriesB plan = ez :: rest ->
  exists E, gp_param_flat params (ge_view ez) = Some E /\
    forall r d t, 0 <= r < Rm -> 0 <= d < gpp_D plan -> 0 <= t < ge_sz ez ->
      0 <= ge_cr ez * r + ge_cd ez * d + t < E.
Proof.
  intros params plan Rm ez rest C Eb; unfold gp_copy_extentb in C; rewrite Eb in C.
  destruct (gp_param_flat params (ge_view ez)) as [E|] eqn:F; [|discriminate].
  repeat rewrite andb_true_iff in C; destruct C as [[[[Cr Cd] Sz] D0] Bound].
  apply Z.leb_le in Cr, Cd, Bound; apply Z.ltb_lt in Sz, D0.
  exists E; split; [reflexivity|].
  intros r d t Hr Hd Ht.
  assert (Mr : ge_cr ez * r <= ge_cr ez * (Rm - 1)) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (Md : ge_cd ez * d <= ge_cd ez * (gpp_D plan - 1)) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (Pr : 0 <= ge_cr ez * r) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Pd : 0 <= ge_cd ez * d) by (apply Z.mul_nonneg_nonneg; lia).
  clear - Mr Md Pr Pd Ht Bound; lia.
Qed.
