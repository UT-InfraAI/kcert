(** * Finite source check, canonical decoded candidate, and exact semantic proof
    for [loop.unroll_and_jam].
    Proves byte-for-byte identical memory and return values for both general
    mode (with cleanup tail loop) and aligned mode (omitting the tail loop),
    targeting register-blocked carried reductions (e.g. GEMM, dot, RMSNorm) and
    read-only void inner loops at arbitrary void-loop nesting depth.

    Checked memory-effect scope ([unroll_and_jam_source_check]):
    - [pre] must consist of read-only primitives ([forallb readonly_primitiveb pre])
      and [inner_body] must be read-only ([readonly_regionb inner_body]); inner
      loops containing [memref.store] are rejected fail-closed because jamming
      interleaves inner-iteration memory effects across outer iterations.
    - Memory writes occur in [post], and every view written in [post] must be
      contract-separated from every view read in [pre] and [inner_body]. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome
  RuntimeBinding RuntimeTypes RuntimeStructured MixedOperands Structured StructuredIR
  StaticStructured RuntimeMemory SequenceAdmission FloatingOps FloatingTransportTotality.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryTotality FiniteMemory
  KernelArguments LaunchContext ThreadStep MemoryFraming.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import
  base.BoundedEnvironment memory.RankOneAccess
  admission.LaunchAdmission admission.IndexQuotientAdmission admission.LoopAdmission
  admission.MappedLoopAdmission admission.ProgramAdmission admission.PreciseContextualAdmission
  contextual.ContextualAdmission contextual.ContextualValueAdmission
  execution.StructuredEquality execution.StructuredFuelMonotonicity
  execution.StructuredBodyCorrespondence
  execution.StructuredBindingFrame execution.OrdinaryLoopResults
  execution.TerminalValueLoopExecution execution.IterationFootprints
  execution.IterationIndependence execution.StoreViewFrame execution.RuntimeResultReadFrames
  readonly.ReadonlyRegion
  rewrite.AdmittedReplacement rewrite.AdmittedLoopContext
  reindex.EquivReplacement reindex.InterchangeFootprint
  tiling.OrderedTileControlPrefix.
From Kcert.Forms.loop_tile_ordered Require Import Eligibility.
From Kcert.Forms.loop_reindex Require Import CoalesceChecked InterchangeChecked.
From Kcert.Forms.loop_unroll_and_jam Require Import Rewrite.
Import ListNotations.
Open Scope Z_scope.

(** * Section 1: List, deduplication, and renaming injectivity lemmas. *)

Lemma uj_index_of_some_in : forall ids x j,
  uj_index_of ids x = Some j -> In x ids /\ (j < List.length ids)%nat.
Proof.
  induction ids as [|y rest IH]; intros x j H; cbn in H; [discriminate|].
  destruct (Nat.eqb x y) eqn:Eq.
  - apply Nat.eqb_eq in Eq; subst y; injection H as <-; split; [left; reflexivity|cbn [List.length]; lia].
  - destruct (uj_index_of rest x) as [j'|] eqn:Hr; [|discriminate].
    injection H as <-; destruct (IH x j' Hr) as [Hin Hlt]; split; [right; exact Hin|cbn [List.length]; lia].
Qed.

Lemma uj_index_of_none_notin : forall ids x,
  uj_index_of ids x = None -> ~In x ids.
Proof.
  induction ids as [|y rest IH]; intros x H Hin; cbn in H, Hin; [contradiction|].
  destruct (Nat.eqb x y) eqn:Eq; [discriminate|].
  destruct (uj_index_of rest x) as [j'|] eqn:Hr; [discriminate|].
  destruct Hin as [->|Hin]; [rewrite Nat.eqb_refl in Eq; discriminate|exact (IH x Hr Hin)].
Qed.

Lemma uj_index_of_in_some : forall ids x,
  In x ids -> exists j, uj_index_of ids x = Some j /\ (j < List.length ids)%nat.
Proof.
  intros ids x Hin; destruct (uj_index_of ids x) as [j|] eqn:E.
  - exists j; split; [reflexivity|exact (proj2 (uj_index_of_some_in _ _ _ E))].
  - exfalso; exact (uj_index_of_none_notin _ _ E Hin).
Qed.

Lemma uj_index_of_inj : forall ids x y j,
  uj_index_of ids x = Some j -> uj_index_of ids y = Some j -> x = y.
Proof.
  induction ids as [|z rest IH]; intros x y j Hx Hy; cbn in Hx, Hy; [discriminate|].
  destruct (Nat.eqb x z) eqn:Ex; destruct (Nat.eqb y z) eqn:Ey.
  - apply Nat.eqb_eq in Ex, Ey; congruence.
  - injection Hx as <-; destruct (uj_index_of rest y); discriminate.
  - injection Hy as <-; destruct (uj_index_of rest x); discriminate.
  - destruct (uj_index_of rest x) as [jx|] eqn:Hrx; [|discriminate].
    destruct (uj_index_of rest y) as [jy|] eqn:Hry; [|discriminate].
    assert (jx = jy) by congruence; subst jy.
    eapply IH; eassumption.
Qed.

Lemma uj_dedup_aux_in : forall seen ids x,
  In x (uj_dedup_aux seen ids) <-> In x ids /\ ~In x seen.
Proof.
  intros seen ids; revert seen; induction ids as [|a rest IH]; intros seen x; cbn.
  - tauto.
  - destruct (existsb (Nat.eqb a) seen) eqn:E.
    + rewrite IH; split; [intros [Hin Hnot]; auto|intros [[->|Hin] Hnot]; [|auto]].
      apply existsb_exists in E as [y [Hys Eq]]; apply Nat.eqb_eq in Eq; subst y; contradiction.
    + cbn; rewrite IH; split.
      * intros [->|[Hin Hnot]].
        -- split; [left; reflexivity|intro Hs].
           assert (Htrue : existsb (Nat.eqb x) seen = true)
             by (apply existsb_exists; exists x; split; [exact Hs|apply Nat.eqb_refl]); congruence.
        -- split; [right; exact Hin|intro Hs; apply Hnot; right; exact Hs].
      * intros [[->|Hin] Hnot]; [left; reflexivity|].
        destruct (Nat.eq_dec a x) as [->|Hneq]; [left; reflexivity|].
        right; split; [exact Hin|intros [->|Hs]; contradiction].
Qed.

Lemma uj_dedup_in : forall ids x, In x (uj_dedup ids) <-> In x ids.
Proof.
  intros ids x; unfold uj_dedup; rewrite uj_dedup_aux_in; cbn; tauto.
Qed.

Lemma uj_option_map_some : forall A B (f : A -> option B) xs ys,
  uj_option_map f xs = Some ys ->
  Forall2 (fun x y => f x = Some y) xs ys.
Proof.
  intros A B f; induction xs as [|x rest IH]; intros ys H; cbn in H.
  - injection H as <-; constructor.
  - destruct (f x) as [y|] eqn:Ey; [|discriminate].
    destruct (uj_option_map f rest) as [zs|] eqn:Ez; [|discriminate].
    injection H as <-; constructor; [exact Ey|exact (IH zs eq_refl)].
Qed.

Lemma uj_Forall2_In_l : forall A B (R : A -> B -> Prop) xs ys x,
  Forall2 R xs ys -> In x xs -> exists y, In y ys /\ R x y.
Proof.
  intros A B R xs ys x Hfa; induction Hfa; intros Hin; cbn in Hin; [contradiction|].
  destruct Hin as [->|Hin].
  - exists y; split; [left; reflexivity|exact H].
  - destruct (IHHfa Hin) as [y0 [Hy0 Hr]]; exists y0; split; [right; exact Hy0|exact Hr].
Qed.

Lemma uj_Forall2_In_r : forall A B (R : A -> B -> Prop) xs ys y,
  Forall2 R xs ys -> In y ys -> exists x, In x xs /\ R x y.
Proof.
  intros A B R xs ys y Hfa; induction Hfa; intros Hin; cbn in Hin; [contradiction|].
  destruct Hin as [->|Hin].
  - exists x; split; [left; reflexivity|exact H].
  - destruct (IHHfa Hin) as [x0 [Hx0 Hr]]; exists x0; split; [right; exact Hx0|exact Hr].
Qed.

Lemma uj_seq_nth_error : forall len start i,
  (i < len)%nat -> nth_error (seq start len) i = Some (start + i)%nat.
Proof.
  induction len as [|len IH]; intros start [|i] Hi; cbn; try lia.
  - f_equal; lia.
  - rewrite IH by lia; f_equal; lia.
Qed.

Lemma uj_nth_error_combine : forall A B (xs : list A) (ys : list B) i a b,
  nth_error xs i = Some a -> nth_error ys i = Some b ->
  nth_error (combine xs ys) i = Some (a, b).
Proof.
  intros A B; induction xs as [|x xs IH]; intros [|y ys] [|i] a b Hx Hy; cbn in *; try discriminate.
  - injection Hx as <-; injection Hy as <-; reflexivity.
  - exact (IH ys i a b Hx Hy).
Qed.

Lemma uj_Forall2_nth_error : forall A B (R : A -> B -> Prop) xs ys i a b,
  Forall2 R xs ys -> nth_error xs i = Some a -> nth_error ys i = Some b -> R a b.
Proof.
  intros A B R xs ys i a b Hfa; revert i; induction Hfa; intros [|i] Hx Hy; cbn in Hx, Hy; try discriminate.
  - injection Hx as <-; injection Hy as <-; exact H.
  - exact (IHHfa i Hx Hy).
Qed.

Lemma uj_outer_rename_local_range : forall base iv locals r id,
  ~In iv locals -> In id locals ->
  (uj_local_base base + r * List.length locals <= uj_outer_rename base iv locals r id <
   uj_local_base base + (r + 1) * List.length locals)%nat.
Proof.
  intros base iv locals r id Hiv Hin.
  unfold uj_outer_rename; destruct (Nat.eqb id iv) eqn:Eq.
  - apply Nat.eqb_eq in Eq; subst id; contradiction.
  - destruct (uj_index_of_in_some locals id Hin) as [j [Hj Hlt]].
    rewrite Hj; lia.
Qed.

Lemma uj_outer_rename_outside : forall base iv locals r id,
  id <> iv -> ~In id locals -> uj_outer_rename base iv locals r id = id.
Proof.
  intros base iv locals r id Hiv Hnot; unfold uj_outer_rename.
  rewrite (proj2 (Nat.eqb_neq _ _) Hiv).
  destruct (uj_index_of locals id) as [j|] eqn:Ej; [|reflexivity].
  exfalso; exact (Hnot (proj1 (uj_index_of_some_in _ _ _ Ej))).
Qed.

Lemma uj_outer_rename_iv : forall base iv locals r,
  uj_outer_rename base iv locals r iv = uj_iv_r_id base r.
Proof.
  intros; unfold uj_outer_rename; rewrite Nat.eqb_refl; reflexivity.
Qed.

Lemma uj_inner_rename_inner_iv : forall base iv inner_iv locals r,
  uj_inner_rename base iv inner_iv locals r inner_iv = uj_k_jam_id base.
Proof.
  intros; unfold uj_inner_rename; rewrite Nat.eqb_refl; reflexivity.
Qed.

Lemma uj_inner_rename_other : forall base iv inner_iv locals r id,
  id <> inner_iv -> uj_inner_rename base iv inner_iv locals r id = uj_outer_rename base iv locals r id.
Proof.
  intros base iv inner_iv locals r id Hneq; unfold uj_inner_rename.
  rewrite (proj2 (Nat.eqb_neq _ _) Hneq); reflexivity.
Qed.

Lemma uj_outer_rename_inj : forall base iv locals u r a b,
  (r < u)%nat -> (u <= 8)%nat ->
  (a < base)%nat -> (b < base)%nat ->
  uj_outer_rename base iv locals r a = uj_outer_rename base iv locals r b -> a = b.
Proof.
  intros base iv locals u r a b Hr Hu Ha Hb Heq.
  unfold uj_outer_rename, uj_iv_r_id, uj_local_base in Heq.
  destruct (Nat.eqb a iv) eqn:Ea; destruct (Nat.eqb b iv) eqn:Eb.
  - apply Nat.eqb_eq in Ea, Eb; congruence.
  - destruct (uj_index_of locals b) as [jb|] eqn:Jb; lia.
  - destruct (uj_index_of locals a) as [ja|] eqn:Ja; lia.
  - destruct (uj_index_of locals a) as [ja|] eqn:Ja;
    destruct (uj_index_of locals b) as [jb|] eqn:Jb; try lia.
    assert (ja = jb) by lia; subst jb; eapply uj_index_of_inj; eassumption.
Qed.

Lemma uj_inner_rename_inj : forall base iv inner_iv locals u r a b,
  (r < u)%nat -> (u <= 8)%nat ->
  (a < base)%nat -> (b < base)%nat ->
  uj_inner_rename base iv inner_iv locals r a = uj_inner_rename base iv inner_iv locals r b -> a = b.
Proof.
  intros base iv inner_iv locals u r a b Hr Hu Ha Hb Heq.
  unfold uj_inner_rename in Heq.
  destruct (Nat.eqb a inner_iv) eqn:Ea; destruct (Nat.eqb b inner_iv) eqn:Eb.
  - apply Nat.eqb_eq in Ea, Eb; congruence.
  - unfold uj_k_jam_id, uj_outer_rename, uj_iv_r_id, uj_local_base in Heq.
    destruct (Nat.eqb b iv); [lia|destruct (uj_index_of locals b); lia].
  - unfold uj_k_jam_id, uj_outer_rename, uj_iv_r_id, uj_local_base in Heq.
    destruct (Nat.eqb a iv); [lia|destruct (uj_index_of locals a); lia].
  - exact (uj_outer_rename_inj base iv locals u r a b Hr Hu Ha Hb Heq).
Qed.

Lemma uj_outer_rename_not_in_other_copy : forall base iv locals u r1 r2 id,
  (r1 < u)%nat -> (u <= 8)%nat -> r1 <> r2 -> (id < base)%nat ->
  ~ (uj_local_base base + r2 * List.length locals <= uj_outer_rename base iv locals r1 id <
     uj_local_base base + (r2 + 1) * List.length locals)%nat.
Proof.
  intros base iv locals u r1 r2 id Hr1 Hu Hneq Hid Hrange.
  unfold uj_outer_rename, uj_iv_r_id, uj_local_base in Hrange.
  destruct (Nat.eqb id iv); [lia|].
  destruct (uj_index_of locals id) as [j|] eqn:Ej; [|lia].
  pose proof (proj2 (uj_index_of_some_in _ _ _ Ej)) as Hj.
  destruct (Nat.lt_total r1 r2) as [Hlt|[->|Hgt]]; [|contradiction|]; nia.
Qed.

Lemma uj_inner_rename_not_in_other_copy : forall base iv inner_iv locals u r1 r2 id,
  (r1 < u)%nat -> (u <= 8)%nat -> r1 <> r2 -> (id < base)%nat ->
  ~ (uj_local_base base + r2 * List.length locals <= uj_inner_rename base iv inner_iv locals r1 id <
     uj_local_base base + (r2 + 1) * List.length locals)%nat.
Proof.
  intros base iv inner_iv locals u r1 r2 id Hr1 Hu Hneq Hid Hrange.
  unfold uj_inner_rename in Hrange.
  destruct (Nat.eqb id inner_iv).
  - unfold uj_k_jam_id, uj_local_base in Hrange; lia.
  - exact (uj_outer_rename_not_in_other_copy base iv locals u r1 r2 id Hr1 Hu Hneq Hid Hrange).
Qed.

Lemma uj_outer_rename_not_k_jam : forall base iv locals u r id,
  (r < u)%nat -> (u <= 8)%nat -> (id < base)%nat ->
  uj_outer_rename base iv locals r id <> uj_k_jam_id base.
Proof.
  intros base iv locals u r id Hr Hu Hid.
  unfold uj_outer_rename, uj_iv_r_id, uj_local_base, uj_k_jam_id.
  destruct (Nat.eqb id iv); [lia|destruct (uj_index_of locals id); lia].
Qed.

(** * Section 2: Structured IR renaming, ID bounds, defined IDs, load views, and splitting. *)

Definition rename_index_operand (rho : nat -> nat) (op : index_operand) : index_operand :=
  match op with
  | StaticIndex z => StaticIndex z
  | DynamicIndex id => DynamicIndex (rho id)
  end.

Fixpoint rename_structured_region (rho : nat -> nat) (r : structured_region) {struct r} : structured_region :=
  match r with
  | RegionEnd kind ids => RegionEnd kind (map rho ids)
  | RegionDo instr next => RegionDo (rename_structured_instruction rho instr) (rename_structured_region rho next)
  end
with rename_structured_instruction (rho : nat -> nat) (i : structured_instruction) {struct i} : structured_instruction :=
  match i with
  | ScalarInstruction res op args => ScalarInstruction (rho res) op (map rho args)
  | LoadInstruction res view indices => LoadInstruction (rho res) (rho view) (map rho indices)
  | StoreInstruction view val indices => StoreInstruction (rho view) (rho val) (map rho indices)
  | DimInstruction res view dim => DimInstruction (rho res) (rho view) (rho dim)
  | CastInstruction res src ty => CastInstruction (rho res) (rho src) ty
  | SubViewInstruction res src os ns ss ty =>
      SubViewInstruction (rho res) (rho src)
        (map (rename_index_operand rho) os)
        (map (rename_index_operand rho) ns)
        (map (rename_index_operand rho) ss) ty
  | GpuIdentityInstruction res op args => GpuIdentityInstruction (rho res) op (map rho args)
  | BarrierInstruction op args => BarrierInstruction op (map rho args)
  | IfInstruction cond results types yes no =>
      IfInstruction (rho cond) (map rho results) types
        (rename_structured_region rho yes) (rename_structured_region rho no)
  | ForInstruction lo hi st ind args init results types body =>
      ForInstruction (rho lo) (rho hi) (rho st) (rho ind)
        (map rho args) (map rho init) (map rho results) types
        (rename_structured_region rho body)
  | FloatingInstruction res op args => FloatingInstruction (rho res) op (map rho args)
  | UnsupportedInstruction name => UnsupportedInstruction name
  end.

Lemma rename_instruction_result_ids : forall rho i,
  instruction_result_ids (rename_structured_instruction rho i) = map rho (instruction_result_ids i).
Proof. intros rho []; reflexivity. Qed.

Definition uj_ids_belowb (base : nat) (ids : list nat) : bool :=
  forallb (fun id => Nat.ltb id base) ids.

Definition uj_index_op_belowb (base : nat) (op : index_operand) : bool :=
  match op with
  | StaticIndex _ => true
  | DynamicIndex id => Nat.ltb id base
  end.

Fixpoint uj_region_ids_belowb (base : nat) (r : structured_region) {struct r} : bool :=
  match r with
  | RegionEnd _ ids => uj_ids_belowb base ids
  | RegionDo instr next => uj_instr_ids_belowb base instr && uj_region_ids_belowb base next
  end
with uj_instr_ids_belowb (base : nat) (i : structured_instruction) {struct i} : bool :=
  match i with
  | ScalarInstruction res _ args => uj_ids_belowb base (res :: args)
  | LoadInstruction res view indices => uj_ids_belowb base (res :: view :: indices)
  | StoreInstruction view val indices => uj_ids_belowb base (view :: val :: indices)
  | DimInstruction res view dim => uj_ids_belowb base [res; view; dim]
  | CastInstruction res src _ => uj_ids_belowb base [res; src]
  | SubViewInstruction res src os ns ss _ =>
      uj_ids_belowb base [res; src] &&
      forallb (uj_index_op_belowb base) os &&
      forallb (uj_index_op_belowb base) ns &&
      forallb (uj_index_op_belowb base) ss
  | GpuIdentityInstruction res _ args => uj_ids_belowb base (res :: args)
  | BarrierInstruction _ args => uj_ids_belowb base args
  | IfInstruction cond results _ yes no =>
      uj_ids_belowb base (cond :: results) &&
      uj_region_ids_belowb base yes && uj_region_ids_belowb base no
  | ForInstruction lo hi st ind args init results _ body =>
      uj_ids_belowb base (lo :: hi :: st :: ind :: args ++ init ++ results) &&
      uj_region_ids_belowb base body
  | FloatingInstruction res _ args => uj_ids_belowb base (res :: args)
  | UnsupportedInstruction _ => true
  end.

Lemma uj_ids_belowb_spec : forall base ids,
  uj_ids_belowb base ids = true <-> Forall (fun id => (id < base)%nat) ids.
Proof.
  intros base ids; unfold uj_ids_belowb; rewrite Forall_forall, forallb_forall.
  split; intros H x Hin; [apply Nat.ltb_lt|apply Nat.ltb_lt]; auto.
Qed.

Fixpoint structured_region_defined_ids (r : structured_region) {struct r} : list nat :=
  match r with
  | RegionEnd _ _ => []
  | RegionDo instr next => structured_instr_defined_ids instr ++ structured_region_defined_ids next
  end
with structured_instr_defined_ids (i : structured_instruction) {struct i} : list nat :=
  match i with
  | ScalarInstruction res _ _ | LoadInstruction res _ _ | DimInstruction res _ _
  | CastInstruction res _ _ | SubViewInstruction res _ _ _ _ _ | GpuIdentityInstruction res _ _
  | FloatingInstruction res _ _ => [res]
  | IfInstruction _ results _ yes no =>
      results ++ structured_region_defined_ids yes ++ structured_region_defined_ids no
  | ForInstruction _ _ _ ind args _ results _ body =>
      results ++ (ind :: args) ++ structured_region_defined_ids body
  | _ => []
  end.

Lemma instr_result_ids_in_defined : forall i id,
  In id (instruction_result_ids i) -> In id (structured_instr_defined_ids i).
Proof.
  intros [] id Hin; cbn in *; try exact Hin; apply in_or_app; left; exact Hin.
Qed.

Fixpoint region_load_views (r : structured_region) {struct r} : list nat :=
  match r with
  | RegionEnd _ _ => []
  | RegionDo instr next => instr_load_views instr ++ region_load_views next
  end
with instr_load_views (i : structured_instruction) {struct i} : list nat :=
  match i with
  | LoadInstruction _ view _ => [view]
  | IfInstruction _ _ _ yes no => region_load_views yes ++ region_load_views no
  | ForInstruction _ _ _ _ _ _ _ _ body => region_load_views body
  | _ => []
  end.

Fixpoint split_struct_at_first_for (body : structured_region)
    : option (list structured_instruction * structured_instruction * structured_region) :=
  match body with
  | RegionDo (ForInstruction lo hi st ind args init res types inner_body) post =>
      Some ([], ForInstruction lo hi st ind args init res types inner_body, post)
  | RegionDo instr rest =>
      if primitive_instruction instr then
        match split_struct_at_first_for rest with
        | Some (pre, inner, post) => Some (instr :: pre, inner, post)
        | None => None
        end
      else None
  | RegionEnd _ _ => None
  end.

Lemma split_struct_at_first_for_sound : forall body pre inner post,
  split_struct_at_first_for body = Some (pre, inner, post) ->
  body = fold_right RegionDo (RegionDo inner post) pre /\
  forallb primitive_instruction pre = true.
Proof.
  induction body as [k ids|instr rest IH]; intros pre inner post H; cbn in H; [discriminate|].
  destruct instr; cbn in H; try discriminate;
    try (injection H as <- <- <-; cbn; split; reflexivity).
  all: destruct (split_struct_at_first_for rest) as [[[pre' inner'] post']|] eqn:Er; [|discriminate];
       injection H as <- <- <-; destruct (IH _ _ _ eq_refl) as [-> Hp]; cbn; split; [reflexivity|exact Hp].
Qed.

Fixpoint split_struct_region (r : structured_region)
    : list structured_instruction * region_exit * list nat :=
  match r with
  | RegionEnd kind ids => ([], kind, ids)
  | RegionDo instr rest =>
      let '(instrs, kind, ids) := split_struct_region rest in
      (instr :: instrs, kind, ids)
  end.

Lemma split_struct_region_eq : forall r instrs kind ids,
  split_struct_region r = (instrs, kind, ids) ->
  r = fold_right RegionDo (RegionEnd kind ids) instrs.
Proof.
  induction r as [k vs|i rest IH]; intros instrs kind ids H; cbn in H.
  - injection H as <- <- <-; reflexivity.
  - destruct (split_struct_region rest) as [[is' k'] ids'] eqn:Er.
    injection H as <- <- <-; cbn; f_equal; exact (IH _ _ _ eq_refl).
Qed.

Lemma region_ids_belowb_fold : forall base instrs tail,
  uj_region_ids_belowb base (fold_right RegionDo tail instrs) =
  forallb (uj_instr_ids_belowb base) instrs && uj_region_ids_belowb base tail.
Proof.
  induction instrs as [|i rest IH]; intros tail; cbn; [reflexivity|].
  rewrite IH, andb_assoc; reflexivity.
Qed.

Lemma region_load_views_fold : forall instrs tail,
  region_load_views (fold_right RegionDo tail instrs) =
  flat_map instr_load_views instrs ++ region_load_views tail.
Proof.
  induction instrs as [|i rest IH]; intros tail; cbn; [reflexivity|].
  rewrite IH, app_assoc; reflexivity.
Qed.

Lemma region_store_views_fold : forall instrs tail,
  region_store_views (fold_right RegionDo tail instrs) =
  flat_map instruction_store_views instrs ++ region_store_views tail.
Proof.
  induction instrs as [|i rest IH]; intros tail; cbn; [reflexivity|].
  rewrite IH, app_assoc; reflexivity.
Qed.

Lemma region_defined_ids_fold : forall instrs tail,
  structured_region_defined_ids (fold_right RegionDo tail instrs) =
  flat_map structured_instr_defined_ids instrs ++ structured_region_defined_ids tail.
Proof.
  induction instrs as [|i rest IH]; intros tail; cbn; [reflexivity|].
  rewrite IH, app_assoc; reflexivity.
Qed.

Lemma readonly_regionb_fold : forall instrs tail,
  readonly_regionb (fold_right RegionDo tail instrs) =
  forallb readonly_instructionb instrs && readonly_regionb tail.
Proof.
  induction instrs as [|i rest IH]; intros tail; cbn; [reflexivity|].
  rewrite IH, andb_assoc.
  destruct i; reflexivity.
Qed.

(** * Section 3: Canonical decoded candidate [unroll_and_jam_runtime_tail]. *)

Definition uj_runtime_constant (id : nat) (value : Z) : structured_instruction :=
  tile_index_constant id value.

Definition uj_runtime_binary (op : index_arithmetic) (id first second : nat) : structured_instruction :=
  ScalarInstruction id (index_arithmetic_operation op) [first; second].

Definition uj_runtime_divui (id first second : nat) : structured_instruction :=
  ScalarInstruction id index_quotient_operation [first; second].

Definition uj_outer_locals (pre : list structured_instruction)
    (inner_args inner_results : list nat)
    (inner_instrs post_instrs : list structured_instruction) : list nat :=
  uj_dedup (
    flat_map structured_instr_defined_ids pre ++
    inner_args ++
    inner_results ++
    flat_map structured_instr_defined_ids inner_instrs ++
    flat_map structured_instr_defined_ids post_instrs).

Definition uj_iv_prefix (base u : nat) : list structured_instruction :=
  uj_runtime_binary IndexProduct (uj_base_i_id base) (uj_io_id base) (uj_cu_id base) ::
  flat_map (fun r =>
    [uj_runtime_constant (uj_c_r_id base r) (Z.of_nat r);
     uj_runtime_binary IndexSum (uj_iv_r_id base r) (uj_base_i_id base) (uj_c_r_id base r)])
    (seq 0 u).

Definition unroll_and_jam_runtime_tail (base u : nat) (aligned : bool)
    (outer_loop : structured_instruction) (following : structured_region)
    : option structured_region :=
  match outer_loop with
  | ForInstruction lo M st iv [] [] [] [] outer_body =>
      match split_struct_at_first_for outer_body with
      | Some (pre, ForInstruction k0 K ks inner_iv inner_args inner_init inner_results inner_types inner_body, post) =>
          match split_struct_region inner_body, split_struct_region post with
          | (inner_instrs, YieldExit, inner_yield_ids), (post_instrs, YieldExit, []) =>
              let locals := uj_outer_locals pre inner_args inner_results inner_instrs post_instrs in
              let rs := seq 0 u in
              let iv_prefix := uj_iv_prefix base u in
              let pre_copies := flat_map (fun r => map (rename_structured_instruction (uj_outer_rename base iv locals r)) pre) rs in
              let inner_copies := flat_map (fun r => map (rename_structured_instruction (uj_inner_rename base iv inner_iv locals r)) inner_instrs) rs in
              let post_copies := flat_map (fun r => map (rename_structured_instruction (uj_outer_rename base iv locals r)) post_instrs) rs in
              let jam_args := flat_map (fun r => map (uj_outer_rename base iv locals r) inner_args) rs in
              let jam_init := flat_map (fun r => map (uj_outer_rename base iv locals r) inner_init) rs in
              let jam_results := flat_map (fun r => map (uj_outer_rename base iv locals r) inner_results) rs in
              let jam_types := flat_map (fun _ => inner_types) rs in
              let jam_yields := flat_map (fun r => map (uj_inner_rename base iv inner_iv locals r) inner_yield_ids) rs in
              let jammed_inner :=
                ForInstruction k0 K ks (uj_k_jam_id base) jam_args jam_init jam_results jam_types
                  (fold_right RegionDo (RegionEnd YieldExit jam_yields) inner_copies) in
              let blocked_body :=
                fold_right RegionDo
                  (RegionDo jammed_inner (fold_right RegionDo (RegionEnd YieldExit []) post_copies))
                  (iv_prefix ++ pre_copies) in
              let blocked_loop :=
                ForInstruction lo (uj_q_id base) st (uj_io_id base) [] [] [] [] blocked_body in
              let c_u_instr := uj_runtime_constant (uj_cu_id base) (Z.of_nat u) in
              let q_instr := uj_runtime_divui (uj_q_id base) M (uj_cu_id base) in
              if aligned then
                Some (RegionDo c_u_instr (RegionDo q_instr (RegionDo blocked_loop following)))
              else
                let tail_lo_instr := uj_runtime_binary IndexProduct (uj_tail_lo_id base) (uj_q_id base) (uj_cu_id base) in
                let tail_loop := ForInstruction (uj_tail_lo_id base) M st iv [] [] [] [] outer_body in
                Some (RegionDo c_u_instr
                       (RegionDo q_instr
                         (RegionDo blocked_loop
                           (RegionDo tail_lo_instr
                             (RegionDo tail_loop following)))))
          | _, _ => None
          end
      | _ => None
      end
  | _ => None
  end.

(** * Section 4: Instruction-list evaluator and algebraic laws. *)

Fixpoint eval_instr_list (fuel : nat) (iw : index_width) (cfg : byte_memory_config)
    (context : thread_execution_context) (instrs : list structured_instruction)
    (env : runtime_environment) (m : byte_memory) {struct instrs}
    : execution_outcome (runtime_environment * byte_memory) :=
  match instrs with
  | [] => Returned (env, m)
  | i :: rest =>
      match fuel with
      | O => Exhausted
      | S fuel' =>
          bind_execution
            (eval_instruction_in_context iw cfg context fuel' (eval_region_in_context fuel' iw cfg context) i env m)
            (fun '(local, m') => eval_instr_list fuel' iw cfg context rest local m')
      end
  end.

Lemma eval_region_fold_iff : forall instrs tail fuel iw cfg context expected types env m vals final,
  check_execution_context iw context = Returned tt ->
  (eval_region_in_context fuel iw cfg context expected types (fold_right RegionDo tail instrs) env m = Returned (vals, final) <->
   exists env_mid m_mid,
     eval_instr_list fuel iw cfg context instrs env m = Returned (env_mid, m_mid) /\
     eval_region_in_context (fuel - List.length instrs)%nat iw cfg context expected types tail env_mid m_mid = Returned (vals, final)).
Proof.
  induction instrs as [|i rest IH]; intros tail fuel iw cfg context expected types env m vals final Hctx.
  - cbn [fold_right eval_instr_list List.length]; rewrite Nat.sub_0_r; split.
    + intros H; exists env, m; split; [reflexivity|exact H].
    + intros [e [m' [He Hr]]]; injection He as <- <-; exact Hr.
  - split.
    + intros H; destruct fuel as [|fuel']; cbn [fold_right eval_region_in_context] in H; rewrite Hctx in H; cbn [bind_execution] in H; [discriminate|].
      destruct (eval_instruction_in_context iw cfg context fuel' (eval_region_in_context fuel' iw cfg context) i env m)
        as [[local m1]|r| |r|r] eqn:Ei; cbn [bind_execution] in H; try discriminate.
      apply (IH tail fuel' iw cfg context expected types local m1 vals final Hctx) in H as [env_mid [m_mid [Hl Hr]]].
      exists env_mid, m_mid; cbn [eval_instr_list List.length]; rewrite Ei; cbn [bind_execution]; split; [exact Hl|exact Hr].
    + intros [env_mid [m_mid [Hl Hr]]]; destruct fuel as [|fuel']; cbn [eval_instr_list] in Hl; [discriminate|].
      destruct (eval_instruction_in_context iw cfg context fuel' (eval_region_in_context fuel' iw cfg context) i env m)
        as [[local m1]|r| |r|r] eqn:Ei; cbn [bind_execution] in Hl; try discriminate.
      cbn [fold_right eval_region_in_context]; rewrite Hctx; cbn [bind_execution]; rewrite Ei; cbn [bind_execution].
      apply (IH tail fuel' iw cfg context expected types local m1 vals final Hctx).
      exists env_mid, m_mid; split; [exact Hl|exact Hr].
Qed.

Lemma eval_instr_list_app : forall xs ys fuel iw cfg context env m env2 m2,
  (eval_instr_list fuel iw cfg context (xs ++ ys) env m = Returned (env2, m2) <->
   exists env1 m1,
     eval_instr_list fuel iw cfg context xs env m = Returned (env1, m1) /\
     eval_instr_list (fuel - List.length xs)%nat iw cfg context ys env1 m1 = Returned (env2, m2)).
Proof.
  induction xs as [|x rest IH]; intros ys fuel iw cfg context env m env2 m2.
  - cbn [app eval_instr_list List.length]; rewrite Nat.sub_0_r; split.
    + intros H; exists env, m; split; [reflexivity|exact H].
    + intros [e1 [m1 [H1 H2]]]; injection H1 as <- <-; exact H2.
  - split.
    + intros H; destruct fuel as [|fuel']; cbn [app eval_instr_list] in H; [discriminate|].
      destruct (eval_instruction_in_context iw cfg context fuel' (eval_region_in_context fuel' iw cfg context) x env m)
        as [[local m1]|r| |r|r] eqn:Ex; cbn [bind_execution] in H; try discriminate.
      apply (IH ys fuel' iw cfg context local m1 env2 m2) in H as [e_mid [m_mid [H1 H2]]].
      exists e_mid, m_mid; cbn [eval_instr_list List.length]; rewrite Ex; cbn [bind_execution]; auto.
    + intros [e_mid [m_mid [H1 H2]]]; destruct fuel as [|fuel']; cbn [eval_instr_list] in H1; [discriminate|].
      destruct (eval_instruction_in_context iw cfg context fuel' (eval_region_in_context fuel' iw cfg context) x env m)
        as [[local m1]|r| |r|r] eqn:Ex; cbn [bind_execution] in H1; try discriminate.
      cbn [app eval_instr_list]; rewrite Ex; cbn [bind_execution].
      apply (IH ys fuel' iw cfg context local m1 env2 m2); exists e_mid, m_mid; auto.
Qed.

Lemma eval_instr_list_unique : forall xs f1 f2 iw cfg context env m e1 m1 e2 m2,
  eval_instr_list f1 iw cfg context xs env m = Returned (e1, m1) ->
  eval_instr_list f2 iw cfg context xs env m = Returned (e2, m2) ->
  e1 = e2 /\ m1 = m2.
Proof.
  induction xs as [|x rest IH]; intros f1 f2 iw cfg context env m e1 m1 e2 m2 H1 H2; cbn in H1, H2.
  - inversion H1; inversion H2; subst; auto.
  - destruct f1 as [|f1]; [discriminate|]; destruct f2 as [|f2]; [discriminate|].
    destruct (eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context) x env m)
      as [[l1 s1]|r| |r|r] eqn:E1; cbn [bind_execution] in H1; try discriminate.
    destruct (eval_instruction_in_context iw cfg context f2 (eval_region_in_context f2 iw cfg context) x env m)
      as [[l2 s2]|r| |r|r] eqn:E2; cbn [bind_execution] in H2; try discriminate.
    destruct (completed_instruction_unique _ _ _ _ _ _ _ _ _ _ _ _ E1 E2) as [<- <-].
    eapply IH; eassumption.
Qed.

Lemma eval_instr_list_preserves_existing : forall xs fuel iw cfg context env m env' m',
  eval_instr_list fuel iw cfg context xs env m = Returned (env', m') ->
  existing_bindings_preserved env env'.
Proof.
  induction xs as [|x rest IH]; intros fuel iw cfg context env m env' m' H; cbn in H.
  - injection H as <- <-; intros id v Hv; exact Hv.
  - destruct fuel as [|fuel']; [discriminate|].
    destruct (eval_instruction_in_context iw cfg context fuel' (eval_region_in_context fuel' iw cfg context) x env m)
      as [[local mid]|r| |r|r] eqn:Ex; cbn [bind_execution] in H; try discriminate.
    intros id v Hv; eapply (IH fuel' iw cfg context local mid env' m' H).
    eapply (structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Ex); exact Hv.
Qed.

Lemma eval_instr_list_outside_results : forall xs fuel iw cfg context env m env' m',
  eval_instr_list fuel iw cfg context xs env m = Returned (env', m') ->
  forall id, ~In id (flat_map instruction_result_ids xs) -> env' id = env id.
Proof.
  induction xs as [|x rest IH]; intros fuel iw cfg context env m env' m' H id Hnot; cbn in H.
  - injection H as <- <-; reflexivity.
  - destruct fuel as [|fuel']; [discriminate|].
    destruct (eval_instruction_in_context iw cfg context fuel' (eval_region_in_context fuel' iw cfg context) x env m)
      as [[local mid]|r| |r|r] eqn:Ex; cbn [bind_execution] in H; try discriminate.
    rewrite (IH fuel' iw cfg context local mid env' m' H id)
      by (intro Hin; apply Hnot; cbn [flat_map]; apply in_or_app; right; exact Hin).
    eapply actual_instruction_outside_results; [exact Ex|].
    intro Hin; apply Hnot; cbn [flat_map]; apply in_or_app; left; exact Hin.
Qed.

Lemma eval_instr_list_readonly_memory : forall xs fuel iw cfg context env m env' m',
  forallb readonly_instructionb xs = true ->
  eval_instr_list fuel iw cfg context xs env m = Returned (env', m') ->
  m' = m.
Proof.
  induction xs as [|x rest IH]; intros fuel iw cfg context env m env' m' Hro H; cbn in Hro, H.
  - injection H as <- <-; reflexivity.
  - apply andb_true_iff in Hro as [Hrx Hrr].
    destruct fuel as [|fuel']; [discriminate|].
    destruct (eval_instruction_in_context iw cfg context fuel' (eval_region_in_context fuel' iw cfg context) x env m)
      as [[local mid]|r| |r|r] eqn:Ex; cbn [bind_execution] in H; try discriminate.
    assert (Hmid : mid = m).
    { eapply readonly_instruction_memory; [exact Hrx| |exact Ex].
      intros; eapply readonly_region_memory; eassumption. }
    subst mid; eapply IH; eassumption.
Qed.

(** * Section 5: Alpha-renaming soundness for [StructuredIR]. *)

Definition env_matches (base : nat) (rho : nat -> nat) (env1 env2 : runtime_environment) : Prop :=
  forall id, (id < base)%nat -> env2 (rho id) = env1 id.

Definition rho_inj_below (base : nat) (rho : nat -> nat) : Prop :=
  forall a b, (a < base)%nat -> (b < base)%nat -> rho a = rho b -> a = b.

Lemma alpha_lookup_scalar : forall base rho env1 env2 id,
  env_matches base rho env1 env2 -> (id < base)%nat ->
  lookup_scalar env2 (rho id) = lookup_scalar env1 id.
Proof. intros base rho env1 env2 id Hm Hid; unfold lookup_scalar; rewrite (Hm id Hid); reflexivity. Qed.

Lemma alpha_lookup_binding : forall base rho env1 env2 id,
  env_matches base rho env1 env2 -> (id < base)%nat ->
  lookup_binding env2 (rho id) = lookup_binding env1 id.
Proof. intros base rho env1 env2 id Hm Hid; unfold lookup_binding; rewrite (Hm id Hid); reflexivity. Qed.

Lemma alpha_lookup_view : forall base rho env1 env2 id,
  env_matches base rho env1 env2 -> (id < base)%nat ->
  lookup_runtime_view env2 (rho id) = lookup_runtime_view env1 id.
Proof. intros base rho env1 env2 id Hm Hid; unfold lookup_runtime_view; rewrite (Hm id Hid); reflexivity. Qed.

Lemma alpha_lookup_scalars : forall base rho env1 env2 ids,
  env_matches base rho env1 env2 -> uj_ids_belowb base ids = true ->
  lookup_scalars env2 (map rho ids) = lookup_scalars env1 ids.
Proof.
  intros base rho env1 env2; induction ids as [|id rest IH]; intros Hm Hids; [reflexivity|].
  cbn in Hids; apply andb_true_iff in Hids as [Hid Hrest]; apply Nat.ltb_lt in Hid.
  cbn [map lookup_scalars]; rewrite (Hm id Hid), (IH Hm Hrest); reflexivity.
Qed.

Lemma alpha_lookup_bindings : forall base rho env1 env2 ids,
  env_matches base rho env1 env2 -> uj_ids_belowb base ids = true ->
  lookup_bindings env2 (map rho ids) = lookup_bindings env1 ids.
Proof.
  intros base rho env1 env2; induction ids as [|id rest IH]; intros Hm Hids; [reflexivity|].
  cbn in Hids; apply andb_true_iff in Hids as [Hid Hrest]; apply Nat.ltb_lt in Hid.
  cbn [map lookup_bindings]; rewrite (Hm id Hid), (IH Hm Hrest); reflexivity.
Qed.

Lemma alpha_resolve_index_operands : forall iw base rho env1 env2 ops,
  env_matches base rho env1 env2 -> forallb (uj_index_op_belowb base) ops = true ->
  resolve_index_operands iw env2 (map (rename_index_operand rho) ops) = resolve_index_operands iw env1 ops.
Proof.
  intros iw base rho env1 env2; induction ops as [|op rest IH]; intros Hm Hops; [reflexivity|].
  cbn in Hops; apply andb_true_iff in Hops as [Hop Hrest].
  cbn [map resolve_index_operands]; rewrite (IH Hm Hrest).
  destruct op as [z|id]; [reflexivity|].
  cbn in Hop; apply Nat.ltb_lt in Hop; cbn [rename_index_operand resolve_index_operand]; rewrite (Hm id Hop); reflexivity.
Qed.

Lemma alpha_bind_fresh : forall base rho env1 env2 id v local1,
  rho_inj_below base rho -> env_matches base rho env1 env2 -> (id < base)%nat ->
  bind_fresh env1 id v = Returned local1 ->
  exists local2, bind_fresh env2 (rho id) v = Returned local2 /\ env_matches base rho local1 local2.
Proof.
  intros base rho env1 env2 id v local1 Hinj Hm Hid Hbind.
  unfold bind_fresh in Hbind; destruct (env1 id) eqn:E1; [discriminate|].
  injection Hbind as <-.
  exists (fun other => if Nat.eqb other (rho id) then Some v else env2 other); split.
  - unfold bind_fresh; rewrite (Hm id Hid), E1; reflexivity.
  - intros other Hother; destruct (Nat.eqb other id) eqn:Eeq.
    + apply Nat.eqb_eq in Eeq; subst other; rewrite Nat.eqb_refl; reflexivity.
    + destruct (Nat.eqb (rho other) (rho id)) eqn:Er.
      * apply Nat.eqb_eq in Er; pose proof (Hinj other id Hother Hid Er) as ->; rewrite Nat.eqb_refl in Eeq; discriminate.
      * exact (Hm other Hother).
Qed.

Lemma alpha_bind_runtime_values : forall base rho ids env1 env2 vs local1,
  rho_inj_below base rho -> env_matches base rho env1 env2 -> uj_ids_belowb base ids = true ->
  bind_runtime_values env1 ids vs = Returned local1 ->
  exists local2, bind_runtime_values env2 (map rho ids) vs = Returned local2 /\ env_matches base rho local1 local2.
Proof.
  intros base rho; induction ids as [|id rest IH]; intros env1 env2 [|v vs] local1 Hinj Hm Hids Hbind;
    cbn in Hbind; try discriminate.
  - injection Hbind as <-; exists env2; auto.
  - cbn in Hids; apply andb_true_iff in Hids as [Hid Hrest]; apply Nat.ltb_lt in Hid.
    destruct (bind_fresh env1 id v) as [mid1|r| |r|r] eqn:Ef; cbn [bind_execution] in Hbind; try discriminate.
    destruct (alpha_bind_fresh _ _ _ _ _ _ _ Hinj Hm Hid Ef) as [mid2 [Ef2 Hm2]].
    destruct (IH mid1 mid2 vs local1 Hinj Hm2 Hrest Hbind) as [local2 [Hr2 Hmr]].
    exists local2; cbn [map bind_runtime_values]; rewrite Ef2; cbn [bind_execution]; auto.
Qed.

Lemma uj_ids_belowb_app : forall base a b,
  uj_ids_belowb base (a ++ b) = uj_ids_belowb base a && uj_ids_belowb base b.
Proof. intros base a b; unfold uj_ids_belowb; apply forallb_app. Qed.

Lemma alpha_eval_instruction_step : forall fuel iw cfg context base rho
  (run1 run2 : region_runner),
  check_execution_context iw context = Returned tt ->
  rho_inj_below base rho ->
  (forall expected types r env1 env2 m vals final,
     env_matches base rho env1 env2 -> uj_region_ids_belowb base r = true ->
     run1 expected types r env1 m = Returned (vals, final) ->
     run2 expected types (rename_structured_region rho r) env2 m = Returned (vals, final)) ->
  forall i env1 env2 m local1 final,
    env_matches base rho env1 env2 -> uj_instr_ids_belowb base i = true ->
    eval_instruction_in_context iw cfg context fuel run1 i env1 m = Returned (local1, final) ->
    exists local2,
      eval_instruction_in_context iw cfg context fuel run2 (rename_structured_instruction rho i) env2 m = Returned (local2, final) /\
      env_matches base rho local1 local2.
Proof.
  intros fuel iw cfg context base rho run1 run2 Hctx Hinj Hrun i env1 env2 m local1 final Hm Hids E.
  destruct i; unfold eval_instruction_in_context in E |- *; rewrite Hctx in E |- *; cbn [bind_execution] in E |- *.
  - cbn [uj_instr_ids_belowb uj_ids_belowb forallb] in Hids; apply andb_true_iff in Hids as [Hr Ha]; apply Nat.ltb_lt in Hr.
    cbn [rename_structured_instruction]; rewrite (alpha_lookup_scalars _ _ _ _ _ Hm Ha).
    destruct (lookup_scalars env1 operands) as [args|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_scalar iw operation args) as [v|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env1 result (ScalarBinding v)) as [l1|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
    injection E as <- <-; destruct (alpha_bind_fresh _ _ _ _ _ _ _ Hinj Hm Hr Eb) as [l2 [Eb2 Hm2]].
    rewrite Eb2; cbn [bind_execution]; exists l2; auto.
  - cbn [uj_instr_ids_belowb uj_ids_belowb forallb] in Hids; repeat rewrite andb_true_iff in Hids;
      destruct Hids as [Hr [Hv Ha]]; apply Nat.ltb_lt in Hr, Hv.
    cbn [rename_structured_instruction]; rewrite (alpha_lookup_view _ _ _ _ _ Hm Hv), (alpha_lookup_scalars _ _ _ _ _ Hm Ha).
    destruct (lookup_runtime_view env1 view) as [d|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalars env1 indices) as [args|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_runtime_memref_load iw cfg (execution_access_context context) m d args) as [v|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env1 result v) as [l1|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
    injection E as <- <-; destruct (alpha_bind_fresh _ _ _ _ _ _ _ Hinj Hm Hr Eb) as [l2 [Eb2 Hm2]].
    rewrite Eb2; cbn [bind_execution]; exists l2; auto.
  - cbn [uj_instr_ids_belowb uj_ids_belowb forallb] in Hids; repeat rewrite andb_true_iff in Hids;
      destruct Hids as [Hv [Hval Ha]]; apply Nat.ltb_lt in Hv, Hval.
    cbn [rename_structured_instruction]; rewrite (alpha_lookup_view _ _ _ _ _ Hm Hv), (alpha_lookup_binding _ _ _ _ _ Hm Hval), (alpha_lookup_scalars _ _ _ _ _ Hm Ha).
    destruct (lookup_runtime_view env1 view) as [d|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_binding env1 value) as [v|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalars env1 indices) as [args|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_runtime_memref_store iw cfg (execution_access_context context) m d args v) as [m'|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    injection E as <- <-; exists env2; auto.
  - cbn [uj_instr_ids_belowb uj_ids_belowb forallb] in Hids; repeat rewrite andb_true_iff in Hids;
      destruct Hids as [Hr [Hv [Hd _]]]; apply Nat.ltb_lt in Hr, Hv, Hd.
    cbn [rename_structured_instruction]; rewrite (alpha_lookup_view _ _ _ _ _ Hm Hv), (alpha_lookup_scalar _ _ _ _ _ Hm Hd).
    destruct (lookup_runtime_view env1 view) as [d|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalar env1 dimension) as [dim|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_runtime_memref_dim iw d dim) as [v|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env1 result (ScalarBinding v)) as [l1|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
    injection E as <- <-; destruct (alpha_bind_fresh _ _ _ _ _ _ _ Hinj Hm Hr Eb) as [l2 [Eb2 Hm2]].
    rewrite Eb2; cbn [bind_execution]; exists l2; auto.
  - cbn [uj_instr_ids_belowb uj_ids_belowb forallb] in Hids; repeat rewrite andb_true_iff in Hids;
      destruct Hids as [Hr [Hs _]]; apply Nat.ltb_lt in Hr, Hs.
    cbn [rename_structured_instruction]; unfold bind_binding_result, eval_runtime_view_cast in E |- *.
    rewrite (alpha_lookup_view _ _ _ _ _ Hm Hs).
    destruct (lookup_runtime_view env1 source) as [b|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_runtime_memref_cast iw b ty) as [b'|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env1 result b') as [l1|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
    injection E as <- <-; destruct (alpha_bind_fresh _ _ _ _ _ _ _ Hinj Hm Hr Eb) as [l2 [Eb2 Hm2]].
    rewrite Eb2; cbn [bind_execution]; exists l2; auto.
  - cbn [uj_instr_ids_belowb] in Hids; repeat rewrite andb_true_iff in Hids;
      destruct Hids as [[[Hids Ho] Hn] Hs].
    cbn [uj_ids_belowb forallb] in Hids; repeat rewrite andb_true_iff in Hids;
      destruct Hids as [Hr [Hsrc _]]; apply Nat.ltb_lt in Hr, Hsrc.
    cbn [rename_structured_instruction]; unfold bind_binding_result, eval_runtime_view_subview in E |- *.
    rewrite (alpha_lookup_view _ _ _ _ _ Hm Hsrc),
            (alpha_resolve_index_operands _ _ _ _ _ _ Hm Ho),
            (alpha_resolve_index_operands _ _ _ _ _ _ Hm Hn),
            (alpha_resolve_index_operands _ _ _ _ _ _ Hm Hs).
    destruct (lookup_runtime_view env1 source) as [b|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (resolve_index_operands iw env1 offsets) as [os|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (resolve_index_operands iw env1 sizes) as [ns|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (resolve_index_operands iw env1 steps) as [ss|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_runtime_memref_subview iw b os ns ss ty) as [b'|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env1 result b') as [l1|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
    injection E as <- <-; destruct (alpha_bind_fresh _ _ _ _ _ _ _ Hinj Hm Hr Eb) as [l2 [Eb2 Hm2]].
    rewrite Eb2; cbn [bind_execution]; exists l2; auto.
  - cbn [uj_instr_ids_belowb uj_ids_belowb forallb] in Hids; apply andb_true_iff in Hids as [Hr Ha]; apply Nat.ltb_lt in Hr.
    cbn [rename_structured_instruction]; destruct context as [|l c]; [discriminate|].
    rewrite (alpha_lookup_scalars _ _ _ _ _ Hm Ha).
    destruct (lookup_scalars env1 operands) as [args|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_gpu_identity iw l c operation args) as [v|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env1 result (ScalarBinding v)) as [l1|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
    injection E as <- <-; destruct (alpha_bind_fresh _ _ _ _ _ _ _ Hinj Hm Hr Eb) as [l2 [Eb2 Hm2]].
    rewrite Eb2; cbn [bind_execution]; exists l2; auto.
  - discriminate.
  - cbn [uj_instr_ids_belowb] in Hids; repeat rewrite andb_true_iff in Hids;
      destruct Hids as [[Hids Hyes] Hno].
    cbn [uj_ids_belowb forallb] in Hids; apply andb_true_iff in Hids as [Hcond Hres]; apply Nat.ltb_lt in Hcond.
    cbn [rename_structured_instruction]; rewrite (alpha_lookup_scalar _ _ _ _ _ Hm Hcond).
    destruct (lookup_scalar env1 condition) as [v|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    unfold bind_instruction_results, eval_runtime_if, eval_typed_if in E |- *.
    destruct (scalar_arguments_check iw [Integer W1] [v]); [|discriminate].
    destruct v as [ty bits|ty]; [|discriminate].
    destruct (bits =? 0)%Z; unfold check_typed_region_result in E |- *.
    + destruct (run1 YieldExit types no env1 m) as [[vs m']|r| |r|r] eqn:Eno; cbn [bind_execution] in E; try discriminate.
      rewrite (Hrun _ _ _ _ _ _ _ _ Hm Hno Eno); cbn [bind_execution].
      destruct (runtime_arguments_check iw types vs); cbn [bind_execution] in E |- *; [|discriminate].
      destruct (bind_runtime_values env1 results vs) as [l1|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
      injection E as <- <-; destruct (alpha_bind_runtime_values _ _ _ _ _ _ _ Hinj Hm Hres Eb) as [l2 [Eb2 Hm2]].
      rewrite Eb2; cbn [bind_execution]; exists l2; auto.
    + destruct (run1 YieldExit types yes env1 m) as [[vs m']|r| |r|r] eqn:Eyes; cbn [bind_execution] in E; try discriminate.
      rewrite (Hrun _ _ _ _ _ _ _ _ Hm Hyes Eyes); cbn [bind_execution].
      destruct (runtime_arguments_check iw types vs); cbn [bind_execution] in E |- *; [|discriminate].
      destruct (bind_runtime_values env1 results vs) as [l1|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
      injection E as <- <-; destruct (alpha_bind_runtime_values _ _ _ _ _ _ _ Hinj Hm Hres Eb) as [l2 [Eb2 Hm2]].
      rewrite Eb2; cbn [bind_execution]; exists l2; auto.
  - cbn [uj_instr_ids_belowb] in Hids; apply andb_true_iff in Hids as [Hids Hbody].
    cbn [uj_ids_belowb forallb] in Hids; repeat rewrite andb_true_iff in Hids;
      destruct Hids as [Hlo [Hhi [Hst [Hind Hlists]]]]; apply Nat.ltb_lt in Hlo, Hhi, Hst, Hind.
    change (uj_ids_belowb base (arguments ++ initial ++ results) = true) in Hlists.
    rewrite !uj_ids_belowb_app, !andb_true_iff in Hlists; destruct Hlists as [Hargs [Hinit Hres]].
    cbn [rename_structured_instruction].
    rewrite (alpha_lookup_scalar _ _ _ _ _ Hm Hlo), (alpha_lookup_scalar _ _ _ _ _ Hm Hhi),
            (alpha_lookup_scalar _ _ _ _ _ Hm Hst), (alpha_lookup_bindings _ _ _ _ _ Hm Hinit).
    destruct (lookup_scalar env1 lower) as [lo|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalar env1 upper) as [hi|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalar env1 step) as [delta|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_bindings env1 initial) as [vals|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    rewrite !length_map.
    destruct (Nat.eqb (List.length arguments) (List.length types) && Nat.eqb (List.length results) (List.length types)); [|discriminate].
    unfold bind_instruction_results in E |- *.
    match type of E with
    | context [eval_runtime_for fuel iw types ?b1 lo hi delta vals m] =>
        destruct (eval_runtime_for fuel iw types b1 lo hi delta vals m) as [[out state]|r| |r|r] eqn:Efor;
        cbn [bind_execution] in E; try discriminate
    end.
    assert (Hfor2 : eval_runtime_for fuel iw types
      (fun iv carried cur =>
        bind_execution (bind_runtime_values env2 (rho induction :: map rho arguments) (ScalarBinding (make_bits iw Index iv) :: carried))
          (fun local => run2 YieldExit types (rename_structured_region rho body) local cur))
      lo hi delta vals m = Returned (out, state)).
    { refine (proj1 (eval_runtime_for_transport fuel iw types _ _ (fun _ => True) lo hi delta vals m out state _ I Efor)).
      intros iv carried cur next st_m _ Ebody; cbn beta in Ebody |- *.
      destruct (bind_runtime_values env1 (induction :: arguments) (ScalarBinding (make_bits iw Index iv) :: carried))
        as [benv1|r| |r|r] eqn:Eb; cbn [bind_execution] in Ebody; try discriminate.
      assert (Hia : uj_ids_belowb base (induction :: arguments) = true).
      { unfold uj_ids_belowb in Hargs |- *; cbn [forallb]; rewrite (proj2 (Nat.ltb_lt _ _) Hind); exact Hargs. }
      destruct (alpha_bind_runtime_values _ _ _ _ _ _ _ Hinj Hm Hia Eb) as [benv2 [Eb2 Hm2]].
      cbn [map] in Eb2; rewrite Eb2; cbn [bind_execution].
      split; [eapply Hrun; eassumption|exact I]. }
    rewrite Hfor2; cbn [bind_execution].
    destruct (bind_runtime_values env1 results out) as [l1|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
    injection E as <- <-; destruct (alpha_bind_runtime_values _ _ _ _ _ _ _ Hinj Hm Hres Eb) as [l2 [Eb2 Hm2]].
    rewrite Eb2; cbn [bind_execution]; exists l2; auto.
  - cbn [uj_instr_ids_belowb uj_ids_belowb forallb] in Hids; apply andb_true_iff in Hids as [Hr Ha]; apply Nat.ltb_lt in Hr.
    cbn [rename_structured_instruction]; rewrite (alpha_lookup_bindings _ _ _ _ _ Hm Ha).
    destruct (lookup_bindings env1 operands) as [args|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_floating_in (config_hardware cfg) iw operation args) as [v|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env1 result v) as [l1|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
    injection E as <- <-; destruct (alpha_bind_fresh _ _ _ _ _ _ _ Hinj Hm Hr Eb) as [l2 [Eb2 Hm2]].
    rewrite Eb2; cbn [bind_execution]; exists l2; auto.
  - discriminate.
Qed.

Theorem alpha_eval_region : forall fuel iw cfg context base rho expected types r env1 env2 m vals final,
  check_execution_context iw context = Returned tt ->
  rho_inj_below base rho ->
  env_matches base rho env1 env2 ->
  uj_region_ids_belowb base r = true ->
  eval_region_in_context fuel iw cfg context expected types r env1 m = Returned (vals, final) ->
  eval_region_in_context fuel iw cfg context expected types (rename_structured_region rho r) env2 m = Returned (vals, final).
Proof.
  induction fuel as [|fuel IH]; intros iw cfg context base rho expected types r env1 env2 m vals final Hctx Hinj Hm Hids E;
    cbn [eval_region_in_context] in E |- *; rewrite Hctx in E |- *; cbn [bind_execution] in E |- *; [discriminate|].
  destruct r as [kind ids|instr next]; cbn [rename_structured_region uj_region_ids_belowb] in Hids |- *.
  - rewrite (alpha_lookup_bindings _ _ _ _ _ Hm Hids); exact E.
  - apply andb_true_iff in Hids as [Hi Hn].
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instr env1 m)
      as [[l1 m1]|r| |r|r] eqn:Ei; cbn [bind_execution] in E; try discriminate.
    destruct (alpha_eval_instruction_step fuel iw cfg context base rho
      (eval_region_in_context fuel iw cfg context) (eval_region_in_context fuel iw cfg context)
      Hctx Hinj (fun e ts rg e1 e2 mm vs fm => IH iw cfg context base rho e ts rg e1 e2 mm vs fm Hctx Hinj)
      instr env1 env2 m l1 m1 Hm Hi Ei) as [l2 [Ei2 Hm2]].
    rewrite Ei2; cbn [bind_execution]; eapply IH; eassumption.
Qed.

Theorem alpha_eval_instruction : forall fuel iw cfg context base rho i env1 env2 m local1 final,
  check_execution_context iw context = Returned tt ->
  rho_inj_below base rho ->
  env_matches base rho env1 env2 ->
  uj_instr_ids_belowb base i = true ->
  eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) i env1 m = Returned (local1, final) ->
  exists local2,
    eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      (rename_structured_instruction rho i) env2 m = Returned (local2, final) /\
    env_matches base rho local1 local2.
Proof.
  intros fuel iw cfg context base rho i env1 env2 m local1 final Hctx Hinj Hm Hids E.
  eapply alpha_eval_instruction_step; try eassumption.
  intros; eapply alpha_eval_region; eassumption.
Qed.

Theorem alpha_eval_instr_list : forall xs fuel iw cfg context base rho env1 env2 m env1' m',
  check_execution_context iw context = Returned tt ->
  rho_inj_below base rho ->
  env_matches base rho env1 env2 ->
  forallb (uj_instr_ids_belowb base) xs = true ->
  eval_instr_list fuel iw cfg context xs env1 m = Returned (env1', m') ->
  exists env2',
    eval_instr_list fuel iw cfg context (map (rename_structured_instruction rho) xs) env2 m = Returned (env2', m') /\
    env_matches base rho env1' env2'.
Proof.
  induction xs as [|x rest IH]; intros fuel iw cfg context base rho env1 env2 m env1' m' Hctx Hinj Hm Hids E; cbn in Hids, E.
  - injection E as <- <-; exists env2; auto.
  - apply andb_true_iff in Hids as [Hx Hr].
    destruct fuel as [|fuel']; [discriminate|].
    destruct (eval_instruction_in_context iw cfg context fuel' (eval_region_in_context fuel' iw cfg context) x env1 m)
      as [[l1 m1]|r| |r|r] eqn:Ex; cbn [bind_execution] in E; try discriminate.
    destruct (alpha_eval_instruction fuel' iw cfg context base rho x env1 env2 m l1 m1 Hctx Hinj Hm Hx Ex) as [l2 [Ex2 Hm2]].
    destruct (IH fuel' iw cfg context base rho l1 l2 m1 env1' m' Hctx Hinj Hm2 Hr E) as [env2' [Er2 Hmr]].
    exists env2'; cbn [map eval_instr_list]; rewrite Ex2; cbn [bind_execution]; auto.
Qed.

Lemma rename_index_operand_id : forall op, rename_index_operand (fun x => x) op = op.
Proof. intros [z|id]; reflexivity. Qed.

Lemma rename_structured_id :
  (forall r, rename_structured_region (fun x => x) r = r) /\
  (forall i, rename_structured_instruction (fun x => x) i = i).
Proof.
  apply structured_static_ind; intros; cbn; try rewrite !map_id;
    repeat match goal with
    | H : rename_structured_region _ _ = _ |- _ => rewrite H
    | H : rename_structured_instruction _ _ = _ |- _ => rewrite H
    end; try reflexivity.
  rewrite !(map_ext (rename_index_operand (fun x => x)) (fun x => x) rename_index_operand_id), !map_id.
  reflexivity.
Qed.

Lemma agree_below_eval_region : forall fuel iw cfg context base expected types r env1 env2 m vals final,
  check_execution_context iw context = Returned tt ->
  environments_agree_below base env1 env2 ->
  uj_region_ids_belowb base r = true ->
  eval_region_in_context fuel iw cfg context expected types r env1 m = Returned (vals, final) ->
  eval_region_in_context fuel iw cfg context expected types r env2 m = Returned (vals, final).
Proof.
  intros fuel iw cfg context base expected types r env1 env2 m vals final Hctx Hagree Hids E.
  rewrite <- (proj1 rename_structured_id r).
  eapply alpha_eval_region; [exact Hctx|intros a b _ _ H; exact H| |exact Hids|exact E].
  intros id Hid; symmetry; exact (Hagree id Hid).
Qed.

(** * Section 6: Readonly memory independence and parameter-view separation. *)

Definition load_views_bound (env : runtime_environment) (views : list nat) (read_alloc : nat -> Prop) : Prop :=
  forall v, In v views -> exists b d, env v = Some b /\ runtime_view_layout b = Some d /\ read_alloc (view_allocation d).

Lemma load_views_bound_keep : forall env env' views read_alloc,
  load_views_bound env views read_alloc -> existing_bindings_preserved env env' ->
  load_views_bound env' views read_alloc.
Proof.
  intros env env' views read_alloc Hb Hkeep v Hv.
  destruct (Hb v Hv) as [b [d [Ev [Hl Ha]]]]; exists b, d; auto.
Qed.

Lemma load_views_bound_app : forall env xs ys read_alloc,
  load_views_bound env (xs ++ ys) read_alloc ->
  load_views_bound env xs read_alloc /\ load_views_bound env ys read_alloc.
Proof.
  intros env xs ys read_alloc Hb; split; intros v Hv; apply Hb, in_or_app; auto.
Qed.

Lemma eval_runtime_memref_load_same_alloc : forall iw cfg ctx m1 m2 b d args,
  runtime_view_layout b = Some d ->
  m1 (view_allocation d) = m2 (view_allocation d) ->
  eval_runtime_memref_load iw cfg ctx m1 b args = eval_runtime_memref_load iw cfg ctx m2 b args.
Proof.
  intros iw cfg ctx m1 m2 b d args Hlay Hsame.
  rewrite !runtime_load_erasure_equation; destruct (runtime_view_check b); [|reflexivity].
  rewrite Hlay; unfold eval_memref_load, admit_descriptor, eval_byte_load; rewrite Hsame; reflexivity.
Qed.

Lemma readonly_instr_mem_indep_step : forall fuel iw cfg context read_alloc m1 m2 (run : region_runner),
  (forall a, read_alloc a -> m1 a = m2 a) ->
  (forall expected types r env vals final,
     readonly_regionb r = true -> load_views_bound env (region_load_views r) read_alloc ->
     run expected types r env m1 = Returned (vals, final) ->
     final = m1 /\ run expected types r env m2 = Returned (vals, m2)) ->
  forall i env local final,
    readonly_instructionb i = true -> load_views_bound env (instr_load_views i) read_alloc ->
    eval_instruction_in_context iw cfg context fuel run i env m1 = Returned (local, final) ->
    final = m1 /\ eval_instruction_in_context iw cfg context fuel run i env m2 = Returned (local, m2).
Proof.
  intros fuel iw cfg context read_alloc m1 m2 run Hmem Hrun i env local final Hro Hviews E.
  destruct i; cbn [readonly_instructionb readonly_primitiveb instr_load_views] in Hro, Hviews; try discriminate;
    unfold eval_instruction_in_context in E |- *;
    destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
  - destruct (lookup_scalars env operands) as [args|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_scalar iw operation args) as [v|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env result (ScalarBinding v)) as [l|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    injection E as <- <-; auto.
  - destruct (Hviews view (or_introl eq_refl)) as [b [d [Eb [Hlay Hra]]]].
    assert (Hlook : lookup_runtime_view env view = Returned b).
    { unfold lookup_runtime_view; rewrite Eb; destruct b; cbn in Hlay; try discriminate; reflexivity. }
    rewrite Hlook in E |- *; cbn [bind_execution] in E |- *.
    destruct (lookup_scalars env indices) as [args|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    rewrite <- (eval_runtime_memref_load_same_alloc _ _ _ m1 m2 b d args Hlay (Hmem _ Hra)).
    destruct (eval_runtime_memref_load iw cfg (execution_access_context context) m1 b args) as [v|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env result v) as [l|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    injection E as <- <-; auto.
  - destruct (lookup_runtime_view env view) as [d|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalar env dimension) as [dim|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_runtime_memref_dim iw d dim) as [v|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env result (ScalarBinding v)) as [l|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    injection E as <- <-; auto.
  - exact (bind_binding_result_transport _ _ _ m1 m2 _ _ E).
  - exact (bind_binding_result_transport _ _ _ m1 m2 _ _ E).
  - destruct context as [|l c]; [discriminate|].
    destruct (lookup_scalars env operands) as [args|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_gpu_identity iw l c operation args) as [v|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env result (ScalarBinding v)) as [l'|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    injection E as <- <-; auto.
  - apply andb_true_iff in Hro as [Hyes Hno]; apply load_views_bound_app in Hviews as [Hvyes Hvno].
    destruct (lookup_scalar env condition) as [v|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    unfold bind_instruction_results, eval_runtime_if, eval_typed_if in E |- *.
    destruct (scalar_arguments_check iw [Integer W1] [v]); [|discriminate].
    destruct v as [ty bits|ty]; [|discriminate].
    destruct (bits =? 0)%Z; unfold check_typed_region_result in E |- *.
    + destruct (run YieldExit types no env m1) as [[vs m']|r| |r|r] eqn:Er; cbn [bind_execution] in E; try discriminate.
      destruct (Hrun _ _ _ _ _ _ Hno Hvno Er) as [-> Er2]; rewrite Er2; cbn [bind_execution].
      destruct (runtime_arguments_check iw types vs); cbn [bind_execution] in E |- *; [|discriminate].
      destruct (bind_runtime_values env results vs) as [l|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
      injection E as <- <-; auto.
    + destruct (run YieldExit types yes env m1) as [[vs m']|r| |r|r] eqn:Er; cbn [bind_execution] in E; try discriminate.
      destruct (Hrun _ _ _ _ _ _ Hyes Hvyes Er) as [-> Er2]; rewrite Er2; cbn [bind_execution].
      destruct (runtime_arguments_check iw types vs); cbn [bind_execution] in E |- *; [|discriminate].
      destruct (bind_runtime_values env results vs) as [l|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
      injection E as <- <-; auto.
  - destruct (lookup_scalar env lower) as [lo|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalar env upper) as [hi|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalar env step) as [delta|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_bindings env initial) as [vals|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (Nat.eqb (List.length arguments) (List.length types) && Nat.eqb (List.length results) (List.length types)); [|discriminate].
    unfold bind_instruction_results, eval_runtime_for, eval_typed_for in E |- *.
    destruct (scalar_arguments_check iw [Index; Index; Index] [lo; hi; delta] && runtime_arguments_check iw types vals); [|discriminate].
    destruct lo, hi, delta; try discriminate.
    destruct (0 <? signed_bits iw Index bits1)%Z; [|discriminate].
    set (bdy := fun iv carried cur =>
      bind_execution (bind_runtime_values env (induction :: arguments) (ScalarBinding (make_bits iw Index iv) :: carried))
        (fun local0 => run YieldExit types body local0 cur)).
    assert (Hloop : forall f loz hiz stz vs out st_m,
      run_typed_for f iw (runtime_arguments_check iw types) bdy loz hiz stz vs m1 = Returned (out, st_m) ->
      st_m = m1 /\ run_typed_for f iw (runtime_arguments_check iw types) bdy loz hiz stz vs m2 = Returned (out, m2)).
    { induction f as [|f IHf]; intros loz hiz stz vs out st_m Hf; cbn [run_typed_for] in Hf |- *;
        destruct (loz <? hiz)%Z; try discriminate; [inversion Hf; auto| |inversion Hf; auto].
      destruct (signed_index_rangeb iw (loz + stz)); [|discriminate].
      unfold check_typed_region_result in Hf |- *; unfold bdy in Hf |- *.
      destruct (bind_runtime_values env (induction :: arguments) (ScalarBinding (make_bits iw Index loz) :: vs))
        as [benv|r| |r|r] eqn:Eb; cbn [bind_execution] in Hf |- *; try discriminate.
      destruct (run YieldExit types body benv m1) as [[nv nm]|r| |r|r] eqn:Er; cbn [bind_execution] in Hf; try discriminate.
      assert (Hvb : load_views_bound benv (region_load_views body) read_alloc)
        by (eapply load_views_bound_keep; [exact Hviews|eapply bind_runtime_values_preserves_existing; exact Eb]).
      destruct (Hrun _ _ _ _ _ _ Hro Hvb Er) as [-> Er2]; rewrite Er2; cbn [bind_execution].
      destruct (runtime_arguments_check iw types nv); cbn [bind_execution] in Hf |- *; [|discriminate].
      exact (IHf _ _ _ _ _ _ Hf). }
    change (bind_execution (run_typed_for fuel iw (runtime_arguments_check iw types) bdy
      (signed_bits iw Index bits) (signed_bits iw Index bits0) (signed_bits iw Index bits1) vals m1)
      (fun '(values, memory) => bind_execution (bind_runtime_values env results values) (fun next => Returned (next, memory))) = Returned (local, final)) in E.
    destruct (run_typed_for fuel iw (runtime_arguments_check iw types) bdy
      (signed_bits iw Index bits) (signed_bits iw Index bits0) (signed_bits iw Index bits1) vals m1)
      as [[out st_m]|r| |r|r] eqn:Er; cbn [bind_execution] in E; try discriminate.
    destruct (Hloop _ _ _ _ _ _ _ Er) as [-> Er2].
    destruct (bind_runtime_values env results out) as [l|r| |r|r] eqn:Ebr; cbn [bind_execution] in E; try discriminate.
    injection E as <- <-; split; [reflexivity|].
    change (bind_execution (run_typed_for fuel iw (runtime_arguments_check iw types) bdy
      (signed_bits iw Index bits) (signed_bits iw Index bits0) (signed_bits iw Index bits1) vals m2)
      (fun '(values, memory) => bind_execution (bind_runtime_values env results values) (fun next => Returned (next, memory))) = Returned (l, m2)).
    rewrite Er2; cbn [bind_execution]; rewrite Ebr; reflexivity.
  - destruct (lookup_bindings env operands) as [args|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_floating_in (config_hardware cfg) iw operation args) as [v|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env result v) as [l|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    injection E as <- <-; auto.
Qed.

Theorem readonly_region_mem_indep : forall fuel iw cfg context read_alloc m1 m2 expected types r env vals final,
  (forall a, read_alloc a -> m1 a = m2 a) ->
  readonly_regionb r = true ->
  load_views_bound env (region_load_views r) read_alloc ->
  eval_region_in_context fuel iw cfg context expected types r env m1 = Returned (vals, final) ->
  final = m1 /\ eval_region_in_context fuel iw cfg context expected types r env m2 = Returned (vals, m2).
Proof.
  induction fuel as [|fuel IH]; intros iw cfg context read_alloc m1 m2 expected types r env vals final Hmem Hro Hviews E;
    cbn [eval_region_in_context] in E |- *;
    destruct (check_execution_context iw context) as [[]|re| |re|re]; cbn [bind_execution] in E |- *; try discriminate.
  destruct r as [kind ids|instr next].
  - destruct (exit_eqb kind expected); [|discriminate].
    unfold check_runtime_region_result, check_typed_region_result in E |- *.
    destruct (lookup_bindings env ids) as [bs|re| |re|re]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (runtime_arguments_check iw types bs); [|discriminate]; inversion E; auto.
  - destruct (readonly_region_head _ _ Hro) as [Hri Hrn].
    cbn [region_load_views] in Hviews; apply load_views_bound_app in Hviews as [Hvi Hvn].
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instr env m1)
      as [[local mid]|re| |re|re] eqn:Ei; cbn [bind_execution] in E; try discriminate.
    destruct (readonly_instr_mem_indep_step fuel iw cfg context read_alloc m1 m2
      (eval_region_in_context fuel iw cfg context) Hmem
      (fun e ts rg en vs fm => IH iw cfg context read_alloc m1 m2 e ts rg en vs fm Hmem)
      instr env local mid Hri Hvi Ei) as [-> Ei2].
    rewrite Ei2; cbn [bind_execution].
    eapply IH; [exact Hmem|exact Hrn| |exact E].
    eapply load_views_bound_keep; [exact Hvn|eapply structured_instruction_preserves_existing; exact Ei].
Qed.

Theorem readonly_instr_mem_indep : forall fuel iw cfg context read_alloc m1 m2 i env local final,
  (forall a, read_alloc a -> m1 a = m2 a) ->
  readonly_instructionb i = true ->
  load_views_bound env (instr_load_views i) read_alloc ->
  eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) i env m1 = Returned (local, final) ->
  final = m1 /\ eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) i env m2 = Returned (local, m2).
Proof.
  intros fuel iw cfg context read_alloc m1 m2 i env local final Hmem Hro Hviews E.
  eapply readonly_instr_mem_indep_step; try eassumption.
  intros; eapply readonly_region_mem_indep; eassumption.
Qed.

Theorem readonly_instr_list_mem_indep : forall xs fuel iw cfg context read_alloc m1 m2 env env' final,
  (forall a, read_alloc a -> m1 a = m2 a) ->
  forallb readonly_instructionb xs = true ->
  load_views_bound env (flat_map instr_load_views xs) read_alloc ->
  eval_instr_list fuel iw cfg context xs env m1 = Returned (env', final) ->
  final = m1 /\ eval_instr_list fuel iw cfg context xs env m2 = Returned (env', m2).
Proof.
  induction xs as [|x rest IH]; intros fuel iw cfg context read_alloc m1 m2 env env' final Hmem Hro Hviews E; cbn in Hro, Hviews, E.
  - injection E as <- <-; auto.
  - apply andb_true_iff in Hro as [Hrx Hrr]; apply load_views_bound_app in Hviews as [Hvx Hvr].
    destruct fuel as [|fuel']; [discriminate|].
    destruct (eval_instruction_in_context iw cfg context fuel' (eval_region_in_context fuel' iw cfg context) x env m1)
      as [[local mid]|r| |r|r] eqn:Ex; cbn [bind_execution] in E; try discriminate.
    destruct (readonly_instr_mem_indep fuel' iw cfg context read_alloc m1 m2 x env local mid Hmem Hrx Hvx Ex) as [-> Ex2].
    cbn [eval_instr_list]; rewrite Ex2; cbn [bind_execution].
    eapply IH; [exact Hmem|exact Hrr| |exact E].
    eapply load_views_bound_keep; [exact Hvr|eapply structured_instruction_preserves_existing; exact Ex].
Qed.

(** Parameter-view lookup (accepts any [MemrefType] or [FloatingMemrefType] parameter). *)
Fixpoint find_parameter_view (parameters : list (nat * runtime_type)) (id : nat) : option nat :=
  match parameters with
  | [] => None
  | (current, ty) :: rest =>
      if Nat.eqb id current then
        match ty with
        | MemrefType _ | FloatingMemrefType _ _ => Some 0%nat
        | _ => None
        end
      else
        match find_parameter_view rest id with
        | Some pos => Some (S pos)
        | None => None
        end
  end.

Lemma find_parameter_view_sound : forall parameters id pos,
  find_parameter_view parameters id = Some pos ->
  exists ty, nth_error parameters pos = Some (id, ty) /\
    ((exists c, ty = MemrefType c) \/ (exists f c, ty = FloatingMemrefType f c)).
Proof.
  induction parameters as [|[cur ty] rest IH]; intros id pos H; cbn in H; [discriminate|].
  destruct (Nat.eqb id cur) eqn:Eq.
  - apply Nat.eqb_eq in Eq; subst cur.
    destruct ty; try discriminate; injection H as <-; (eexists; split; [reflexivity|eauto]).
  - destruct (find_parameter_view rest id) as [p|] eqn:Hr; [|discriminate].
    injection H as <-; destruct (IH id p Hr) as [ty' [Hnth Hk]]; exists ty'; split; [exact Hnth|exact Hk].
Qed.

Lemma parameter_view_runtime_layout : forall iw cfg parameters schema values entries arguments env id pos,
  NoDup (map fst parameters) ->
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  attach_arguments parameters values = Returned arguments ->
  existing_bindings_preserved (argument_environment arguments) env ->
  find_parameter_view parameters id = Some pos ->
  exists binding d,
    env id = Some binding /\ runtime_view_layout binding = Some d /\ argument_view values pos = Some d.
Proof.
  intros iw cfg parameters schema values entries arguments env id pos Hnodup Hcontract Hattach Hpres Hfind.
  destruct (find_parameter_view_sound _ _ _ Hfind) as [ty [Hnth Hmem]].
  destruct (attached_parameters_bound parameters values arguments env Hnodup Hattach Hpres pos id ty Hnth)
    as [binding [Hval Henv]].
  destruct Hcontract as [Hvalid _].
  assert (Hsig : nth_error (map snd parameters) pos = Some ty) by (rewrite nth_error_map, Hnth; reflexivity).
  assert (Hcheck : runtime_binding_check iw ty binding = true).
  { clear -Hvalid Hsig Hval.
    revert pos ty binding Hsig Hval.
    induction Hvalid; intros [|pos] ty binding Hsig Hval; cbn in Hsig, Hval; try discriminate.
    - injection Hsig as <-; injection Hval as <-; exact H.
    - eapply IHHvalid; eassumption. }
  destruct Hmem as [[c ->]|[f [c ->]]]; destruct binding as [|d| |fmt d]; cbn in Hcheck; try discriminate;
    (eexists; exists d; split; [exact Henv|split; [reflexivity|unfold argument_view; rewrite Hval; reflexivity]]).
Qed.

(** * Section 7: Jammed [run_runtime_for] and outer loop splitting lemmas. *)

Lemma lookup_bindings_app : forall env xs ys,
  lookup_bindings env (xs ++ ys) =
  bind_execution (lookup_bindings env xs)
    (fun vx => bind_execution (lookup_bindings env ys) (fun vy => Returned (vx ++ vy))).
Proof.
  intros env; induction xs as [|x rest IH]; intros ys; cbn.
  - destruct (lookup_bindings env ys); reflexivity.
  - destruct (env x) as [v|]; [|reflexivity].
    rewrite IH; destruct (lookup_bindings env rest) as [vx|r| |r|r]; cbn; try reflexivity.
    destruct (lookup_bindings env ys) as [vy|r| |r|r]; reflexivity.
Qed.

Lemma bind_runtime_values_app : forall ids1 ids2 env vs1 vs2,
  List.length ids1 = List.length vs1 ->
  bind_runtime_values env (ids1 ++ ids2) (vs1 ++ vs2) =
  bind_execution (bind_runtime_values env ids1 vs1)
    (fun mid => bind_runtime_values mid ids2 vs2).
Proof.
  induction ids1 as [|id rest IH]; intros ids2 env [|v vs1] vs2 Hlen; cbn in Hlen; try discriminate.
  - reflexivity.
  - cbn; destruct (bind_fresh env id v) as [mid|r| |r|r]; cbn; [|reflexivity..].
    apply IH; lia.
Qed.

Lemma runtime_arguments_check_app : forall iw ts1 ts2 vs1 vs2,
  List.length ts1 = List.length vs1 ->
  runtime_arguments_check iw (ts1 ++ ts2) (vs1 ++ vs2) =
  runtime_arguments_check iw ts1 vs1 && runtime_arguments_check iw ts2 vs2.
Proof.
  intros iw; induction ts1 as [|t rest IH]; intros ts2 [|v vs1] vs2 Hlen; cbn in Hlen; try discriminate.
  - reflexivity.
  - cbn; rewrite (IH ts2 vs1 vs2 ltac:(lia)), andb_assoc; reflexivity.
Qed.

Record jammed_branch := {
  jb_fuel : nat;
  jb_body : typed_loop_body runtime_binding;
  jb_init : list runtime_binding;
  jb_out  : list runtime_binding;
}.

Lemma jammed_run_runtime_for_joint : forall fuel_jam iw types (body_jam : typed_loop_body runtime_binding)
    (branches : list jammed_branch) k K ks m0 out_jam m_jam,
  (forall b, In b branches ->
    run_runtime_for (jb_fuel b) iw types (jb_body b) k K ks (jb_init b) m0 = Returned (jb_out b, m0)) ->
  (forall b cur vs m' out', In b branches -> jb_body b cur vs m0 = Returned (out', m') -> m' = m0) ->
  (forall cur (cur_inits nexts : list (list runtime_binding)) next_jam m_mid,
    Forall2 (fun b p => jb_body b cur (fst p) m0 = Returned (snd p, m0)) branches (combine cur_inits nexts) ->
    List.length cur_inits = List.length branches ->
    List.length nexts = List.length branches ->
    body_jam cur (concat cur_inits) m0 = Returned (next_jam, m_mid) ->
    next_jam = concat nexts /\ m_mid = m0) ->
  run_runtime_for fuel_jam iw (flat_map (fun _ => types) branches) body_jam k K ks (concat (map jb_init branches)) m0
    = Returned (out_jam, m_jam) ->
  out_jam = concat (map jb_out branches) /\ m_jam = m0.
Proof.
  induction fuel_jam as [|fuel_jam IH]; intros iw types body_jam branches k K ks m0 out_jam m_jam Hruns Hro Hstep Hjam.
  - cbn [run_runtime_for run_typed_for] in Hjam; destruct (k <? K)%Z eqn:Hlt; [discriminate|].
    injection Hjam as <- <-; split; [|reflexivity].
    f_equal; apply map_ext_in; intros b Hb.
    specialize (Hruns b Hb); unfold run_runtime_for in Hruns.
    rewrite (run_typed_for_zero_iterations _ _ _ _ _ _ _ _ _ _ (proj1 (Z.ltb_ge _ _) Hlt)) in Hruns.
    injection Hruns as ->; reflexivity.
  - cbn [run_runtime_for run_typed_for] in Hjam; destruct (k <? K)%Z eqn:Hlt.
    + destruct (signed_index_rangeb iw (k + ks)) eqn:Hrng; [|discriminate].
      unfold check_typed_region_result in Hjam.
      destruct (body_jam k (concat (map jb_init branches)) m0) as [[next_jam m_mid]|r| |r|r] eqn:Ej;
        cbn [bind_execution] in Hjam; try discriminate.
      destruct (runtime_arguments_check iw (flat_map (fun _ => types) branches) next_jam) eqn:Hchk;
        cbn [bind_execution] in Hjam; try discriminate.
      assert (Hstep_all : exists next_branches : list jammed_branch,
        Forall2 (fun b b' =>
          jb_body b' = jb_body b /\ jb_out b' = jb_out b /\
          jb_body b k (jb_init b) m0 = Returned (jb_init b', m0) /\
          run_runtime_for (jb_fuel b') iw types (jb_body b') (k + ks) K ks (jb_init b') m0 = Returned (jb_out b', m0))
          branches next_branches).
      { clear Hjam Ej Hchk Hstep IH.
        induction branches as [|b rest IHb].
        - exists []; constructor.
        - assert (Hr0 := Hruns b (or_introl eq_refl)).
          destruct (jb_fuel b) as [|fb'] eqn:Efb; cbn [run_runtime_for run_typed_for] in Hr0; rewrite Hlt in Hr0; [discriminate|].
          rewrite Hrng in Hr0; unfold check_typed_region_result in Hr0.
          destruct (jb_body b k (jb_init b) m0) as [[nv nm]|r| |r|r] eqn:Eb; cbn [bind_execution] in Hr0; try discriminate.
          assert (Hnm : nm = m0) by (eapply Hro; [left; reflexivity|exact Eb]); subst nm.
          destruct (runtime_arguments_check iw types nv); cbn [bind_execution] in Hr0; [|discriminate].
          destruct (IHb (fun x Hx => Hruns x (or_intror Hx)) (fun x cur vs m' out' Hx => Hro x cur vs m' out' (or_intror Hx)))
            as [nb_rest Hnb_rest].
          exists ({| jb_fuel := fb'; jb_body := jb_body b; jb_init := nv; jb_out := jb_out b |} :: nb_rest).
          constructor; [auto|exact Hnb_rest]. }
      destruct Hstep_all as [next_branches Hnb].
      assert (Hlen : List.length next_branches = List.length branches) by (symmetry; eapply Forall2_length; exact Hnb).
      assert (Hcomb : Forall2 (fun b p => jb_body b k (fst p) m0 = Returned (snd p, m0))
        branches (combine (map jb_init branches) (map jb_init next_branches))).
      { clear -Hnb; induction Hnb; cbn; constructor; [tauto|exact IHHnb]. }
      destruct (Hstep k (map jb_init branches) (map jb_init next_branches) next_jam m_mid Hcomb
        (length_map _ _) (eq_trans (length_map _ _) Hlen) Ej) as [Hnj ->]; subst next_jam.
      assert (Htypes_eq : flat_map (fun _ => types) next_branches = flat_map (fun _ => types) branches).
      { clear -Hlen; revert next_branches Hlen; induction branches; intros [|? ?] Hlen; cbn in *; try discriminate; [reflexivity|f_equal; auto]. }
      assert (Hout_eq : map jb_out next_branches = map jb_out branches).
      { clear -Hnb; induction Hnb; cbn; [reflexivity|f_equal; [tauto|exact IHHnb]]. }
      rewrite <- Htypes_eq in Hjam; rewrite <- Hout_eq.
      eapply IH with (branches := next_branches); [| | |exact Hjam].
      * intros b' Hb'.
        destruct (uj_Forall2_In_r _ _ _ _ _ _ Hnb Hb') as [b [Hb [_ [_ [_ Hr']]]]]; exact Hr'.
      * intros b' cur vs m' out' Hb' Er.
        destruct (uj_Forall2_In_r _ _ _ _ _ _ Hnb Hb') as [b [Hb [Hbe _]]]; rewrite Hbe in Er; eapply Hro; eassumption.
      * intros cur cur_inits nexts nj mm Hfa Hl1 Hl2 Ebj.
        eapply Hstep with (cur_inits := cur_inits) (nexts := nexts); [|lia|lia|exact Ebj].
        clear -Hnb Hfa.
        revert cur_inits nexts Hfa; induction Hnb; intros cur_inits nexts Hfa;
          destruct cur_inits, nexts; cbn in Hfa |- *; inversion Hfa as [|? ? ? ? Hhd Htl]; subst; constructor.
        -- destruct H as [Hbe _]; rewrite <- Hbe; exact Hhd.
        -- exact (IHHnb _ _ Htl).
    + injection Hjam as <- <-; split; [|reflexivity].
      f_equal; apply map_ext_in; intros b Hb.
      specialize (Hruns b Hb); unfold run_runtime_for in Hruns.
      rewrite (run_typed_for_zero_iterations _ _ _ _ _ _ _ _ _ _ (proj1 (Z.ltb_ge _ _) Hlt)) in Hruns.
      injection Hruns as ->; reflexivity.
Qed.

Fixpoint run_offset_steps (base_i : Z) (rs : list nat) (body : typed_loop_body runtime_binding)
    (m0 mf : byte_memory) : Prop :=
  match rs with
  | [] => mf = m0
  | r :: rest => exists m1,
      body (base_i + Z.of_nat r) [] m0 = Returned ([], m1) /\
      run_offset_steps base_i rest body m1 mf
  end.

Lemma run_for_split_offset_steps : forall k start base_i fuel iw body hi m0 mf,
  base_i + Z.of_nat start + Z.of_nat k <= hi ->
  run_runtime_for fuel iw [] body (base_i + Z.of_nat start) hi 1 [] m0 = Returned ([], mf) ->
  exists fuel' m_mid,
    run_offset_steps base_i (seq start k) body m0 m_mid /\
    run_runtime_for fuel' iw [] body (base_i + Z.of_nat (start + k)) hi 1 [] m_mid = Returned ([], mf).
Proof.
  induction k as [|k IH]; intros start base_i fuel iw body hi m0 mf Hle Hrun.
  - exists fuel, m0; cbn; rewrite Nat.add_0_r; auto.
  - destruct fuel as [|fuel']; cbn [run_runtime_for run_typed_for] in Hrun;
      rewrite (proj2 (Z.ltb_lt (base_i + Z.of_nat start) hi) ltac:(lia)) in Hrun; [discriminate|].
    destruct (signed_index_rangeb iw (base_i + Z.of_nat start + 1)); [|discriminate].
    unfold check_typed_region_result in Hrun.
    destruct (body (base_i + Z.of_nat start) [] m0) as [[vs m1]|r| |r|r] eqn:Eb; cbn [bind_execution] in Hrun; try discriminate.
    destruct vs; cbn [runtime_arguments_check bind_execution] in Hrun; [|discriminate].
    replace (base_i + Z.of_nat start + 1) with (base_i + Z.of_nat (S start)) in Hrun by lia.
    destruct (IH (S start) base_i fuel' iw body hi m1 mf ltac:(lia) Hrun) as [fuel'' [m_mid [Hsteps Hrem]]].
    exists fuel'', m_mid; cbn [seq run_offset_steps]; split.
    + exists m1; split; [exact Eb|exact Hsteps].
    + replace (start + S k)%nat with (S start + k)%nat by lia; exact Hrem.
Qed.

Lemma run_for_blocks_joint : forall fuel_blk fuel_src iw (src_body blk_body : typed_loop_body runtime_binding)
    u io Q M m0 m_end m_blk,
  0 <= io <= Q ->
  Q * Z.of_nat u <= M ->
  run_runtime_for fuel_src iw [] src_body (io * Z.of_nat u) M 1 [] m0 = Returned ([], m_end) ->
  run_runtime_for fuel_blk iw [] blk_body io Q 1 [] m0 = Returned ([], m_blk) ->
  (forall j m m1 m2, io <= j < Q ->
     run_offset_steps (j * Z.of_nat u) (seq 0 u) src_body m m1 ->
     blk_body j [] m = Returned ([], m2) -> m2 = m1) ->
  exists fuel_rem,
    run_runtime_for fuel_rem iw [] src_body (Q * Z.of_nat u) M 1 [] m_blk = Returned ([], m_end).
Proof.
  induction fuel_blk as [|fuel_blk IH]; intros fuel_src iw src_body blk_body u io Q M m0 m_end m_blk
    Hio Hqm Hsrc Hblk Hblock.
  - cbn [run_runtime_for run_typed_for] in Hblk; destruct (io <? Q)%Z eqn:Hlt; [discriminate|].
    apply Z.ltb_ge in Hlt; assert (io = Q) by lia; subst io; injection Hblk as <-; exists fuel_src; exact Hsrc.
  - cbn [run_runtime_for run_typed_for] in Hblk; destruct (io <? Q)%Z eqn:Hlt.
    + apply Z.ltb_lt in Hlt; destruct (signed_index_rangeb iw (io + 1)); [|discriminate].
      unfold check_typed_region_result in Hblk.
      destruct (blk_body io [] m0) as [[vs m_next]|r| |r|r] eqn:Eb; cbn [bind_execution] in Hblk; try discriminate.
      destruct vs; cbn [runtime_arguments_check bind_execution] in Hblk; [|discriminate].
      assert (Hstart : io * Z.of_nat u = io * Z.of_nat u + Z.of_nat 0) by lia.
      rewrite Hstart in Hsrc.
      destruct (run_for_split_offset_steps u 0 (io * Z.of_nat u) fuel_src iw src_body M m0 m_end ltac:(nia) Hsrc)
        as [fuel_src' [m1 [Hsteps Hrem]]].
      assert (Hm_eq : m_next = m1) by (eapply Hblock with (j := io); [lia|exact Hsteps|exact Eb]); subst m_next.
      replace (io * Z.of_nat u + Z.of_nat (0 + u)) with ((io + 1) * Z.of_nat u) in Hrem by lia.
      exact (IH fuel_src' iw src_body blk_body u (io + 1) Q M m1 m_end m_blk ltac:(lia) Hqm Hrem Hblk (fun j m ma mb Hj => Hblock j m ma mb ltac:(lia))).
    + apply Z.ltb_ge in Hlt; assert (io = Q) by lia; subst io; injection Hblk as <-; exists fuel_src; exact Hsrc.
Qed.

Lemma void_run_for_tail_joint : forall fuel1 fuel2 iw (body1 body2 : typed_loop_body runtime_binding)
    lo hi m0 m1 m2,
  (forall i m ma mb, lo <= i < hi ->
     body1 i [] m = Returned ([], ma) -> body2 i [] m = Returned ([], mb) -> mb = ma) ->
  run_runtime_for fuel1 iw [] body1 lo hi 1 [] m0 = Returned ([], m1) ->
  run_runtime_for fuel2 iw [] body2 lo hi 1 [] m0 = Returned ([], m2) ->
  m1 = m2.
Proof.
  induction fuel1 as [|fuel1 IH]; intros fuel2 iw body1 body2 lo hi m0 m1 m2 Hstep H1 H2.
  - cbn [run_runtime_for run_typed_for] in H1; destruct (lo <? hi)%Z eqn:Hlt; [discriminate|].
    unfold run_runtime_for in H2; rewrite (run_typed_for_zero_iterations _ _ _ _ _ _ _ _ _ _ (proj1 (Z.ltb_ge _ _) Hlt)) in H2.
    injection H1 as <-; injection H2 as <-; reflexivity.
  - cbn [run_runtime_for run_typed_for] in H1; destruct (lo <? hi)%Z eqn:Hlt.
    + destruct fuel2 as [|fuel2]; cbn [run_runtime_for run_typed_for] in H2; rewrite Hlt in H2; [discriminate|].
      destruct (signed_index_rangeb iw (lo + 1)); [|discriminate].
      unfold check_typed_region_result in H1, H2.
      destruct (body1 lo [] m0) as [[v1 ma]|r| |r|r] eqn:E1; cbn [bind_execution] in H1; try discriminate.
      destruct v1; cbn [runtime_arguments_check bind_execution] in H1; [|discriminate].
      destruct (body2 lo [] m0) as [[v2 mb]|r| |r|r] eqn:E2; cbn [bind_execution] in H2; try discriminate.
      destruct v2; cbn [runtime_arguments_check bind_execution] in H2; [|discriminate].
      assert (mb = ma) by (eapply Hstep with (i := lo); [apply Z.ltb_lt in Hlt; lia|exact E1|exact E2]); subst mb.
      exact (IH fuel2 iw body1 body2 (lo + 1) hi ma m1 m2 (fun i m a b Hi => Hstep i m a b ltac:(lia)) H1 H2).
    + unfold run_runtime_for in H2; rewrite (run_typed_for_zero_iterations _ _ _ _ _ _ _ _ _ _ (proj1 (Z.ltb_ge _ _) Hlt)) in H2.
      injection H1 as <-; injection H2 as <-; reflexivity.
Qed.

(** * Section 8: Finite source check [unroll_and_jam_source_check]. *)

Definition uj_fact_present (facts : admission_facts) (id : nat) : bool :=
  match admission_lookup facts id with Some _ => true | None => false end.

Lemma uj_fact_absent_env : forall iw cfg ctx base facts env id,
  admission_environment_models iw cfg ctx base facts env ->
  uj_fact_present facts id = false ->
  env id = None.
Proof.
  intros iw cfg ctx base facts env id Hmod Habs.
  unfold uj_fact_present in Habs; specialize (Hmod id).
  destruct (admission_lookup facts id); [discriminate|exact Hmod].
Qed.

Lemma facts_ids_below_env_none : forall iw cfg ctx base_mem base facts env id,
  admission_environment_models iw cfg ctx base_mem facts env ->
  forallb (fun p => Nat.ltb (fst p) base) facts = true ->
  (base <= id)%nat ->
  env id = None.
Proof.
  intros iw cfg ctx base_mem base facts env id Hmod Hbelow Hge.
  assert (Hnone : admission_lookup facts id = None).
  { clear Hmod; induction facts as [|[k f] rest IH]; cbn in *; [reflexivity|].
    apply andb_true_iff in Hbelow as [Hk Hr]; apply Nat.ltb_lt in Hk.
    rewrite (proj2 (Nat.eqb_neq id k) ltac:(lia)); exact (IH Hr). }
  specialize (Hmod id); rewrite Hnone in Hmod; exact Hmod.
Qed.

Definition unroll_and_jam_source_check (iw : index_width) (parameters : list (nat * runtime_type))
    (schema : input_contract_schema) (facts : admission_facts)
    (base u : nat) (aligned : bool)
    (outer_loop : structured_instruction) (following : structured_region) : bool :=
  (2 <=? u)%nat && (u <=? 8)%nat &&
  match outer_loop with
  | ForInstruction lo M st iv [] [] [] [] outer_body =>
      match split_struct_at_first_for outer_body with
      | Some (pre, ForInstruction k0 K ks inner_iv inner_args inner_init inner_results inner_types inner_body, post) =>
          match split_struct_region inner_body, split_struct_region post, tile_index_fact facts M with
          | (inner_instrs, YieldExit, inner_yield_ids), (post_instrs, YieldExit, []), Some (M_lo, M_end) =>
              let locals := uj_outer_locals pre inner_args inner_results inner_instrs post_instrs in
              let read_views := flat_map instr_load_views pre ++ region_load_views inner_body in
              let write_views := region_store_views post in
              coalesce_exact_fact facts lo 0 &&
              coalesce_exact_fact facts st 1 &&
              (0 <=? M_lo)%Z && (M_lo <? M_end)%Z && (M_end <=? scalar_half iw Index)%Z &&
              (if aligned then (M_end =? M_lo + 1)%Z && (Z.modulo M_lo (Z.of_nat u) =? 0)%Z else true) &&
              uj_fact_present facts k0 && uj_fact_present facts K && uj_fact_present facts ks &&
              Nat.eqb (List.length inner_args) (List.length inner_types) &&
              Nat.eqb (List.length inner_init) (List.length inner_types) &&
              Nat.eqb (List.length inner_results) (List.length inner_types) &&
              Nat.eqb (List.length inner_yield_ids) (List.length inner_types) &&
              uj_instr_ids_belowb base outer_loop &&
              uj_region_ids_belowb base following &&
              forallb (fun p => Nat.ltb (fst p) base) facts &&
              negb (Nat.eqb iv inner_iv) &&
              negb (existsb (Nat.eqb iv) locals) &&
              negb (existsb (Nat.eqb inner_iv) locals) &&
              forallb (fun id => negb (uj_fact_present facts id)) (iv :: inner_iv :: locals) &&
              nat_nodupb inner_args && nat_nodupb inner_results &&
              forallb readonly_primitiveb pre &&
              readonly_regionb inner_body &&
              nat_nodupb (map fst parameters) &&
              match uj_option_map (find_parameter_view parameters) read_views,
                    uj_option_map (find_parameter_view parameters) write_views with
              | Some rposs, Some wposs =>
                  forallb (fun rpos => forallb (fun spos => iteration_separation_check schema rpos spos) wposs) rposs
              | _, _ => false
              end
          | _, _, _ => false
          end
      | _ => false
      end
  | _ => false
  end.

(** * Section 9: Main unroll-and-jam tail equivalence theorem. *)

Lemma uj_index_half_ge : forall iw, 16 <= scalar_half iw Index.
Proof. intros []; vm_compute; discriminate. Qed.

Lemma uj_iv_prefix_eval : forall iw cfg context base u io_val env m,
  check_execution_context iw context = Returned tt ->
  (2 <= u)%nat -> (u <= 8)%nat ->
  0 <= io_val -> (io_val + 1) * Z.of_nat u <= scalar_half iw Index ->
  env (uj_cu_id base) = Some (ScalarBinding (Bits Index (Z.of_nat u))) ->
  env (uj_io_id base) = Some (ScalarBinding (Bits Index io_val)) ->
  (forall id, (uj_base_i_id base <= id)%nat -> env id = None) ->
  forall fuel env' m',
    eval_instr_list fuel iw cfg context (uj_iv_prefix base u) env m = Returned (env', m') ->
    m' = m /\
    (forall id, (id < base)%nat -> env' id = env id) /\
    (forall id, (uj_local_base base <= id)%nat -> env' id = None) /\
    (forall r, (r < u)%nat -> env' (uj_iv_r_id base r) = Some (ScalarBinding (Bits Index (io_val * Z.of_nat u + Z.of_nat r)))).
Proof.
  intros iw cfg context base u io_val env m Hctx Hu1 Hu2 Hio Hbound Hcu Hio_env Hnone fuel env' m' Hrun.
  pose proof (index_half_modulus iw) as Hhalf; pose proof (uj_index_half_ge iw) as Hhalf_big.
  assert (Hwf_u : value_well_formed iw (Bits Index (Z.of_nat u))) by (unfold value_well_formed; lia).
  assert (Hwf_io : value_well_formed iw (Bits Index io_val)) by (unfold value_well_formed; nia).
  assert (Hwf_base : value_well_formed iw (Bits Index (io_val * Z.of_nat u))) by (unfold value_well_formed; nia).
  unfold uj_iv_prefix in Hrun; destruct fuel as [|fuel']; cbn [eval_instr_list] in Hrun; [discriminate|].
  assert (Ebase : eval_instruction_in_context iw cfg context fuel' (eval_region_in_context fuel' iw cfg context)
    (uj_runtime_binary IndexProduct (uj_base_i_id base) (uj_io_id base) (uj_cu_id base)) env m =
    Returned (fun other => if Nat.eqb other (uj_base_i_id base) then Some (ScalarBinding (Bits Index (io_val * Z.of_nat u))) else env other, m)).
  { unfold eval_instruction_in_context, uj_runtime_binary; rewrite Hctx; cbn [bind_execution lookup_scalars].
    rewrite Hio_env, Hcu; cbn [bind_execution].
    rewrite (index_arithmetic_eval iw IndexProduct io_val (Z.of_nat u) Hwf_io Hwf_u).
    unfold make_bits, index_arithmetic_value; rewrite (normalize_bits_small _ _ _ Hwf_base); cbn [bind_execution].
    unfold bind_fresh; rewrite (Hnone _ (Nat.le_refl _)); reflexivity. }
  rewrite Ebase in Hrun; cbn [bind_execution] in Hrun.
  set (env0 := fun other => if Nat.eqb other (uj_base_i_id base) then Some (ScalarBinding (Bits Index (io_val * Z.of_nat u))) else env other) in Hrun.
  assert (Hloop : forall k start f e1 e2 m2,
    (start + k <= u)%nat ->
    e1 (uj_base_i_id base) = Some (ScalarBinding (Bits Index (io_val * Z.of_nat u))) ->
    (forall id, (id < base)%nat -> e1 id = env id) ->
    (forall id, (uj_c_r_id base start <= id)%nat -> e1 id = None) ->
    (forall r, (r < start)%nat -> e1 (uj_iv_r_id base r) = Some (ScalarBinding (Bits Index (io_val * Z.of_nat u + Z.of_nat r)))) ->
    eval_instr_list f iw cfg context
      (flat_map (fun r => [uj_runtime_constant (uj_c_r_id base r) (Z.of_nat r);
                           uj_runtime_binary IndexSum (uj_iv_r_id base r) (uj_base_i_id base) (uj_c_r_id base r)]) (seq start k))
      e1 m = Returned (e2, m2) ->
    m2 = m /\
    (forall id, (id < base)%nat -> e2 id = env id) /\
    (forall id, (uj_local_base base <= id)%nat -> e2 id = None) /\
    (forall r, (r < start + k)%nat -> e2 (uj_iv_r_id base r) = Some (ScalarBinding (Bits Index (io_val * Z.of_nat u + Z.of_nat r))))).
  { induction k as [|k IHk]; intros start f e1 e2 m2 Hsk Hbi Hlow Hhi Hprev Hseq; cbn [seq flat_map app eval_instr_list] in Hseq.
    - injection Hseq as <- <-; repeat split; try assumption.
      + intros id Hid; apply Hhi; unfold uj_c_r_id, uj_local_base in *; lia.
      + intros r Hr; apply Hprev; lia.
    - destruct f as [|f1]; [discriminate|].
      assert (Hwf_r : value_well_formed iw (Bits Index (Z.of_nat start))) by (unfold value_well_formed; lia).
      assert (Hwf_ivr : value_well_formed iw (Bits Index (io_val * Z.of_nat u + Z.of_nat start))) by (unfold value_well_formed; nia).
      assert (Ecr : eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context)
        (uj_runtime_constant (uj_c_r_id base start) (Z.of_nat start)) e1 m =
        Returned (fun other => if Nat.eqb other (uj_c_r_id base start) then Some (ScalarBinding (Bits Index (Z.of_nat start))) else e1 other, m)).
      { unfold eval_instruction_in_context, uj_runtime_constant, tile_index_constant; rewrite Hctx; cbn [bind_execution lookup_scalars].
        rewrite (tile_index_constant_eval iw (Z.of_nat start) Hwf_r); cbn [bind_execution].
        unfold bind_fresh; rewrite (Hhi _ (Nat.le_refl _)); reflexivity. }
      rewrite Ecr in Hseq; cbn [bind_execution] in Hseq.
      destruct f1 as [|f2]; [discriminate|].
      set (e_c := fun other => if Nat.eqb other (uj_c_r_id base start) then Some (ScalarBinding (Bits Index (Z.of_nat start))) else e1 other) in Hseq.
      assert (Eiv : eval_instruction_in_context iw cfg context f2 (eval_region_in_context f2 iw cfg context)
        (uj_runtime_binary IndexSum (uj_iv_r_id base start) (uj_base_i_id base) (uj_c_r_id base start)) e_c m =
        Returned (fun other => if Nat.eqb other (uj_iv_r_id base start) then Some (ScalarBinding (Bits Index (io_val * Z.of_nat u + Z.of_nat start))) else e_c other, m)).
      { unfold eval_instruction_in_context, uj_runtime_binary; rewrite Hctx; cbn [bind_execution lookup_scalars].
        unfold e_c; rewrite (proj2 (Nat.eqb_neq (uj_base_i_id base) (uj_c_r_id base start)) ltac:(unfold uj_base_i_id, uj_c_r_id; lia)), Hbi, Nat.eqb_refl.
        cbn [bind_execution].
        rewrite (index_arithmetic_eval iw IndexSum (io_val * Z.of_nat u) (Z.of_nat start) Hwf_base Hwf_r).
        unfold make_bits, index_arithmetic_value; rewrite (normalize_bits_small _ _ _ Hwf_ivr); cbn [bind_execution].
        unfold bind_fresh; rewrite (proj2 (Nat.eqb_neq (uj_iv_r_id base start) (uj_c_r_id base start)) ltac:(unfold uj_iv_r_id, uj_c_r_id; lia)).
        rewrite (Hhi (uj_iv_r_id base start) ltac:(unfold uj_iv_r_id, uj_c_r_id; lia)); reflexivity. }
      rewrite Eiv in Hseq; cbn [bind_execution] in Hseq.
      replace (start + S k)%nat with (S start + k)%nat by lia.
      eapply IHk with (start := S start); [lia| | | | |exact Hseq].
      + unfold e_c; rewrite (proj2 (Nat.eqb_neq (uj_base_i_id base) (uj_iv_r_id base start)) ltac:(unfold uj_base_i_id, uj_iv_r_id; lia)),
          (proj2 (Nat.eqb_neq (uj_base_i_id base) (uj_c_r_id base start)) ltac:(unfold uj_base_i_id, uj_c_r_id; lia)); exact Hbi.
      + intros id Hid; unfold e_c; rewrite (proj2 (Nat.eqb_neq id (uj_iv_r_id base start)) ltac:(unfold uj_iv_r_id; lia)),
          (proj2 (Nat.eqb_neq id (uj_c_r_id base start)) ltac:(unfold uj_c_r_id; lia)); exact (Hlow id Hid).
      + intros id Hid; unfold e_c; rewrite (proj2 (Nat.eqb_neq id (uj_iv_r_id base start)) ltac:(unfold uj_iv_r_id, uj_c_r_id in *; lia)),
          (proj2 (Nat.eqb_neq id (uj_c_r_id base start)) ltac:(unfold uj_c_r_id in *; lia)); apply Hhi; unfold uj_c_r_id in *; lia.
      + intros r Hr; destruct (Nat.eq_dec r start) as [->|Hneq].
        * rewrite Nat.eqb_refl; reflexivity.
        * unfold e_c; rewrite (proj2 (Nat.eqb_neq (uj_iv_r_id base r) (uj_iv_r_id base start)) ltac:(unfold uj_iv_r_id; lia)),
            (proj2 (Nat.eqb_neq (uj_iv_r_id base r) (uj_c_r_id base start)) ltac:(unfold uj_iv_r_id, uj_c_r_id; lia)); apply Hprev; lia. }
  eapply Hloop with (start := 0%nat) (k := u); [lia| | | |intros r Hr; lia|exact Hrun].
  - unfold env0; rewrite Nat.eqb_refl; reflexivity.
  - intros id Hid; unfold env0; rewrite (proj2 (Nat.eqb_neq id (uj_base_i_id base)) ltac:(unfold uj_base_i_id; lia)); reflexivity.
  - intros id Hid; unfold env0; rewrite (proj2 (Nat.eqb_neq id (uj_base_i_id base)) ltac:(unfold uj_base_i_id, uj_c_r_id in *; lia)).
    apply Hnone; unfold uj_base_i_id, uj_c_r_id in *; lia.
Qed.

Lemma uj_control_prefix_eval : forall iw cfg context base u M_id M_val env m,
  check_execution_context iw context = Returned tt ->
  (2 <= u)%nat -> (u <= 8)%nat ->
  0 <= M_val < scalar_half iw Index ->
  env M_id = Some (ScalarBinding (Bits Index M_val)) ->
  (forall id, (base <= id)%nat -> env id = None) ->
  forall f env_q m_q,
    eval_instr_list f iw cfg context
      [uj_runtime_constant (uj_cu_id base) (Z.of_nat u);
       uj_runtime_divui (uj_q_id base) M_id (uj_cu_id base)] env m = Returned (env_q, m_q) ->
    m_q = m /\
    environments_agree_below base env env_q /\
    env_q (uj_cu_id base) = Some (ScalarBinding (Bits Index (Z.of_nat u))) /\
    env_q (uj_q_id base) = Some (ScalarBinding (Bits Index (M_val / Z.of_nat u))) /\
    (forall id, (uj_tail_lo_id base <= id)%nat -> env_q id = None).
Proof.
  intros iw cfg context base u M_id M_val env m Hctx Hu1 Hu2 HM HM_env Hnone f env_q m_q Hrun.
  pose proof (index_half_modulus iw) as Hhalf; pose proof (uj_index_half_ge iw) as Hhalf_big.
  assert (Hwf_u : value_well_formed iw (Bits Index (Z.of_nat u))) by (unfold value_well_formed; lia).
  assert (Hwf_M : value_well_formed iw (Bits Index M_val)) by (unfold value_well_formed; lia).
  assert (Hq_range : 0 <= M_val / Z.of_nat u <= M_val) by (split; [apply Z.div_pos|apply Z.div_le_upper_bound]; nia).
  assert (Hwf_q : value_well_formed iw (Bits Index (M_val / Z.of_nat u))) by (unfold value_well_formed; lia).
  destruct f as [|f1]; cbn [eval_instr_list] in Hrun; [discriminate|].
  assert (Ecu : eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context)
    (uj_runtime_constant (uj_cu_id base) (Z.of_nat u)) env m =
    Returned (fun other => if Nat.eqb other (uj_cu_id base) then Some (ScalarBinding (Bits Index (Z.of_nat u))) else env other, m)).
  { unfold eval_instruction_in_context, uj_runtime_constant, tile_index_constant; rewrite Hctx; cbn [bind_execution lookup_scalars].
    rewrite (tile_index_constant_eval iw (Z.of_nat u) Hwf_u); cbn [bind_execution].
    unfold bind_fresh; rewrite (Hnone (uj_cu_id base) ltac:(unfold uj_cu_id; lia)); reflexivity. }
  rewrite Ecu in Hrun; cbn [bind_execution] in Hrun.
  destruct f1 as [|f2]; [discriminate|].
  set (e1 := fun other => if Nat.eqb other (uj_cu_id base) then Some (ScalarBinding (Bits Index (Z.of_nat u))) else env other) in Hrun.
  assert (HM_lt : M_id <> uj_cu_id base).
  { intros ->; rewrite (Hnone (uj_cu_id base) ltac:(unfold uj_cu_id; lia)) in HM_env; discriminate. }
  assert (Eq : eval_instruction_in_context iw cfg context f2 (eval_region_in_context f2 iw cfg context)
    (uj_runtime_divui (uj_q_id base) M_id (uj_cu_id base)) e1 m =
    Returned (fun other => if Nat.eqb other (uj_q_id base) then Some (ScalarBinding (Bits Index (M_val / Z.of_nat u))) else e1 other, m)).
  { unfold eval_instruction_in_context, uj_runtime_divui; rewrite Hctx; cbn [bind_execution lookup_scalars].
    unfold e1; rewrite (proj2 (Nat.eqb_neq _ _) HM_lt), HM_env, Nat.eqb_refl; cbn [bind_execution].
    rewrite (index_quotient_eval iw M_val (Z.of_nat u) Hwf_M Hwf_u ltac:(lia)).
    unfold make_bits; rewrite (normalize_bits_small _ _ _ Hwf_q); cbn [bind_execution].
    unfold bind_fresh; rewrite (proj2 (Nat.eqb_neq (uj_q_id base) (uj_cu_id base)) ltac:(unfold uj_q_id, uj_cu_id; lia)),
      (Hnone (uj_q_id base) ltac:(unfold uj_q_id; lia)); reflexivity. }
  rewrite Eq in Hrun; cbn [bind_execution] in Hrun; injection Hrun as <- <-.
  repeat split.
  - intros id Hid; unfold e1; rewrite (proj2 (Nat.eqb_neq id (uj_q_id base)) ltac:(unfold uj_q_id; lia)),
      (proj2 (Nat.eqb_neq id (uj_cu_id base)) ltac:(unfold uj_cu_id; lia)); reflexivity.
  - unfold e1; rewrite (proj2 (Nat.eqb_neq (uj_cu_id base) (uj_q_id base)) ltac:(unfold uj_cu_id, uj_q_id; lia)), Nat.eqb_refl; reflexivity.
  - rewrite Nat.eqb_refl; reflexivity.
  - intros id Hid; unfold e1; rewrite (proj2 (Nat.eqb_neq id (uj_q_id base)) ltac:(unfold uj_tail_lo_id, uj_q_id in *; lia)),
      (proj2 (Nat.eqb_neq id (uj_cu_id base)) ltac:(unfold uj_tail_lo_id, uj_cu_id in *; lia)).
    apply Hnone; unfold uj_tail_lo_id in *; lia.
Qed.

(** Helper: run a sequence of renamed copies [r in rs] against per-copy original runs,
    preserving [env_matches] for all copies. *)
Lemma run_renamed_copies_readonly : forall (rs : list nat) base u (rho : nat -> nat -> nat)
    (xs : list structured_instruction) (locals : list nat)
    iw cfg context fuel env_jam m0 env_jam_end m_end
    (orig_envs orig_after : nat -> runtime_environment) (orig_fuels : nat -> nat),
  check_execution_context iw context = Returned tt ->
  NoDup rs ->
  (forall r, In r rs -> (r < u)%nat) ->
  (forall r, In r rs -> rho_inj_below base (rho r)) ->
  (forall r id, In r rs -> In id (flat_map instruction_result_ids xs) ->
     (uj_local_base base + r * List.length locals <= rho r id < uj_local_base base + (r + 1) * List.length locals)%nat) ->
  (forall r1 r2 id, (r1 < u)%nat -> r1 <> r2 -> (id < base)%nat ->
     ~ (uj_local_base base + r2 * List.length locals <= rho r1 id < uj_local_base base + (r2 + 1) * List.length locals)%nat) ->
  forallb (uj_instr_ids_belowb base) xs = true ->
  forallb readonly_instructionb xs = true ->
  (forall r, (r < u)%nat -> env_matches base (rho r) (orig_envs r) env_jam) ->
  (forall r, In r rs -> eval_instr_list (orig_fuels r) iw cfg context xs (orig_envs r) m0 = Returned (orig_after r, m0)) ->
  eval_instr_list fuel iw cfg context (flat_map (fun r => map (rename_structured_instruction (rho r)) xs) rs) env_jam m0
    = Returned (env_jam_end, m_end) ->
  m_end = m0 /\
  (forall r, In r rs -> env_matches base (rho r) (orig_after r) env_jam_end) /\
  (forall r, (r < u)%nat -> ~In r rs -> env_matches base (rho r) (orig_envs r) env_jam_end).
Proof.
  induction rs as [|r rest IH]; intros base u rho xs locals iw cfg context fuel env_jam m0 env_jam_end m_end
    orig_envs orig_after orig_fuels Hctx Hnd Hru Hinj Hloc Hdisj Hids Hro Hmatch Horig Hrun.
  - cbn in Hrun; injection Hrun as <- <-; repeat split; [intros ? []|intros r' Hr' _; exact (Hmatch r' Hr')].
  - inversion Hnd as [|? ? Hnot_in Hnd_rest]; subst.
    cbn [flat_map] in Hrun; apply eval_instr_list_app in Hrun as [env_mid [m_mid [Hhead Htail]]].
    assert (Hr_lt : (r < u)%nat) by (apply Hru; left; reflexivity).
    destruct (alpha_eval_instr_list xs (orig_fuels r) iw cfg context base (rho r)
      (orig_envs r) env_jam m0 (orig_after r) m0 Hctx (Hinj r (or_introl eq_refl))
      (Hmatch r Hr_lt) Hids (Horig r (or_introl eq_refl))) as [env_mid' [Hhead' Hm_r]].
    destruct (eval_instr_list_unique _ _ _ _ _ _ _ _ _ _ _ _ Hhead Hhead') as [-> ->].
    assert (Hkeep_other : forall r', (r' < u)%nat -> r' <> r -> env_matches base (rho r') (orig_envs r') env_mid').
    { intros r' Hr' Hneq id Hid.
      rewrite (eval_instr_list_outside_results _ _ _ _ _ _ _ _ _ Hhead' (rho r' id)).
      - exact (Hmatch r' Hr' id Hid).
      - intro Hin; apply in_flat_map in Hin as [yi [Hyi Hin]].
        apply in_map_iff in Hyi as [xi [<- Hxi]].
        rewrite rename_instruction_result_ids in Hin.
        apply in_map_iff in Hin as [zid [Ezid Hzid]].
        assert (Hres_in : In zid (flat_map instruction_result_ids xs))
          by (apply in_flat_map; exists xi; auto).
        pose proof (Hloc r zid (or_introl eq_refl) Hres_in) as Hrng.
        rewrite Ezid in Hrng; exact (Hdisj r' r id Hr' Hneq Hid Hrng). }
    assert (Hmatch' : forall r', (r' < u)%nat ->
      env_matches base (rho r') (if Nat.eqb r' r then orig_after r else orig_envs r') env_mid').
    { intros r' Hr'; destruct (Nat.eqb r' r) eqn:Eq.
      - apply Nat.eqb_eq in Eq; subst r'; exact Hm_r.
      - apply Nat.eqb_neq in Eq; exact (Hkeep_other r' Hr' Eq). }
    destruct (IH base u rho xs locals iw cfg context (fuel - List.length (map (rename_structured_instruction (rho r)) xs))%nat
      env_mid' m0 env_jam_end m_end
      (fun r' => if Nat.eqb r' r then orig_after r else orig_envs r') orig_after orig_fuels
      Hctx Hnd_rest (fun x Hx => Hru x (or_intror Hx)) (fun x Hx => Hinj x (or_intror Hx))
      (fun x id Hx => Hloc x id (or_intror Hx)) Hdisj Hids Hro Hmatch'
      (fun x Hx => ltac:(cbn beta; rewrite (proj2 (Nat.eqb_neq x r) ltac:(intro E; subst x; contradiction)); exact (Horig x (or_intror Hx))))
      Htail) as [-> [Hin_rest Hout_rest]].
    repeat split.
    + intros r' [<-|Hin].
      * specialize (Hout_rest r Hr_lt Hnot_in); rewrite Nat.eqb_refl in Hout_rest; exact Hout_rest.
      * exact (Hin_rest r' Hin).
    + intros r' Hr' Hnot.
      assert (Hneq : r' <> r) by (intro E; subst r'; apply Hnot; left; reflexivity).
      assert (Hnot' : ~In r' rest) by (intro Hin; apply Hnot; right; exact Hin).
      specialize (Hout_rest r' Hr' Hnot'); rewrite (proj2 (Nat.eqb_neq _ _) Hneq) in Hout_rest; exact Hout_rest.
Qed.

(** Helper: run a sequence of renamed [post_r] copies sequentially on [m_0 -> m_1 -> ... -> m_u]. *)
Lemma run_renamed_copies_seq : forall (rs : list nat) base u (rho : nat -> nat -> nat)
    (xs : list structured_instruction) (locals : list nat)
    iw cfg context fuel env_jam m0 env_jam_end m_end
    (orig_envs : nat -> runtime_environment) (orig_fuels : nat -> nat) (m_seq : nat -> byte_memory),
  check_execution_context iw context = Returned tt ->
  NoDup rs ->
  (forall r, In r rs -> (r < u)%nat) ->
  (forall r, In r rs -> rho_inj_below base (rho r)) ->
  (forall r id, In r rs -> In id (flat_map instruction_result_ids xs) ->
     (uj_local_base base + r * List.length locals <= rho r id < uj_local_base base + (r + 1) * List.length locals)%nat) ->
  (forall r1 r2 id, (r1 < u)%nat -> r1 <> r2 -> (id < base)%nat ->
     ~ (uj_local_base base + r2 * List.length locals <= rho r1 id < uj_local_base base + (r2 + 1) * List.length locals)%nat) ->
  forallb (uj_instr_ids_belowb base) xs = true ->
  (forall r, In r rs -> env_matches base (rho r) (orig_envs r) env_jam) ->
  (forall k, match nth_error rs k with
             | Some r => exists e_after,
                 eval_instr_list (orig_fuels r) iw cfg context xs (orig_envs r) (m_seq k) = Returned (e_after, m_seq (S k))
             | None => True end) ->
  m0 = m_seq 0%nat ->
  eval_instr_list fuel iw cfg context (flat_map (fun r => map (rename_structured_instruction (rho r)) xs) rs) env_jam m0
    = Returned (env_jam_end, m_end) ->
  m_end = m_seq (List.length rs).
Proof.
  induction rs as [|r rest IH]; intros base u rho xs locals iw cfg context fuel env_jam m0 env_jam_end m_end
    orig_envs orig_fuels m_seq Hctx Hnd Hru Hinj Hloc Hdisj Hids Hmatch Horig Hm0 Hrun.
  - cbn in Hrun |- *; injection Hrun as <- <-; exact Hm0.
  - inversion Hnd as [|? ? Hnot_in Hnd_rest]; subst.
    cbn [flat_map] in Hrun; apply eval_instr_list_app in Hrun as [env_mid [m_mid [Hhead Htail]]].
    pose proof (Horig 0%nat) as H0; cbn in H0; destruct H0 as [e_after H0].
    destruct (alpha_eval_instr_list xs (orig_fuels r) iw cfg context base (rho r)
      (orig_envs r) env_jam (m_seq 0%nat) e_after (m_seq 1%nat) Hctx (Hinj r (or_introl eq_refl))
      (Hmatch r (or_introl eq_refl)) Hids H0) as [env_mid' [Hhead' _]].
    destruct (eval_instr_list_unique _ _ _ _ _ _ _ _ _ _ _ _ Hhead Hhead') as [-> ->].
    assert (Hmatch_rest : forall r', In r' rest -> env_matches base (rho r') (orig_envs r') env_mid').
    { intros r' Hr' id Hid.
      assert (Hneq : r' <> r) by (intro E; subst r'; contradiction).
      rewrite (eval_instr_list_outside_results _ _ _ _ _ _ _ _ _ Hhead' (rho r' id)).
      - exact (Hmatch r' (or_intror Hr') id Hid).
      - intro Hin; apply in_flat_map in Hin as [yi [Hyi Hin]].
        apply in_map_iff in Hyi as [xi [<- Hxi]].
        rewrite rename_instruction_result_ids in Hin; apply in_map_iff in Hin as [zid [Ezid Hzid]].
        assert (Hres_in : In zid (flat_map instruction_result_ids xs)) by (apply in_flat_map; exists xi; auto).
        pose proof (Hloc r zid (or_introl eq_refl) Hres_in) as Hrng; rewrite Ezid in Hrng.
        exact (Hdisj r' r id (Hru r' (or_intror Hr')) Hneq Hid Hrng). }
    cbn [List.length]; eapply (IH base u rho xs locals iw cfg context
      (fuel - List.length (map (rename_structured_instruction (rho r)) xs))%nat
      env_mid' (m_seq 1%nat) env_jam_end m_end orig_envs orig_fuels (fun k => m_seq (S k))
      Hctx Hnd_rest (fun x Hx => Hru x (or_intror Hx)) (fun x Hx => Hinj x (or_intror Hx))
      (fun x id Hx => Hloc x id (or_intror Hx)) Hdisj Hids Hmatch_rest
      (fun k => Horig (S k)) eq_refl Htail).
Qed.

Lemma bind_runtime_values_copies_match : forall (rs : list nat) base u (rho : nat -> nat -> nat)
    (ids : list nat) (locals : list nat)
    (env_orig : nat -> runtime_environment) (env_orig_after : nat -> runtime_environment)
    (vals : nat -> list runtime_binding) (env_jam env_jam_after : runtime_environment),
  NoDup rs ->
  (forall r, In r rs -> (r < u)%nat) ->
  (forall r, In r rs -> rho_inj_below base (rho r)) ->
  uj_ids_belowb base ids = true ->
  (forall r id, In r rs -> In id ids ->
     (uj_local_base base + r * List.length locals <= rho r id < uj_local_base base + (r + 1) * List.length locals)%nat) ->
  (forall r1 r2 id, (r1 < u)%nat -> r1 <> r2 -> (id < base)%nat ->
     ~ (uj_local_base base + r2 * List.length locals <= rho r1 id < uj_local_base base + (r2 + 1) * List.length locals)%nat) ->
  (forall r, (r < u)%nat -> env_matches base (rho r) (env_orig r) env_jam) ->
  (forall r, In r rs -> bind_runtime_values (env_orig r) ids (vals r) = Returned (env_orig_after r)) ->
  bind_runtime_values env_jam (flat_map (fun r => map (rho r) ids) rs) (concat (map vals rs)) = Returned env_jam_after ->
  (forall r, In r rs -> env_matches base (rho r) (env_orig_after r) env_jam_after) /\
  (forall r, (r < u)%nat -> ~In r rs -> env_matches base (rho r) (env_orig r) env_jam_after).
Proof.
  induction rs as [|r rest IH]; intros base u rho ids locals env_orig env_orig_after vals env_jam env_jam_after
    Hnd Hru Hinj Hids Hloc Hdisj Hmatch Horig Hbind.
  - cbn in Hbind; injection Hbind as <-; split; [intros ? []|intros r' Hr' _; exact (Hmatch r' Hr')].
  - inversion Hnd as [|? ? Hnot_in Hnd_rest]; subst.
    assert (Hr_lt : (r < u)%nat) by (apply Hru; left; reflexivity).
    assert (Hlen_r : List.length (map (rho r) ids) = List.length (vals r)).
    { rewrite length_map; generalize (Horig r (or_introl eq_refl)); clear.
      set (vs0 := vals r); set (e1 := env_orig r); set (e2 := env_orig_after r); clearbody vs0 e1 e2.
      revert vs0 e1 e2; induction ids as [|x xs IHx]; intros [|v vs] e1 e2 Ho; cbn in Ho; try discriminate; [reflexivity|].
      destruct (bind_fresh e1 x v) as [m|re| |re|re]; cbn in Ho; try discriminate; cbn; f_equal; eauto. }
    cbn [flat_map map concat] in Hbind; rewrite (bind_runtime_values_app _ _ _ _ _ Hlen_r) in Hbind.
    destruct (alpha_bind_runtime_values base (rho r) ids (env_orig r) env_jam (vals r) (env_orig_after r)
      (Hinj r (or_introl eq_refl)) (Hmatch r Hr_lt) Hids (Horig r (or_introl eq_refl))) as [env_mid [Eb_r Hm_r]].
    rewrite Eb_r in Hbind; cbn [bind_execution] in Hbind.
    assert (Hmatch' : forall r', (r' < u)%nat ->
      env_matches base (rho r') (if Nat.eqb r' r then env_orig_after r else env_orig r') env_mid).
    { intros r' Hr'; destruct (Nat.eqb r' r) eqn:Eq.
      - apply Nat.eqb_eq in Eq; subst r'; exact Hm_r.
      - apply Nat.eqb_neq in Eq; intros id Hid.
        rewrite (bind_runtime_values_frame _ _ _ _ _ Eb_r).
        + exact (Hmatch r' Hr' id Hid).
        + intro Hin; apply in_map_iff in Hin as [zid [Ezid Hzid]].
          pose proof (Hloc r zid (or_introl eq_refl) Hzid) as Hrng; rewrite Ezid in Hrng.
          exact (Hdisj r' r id Hr' Eq Hid Hrng). }
    destruct (IH base u rho ids locals
      (fun r' => if Nat.eqb r' r then env_orig_after r else env_orig r') env_orig_after vals env_mid env_jam_after
      Hnd_rest (fun x Hx => Hru x (or_intror Hx)) (fun x Hx => Hinj x (or_intror Hx)) Hids
      (fun x id Hx => Hloc x id (or_intror Hx)) Hdisj Hmatch'
      (fun x Hx => ltac:(cbn beta; rewrite (proj2 (Nat.eqb_neq x r) ltac:(intro E; subst x; contradiction)); exact (Horig x (or_intror Hx))))
      Hbind) as [Hin_rest Hout_rest].
    split.
    + intros r' [<-|Hin].
      * specialize (Hout_rest r Hr_lt Hnot_in); rewrite Nat.eqb_refl in Hout_rest; exact Hout_rest.
      * exact (Hin_rest r' Hin).
    + intros r' Hr' Hnot.
      assert (Hneq : r' <> r) by (intro E; subst r'; apply Hnot; left; reflexivity).
      assert (Hnot' : ~In r' rest) by (intro Hin; apply Hnot; right; exact Hin).
      specialize (Hout_rest r' Hr' Hnot'); rewrite (proj2 (Nat.eqb_neq _ _) Hneq) in Hout_rest; exact Hout_rest.
Qed.

Lemma lookup_bindings_copies : forall (rs : list nat) base (rho : nat -> nat -> nat)
    (ids : list nat) (env_orig : nat -> runtime_environment) (vals : nat -> list runtime_binding)
    (env_jam : runtime_environment),
  uj_ids_belowb base ids = true ->
  (forall r, In r rs -> env_matches base (rho r) (env_orig r) env_jam) ->
  (forall r, In r rs -> lookup_bindings (env_orig r) ids = Returned (vals r)) ->
  lookup_bindings env_jam (flat_map (fun r => map (rho r) ids) rs) = Returned (concat (map vals rs)).
Proof.
  induction rs as [|r rest IH]; intros base rho ids env_orig vals env_jam Hids Hmatch Hlook; cbn; [reflexivity|].
  rewrite lookup_bindings_app, (alpha_lookup_bindings base (rho r) (env_orig r) env_jam ids (Hmatch r (or_introl eq_refl)) Hids).
  rewrite (Hlook r (or_introl eq_refl)); cbn [bind_execution].
  rewrite (IH base rho ids env_orig vals env_jam Hids (fun x Hx => Hmatch x (or_intror Hx)) (fun x Hx => Hlook x (or_intror Hx))); reflexivity.
Qed.

Theorem checked_unroll_and_jam_tail_joint : forall iw parameters schema facts base u aligned
    outer_loop following candidate,
  unroll_and_jam_source_check iw parameters schema facts base u aligned outer_loop following = true ->
  unroll_and_jam_runtime_tail base u aligned outer_loop following = Some candidate ->
  forall cfg context base_mem env memory first_fuel second_fuel expected types out final other last,
    check_execution_context iw context = Returned tt ->
    admission_environment_models iw cfg (execution_access_context context) base_mem facts env ->
    contract_environment iw parameters schema cfg env ->
    eval_region_in_context first_fuel iw cfg context expected types (RegionDo outer_loop following) env memory = Returned (out, final) ->
    eval_region_in_context second_fuel iw cfg context expected types candidate env memory = Returned (other, last) ->
    out = other /\ final = last.
Proof.
  intros iw parameters schema facts base u aligned outer_loop following candidate Hcheck Hcand
    cfg context base_mem env memory first_fuel second_fuel expected types out final other last
    Hctx Hmodels [values [entries [arguments [Hcontract [Hattach Hpres]]]]] Hsrc Htgt.
  unfold unroll_and_jam_source_check in Hcheck.
  destruct outer_loop as [| | | | | | | | |lo M st iv oargs oinit ores otypes outer_body| |];
    try (rewrite !andb_false_r in Hcheck; discriminate).
  destruct oargs, oinit, ores, otypes; try (rewrite !andb_false_r in Hcheck; discriminate).
  destruct (split_struct_at_first_for outer_body) as [[[pre inner_instr] post]|] eqn:Esplit;
    [|rewrite !andb_false_r in Hcheck; discriminate].
  destruct inner_instr as [| | | | | | | | |k0 K ks inner_iv inner_args inner_init inner_results inner_types inner_body| |];
    try (rewrite !andb_false_r in Hcheck; discriminate).
  destruct (split_struct_region inner_body) as [[inner_instrs inner_exit] inner_yield_ids] eqn:Einner_split.
  destruct inner_exit; [|rewrite !andb_false_r in Hcheck; discriminate].
  destruct (split_struct_region post) as [[post_instrs post_exit] post_yield_ids] eqn:Epost_split.
  destruct post_exit; [|rewrite !andb_false_r in Hcheck; discriminate].
  destruct post_yield_ids; [|rewrite !andb_false_r in Hcheck; discriminate].
  destruct (tile_index_fact facts M) as [[M_lo M_end]|] eqn:EM_fact;
    [|rewrite !andb_false_r in Hcheck; discriminate].
  set (locals := uj_outer_locals pre inner_args inner_results inner_instrs post_instrs) in *.
  set (read_views := flat_map instr_load_views pre ++ region_load_views inner_body) in *.
  set (write_views := region_store_views post) in *.
  destruct (uj_option_map (find_parameter_view parameters) read_views) as [rposs|] eqn:Erposs;
    [|rewrite !andb_false_r in Hcheck; discriminate].
  destruct (uj_option_map (find_parameter_view parameters) write_views) as [wposs|] eqn:Ewposs;
    [|rewrite !andb_false_r in Hcheck; discriminate].
  repeat rewrite andb_true_iff in Hcheck.
  destruct Hcheck as [[Hu1 Hu2] [[[[[[[[[[[[[[[[[[[[[[[[[Hlo_exact Hst_exact] HM_lo] HM_lt] HM_end] Haligned_chk]
    Hk0_pres] HK_pres] Hks_pres] Hlen_args] Hlen_init] Hlen_res] Hlen_yield]
    Houter_ids] Hfoll_ids] Hfacts_below] Hiv_neq] Hiv_not_loc] Hiiv_not_loc] Hloc_abs]
    Hnd_args] Hnd_res] Hpre_ro] Hinner_ro] Hnd_params] Hsep]].
  apply Nat.leb_le in Hu1, Hu2.
  apply Z.leb_le in HM_lo, HM_end; apply Z.ltb_lt in HM_lt.
  apply Nat.eqb_eq in Hlen_args, Hlen_init, Hlen_res, Hlen_yield.
  apply negb_true_iff, Nat.eqb_neq in Hiv_neq.
  apply negb_true_iff in Hiv_not_loc, Hiiv_not_loc.
  assert (Hiv_notin : ~In iv locals).
  { intro Hin; assert (He : existsb (Nat.eqb iv) locals = true)
      by (apply existsb_exists; exists iv; split; [exact Hin|apply Nat.eqb_refl]); congruence. }
  assert (Hiiv_notin : ~In inner_iv locals).
  { intro Hin; assert (He : existsb (Nat.eqb inner_iv) locals = true)
      by (apply existsb_exists; exists inner_iv; split; [exact Hin|apply Nat.eqb_refl]); congruence. }
  pose proof (nat_nodupb_sound _ Hnd_params) as Hparams_nodup.
  pose proof (split_struct_at_first_for_sound _ _ _ _ Esplit) as [Houter_body_eq Hpre_prim].
  pose proof (split_struct_region_eq _ _ _ _ Einner_split) as Hinner_body_eq.
  pose proof (split_struct_region_eq _ _ _ _ Epost_split) as Hpost_eq.
  (* Unfold canonical candidate *)
  unfold unroll_and_jam_runtime_tail in Hcand; rewrite Esplit, Einner_split, Epost_split in Hcand.
  fold locals in Hcand.
  (* Extract loop bounds from facts *)
  pose proof (coalesce_exact_fact_models _ _ _ _ _ _ _ _ Hlo_exact Hmodels) as Hlo_env.
  pose proof (coalesce_exact_fact_models _ _ _ _ _ _ _ _ Hst_exact Hmodels) as Hst_env.
  destruct (tile_index_fact_models _ _ _ _ _ _ _ _ _ EM_fact Hmodels) as [M_val [HM_env [HM_wf HM_rng]]].
  assert (HM_bounds : 0 <= M_val < scalar_half iw Index) by lia.
  pose proof (index_half_modulus iw) as Hhalf; pose proof (uj_index_half_ge iw) as Hhalf_big.
  assert (Henv_ge_none : forall id, (base <= id)%nat -> env id = None)
    by (intros id Hge; eapply facts_ids_below_env_none; eassumption).
  (* Decompose ID bounds of outer_loop *)
  cbn [uj_instr_ids_belowb] in Houter_ids; apply andb_true_iff in Houter_ids as [Houter_hdr_ids Houter_body_ids].
  cbn [uj_ids_belowb forallb] in Houter_hdr_ids; repeat rewrite andb_true_iff in Houter_hdr_ids;
    destruct Houter_hdr_ids as [Hlo_lt [HM_lt_b [Hst_lt [Hiv_lt _]]]]; apply Nat.ltb_lt in Hlo_lt, HM_lt_b, Hst_lt, Hiv_lt.
  rewrite Houter_body_eq, region_ids_belowb_fold, andb_true_iff in Houter_body_ids;
    destruct Houter_body_ids as [Hpre_ids Hinner_and_post_ids].
  cbn [uj_region_ids_belowb] in Hinner_and_post_ids; apply andb_true_iff in Hinner_and_post_ids as [Hinner_ids Hpost_ids].
  cbn [uj_instr_ids_belowb] in Hinner_ids; apply andb_true_iff in Hinner_ids as [Hinner_hdr_ids Hinner_body_ids].
  cbn [uj_ids_belowb forallb] in Hinner_hdr_ids; repeat rewrite andb_true_iff in Hinner_hdr_ids;
    destruct Hinner_hdr_ids as [Hk0_lt [HK_lt [Hks_lt [Hiiv_lt Hinner_lists_ids]]]];
    apply Nat.ltb_lt in Hk0_lt, HK_lt, Hks_lt, Hiiv_lt.
  change (uj_ids_belowb base (inner_args ++ inner_init ++ inner_results) = true) in Hinner_lists_ids.
  rewrite !uj_ids_belowb_app, !andb_true_iff in Hinner_lists_ids;
    destruct Hinner_lists_ids as [Hargs_ids [Hinit_ids Hres_ids]].
  rewrite Hinner_body_eq, region_ids_belowb_fold, andb_true_iff in Hinner_body_ids;
    destruct Hinner_body_ids as [Hinner_instrs_ids Hinner_yield_ids].
  cbn [uj_region_ids_belowb] in Hinner_yield_ids.
  rewrite Hpost_eq, region_ids_belowb_fold, andb_true_iff in Hpost_ids;
    destruct Hpost_ids as [Hpost_instrs_ids _].
  (* Local IDs are absent in env *)
  assert (Hloc_env_none : forall id, In id (iv :: inner_iv :: locals) -> env id = None).
  { intros id Hin; eapply uj_fact_absent_env; [exact Hmodels|].
    rewrite forallb_forall in Hloc_abs; specialize (Hloc_abs id Hin); apply negb_true_iff in Hloc_abs; exact Hloc_abs. }
  assert (Hiv_none : env iv = None) by (apply Hloc_env_none; left; reflexivity).
  assert (Hiiv_none : env inner_iv = None) by (apply Hloc_env_none; right; left; reflexivity).
  (* Bound facts for k0, K, ks *)
  assert (Hfact_not_loc : forall x, uj_fact_present facts x = true -> x <> iv /\ ~In x locals).
  { intros x Hx; unfold uj_fact_present in Hx; specialize (Hmodels x); destruct (admission_lookup facts x); [|discriminate].
    destruct Hmodels as [? [Henv_x _]]; split; [intro E; subst x; congruence|intro Hin; pose proof (Hloc_env_none x (or_intror (or_intror Hin))); congruence]. }
  pose proof (Hfact_not_loc k0 Hk0_pres) as Hk0_not_loc.
  pose proof (Hfact_not_loc K HK_pres) as HK_not_loc.
  pose proof (Hfact_not_loc ks Hks_pres) as Hks_not_loc.
  (* Memory separation predicates *)
  set (read_alloc := fun a : nat => exists rpos d, In rpos rposs /\ argument_view values rpos = Some d /\ view_allocation d = a).
  set (write_alloc := fun a : nat => exists spos d, In spos wposs /\ argument_view values spos = Some d /\ view_allocation d = a).
  assert (Hdisj_rw : forall a, read_alloc a -> ~write_alloc a).
  { intros a [rpos [dr [Hr [Hvr Ear]]]] [spos [dw [Hs [Hvw Eaw]]]].
    rewrite forallb_forall in Hsep; specialize (Hsep rpos Hr); rewrite forallb_forall in Hsep; specialize (Hsep spos Hs).
    pose proof (contract_separated_allocations iw cfg parameters schema values entries Hcontract rpos spos dr dw Hsep Hvr Hvw) as Hdiff.
    congruence. }
  assert (Hread_views_bound : forall env', existing_bindings_preserved env env' ->
    load_views_bound env' read_views read_alloc).
  { intros env' Hext v Hv.
    pose proof (uj_option_map_some _ _ _ _ _ Erposs) as Hfa.
    destruct (uj_Forall2_In_l _ _ _ _ _ _ Hfa Hv) as [rpos [Hrpos Hfind]].
    destruct (parameter_view_runtime_layout iw cfg parameters schema values entries arguments env' v rpos
      Hparams_nodup Hcontract Hattach (fun id val H => Hext id val (Hpres id val H)) Hfind) as [b [d [Eb [Hlay Hview]]]].
    exists b, d; repeat split; try assumption; exists rpos, d; auto. }
  assert (Hwrite_views_bound : forall env', existing_bindings_preserved env env' ->
    store_views_bound env' write_views write_alloc).
  { intros env' Hext v Hv.
    pose proof (uj_option_map_some _ _ _ _ _ Ewposs) as Hfa.
    destruct (uj_Forall2_In_l _ _ _ _ _ _ Hfa Hv) as [spos [Hspos Hfind]].
    destruct (parameter_view_runtime_layout iw cfg parameters schema values entries arguments env' v spos
      Hparams_nodup Hcontract Hattach (fun id val H => Hext id val (Hpres id val H)) Hfind) as [b [d [Eb [Hlay Hview]]]].
    exists b, d; repeat split; try assumption; exists spos, d; auto. }
  (* Readonlyness of pre and inner_instrs *)
  assert (Hpre_ro_inst : forallb readonly_instructionb pre = true).
  { clear -Hpre_ro Hpre_prim; induction pre as [|x xs IH]; cbn in *; [reflexivity|].
    apply andb_true_iff in Hpre_ro as [Hr1 Hrr]; apply andb_true_iff in Hpre_prim as [Hp1 Hpr].
    destruct x; cbn in *; try discriminate; exact (IH Hrr Hpr). }
  assert (Hinner_instrs_ro : forallb readonly_instructionb inner_instrs = true).
  { rewrite Hinner_body_eq, readonly_regionb_fold, andb_true_iff in Hinner_ro; exact (proj1 Hinner_ro). }
  (* Helper membership in locals *)
  assert (Hpre_in_locals : forall id, In id (flat_map instruction_result_ids pre) -> In id locals).
  { intros id Hin; unfold locals, uj_outer_locals; rewrite uj_dedup_in; apply in_or_app; left.
    apply in_flat_map in Hin as [x [Hx Hid]]; apply in_flat_map; exists x; split; [exact Hx|apply instr_result_ids_in_defined; exact Hid]. }
  assert (Hargs_in_locals : forall id, In id inner_args -> In id locals).
  { intros id Hin; unfold locals, uj_outer_locals; rewrite uj_dedup_in; apply in_or_app; right; apply in_or_app; left; exact Hin. }
  assert (Hres_in_locals : forall id, In id inner_results -> In id locals).
  { intros id Hin; unfold locals, uj_outer_locals; rewrite uj_dedup_in; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact Hin. }
  assert (Hinner_in_locals : forall id, In id (flat_map instruction_result_ids inner_instrs) -> In id locals).
  { intros id Hin; unfold locals, uj_outer_locals; rewrite uj_dedup_in; apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left.
    apply in_flat_map in Hin as [x [Hx Hid]]; apply in_flat_map; exists x; split; [exact Hx|apply instr_result_ids_in_defined; exact Hid]. }
  assert (Hpost_in_locals : forall id, In id (flat_map instruction_result_ids post_instrs) -> In id locals).
  { intros id Hin; unfold locals, uj_outer_locals; rewrite uj_dedup_in; apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; apply in_or_app; right.
    apply in_flat_map in Hin as [x [Hx Hid]]; apply in_flat_map; exists x; split; [exact Hx|apply instr_result_ids_in_defined; exact Hid]. }
  (* Step 1: Decompose Source execution of RegionDo outer_loop following *)
  destruct first_fuel as [|first_fuel']; cbn [eval_region_in_context] in Hsrc; rewrite Hctx in Hsrc; cbn [bind_execution] in Hsrc; [discriminate|].
  destruct (eval_instruction_in_context iw cfg context first_fuel' (eval_region_in_context first_fuel' iw cfg context)
    (ForInstruction lo M st iv [] [] [] [] outer_body) env memory)
    as [[env_after_src m_after_src]|r| |r|r] eqn:Esrc_loop; cbn [bind_execution] in Hsrc; try discriminate.
  destruct (actual_loop_runtime_result first_fuel' iw cfg context lo M st iv [] [] [] [] outer_body env memory
    env_after_src m_after_src 0 M_val 1 [] Hctx Hlo_env HM_env Hst_env eq_refl Esrc_loop)
    as [src_ret [Hsrc_for Hsrc_bind]].
  assert (Hsrc_env_eq : env_after_src = env) by (destruct src_ret; cbn in Hsrc_bind; try discriminate; injection Hsrc_bind; auto).
  assert (Hsrc_ret_nil : src_ret = []) by (destruct src_ret; cbn in Hsrc_bind; try discriminate; reflexivity).
  subst env_after_src src_ret.
  rewrite (signed_nonnegative_index iw 0 ltac:(lia)), (signed_nonnegative_index iw M_val HM_bounds),
          (signed_nonnegative_index iw 1 ltac:(lia)) in Hsrc_for.
  (* Step 2: Decompose Candidate execution of c_u; q; blocked_loop; [tail_lo; tail_loop]; following *)
  set (Q := M_val / Z.of_nat u).
  assert (HQ_range : 0 <= Q <= M_val) by (unfold Q; split; [apply Z.div_pos|apply Z.div_le_upper_bound]; nia).
  assert (HQ_mul : Q * Z.of_nat u <= M_val).
  { unfold Q; pose proof (Z.div_mod M_val (Z.of_nat u) ltac:(lia)) as Hdm; pose proof (Z.mod_pos_bound M_val (Z.of_nat u) ltac:(lia)); nia. }
  set (rs := seq 0 u).
  set (pre_copies := flat_map (fun r => map (rename_structured_instruction (uj_outer_rename base iv locals r)) pre) rs).
  set (inner_copies := flat_map (fun r => map (rename_structured_instruction (uj_inner_rename base iv inner_iv locals r)) inner_instrs) rs).
  set (post_copies := flat_map (fun r => map (rename_structured_instruction (uj_outer_rename base iv locals r)) post_instrs) rs).
  set (jam_args := flat_map (fun r => map (uj_outer_rename base iv locals r) inner_args) rs).
  set (jam_init := flat_map (fun r => map (uj_outer_rename base iv locals r) inner_init) rs).
  set (jam_results := flat_map (fun r => map (uj_outer_rename base iv locals r) inner_results) rs).
  set (jam_types := flat_map (fun _ => inner_types) rs).
  set (jam_yields := flat_map (fun r => map (uj_inner_rename base iv inner_iv locals r) inner_yield_ids) rs).
  set (jammed_inner := ForInstruction k0 K ks (uj_k_jam_id base) jam_args jam_init jam_results jam_types
                         (fold_right RegionDo (RegionEnd YieldExit jam_yields) inner_copies)).
  set (blocked_body := fold_right RegionDo (RegionDo jammed_inner (fold_right RegionDo (RegionEnd YieldExit []) post_copies)) (uj_iv_prefix base u ++ pre_copies)).
  set (blocked_loop := ForInstruction lo (uj_q_id base) st (uj_io_id base) [] [] [] [] blocked_body).
  (* Core block-equivalence lemma for a single jammed iteration io with 0 <= io < Q *)
  assert (Hblock_equiv : forall env_q,
    environments_agree_below base env env_q ->
    env_q (uj_cu_id base) = Some (ScalarBinding (Bits Index (Z.of_nat u))) ->
    (forall id, (uj_io_id base <= id)%nat -> env_q id = None) ->
    forall blk_fuel io m0 m1 m2,
      0 <= io < Q ->
      run_offset_steps (io * Z.of_nat u) rs
        (ordinary_terminal_loop_body first_fuel' iw cfg context env iv [] [] outer_body) m0 m1 ->
      ordinary_terminal_loop_body blk_fuel iw cfg context env_q (uj_io_id base) [] [] blocked_body io [] m0 = Returned ([], m2) ->
      m2 = m1).
  { intros env_q Hq_agree Hq_cu Hq_none blk_fuel io m0 m1 m2 Hio Hsteps Hblk_iter.
    (* Step A: Unpack run_offset_steps into per-copy original executions on m_seq 0..u *)
    assert (Horig_steps : exists (m_seq : nat -> byte_memory)
      (env_iter env_pre env_inner : nat -> runtime_environment)
      (in_init in_out : nat -> list runtime_binding)
      (f_pre f_in f_post : nat -> nat),
      m_seq 0%nat = m0 /\ m_seq u = m1 /\
      (forall r, (r < u)%nat ->
        env_iter r = (fun x => if Nat.eqb x iv then Some (ScalarBinding (make_bits iw Index (io * Z.of_nat u + Z.of_nat r))) else env x) /\
        eval_instr_list (f_pre r) iw cfg context pre (env_iter r) m0 = Returned (env_pre r, m0) /\
        lookup_bindings (env_pre r) inner_init = Returned (in_init r) /\
        (exists k0v Kv ksv,
          (env_pre r) k0 = Some (ScalarBinding (Bits Index k0v)) /\
          (env_pre r) K = Some (ScalarBinding (Bits Index Kv)) /\
          (env_pre r) ks = Some (ScalarBinding (Bits Index ksv)) /\
          run_runtime_for (f_in r) iw inner_types
            (ordinary_terminal_loop_body (f_in r) iw cfg context (env_pre r) inner_iv inner_args inner_types inner_body)
            (signed_bits iw Index k0v) (signed_bits iw Index Kv) (signed_bits iw Index ksv) (in_init r) m0 = Returned (in_out r, m0)) /\
        bind_runtime_values (env_pre r) inner_results (in_out r) = Returned (env_inner r) /\
        (exists e_p, eval_instr_list (f_post r) iw cfg context post_instrs (env_inner r) (m_seq r) = Returned (e_p, m_seq (S r))))).
    { (* Extract inductively over seq start k *)
      assert (Hextract : forall k start cur_m final_m,
        (start + k <= u)%nat ->
        unchanged_outside write_alloc m0 cur_m ->
        run_offset_steps (io * Z.of_nat u) (seq start k)
          (ordinary_terminal_loop_body first_fuel' iw cfg context env iv [] [] outer_body) cur_m final_m ->
        exists (m_seq : nat -> byte_memory)
          (env_iter env_pre env_inner : nat -> runtime_environment)
          (in_init in_out : nat -> list runtime_binding)
          (f_pre f_in f_post : nat -> nat),
          m_seq start = cur_m /\ m_seq (start + k)%nat = final_m /\
          (forall r, (start <= r < start + k)%nat ->
            env_iter r = (fun x => if Nat.eqb x iv then Some (ScalarBinding (make_bits iw Index (io * Z.of_nat u + Z.of_nat r))) else env x) /\
            eval_instr_list (f_pre r) iw cfg context pre (env_iter r) m0 = Returned (env_pre r, m0) /\
            lookup_bindings (env_pre r) inner_init = Returned (in_init r) /\
            (exists k0v Kv ksv,
              (env_pre r) k0 = Some (ScalarBinding (Bits Index k0v)) /\
              (env_pre r) K = Some (ScalarBinding (Bits Index Kv)) /\
              (env_pre r) ks = Some (ScalarBinding (Bits Index ksv)) /\
              run_runtime_for (f_in r) iw inner_types
                (ordinary_terminal_loop_body (f_in r) iw cfg context (env_pre r) inner_iv inner_args inner_types inner_body)
                (signed_bits iw Index k0v) (signed_bits iw Index Kv) (signed_bits iw Index ksv) (in_init r) m0 = Returned (in_out r, m0)) /\
            bind_runtime_values (env_pre r) inner_results (in_out r) = Returned (env_inner r) /\
            (exists e_p, eval_instr_list (f_post r) iw cfg context post_instrs (env_inner r) (m_seq r) = Returned (e_p, m_seq (S r))))).
      { induction k as [|k IHk]; intros start cur_m final_m Hsk Hunc Hst; cbn [seq run_offset_steps] in Hst.
        - subst final_m; exists (fun _ => cur_m), (fun _ => env), (fun _ => env), (fun _ => env),
            (fun _ => []), (fun _ => []), (fun _ => 0%nat), (fun _ => 0%nat), (fun _ => 0%nat).
          rewrite Nat.add_0_r; split; [reflexivity|split; [reflexivity|intros r' Hr'; lia]].
        - destruct Hst as [m_next [Hiter Hrest]].
          unfold ordinary_terminal_loop_body in Hiter; cbn [bind_runtime_values] in Hiter.
          unfold bind_fresh in Hiter; rewrite Hiv_none in Hiter; cbn [bind_execution] in Hiter.
          set (ei := fun x => if Nat.eqb x iv then Some (ScalarBinding (make_bits iw Index (io * Z.of_nat u + Z.of_nat start))) else env x) in Hiter.
          assert (Hei_pres : existing_bindings_preserved env ei).
          { intros id v Hv; unfold ei; destruct (Nat.eqb id iv) eqn:Eq; [apply Nat.eqb_eq in Eq; subst id; congruence|exact Hv]. }
          rewrite Houter_body_eq in Hiter.
          apply (eval_region_fold_iff pre _ first_fuel' iw cfg context YieldExit [] ei cur_m [] m_next Hctx) in Hiter
            as [epre [m_pre [Epre Eafter_pre]]].
          assert (Hread_eq : forall a, read_alloc a -> cur_m a = m0 a)
            by (intros a Ha; apply Hunc; exact (Hdisj_rw a Ha)).
          assert (Hpre_views : load_views_bound ei (flat_map instr_load_views pre) read_alloc).
          { apply load_views_bound_app with (ys := region_load_views inner_body); exact (Hread_views_bound ei Hei_pres). }
          destruct (readonly_instr_list_mem_indep pre first_fuel' iw cfg context read_alloc cur_m m0 ei epre m_pre
            Hread_eq Hpre_ro_inst Hpre_views Epre) as [-> Epre_m0].
          assert (Hepre_pres : existing_bindings_preserved env epre).
          { intros id v Hv; eapply (eval_instr_list_preserves_existing _ _ _ _ _ _ _ _ _ Epre); exact (Hei_pres id v Hv). }
          set (f1 := (first_fuel' - List.length pre)%nat) in Eafter_pre.
          destruct f1 as [|f2]; cbn [eval_region_in_context] in Eafter_pre; rewrite Hctx in Eafter_pre; cbn [bind_execution] in Eafter_pre; [discriminate|].
          destruct (eval_instruction_in_context iw cfg context f2 (eval_region_in_context f2 iw cfg context)
            (ForInstruction k0 K ks inner_iv inner_args inner_init inner_results inner_types inner_body) epre cur_m)
            as [[einner m_in]|r| |r|r] eqn:Einner_cur; cbn [bind_execution] in Eafter_pre; try discriminate.
          assert (Hinner_views : load_views_bound epre (region_load_views inner_body) read_alloc).
          { apply load_views_bound_app with (xs := flat_map instr_load_views pre); exact (Hread_views_bound epre Hepre_pres). }
          destruct (readonly_instr_mem_indep f2 iw cfg context read_alloc cur_m m0
            (ForInstruction k0 K ks inner_iv inner_args inner_init inner_results inner_types inner_body)
            epre einner m_in Hread_eq Hinner_ro Hinner_views Einner_cur) as [-> Einner_m0].
          (* Extract k0, K, ks and run_runtime_for from Einner_m0 *)
          assert (Einner_parts : exists in_i in_o k0v Kv ksv,
            lookup_bindings epre inner_init = Returned in_i /\
            epre k0 = Some (ScalarBinding (Bits Index k0v)) /\
            epre K = Some (ScalarBinding (Bits Index Kv)) /\
            epre ks = Some (ScalarBinding (Bits Index ksv)) /\
            run_runtime_for f2 iw inner_types
              (ordinary_terminal_loop_body f2 iw cfg context epre inner_iv inner_args inner_types inner_body)
              (signed_bits iw Index k0v) (signed_bits iw Index Kv) (signed_bits iw Index ksv) in_i m0 = Returned (in_o, m0) /\
            bind_runtime_values epre inner_results in_o = Returned einner).
          { unfold eval_instruction_in_context in Einner_m0; rewrite Hctx in Einner_m0; cbn [bind_execution] in Einner_m0.
            destruct (lookup_scalar epre k0) as [lo_v|r| |r|r] eqn:Ek0; cbn [bind_execution] in Einner_m0; try discriminate.
            destruct (lookup_scalar epre K) as [hi_v|r| |r|r] eqn:EK; cbn [bind_execution] in Einner_m0; try discriminate.
            destruct (lookup_scalar epre ks) as [st_v|r| |r|r] eqn:Eks; cbn [bind_execution] in Einner_m0; try discriminate.
            destruct (lookup_bindings epre inner_init) as [in_i|r| |r|r] eqn:Eini; cbn [bind_execution] in Einner_m0; try discriminate.
            destruct (Nat.eqb (List.length inner_args) (List.length inner_types) && Nat.eqb (List.length inner_results) (List.length inner_types)); [|discriminate].
            unfold bind_instruction_results, eval_runtime_for, eval_typed_for in Einner_m0.
            destruct (scalar_arguments_check iw [Index; Index; Index] [lo_v; hi_v; st_v] && runtime_arguments_check iw inner_types in_i) eqn:Echk; [|discriminate].
            destruct lo_v as [[|] k0v|]; destruct hi_v as [[|] Kv|]; destruct st_v as [[|] ksv|];
              cbn [scalar_arguments_check value_type scalar_type_eqb andb] in Echk;
              rewrite ?andb_false_r in Echk; try discriminate.
            destruct (0 <? signed_bits iw Index ksv)%Z; [|discriminate].
            unfold lookup_scalar in Ek0, EK, Eks;
              destruct (epre k0) as [[v| | |]|]; try discriminate; injection Ek0 as ->;
              destruct (epre K) as [[v| | |]|]; try discriminate; injection EK as ->;
              destruct (epre ks) as [[v| | |]|]; try discriminate; injection Eks as ->.
            change (bind_execution
              (run_runtime_for f2 iw inner_types
                (ordinary_terminal_loop_body f2 iw cfg context epre inner_iv inner_args inner_types inner_body)
                (signed_bits iw Index k0v) (signed_bits iw Index Kv) (signed_bits iw Index ksv) in_i m0)
              (fun '(vs, mm) => bind_execution (bind_runtime_values epre inner_results vs) (fun nx => Returned (nx, mm))) = Returned (einner, m0)) in Einner_m0.
            destruct (run_runtime_for f2 iw inner_types
              (ordinary_terminal_loop_body f2 iw cfg context epre inner_iv inner_args inner_types inner_body)
              (signed_bits iw Index k0v) (signed_bits iw Index Kv) (signed_bits iw Index ksv) in_i m0)
              as [[in_o m_in']|r| |r|r] eqn:Er; cbn [bind_execution] in Einner_m0; try discriminate.
            destruct (bind_runtime_values epre inner_results in_o) as [e'|r| |r|r] eqn:Eb; cbn [bind_execution] in Einner_m0; try discriminate.
            injection Einner_m0 as <- <-; exists in_i, in_o, k0v, Kv, ksv; repeat split; assumption || reflexivity. }
          destruct Einner_parts as [in_i [in_o [k0v [Kv [ksv [Eini [Ek0 [EK [Eks [Erun_in Ebind_in]]]]]]]]]].
          (* Extract post execution and framing *)
          assert (Heinner_pres : existing_bindings_preserved env einner).
          { intros id v Hv; eapply (bind_runtime_values_preserves_existing _ _ _ _ Ebind_in); exact (Hepre_pres id v Hv). }
          assert (Hunc_next : unchanged_outside write_alloc m0 m_next).
          { eapply region_store_frame; [exact (Hwrite_views_bound einner Heinner_pres)|exact Hunc|exact Eafter_pre]. }
          rewrite Hpost_eq in Eafter_pre.
          apply (eval_region_fold_iff post_instrs (RegionEnd YieldExit []) f2 iw cfg context YieldExit [] einner cur_m [] m_next Hctx) in Eafter_pre
            as [epost [m_post [Epost Epost_end]]].
          assert (Hm_post_eq : m_post = m_next).
          { destruct (f2 - List.length post_instrs)%nat; cbn [eval_region_in_context] in Epost_end; rewrite Hctx in Epost_end; cbn in Epost_end; try discriminate.
            injection Epost_end; auto. }
          subst m_post.
          (* Recurse on remaining steps *)
          destruct (IHk (S start) m_next final_m ltac:(lia) Hunc_next Hrest)
            as [m_seq' [ei' [epre' [ein' [ini' [ino' [fp' [fi' [fpo' [Hms_s [Hms_e Hrec]]]]]]]]]]].
          exists (fun idx => if Nat.eqb idx start then cur_m else m_seq' idx),
                 (fun r => if Nat.eqb r start then ei else ei' r),
                 (fun r => if Nat.eqb r start then epre else epre' r),
                 (fun r => if Nat.eqb r start then einner else ein' r),
                 (fun r => if Nat.eqb r start then in_i else ini' r),
                 (fun r => if Nat.eqb r start then in_o else ino' r),
                 (fun r => if Nat.eqb r start then first_fuel' else fp' r),
                 (fun r => if Nat.eqb r start then f2 else fi' r),
                 (fun r => if Nat.eqb r start then f2 else fpo' r).
          split; [|split].
          * rewrite Nat.eqb_refl; reflexivity.
          * rewrite (proj2 (Nat.eqb_neq (start + S k)%nat start) ltac:(lia)); replace (start + S k)%nat with (S start + k)%nat by lia; exact Hms_e.
          * intros idx Hr; destruct (Nat.eq_dec idx start) as [->|Hneq].
            -- rewrite Nat.eqb_refl; rewrite (proj2 (Nat.eqb_neq (S start) start) ltac:(lia)), Hms_s.
               split; [reflexivity|split; [exact Epre_m0|split; [exact Eini|
                 split; [exists k0v, Kv, ksv; split; [exact Ek0|split; [exact EK|split; [exact Eks|exact Erun_in]]]|
                 split; [exact Ebind_in|exists epost; exact Epost]]]]].
            -- rewrite (proj2 (Nat.eqb_neq idx start) Hneq), (proj2 (Nat.eqb_neq (S idx) start) ltac:(lia)).
               exact (Hrec idx ltac:(lia)). }
      destruct (Hextract u 0%nat m0 m1 ltac:(lia) (fun _ _ => eq_refl) Hsteps)
        as [m_seq [ei [epre [ein [ini [ino [fp [fi [fpo [Hm0 [Hmu Hrec]]]]]]]]]]].
      exists m_seq, ei, epre, ein, ini, ino, fp, fi, fpo; split; [exact Hm0|split; [exact Hmu|intros idx Hr; exact (Hrec idx ltac:(lia))]]. }
    destruct Horig_steps as [m_seq [env_iter [env_pre [env_inner [in_init [in_out [f_pre [f_in [f_post [Hm0 [Hmu Horig_r]]]]]]]]]]].
    (* Step B: Unpack Target blocked_body execution *)
    unfold ordinary_terminal_loop_body in Hblk_iter; cbn [bind_runtime_values] in Hblk_iter.
    unfold bind_fresh in Hblk_iter; rewrite (Hq_none _ (Nat.le_refl _)) in Hblk_iter; cbn [bind_execution] in Hblk_iter.
    assert (Hwf_io : value_well_formed iw (Bits Index io)) by (unfold value_well_formed; lia).
    unfold make_bits in Hblk_iter; rewrite (normalize_bits_small _ _ _ Hwf_io) in Hblk_iter.
    set (env_io := fun other => if Nat.eqb other (uj_io_id base) then Some (ScalarBinding (Bits Index io)) else env_q other) in Hblk_iter.
    unfold blocked_body in Hblk_iter.
    apply (eval_region_fold_iff (uj_iv_prefix base u ++ pre_copies) _ blk_fuel iw cfg context YieldExit [] env_io m0 [] m2 Hctx) in Hblk_iter
      as [env_pre_all [m_pre_all [Eiv_pre Eafter_pre_all]]].
    apply eval_instr_list_app in Eiv_pre as [env_iv_all [m_iv_all [Eiv Epre_copies]]].
    (* Evaluate uj_iv_prefix *)
    destruct (uj_iv_prefix_eval iw cfg context base u io env_io m0 Hctx Hu1 Hu2 ltac:(lia) ltac:(nia)
      ltac:(unfold env_io; rewrite (proj2 (Nat.eqb_neq (uj_cu_id base) (uj_io_id base)) ltac:(unfold uj_cu_id, uj_io_id; lia)); exact Hq_cu)
      ltac:(unfold env_io; rewrite Nat.eqb_refl; reflexivity)
      ltac:(intros id Hid; unfold env_io; rewrite (proj2 (Nat.eqb_neq id (uj_io_id base)) ltac:(unfold uj_base_i_id, uj_io_id in *; lia)); apply Hq_none; unfold uj_base_i_id, uj_io_id in *; lia)
      blk_fuel env_iv_all m_iv_all Eiv)
      as [-> [Hiv_low [Hiv_hi Hiv_vals]]].
    (* env_matches for all r < u at entry of pre_copies *)
    assert (Hmatch_pre0 : forall r, (r < u)%nat -> env_matches base (uj_outer_rename base iv locals r) (env_iter r) env_iv_all).
    { intros r Hr id Hid.
      destruct (Horig_r r Hr) as [Hei _]; rewrite Hei.
      unfold uj_outer_rename; destruct (Nat.eqb id iv) eqn:Eiv_eq.
      - rewrite (Hiv_vals r Hr).
        assert (Hwf_ir : value_well_formed iw (Bits Index (io * Z.of_nat u + Z.of_nat r))) by (unfold value_well_formed; nia).
        unfold make_bits; rewrite (normalize_bits_small _ _ _ Hwf_ir); reflexivity.
      - destruct (uj_index_of locals id) as [j|] eqn:Ej.
        + pose proof (proj1 (uj_index_of_some_in _ _ _ Ej)) as Hin_loc.
          rewrite (Hiv_hi (uj_local_base base + r * List.length locals + j)%nat ltac:(lia)), (Hloc_env_none id (or_intror (or_intror Hin_loc))); reflexivity.
        + rewrite (Hiv_low id Hid); unfold env_io; rewrite (proj2 (Nat.eqb_neq id (uj_io_id base)) ltac:(unfold uj_io_id; lia)).
          symmetry; exact (Hq_agree id Hid). }
    (* Evaluate pre_copies *)
    destruct (run_renamed_copies_readonly rs base u (uj_outer_rename base iv locals) pre locals iw cfg context
      (blk_fuel - List.length (uj_iv_prefix base u))%nat env_iv_all m0 env_pre_all m_pre_all env_iter env_pre f_pre
      Hctx (seq_NoDup _ _) (fun r Hr => ltac:(apply in_seq in Hr; lia))
      (fun r Hr a b Ha Hb => uj_outer_rename_inj base iv locals u r a b ltac:(apply in_seq in Hr; lia) Hu2 Ha Hb)
      (fun r id Hr Hid => uj_outer_rename_local_range base iv locals r id Hiv_notin (Hpre_in_locals id Hid))
      (fun r1 r2 id Hr1 Hneq Hid => uj_outer_rename_not_in_other_copy base iv locals u r1 r2 id Hr1 Hu2 Hneq Hid)
      Hpre_ids Hpre_ro_inst Hmatch_pre0
      (fun r Hr => proj1 (proj2 (Horig_r r ltac:(apply in_seq in Hr; lia))))
      Epre_copies) as [-> [Hmatch_pre_all _]].
    (* Step C: Evaluate jammed_inner *)
    set (f_blk1 := (blk_fuel - List.length (uj_iv_prefix base u ++ pre_copies))%nat) in Eafter_pre_all.
    destruct f_blk1 as [|f_blk2]; cbn [eval_region_in_context] in Eafter_pre_all; rewrite Hctx in Eafter_pre_all; cbn [bind_execution] in Eafter_pre_all; [discriminate|].
    destruct (eval_instruction_in_context iw cfg context f_blk2 (eval_region_in_context f_blk2 iw cfg context)
      jammed_inner env_pre_all m0) as [[env_post0 m_after_jam]|r| |r|r] eqn:Ejam_inst; cbn [bind_execution] in Eafter_pre_all; try discriminate.
    (* Extract k0, K, ks from copy 0 (which exists since u >= 2) *)
    assert (H0_lt : (0 < u)%nat) by lia.
    assert (H0_in : In 0%nat rs) by (apply in_seq; lia).
    destruct (Horig_r 0%nat H0_lt) as [_ [_ [_ [[k0v [Kv [ksv [Ek0_0 [EK_0 [Eks_0 _]]]]]] _]]]].
    assert (Hk0_all : env_pre_all k0 = Some (ScalarBinding (Bits Index k0v))).
    { rewrite <- (uj_outer_rename_outside base iv locals 0%nat k0 (proj1 Hk0_not_loc) (proj2 Hk0_not_loc)).
      rewrite (Hmatch_pre_all 0%nat H0_in k0 Hk0_lt); exact Ek0_0. }
    assert (HK_all : env_pre_all K = Some (ScalarBinding (Bits Index Kv))).
    { rewrite <- (uj_outer_rename_outside base iv locals 0%nat K (proj1 HK_not_loc) (proj2 HK_not_loc)).
      rewrite (Hmatch_pre_all 0%nat H0_in K HK_lt); exact EK_0. }
    assert (Hks_all : env_pre_all ks = Some (ScalarBinding (Bits Index ksv))).
    { rewrite <- (uj_outer_rename_outside base iv locals 0%nat ks (proj1 Hks_not_loc) (proj2 Hks_not_loc)).
      rewrite (Hmatch_pre_all 0%nat H0_in ks Hks_lt); exact Eks_0. }
    assert (Hjam_init_look : lookup_bindings env_pre_all jam_init = Returned (concat (map in_init rs))).
    { eapply lookup_bindings_copies; [exact Hinit_ids|exact Hmatch_pre_all|].
      intros r Hr; exact (proj1 (proj2 (proj2 (Horig_r r ltac:(apply in_seq in Hr; lia))))). }
    destruct (actual_loop_runtime_result f_blk2 iw cfg context k0 K ks (uj_k_jam_id base) jam_args jam_init jam_results jam_types
      (fold_right RegionDo (RegionEnd YieldExit jam_yields) inner_copies) env_pre_all m0 env_post0 m_after_jam
      k0v Kv ksv (concat (map in_init rs)) Hctx Hk0_all HK_all Hks_all Hjam_init_look Ejam_inst)
      as [jam_ret [Hjam_for Hjam_bind]].
    (* Construct jammed_branch list for rs = seq 0 u *)
    set (mk_branch := fun r =>
      {| jb_fuel := f_in r;
         jb_body := ordinary_terminal_loop_body (f_in r) iw cfg context (env_pre r) inner_iv inner_args inner_types inner_body;
         jb_init := in_init r;
         jb_out  := in_out r |}).
    set (branches := map mk_branch rs).
    assert (Hbr_types : flat_map (fun _ => inner_types) branches = jam_types)
      by (unfold branches, jam_types; clear; induction rs; cbn; [reflexivity|f_equal; assumption]).
    assert (Hbr_init : concat (map jb_init branches) = concat (map in_init rs))
      by (unfold branches; rewrite map_map; reflexivity).
    assert (Hbr_out : concat (map jb_out branches) = concat (map in_out rs))
      by (unfold branches; rewrite map_map; reflexivity).
    assert (Hjam_eq : jam_ret = concat (map in_out rs) /\ m_after_jam = m0).
    { rewrite <- Hbr_out; rewrite <- Hbr_types, <- Hbr_init in Hjam_for.
      eapply jammed_run_runtime_for_joint with (branches := branches); [| | |exact Hjam_for].
      - intros b Hb; apply in_map_iff in Hb as [r [<- Hr]].
        assert (Hr_lt : (r < u)%nat) by (apply in_seq in Hr; lia).
        destruct (Horig_r r Hr_lt) as [_ [_ [_ [[k0v' [Kv' [ksv' [Ek0' [EK' [Eks' Hrun']]]]]] _]]]].
        assert (Ek0_eq : k0v' = k0v).
        { pose proof (Hmatch_pre_all r Hr k0 Hk0_lt) as H1.
          rewrite (uj_outer_rename_outside base iv locals r k0 (proj1 Hk0_not_loc) (proj2 Hk0_not_loc)) in H1.
          rewrite Hk0_all, Ek0' in H1; injection H1; auto. }
        assert (EK_eq : Kv' = Kv).
        { pose proof (Hmatch_pre_all r Hr K HK_lt) as H1.
          rewrite (uj_outer_rename_outside base iv locals r K (proj1 HK_not_loc) (proj2 HK_not_loc)) in H1.
          rewrite HK_all, EK' in H1; injection H1; auto. }
        assert (Eks_eq : ksv' = ksv).
        { pose proof (Hmatch_pre_all r Hr ks Hks_lt) as H1.
          rewrite (uj_outer_rename_outside base iv locals r ks (proj1 Hks_not_loc) (proj2 Hks_not_loc)) in H1.
          rewrite Hks_all, Eks' in H1; injection H1; auto. }
        subst k0v' Kv' ksv'; exact Hrun'.
      - intros b cur vs m' out' Hb Ebody; apply in_map_iff in Hb as [r [<- Hr]].
        unfold mk_branch in Ebody; cbn [jb_body] in Ebody; unfold ordinary_terminal_loop_body in Ebody.
        destruct (bind_runtime_values (env_pre r) (inner_iv :: inner_args) (ScalarBinding (make_bits iw Index cur) :: vs))
          as [le|re| |re|re]; cbn [bind_execution] in Ebody; try discriminate.
        eapply readonly_region_memory; [exact Hinner_ro|exact Ebody].
      - (* Single jammed inner iteration! *)
        intros cur cur_inits nexts next_jam m_mid Hfa Hl1 Hl2 Ebj.
        unfold ordinary_terminal_loop_body in Ebj; cbn [bind_runtime_values] in Ebj.
        assert (Hk_jam_none : env_pre_all (uj_k_jam_id base) = None).
        { rewrite (eval_instr_list_outside_results _ _ _ _ _ _ _ _ _ Epre_copies (uj_k_jam_id base)).
          - rewrite (eval_instr_list_outside_results _ _ _ _ _ _ _ _ _ Eiv (uj_k_jam_id base)).
            + unfold env_io; rewrite (proj2 (Nat.eqb_neq (uj_k_jam_id base) (uj_io_id base)) ltac:(unfold uj_k_jam_id, uj_io_id; lia)).
              apply Hq_none; unfold uj_k_jam_id, uj_io_id; lia.
            + clear -Hu2; unfold uj_iv_prefix, uj_runtime_binary, uj_runtime_constant, tile_index_constant, uj_k_jam_id, uj_base_i_id, uj_c_r_id, uj_iv_r_id.
              cbn; intros [H|Hin]; [lia|].
              apply in_flat_map in Hin as [x [Hx Hix]]; apply in_flat_map in Hx as [r [_ Hx]].
              destruct Hx as [<-|[<-|[]]]; cbn in Hix; destruct Hix as [H|[]]; lia.
          - intro Hin; apply in_flat_map in Hin as [yi [Hyi Hin]].
            apply in_flat_map in Hyi as [r [Hr Hyi]]; apply in_map_iff in Hyi as [xi [<- Hxi]].
            rewrite rename_instruction_result_ids in Hin; apply in_map_iff in Hin as [zid [Ezid Hzid]].
            assert (Hres : In zid (flat_map instruction_result_ids pre)) by (apply in_flat_map; exists xi; auto).
            pose proof (uj_outer_rename_local_range base iv locals r zid Hiv_notin (Hpre_in_locals zid Hres)) as Hrng.
            unfold uj_k_jam_id, uj_local_base in *; lia. }
        unfold bind_fresh in Ebj; rewrite Hk_jam_none in Ebj; cbn [bind_execution] in Ebj.
        set (env_kjam := fun other => if Nat.eqb other (uj_k_jam_id base) then Some (ScalarBinding (make_bits iw Index cur)) else env_pre_all other) in Ebj.
        destruct (bind_runtime_values env_kjam jam_args (concat cur_inits)) as [env_k0|re| |re|re] eqn:Ebind_args;
          cbn [bind_execution] in Ebj; try discriminate.
        (* Convert cur_inits and nexts into functions of r < u *)
        set (ci_f := fun r => nth r cur_inits []).
        set (nx_f := fun r => nth r nexts []).
        assert (Hcur_eq : cur_inits = map ci_f rs).
        { unfold branches in Hl1; rewrite length_map in Hl1.
          apply nth_ext with (d := []) (d' := []); [rewrite length_map; exact Hl1|].
          intros idx Hidx; rewrite (nth_indep (map ci_f rs) [] (ci_f 0%nat)) by (rewrite length_map; lia).
          rewrite map_nth; unfold rs, ci_f; rewrite seq_nth; [reflexivity|unfold rs in Hl1; rewrite length_seq in Hl1; lia]. }
        assert (Hnx_eq : nexts = map nx_f rs).
        { unfold branches in Hl2; rewrite length_map in Hl2.
          apply nth_ext with (d := []) (d' := []); [rewrite length_map; exact Hl2|].
          intros idx Hidx; rewrite (nth_indep (map nx_f rs) [] (nx_f 0%nat)) by (rewrite length_map; lia).
          rewrite map_nth; unfold rs, nx_f; rewrite seq_nth; [reflexivity|unfold rs in Hl2; rewrite length_seq in Hl2; lia]. }
        assert (Hstep_r : forall r, (r < u)%nat ->
          exists env_kr env_k_end,
            bind_runtime_values (env_pre r) (inner_iv :: inner_args) (ScalarBinding (make_bits iw Index cur) :: ci_f r) = Returned env_kr /\
            eval_instr_list (f_in r) iw cfg context inner_instrs env_kr m0 = Returned (env_k_end, m0) /\
            lookup_bindings env_k_end inner_yield_ids = Returned (nx_f r)).
        { intros r Hr.
          assert (Hr_len : (r < List.length branches)%nat) by (unfold branches, rs; rewrite length_map, length_seq; exact Hr).
          assert (Hbr_nth : nth_error branches r = Some (mk_branch r)).
          { unfold branches, rs; rewrite nth_error_map, uj_seq_nth_error by exact Hr; reflexivity. }
          assert (Hcomb_nth : nth_error (combine cur_inits nexts) r = Some (ci_f r, nx_f r)).
          { rewrite Hcur_eq, Hnx_eq; unfold rs; apply uj_nth_error_combine;
              rewrite nth_error_map, uj_seq_nth_error by exact Hr; reflexivity. }
          pose proof (uj_Forall2_nth_error _ _ _ _ _ r _ _ Hfa Hbr_nth Hcomb_nth) as Hfa_r; cbn [fst snd] in Hfa_r.
          unfold mk_branch in Hfa_r; cbn [jb_body] in Hfa_r; unfold ordinary_terminal_loop_body in Hfa_r.
          destruct (bind_runtime_values (env_pre r) (inner_iv :: inner_args) (ScalarBinding (make_bits iw Index cur) :: ci_f r))
            as [env_kr|re| |re|re] eqn:Ebr; cbn [bind_execution] in Hfa_r; try discriminate.
          rewrite Hinner_body_eq in Hfa_r.
          apply (eval_region_fold_iff inner_instrs (RegionEnd YieldExit inner_yield_ids) (f_in r) iw cfg context YieldExit inner_types env_kr m0 (nx_f r) m0 Hctx)
            in Hfa_r as [env_k_end [m_ke [Eik Eend]]].
          assert (Hm_ke : m_ke = m0) by (eapply eval_instr_list_readonly_memory; [exact Hinner_instrs_ro|exact Eik]); subst m_ke.
          destruct ((f_in r) - List.length inner_instrs)%nat; cbn [eval_region_in_context] in Eend; rewrite Hctx in Eend; cbn in Eend; [discriminate|].
          unfold check_runtime_region_result, check_typed_region_result in Eend.
          destruct (lookup_bindings env_k_end inner_yield_ids) as [vs|re| |re|re] eqn:Elook; cbn [bind_execution] in Eend; try discriminate.
          destruct (runtime_arguments_check iw inner_types vs); [|discriminate]; injection Eend as ->; exists env_kr, env_k_end; auto. }
        (* Bind inner_iv in env_pre r -> env_k_iv r *)
        assert (Hpre_iiv_none : forall r, (r < u)%nat -> (env_pre r) inner_iv = None).
        { intros r Hr; destruct (Hstep_r r Hr) as [ekr [_ [Ebr _]]]; cbn [bind_runtime_values] in Ebr.
          unfold bind_fresh in Ebr; destruct ((env_pre r) inner_iv); [discriminate|reflexivity]. }
        set (env_k_iv := fun r other => if Nat.eqb other inner_iv then Some (ScalarBinding (make_bits iw Index cur)) else (env_pre r) other).
        assert (Hmatch_kjam : forall r, (r < u)%nat -> env_matches base (uj_inner_rename base iv inner_iv locals r) (env_k_iv r) env_kjam).
        { intros r Hr id Hid; unfold uj_inner_rename, env_k_iv, env_kjam.
          destruct (Nat.eqb id inner_iv) eqn:Eq.
          - rewrite Nat.eqb_refl; reflexivity.
          - rewrite (proj2 (Nat.eqb_neq _ _) (uj_outer_rename_not_k_jam base iv locals u r id Hr Hu2 Hid)).
            exact (Hmatch_pre_all r ltac:(apply in_seq; lia) id Hid). }
        (* Bind inner_args for all copies *)
        assert (Hbind_orig_args : forall r, In r rs ->
          exists ekr, bind_runtime_values (env_k_iv r) inner_args (ci_f r) = Returned ekr /\
            exists eke, eval_instr_list (f_in r) iw cfg context inner_instrs ekr m0 = Returned (eke, m0) /\
            lookup_bindings eke inner_yield_ids = Returned (nx_f r)).
        { intros r Hr; destruct (Hstep_r r ltac:(apply in_seq in Hr; lia)) as [ekr [eke [Ebr [Eik Elook]]]].
          cbn [bind_runtime_values] in Ebr; unfold bind_fresh in Ebr; rewrite (Hpre_iiv_none r ltac:(apply in_seq in Hr; lia)) in Ebr; cbn [bind_execution] in Ebr.
          exists ekr; split; [exact Ebr|exists eke; auto]. }
        (* Build env_kr_f and env_ke_f cleanly without choice via eval_instr_list determinism *)
        set (env_kr_f := fun r =>
          match bind_runtime_values (env_k_iv r) inner_args (ci_f r) with Returned e => e | _ => env_k_iv r end).
        set (env_ke_f := fun r =>
          match eval_instr_list (f_in r) iw cfg context inner_instrs (env_kr_f r) m0 with Returned (e, _) => e | _ => env_kr_f r end).
        assert (Hkr_spec : forall r, In r rs -> bind_runtime_values (env_k_iv r) inner_args (ci_f r) = Returned (env_kr_f r)).
        { intros r Hr; destruct (Hbind_orig_args r Hr) as [ekr [Ebr _]]; unfold env_kr_f; rewrite Ebr; reflexivity. }
        assert (Hke_spec : forall r, In r rs ->
          eval_instr_list (f_in r) iw cfg context inner_instrs (env_kr_f r) m0 = Returned (env_ke_f r, m0) /\
          lookup_bindings (env_ke_f r) inner_yield_ids = Returned (nx_f r)).
        { intros r Hr; destruct (Hbind_orig_args r Hr) as [ekr [Ebr [eke [Eik Elook]]]].
          assert (Hekr_eq : env_kr_f r = ekr) by (unfold env_kr_f; rewrite Ebr; reflexivity).
          rewrite Hekr_eq; unfold env_ke_f; rewrite Hekr_eq, Eik; auto. }
        (* Relate jam_args = flat_map (map inner_rename inner_args) since ~In inner_iv inner_args *)
        assert (Hargs_rename_eq : jam_args = flat_map (fun r => map (uj_inner_rename base iv inner_iv locals r) inner_args) rs).
        { unfold jam_args; rewrite !flat_map_concat_map; f_equal; apply map_ext; intros r; apply map_ext_in; intros a Ha.
          symmetry; apply uj_inner_rename_other; intro E; subst a; exact (Hiiv_notin (Hargs_in_locals inner_iv Ha)). }
        rewrite Hargs_rename_eq, Hcur_eq in Ebind_args.
        destruct (bind_runtime_values_copies_match rs base u (uj_inner_rename base iv inner_iv locals)
          inner_args locals env_k_iv env_kr_f ci_f env_kjam env_k0
          (seq_NoDup _ _) (fun r Hr => ltac:(apply in_seq in Hr; lia))
          (fun r Hr a b Ha Hb => uj_inner_rename_inj base iv inner_iv locals u r a b ltac:(apply in_seq in Hr; lia) Hu2 Ha Hb)
          Hargs_ids
          (fun r id Hr Hid =>
            ltac:(rewrite uj_inner_rename_other by (intro E; subst id; exact (Hiiv_notin (Hargs_in_locals inner_iv Hid)));
                  exact (uj_outer_rename_local_range base iv locals r id Hiv_notin (Hargs_in_locals id Hid))))
          (fun r1 r2 id Hr1 Hneq Hid => uj_inner_rename_not_in_other_copy base iv inner_iv locals u r1 r2 id Hr1 Hu2 Hneq Hid)
          Hmatch_kjam Hkr_spec Ebind_args) as [Hmatch_k0 _].
        (* Evaluate inner_copies + RegionEnd YieldExit jam_yields *)
        rewrite Hbr_types in Ebj.
        apply (eval_region_fold_iff inner_copies (RegionEnd YieldExit jam_yields) f_blk2 iw cfg context YieldExit jam_types env_k0 m0 next_jam m_mid Hctx)
          in Ebj as [env_k_all [m_k_all [Eic Eend_jam]]].
        destruct (run_renamed_copies_readonly rs base u (uj_inner_rename base iv inner_iv locals) inner_instrs locals iw cfg context
          f_blk2 env_k0 m0 env_k_all m_k_all env_kr_f env_ke_f f_in
          Hctx (seq_NoDup _ _) (fun r Hr => ltac:(apply in_seq in Hr; lia))
          (fun r Hr a b Ha Hb => uj_inner_rename_inj base iv inner_iv locals u r a b ltac:(apply in_seq in Hr; lia) Hu2 Ha Hb)
          (fun r id Hr Hid =>
            ltac:(rewrite uj_inner_rename_other by (intro E; subst id; exact (Hiiv_notin (Hinner_in_locals inner_iv Hid)));
                  exact (uj_outer_rename_local_range base iv locals r id Hiv_notin (Hinner_in_locals id Hid))))
          (fun r1 r2 id Hr1 Hneq Hid => uj_inner_rename_not_in_other_copy base iv inner_iv locals u r1 r2 id Hr1 Hu2 Hneq Hid)
          Hinner_instrs_ids Hinner_instrs_ro (fun r Hr => Hmatch_k0 r ltac:(apply in_seq; lia))
          (fun r Hr => proj1 (Hke_spec r Hr)) Eic) as [-> [Hmatch_k_all _]].
        destruct (f_blk2 - List.length inner_copies)%nat; cbn [eval_region_in_context] in Eend_jam; rewrite Hctx in Eend_jam; cbn in Eend_jam; [discriminate|].
        unfold check_runtime_region_result, check_typed_region_result, jam_yields in Eend_jam.
        rewrite (lookup_bindings_copies rs base (uj_inner_rename base iv inner_iv locals) inner_yield_ids env_ke_f nx_f env_k_all
          Hinner_yield_ids Hmatch_k_all (fun r Hr => proj2 (Hke_spec r Hr))) in Eend_jam; cbn [bind_execution] in Eend_jam.
        destruct (runtime_arguments_check iw jam_types (concat (map nx_f rs))); [|discriminate].
        injection Eend_jam as <- <-; rewrite Hnx_eq; auto. }
    destruct Hjam_eq as [-> ->].
    (* Step D: Bind jam_results and evaluate post_copies *)
    unfold jam_results in Hjam_bind.
    destruct (bind_runtime_values_copies_match rs base u (uj_outer_rename base iv locals)
      inner_results locals env_pre env_inner in_out env_pre_all env_post0
      (seq_NoDup _ _) (fun r Hr => ltac:(apply in_seq in Hr; lia))
      (fun r Hr a b Ha Hb => uj_outer_rename_inj base iv locals u r a b ltac:(apply in_seq in Hr; lia) Hu2 Ha Hb)
      Hres_ids
      (fun r id Hr Hid => uj_outer_rename_local_range base iv locals r id Hiv_notin (Hres_in_locals id Hid))
      (fun r1 r2 id Hr1 Hneq Hid => uj_outer_rename_not_in_other_copy base iv locals u r1 r2 id Hr1 Hu2 Hneq Hid)
      (fun r Hr => Hmatch_pre_all r ltac:(apply in_seq; lia))
      (fun r Hr => proj1 (proj2 (proj2 (proj2 (proj2 (Horig_r r ltac:(apply in_seq in Hr; lia)))))))
      Hjam_bind) as [Hmatch_post0 _].
    apply (eval_region_fold_iff post_copies (RegionEnd YieldExit []) f_blk2 iw cfg context YieldExit [] env_post0 m0 [] m2 Hctx)
      in Eafter_pre_all as [env_post_end [m_post_end [Epc Epost_end]]].
    assert (Hm2_eq : m_post_end = m2).
    { destruct (f_blk2 - List.length post_copies)%nat; cbn [eval_region_in_context] in Epost_end; rewrite Hctx in Epost_end; cbn in Epost_end; [discriminate|].
      injection Epost_end; auto. }
    subst m_post_end.
    rewrite <- Hmu; replace u with (List.length rs) by (unfold rs; rewrite length_seq; reflexivity).
    unfold post_copies in Epc.
    eapply (run_renamed_copies_seq rs base u (uj_outer_rename base iv locals) post_instrs locals
      iw cfg context f_blk2 env_post0 m0 env_post_end m2 env_inner f_post m_seq
      Hctx (seq_NoDup _ _) (fun r Hr => ltac:(apply in_seq in Hr; lia))
      (fun r Hr a b Ha Hb => uj_outer_rename_inj base iv locals u r a b ltac:(apply in_seq in Hr; lia) Hu2 Ha Hb)
      (fun r id Hr Hid => uj_outer_rename_local_range base iv locals r id Hiv_notin (Hpost_in_locals id Hid))
      (fun r1 r2 id Hr1 Hneq Hid => uj_outer_rename_not_in_other_copy base iv locals u r1 r2 id Hr1 Hu2 Hneq Hid)
      Hpost_instrs_ids Hmatch_post0); [|symmetry; exact Hm0|exact Epc].
    intros k; destruct (nth_error rs k) as [r|] eqn:Ek; [|exact I].
    assert (Hr_eq : r = k /\ (k < u)%nat).
    { unfold rs in Ek; destruct (Nat.ltb k u) eqn:Hlt.
      - apply Nat.ltb_lt in Hlt; rewrite uj_seq_nth_error in Ek by exact Hlt; injection Ek as <-; auto.
      - apply Nat.ltb_ge in Hlt; assert (En : nth_error (seq 0 u) k = None) by (apply nth_error_None; rewrite length_seq; exact Hlt); rewrite En in Ek; discriminate. }
    destruct Hr_eq as [-> Hk]; exact (proj2 (proj2 (proj2 (proj2 (proj2 (Horig_r k Hk)))))). }
  (* Step 3: Split on aligned vs general mode *)
  destruct aligned.
  - (* Aligned mode: M_val mod u = 0, so Q * u = M_val *)
    apply andb_true_iff in Haligned_chk as [HM_exact HM_mod].
    apply Z.eqb_eq in HM_exact, HM_mod.
    assert (HM_val_eq : M_val = M_lo) by lia; subst M_val.
    assert (HQ_exact : Q * Z.of_nat u = M_lo).
    { unfold Q; pose proof (Z.div_mod M_lo (Z.of_nat u) ltac:(lia)); lia. }
    injection Hcand as <-.
    change (eval_region_in_context second_fuel iw cfg context expected types
      (fold_right RegionDo (RegionDo blocked_loop following)
        [uj_runtime_constant (uj_cu_id base) (Z.of_nat u); uj_runtime_divui (uj_q_id base) M (uj_cu_id base)])
      env memory = Returned (other, last)) in Htgt.
    apply (eval_region_fold_iff _ _ second_fuel iw cfg context expected types env memory other last Hctx) in Htgt
      as [env_q [m_q [Ectrl Eafter_ctrl]]].
    destruct (uj_control_prefix_eval iw cfg context base u M M_lo env memory Hctx Hu1 Hu2 HM_bounds HM_env Henv_ge_none
      second_fuel env_q m_q Ectrl) as [-> [Hq_agree [Hq_cu [Hq_q Hq_none]]]].
    cbn [List.length] in Eafter_ctrl.
    destruct (second_fuel - 2)%nat as [|f_t2]; cbn [eval_region_in_context] in Eafter_ctrl; rewrite Hctx in Eafter_ctrl; cbn [bind_execution] in Eafter_ctrl; [discriminate|].
    destruct (eval_instruction_in_context iw cfg context f_t2 (eval_region_in_context f_t2 iw cfg context)
      blocked_loop env_q memory) as [[env_after_blk m_after_blk]|r| |r|r] eqn:Eblk; cbn [bind_execution] in Eafter_ctrl; try discriminate.
    destruct (actual_loop_runtime_result f_t2 iw cfg context lo (uj_q_id base) st (uj_io_id base) [] [] [] [] blocked_body env_q memory
      env_after_blk m_after_blk 0 Q 1 [] Hctx
      ltac:(rewrite <- (Hq_agree lo Hlo_lt); exact Hlo_env) Hq_q
      ltac:(rewrite <- (Hq_agree st Hst_lt); exact Hst_env) eq_refl Eblk)
      as [blk_ret [Hblk_for Hblk_bind]].
    assert (Hblk_env_eq : env_after_blk = env_q) by (destruct blk_ret; cbn in Hblk_bind; try discriminate; injection Hblk_bind; auto).
    assert (Hblk_ret_nil : blk_ret = []) by (destruct blk_ret; cbn in Hblk_bind; try discriminate; reflexivity).
    subst env_after_blk blk_ret.
    rewrite (signed_nonnegative_index iw 0 ltac:(lia)), (signed_nonnegative_index iw Q ltac:(lia)),
            (signed_nonnegative_index iw 1 ltac:(lia)) in Hblk_for.
    replace 0 with (0 * Z.of_nat u) in Hsrc_for by lia.
    destruct (run_for_blocks_joint f_t2 first_fuel' iw
      (ordinary_terminal_loop_body first_fuel' iw cfg context env iv [] [] outer_body)
      (ordinary_terminal_loop_body f_t2 iw cfg context env_q (uj_io_id base) [] [] blocked_body)
      u 0 Q M_lo memory m_after_src m_after_blk ltac:(lia) HQ_mul Hsrc_for Hblk_for
      (fun j m m1 m2 Hj => Hblock_equiv env_q Hq_agree Hq_cu
        (fun id Hid => Hq_none id ltac:(unfold uj_io_id, uj_tail_lo_id in *; lia)) f_t2 j m m1 m2 Hj))
      as [f_rem Hrem].
    rewrite HQ_exact in Hrem; unfold run_runtime_for in Hrem.
    rewrite (run_typed_for_zero_iterations _ _ _ _ _ _ _ _ _ _ (Z.le_refl M_lo)) in Hrem.
    injection Hrem as ->.
    pose proof (agree_below_eval_region first_fuel' iw cfg context base expected types following env env_q m_after_src out final
      Hctx Hq_agree Hfoll_ids Hsrc) as Hsrc_foll_q.
    exact (completed_region_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsrc_foll_q Eafter_ctrl).
  - (* General mode: blocked_loop followed by tail_lo = muli q, c_u and tail_loop *)
    injection Hcand as <-.
    change (eval_region_in_context second_fuel iw cfg context expected types
      (fold_right RegionDo (RegionDo blocked_loop (RegionDo (uj_runtime_binary IndexProduct (uj_tail_lo_id base) (uj_q_id base) (uj_cu_id base))
        (RegionDo (ForInstruction (uj_tail_lo_id base) M st iv [] [] [] [] outer_body) following)))
        [uj_runtime_constant (uj_cu_id base) (Z.of_nat u); uj_runtime_divui (uj_q_id base) M (uj_cu_id base)])
      env memory = Returned (other, last)) in Htgt.
    apply (eval_region_fold_iff _ _ second_fuel iw cfg context expected types env memory other last Hctx) in Htgt
      as [env_q [m_q [Ectrl Eafter_ctrl]]].
    destruct (uj_control_prefix_eval iw cfg context base u M M_val env memory Hctx Hu1 Hu2 HM_bounds HM_env Henv_ge_none
      second_fuel env_q m_q Ectrl) as [-> [Hq_agree [Hq_cu [Hq_q Hq_none]]]].
    cbn [List.length] in Eafter_ctrl.
    destruct (second_fuel - 2)%nat as [|f_t2]; cbn [eval_region_in_context] in Eafter_ctrl; rewrite Hctx in Eafter_ctrl; cbn [bind_execution] in Eafter_ctrl; [discriminate|].
    destruct (eval_instruction_in_context iw cfg context f_t2 (eval_region_in_context f_t2 iw cfg context)
      blocked_loop env_q memory) as [[env_after_blk m_after_blk]|r| |r|r] eqn:Eblk; cbn [bind_execution] in Eafter_ctrl; try discriminate.
    destruct (actual_loop_runtime_result f_t2 iw cfg context lo (uj_q_id base) st (uj_io_id base) [] [] [] [] blocked_body env_q memory
      env_after_blk m_after_blk 0 Q 1 [] Hctx
      ltac:(rewrite <- (Hq_agree lo Hlo_lt); exact Hlo_env) Hq_q
      ltac:(rewrite <- (Hq_agree st Hst_lt); exact Hst_env) eq_refl Eblk)
      as [blk_ret [Hblk_for Hblk_bind]].
    assert (Hblk_env_eq : env_after_blk = env_q) by (destruct blk_ret; cbn in Hblk_bind; try discriminate; injection Hblk_bind; auto).
    assert (Hblk_ret_nil : blk_ret = []) by (destruct blk_ret; cbn in Hblk_bind; try discriminate; reflexivity).
    subst env_after_blk blk_ret.
    rewrite (signed_nonnegative_index iw 0 ltac:(lia)), (signed_nonnegative_index iw Q ltac:(lia)),
            (signed_nonnegative_index iw 1 ltac:(lia)) in Hblk_for.
    replace 0 with (0 * Z.of_nat u) in Hsrc_for by lia.
    destruct (run_for_blocks_joint f_t2 first_fuel' iw
      (ordinary_terminal_loop_body first_fuel' iw cfg context env iv [] [] outer_body)
      (ordinary_terminal_loop_body f_t2 iw cfg context env_q (uj_io_id base) [] [] blocked_body)
      u 0 Q M_val memory m_after_src m_after_blk ltac:(lia) HQ_mul Hsrc_for Hblk_for
      (fun j m m1 m2 Hj => Hblock_equiv env_q Hq_agree Hq_cu
        (fun id Hid => Hq_none id ltac:(unfold uj_io_id, uj_tail_lo_id in *; lia)) f_t2 j m m1 m2 Hj))
      as [f_rem Hrem].
    (* Evaluate tail_lo = muli q, c_u *)
    destruct f_t2 as [|f_t3]; cbn [eval_region_in_context] in Eafter_ctrl; rewrite Hctx in Eafter_ctrl; cbn [bind_execution] in Eafter_ctrl; [discriminate|].
    assert (Hwf_q : value_well_formed iw (Bits Index Q)) by (unfold value_well_formed; lia).
    assert (Hwf_u : value_well_formed iw (Bits Index (Z.of_nat u))) by (unfold value_well_formed; lia).
    assert (Hwf_qu : value_well_formed iw (Bits Index (Q * Z.of_nat u))) by (unfold value_well_formed; nia).
    assert (Etail_lo : eval_instruction_in_context iw cfg context f_t3 (eval_region_in_context f_t3 iw cfg context)
      (uj_runtime_binary IndexProduct (uj_tail_lo_id base) (uj_q_id base) (uj_cu_id base)) env_q m_after_blk =
      Returned (fun other => if Nat.eqb other (uj_tail_lo_id base) then Some (ScalarBinding (Bits Index (Q * Z.of_nat u))) else env_q other, m_after_blk)).
    { unfold eval_instruction_in_context, uj_runtime_binary; rewrite Hctx; cbn [bind_execution lookup_scalars].
      rewrite Hq_q, Hq_cu; fold Q; cbn [bind_execution].
      rewrite (index_arithmetic_eval iw IndexProduct Q (Z.of_nat u) Hwf_q Hwf_u).
      unfold make_bits, index_arithmetic_value; rewrite (normalize_bits_small _ _ _ Hwf_qu); cbn [bind_execution].
      unfold bind_fresh; rewrite (Hq_none _ (Nat.le_refl _)); reflexivity. }
    rewrite Etail_lo in Eafter_ctrl; cbn [bind_execution] in Eafter_ctrl.
    set (env_tl := fun other => if Nat.eqb other (uj_tail_lo_id base) then Some (ScalarBinding (Bits Index (Q * Z.of_nat u))) else env_q other) in Eafter_ctrl.
    assert (Htl_agree : environments_agree_below base env env_tl).
    { intros id Hid; unfold env_tl; rewrite (proj2 (Nat.eqb_neq id (uj_tail_lo_id base)) ltac:(unfold uj_tail_lo_id; lia)); exact (Hq_agree id Hid). }
    (* Evaluate tail_loop *)
    destruct f_t3 as [|f_t4]; cbn [eval_region_in_context] in Eafter_ctrl; rewrite Hctx in Eafter_ctrl; cbn [bind_execution] in Eafter_ctrl; [discriminate|].
    destruct (eval_instruction_in_context iw cfg context f_t4 (eval_region_in_context f_t4 iw cfg context)
      (ForInstruction (uj_tail_lo_id base) M st iv [] [] [] [] outer_body) env_tl m_after_blk)
      as [[env_after_tl m_after_tl]|r| |r|r] eqn:Etl; cbn [bind_execution] in Eafter_ctrl; try discriminate.
    destruct (actual_loop_runtime_result f_t4 iw cfg context (uj_tail_lo_id base) M st iv [] [] [] [] outer_body env_tl m_after_blk
      env_after_tl m_after_tl (Q * Z.of_nat u) M_val 1 [] Hctx
      ltac:(unfold env_tl; rewrite Nat.eqb_refl; reflexivity)
      ltac:(rewrite <- (Htl_agree M HM_lt_b); exact HM_env)
      ltac:(rewrite <- (Htl_agree st Hst_lt); exact Hst_env) eq_refl Etl)
      as [tl_ret [Htl_for Htl_bind]].
    assert (Htl_env_eq : env_after_tl = env_tl) by (destruct tl_ret; cbn in Htl_bind; try discriminate; injection Htl_bind; auto).
    assert (Htl_ret_nil : tl_ret = []) by (destruct tl_ret; cbn in Htl_bind; try discriminate; reflexivity).
    subst env_after_tl tl_ret.
    rewrite (signed_nonnegative_index iw (Q * Z.of_nat u) ltac:(nia)),
            (signed_nonnegative_index iw M_val HM_bounds),
            (signed_nonnegative_index iw 1 ltac:(lia)) in Htl_for.
    assert (Houter_body_ids_all : uj_region_ids_belowb base outer_body = true).
    { rewrite Houter_body_eq, region_ids_belowb_fold, Hpre_ids; cbn [andb uj_region_ids_belowb uj_instr_ids_belowb].
      rewrite Hinner_body_eq, region_ids_belowb_fold, Hinner_instrs_ids.
      rewrite Hpost_eq, region_ids_belowb_fold, Hpost_instrs_ids.
      cbn [uj_region_ids_belowb andb].
      rewrite Hinner_yield_ids; unfold uj_ids_belowb in Hargs_ids, Hinit_ids, Hres_ids |- *; cbn [forallb].
      rewrite !forallb_app, (proj2 (Nat.ltb_lt _ _) Hk0_lt), (proj2 (Nat.ltb_lt _ _) HK_lt),
              (proj2 (Nat.ltb_lt _ _) Hks_lt), (proj2 (Nat.ltb_lt _ _) Hiiv_lt),
              Hargs_ids, Hinit_ids, Hres_ids; reflexivity. }
    assert (Hm_tail_eq : m_after_src = m_after_tl).
    { eapply void_run_for_tail_joint; [|exact Hrem|exact Htl_for].
      intros i m ma mb Hi Eb1 Eb2.
      unfold ordinary_terminal_loop_body in Eb1, Eb2; cbn [bind_runtime_values] in Eb1, Eb2.
      unfold bind_fresh in Eb1, Eb2; rewrite Hiv_none in Eb1; rewrite <- (Htl_agree iv Hiv_lt), Hiv_none in Eb2; cbn [bind_execution] in Eb1, Eb2.
      pose proof (agree_below_eval_region first_fuel' iw cfg context base YieldExit [] outer_body
        (fun o => if Nat.eqb o iv then Some (ScalarBinding (make_bits iw Index i)) else env o)
        (fun o => if Nat.eqb o iv then Some (ScalarBinding (make_bits iw Index i)) else env_tl o)
        m [] ma Hctx
        ltac:(intros id Hid; destruct (Nat.eqb id iv); [reflexivity|exact (Htl_agree id Hid)])
        Houter_body_ids_all Eb1) as Eb1'.
      destruct (completed_region_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eb1' Eb2) as [_ <-]; reflexivity. }
    subst m_after_tl.
    pose proof (agree_below_eval_region first_fuel' iw cfg context base expected types following env env_tl m_after_src out final
      Hctx Htl_agree Hfoll_ids Hsrc) as Hsrc_foll_tl.
    exact (completed_region_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsrc_foll_tl Eafter_ctrl).
Qed.

(** * Section 10: Region-tail path certification under arbitrary void enclosing loops. *)

Section PathCertification.
Context (iw : index_width) (scope : thread_execution_context -> Prop)
        (parameters : list (nat * runtime_type)) (schema : input_contract_schema)
        (base u : nat) (aligned : bool).
Context (checker : forall facts instruction, option (contextual_instruction_admission iw scope facts instruction)).

Record uj_region_rewrite (expected : region_exit) (facts : admission_facts)
    (types : list runtime_type) (source candidate : structured_region) := {
  uj_region_source : contextual_value_region_admission iw scope expected facts types source;
  uj_region_joint : forall cfg context base_mem env memory first_fuel second_fuel out final other last,
    scope context ->
    check_execution_context iw context = Returned tt ->
    admission_environment_models iw cfg (execution_access_context context) base_mem facts env ->
    contract_environment iw parameters schema cfg env ->
    memory_initialized_extension base_mem memory ->
    eval_region_in_context first_fuel iw cfg context expected types source env memory = Returned (out, final) ->
    eval_region_in_context second_fuel iw cfg context expected types candidate env memory = Returned (other, last) ->
    out = other /\ final = last
}.

Fixpoint certify_unroll_and_jam_path expected facts types (path : list nat)
    (source candidate : structured_region) {struct source}
    : option (uj_region_rewrite expected facts types source candidate).
Proof.
  destruct source as [kind ids|instruction following]; [exact None|].
  destruct path as [|position rest]; [exact None|].
  destruct position as [|position].
  - destruct rest as [|sub_pos sub_rest].
    + (* Leaf: replace region tail [RegionDo instruction following] with [candidate] *)
      destruct (unroll_and_jam_source_check iw parameters schema facts base u aligned instruction following) eqn:Hcheck; [|exact None].
      destruct (unroll_and_jam_runtime_tail base u aligned instruction following) as [expected_cand|] eqn:Hcand; [|exact None].
      destruct (structured_region_eq_dec expected_cand candidate) as [<-|Hdiff]; [|exact None].
      destruct (certify_precise_contextual_region iw scope checker expected facts types (RegionDo instruction following)) as [Hsrc_admit|]; [|exact None].
      refine (Some {| uj_region_source := Hsrc_admit |}).
      intros cfg context base_mem env memory first_fuel second_fuel out final other last _ Hctx Hmodels Hcaller _ Hsrc Htgt.
      exact (checked_unroll_and_jam_tail_joint iw parameters schema facts base u aligned instruction following expected_cand
        Hcheck Hcand cfg context base_mem env memory first_fuel second_fuel expected types out final other last
        Hctx Hmodels Hcaller Hsrc Htgt).
    + (* Descend into an enclosing void [ForInstruction] *)
      destruct candidate as [ckind cids|replaced next]; [exact None|].
      destruct instruction as [| | | | | | | | |lo hi st ind args init res ctypes body| |];
        [exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None| |exact None|exact None].
      destruct args; [|exact None]; destruct init; [|exact None]; destruct res; [|exact None]; destruct ctypes; [|exact None].
      destruct replaced as [| | | | | | | | |nlo nhi nst nind nargs ninit nres ntypes nbody| |];
        [exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None| |exact None|exact None].
      destruct (structured_instruction_eq_dec
        (ForInstruction lo hi st ind [] [] [] [] body)
        (ForInstruction nlo nhi nst nind nargs ninit nres ntypes body)) as [Hhdr|Hdiff]; [|exact None].
      injection Hhdr as <- <- <- <- <- <- <- <-.
      destruct (structured_region_eq_dec following next) as [<-|Hdiff]; [|exact None].
      destruct (derive_loop_geometry facts lo hi st) as [geometry|]; [|exact None].
      destruct (check_mapped_loop_geometry iw facts lo hi st geometry) eqn:Hgeom; [|exact None].
      destruct (admission_bind facts ind (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))) as [localfacts|] eqn:Hind; [|exact None].
      destruct (certify_unroll_and_jam_path YieldExit localfacts [] (sub_pos :: sub_rest) body nbody) as [nested|]; [|exact None].
      destruct (certify_precise_contextual_region iw scope checker expected facts types following) as [Hfoll_admit|]; [|exact None].
      pose (Hloop_admit := contextual_typed_bounded_loop iw scope facts lo hi st ind [] [] [] [] body
        geometry localfacts localfacts facts Hgeom Hind eq_refl eq_refl eq_refl (uj_region_source _ _ _ _ _ nested)).
      refine (Some {| uj_region_source := contextual_value_sequence iw scope expected facts types
                        (ForInstruction lo hi st ind [] [] [] [] body) following Hloop_admit Hfoll_admit |}).
      intros cfg context base_mem env memory [|first_fuel] [|second_fuel] out final other last
        Hscope Hctx Hmodels Hcaller Hinit Hsrc Htgt;
        cbn [eval_region_in_context] in Hsrc, Htgt; rewrite Hctx in Hsrc, Htgt; cbn [bind_execution] in Hsrc, Htgt; try discriminate.
      destruct (eval_instruction_in_context iw cfg context first_fuel (eval_region_in_context first_fuel iw cfg context)
        (ForInstruction lo hi st ind [] [] [] [] body) env memory) as [[l1 m1]|r| |r|r] eqn:E1; cbn [bind_execution] in Hsrc; try discriminate.
      destruct (eval_instruction_in_context iw cfg context second_fuel (eval_region_in_context second_fuel iw cfg context)
        (ForInstruction lo hi st ind [] [] [] [] nbody) env memory) as [[l2 m2]|r| |r|r] eqn:E2; cbn [bind_execution] in Htgt; try discriminate.
      destruct (checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _ Hgeom Hmodels)
        as [lo_v [hi_v [Hlo [Hhi [Hst [Hlo_wf [Hhi_wf [Hst_wf [Hlo_ge [Hlo_lt [Hhi_rng [Hst_pos Hlast]]]]]]]]]]]].
      destruct (actual_loop_runtime_result first_fuel iw cfg context lo hi st ind [] [] [] [] body env memory l1 m1
        lo_v hi_v (geometry_step geometry) [] Hctx Hlo Hhi Hst eq_refl E1) as [ret1 [Hrun1 Hbind1]].
      destruct (actual_loop_runtime_result second_fuel iw cfg context lo hi st ind [] [] [] [] nbody env memory l2 m2
        lo_v hi_v (geometry_step geometry) [] Hctx Hlo Hhi Hst eq_refl E2) as [ret2 [Hrun2 Hbind2]].
      rewrite (signed_nonnegative_index iw lo_v ltac:(lia)), (signed_nonnegative_index iw hi_v ltac:(lia)),
              (signed_nonnegative_index iw (geometry_step geometry) ltac:(lia)) in Hrun1, Hrun2.
      assert (Hentry : forall i cur, geometry_lower geometry <= i < hi_v -> memory_initialized_extension base_mem cur ->
        exists bound, bind_runtime_values env [ind] [ScalarBinding (make_bits iw Index i)] = Returned bound /\
          admission_environment_models iw cfg (execution_access_context context) base_mem localfacts bound /\
          contract_environment iw parameters schema cfg bound).
      { intros i cur Hrng Hcur.
        assert (Hwf : value_well_formed iw (Bits Index i)) by (unfold value_well_formed; pose proof (index_half_modulus iw); lia).
        assert (Hval : admission_binding_models iw cfg (execution_access_context context) base_mem
          (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry)) (ScalarBinding (make_bits iw Index i)))
          by (exists i; unfold make_bits; rewrite (normalize_bits_small _ _ _ Hwf); split; [reflexivity|split; [exact Hwf|lia]]).
        destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Hind Hmodels Hval) as [bound [Eb Hbm]].
        exists bound; split; [cbn [bind_runtime_values]; rewrite Eb; reflexivity|split; [exact Hbm|]].
        eapply contract_environment_preserved; [exact Hcaller|eapply bind_fresh_preserves_existing; exact Eb]. }
      assert (Hpres : forall i cur nx wr,
        i >= geometry_lower geometry -> i < hi_v -> memory_initialized_extension base_mem cur ->
        ordinary_terminal_loop_body first_fuel iw cfg context env ind [] [] body i [] cur = Returned (nx, wr) ->
        nx = [] /\ memory_initialized_extension base_mem wr).
      { intros i cur nx wr Hl Hh Hcur Hrun.
        destruct (Hentry i cur ltac:(lia) Hcur) as [bound [Eb [Hbm _]]].
        unfold ordinary_terminal_loop_body in Hrun; rewrite Eb in Hrun; cbn [bind_execution] in Hrun.
        destruct (completed_value_region_models _ _ _ _ _ _ (uj_region_source _ _ _ _ _ nested)
          _ _ _ _ _ _ _ _ Hscope Hctx Hbm Hcur Hrun) as [Hty Hwr]; inversion Hty; auto. }
      assert (Hbodies : forall i cur o1 mo1 o2 mo2,
        i >= geometry_lower geometry -> i < hi_v -> memory_initialized_extension base_mem cur ->
        ordinary_terminal_loop_body first_fuel iw cfg context env ind [] [] body i [] cur = Returned (o1, mo1) ->
        ordinary_terminal_loop_body second_fuel iw cfg context env ind [] [] nbody i [] cur = Returned (o2, mo2) ->
        o1 = o2 /\ mo1 = mo2).
      { intros i cur o1 mo1 o2 mo2 Hl Hh Hcur Hr1 Hr2.
        destruct (Hentry i cur ltac:(lia) Hcur) as [bound [Eb [Hbm Hbc]]].
        unfold ordinary_terminal_loop_body in Hr1, Hr2; rewrite Eb in Hr1, Hr2; cbn [bind_execution] in Hr1, Hr2.
        eapply (uj_region_joint _ _ _ _ _ nested); eassumption. }
      destruct (void_for_initialized_joint_completion first_fuel second_fuel iw _ _
        (geometry_lower geometry) hi_v (geometry_step geometry) lo_v memory ret1 m1 ret2 m2
        (memory_initialized_extension base_mem) ltac:(lia) ltac:(lia) Hinit Hpres Hbodies Hrun1 Hrun2) as [Hret_eq Hm_eq].
      subst ret2 m2; rewrite Hbind1 in Hbind2; injection Hbind2 as ->.
      eapply completed_region_unique; [exact Hsrc|exact Htgt].
  - (* Skip an unchanged admitted instruction before the target *)
    destruct candidate as [ckind cids|replaced next]; [exact None|].
    destruct (structured_instruction_eq_dec instruction replaced) as [<-|Hdiff]; [|exact None].
    destruct (certify_precise_contextual_instruction iw scope checker facts instruction) as [Hinst|]; [|exact None].
    destruct (certify_unroll_and_jam_path expected (contextual_instruction_next _ _ _ _ Hinst) types (position :: rest) following next)
      as [tail|]; [|exact None].
    refine (Some {| uj_region_source := contextual_value_sequence iw scope expected facts types
                      instruction following Hinst (uj_region_source _ _ _ _ _ tail) |}).
    intros cfg context base_mem env memory [|first_fuel] [|second_fuel] out final other last
      Hscope Hctx Hmodels Hcaller Hinit Hsrc Htgt;
      cbn [eval_region_in_context] in Hsrc, Htgt; rewrite Hctx in Hsrc, Htgt; cbn [bind_execution] in Hsrc, Htgt; try discriminate.
    destruct (eval_instruction_in_context iw cfg context first_fuel (eval_region_in_context first_fuel iw cfg context)
      instruction env memory) as [[l1 m1]|r| |r|r] eqn:E1; cbn [bind_execution] in Hsrc; try discriminate.
    destruct (eval_instruction_in_context iw cfg context second_fuel (eval_region_in_context second_fuel iw cfg context)
      instruction env memory) as [[l2 m2]|r| |r|r] eqn:E2; cbn [bind_execution] in Htgt; try discriminate.
    destruct (completed_instruction_unique _ _ _ _ _ _ _ _ _ _ _ _ E1 E2) as [<- <-].
    destruct (completed_instruction_models _ _ _ _ Hinst _ _ _ _ _ _ _ _ Hscope Hctx Hmodels Hinit E1) as [Hmodels' Hinit'].
    eapply (uj_region_joint _ _ _ _ _ tail); try eassumption.
    eapply contract_environment_preserved; [exact Hcaller|eapply structured_instruction_preserves_existing; exact E1].
Defined.

End PathCertification.
