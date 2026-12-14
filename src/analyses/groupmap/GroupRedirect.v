(** * Load redirection for [loop.map_group_pipeline] (#1639, design 6.1.d step 4).
    [gr_regionb] relates a source region [R1] (a phase body of one group of the fused keep-mode stage) to
    its redirected copy [R2] in the group-pipeline kernel. [R2] is [R1] renamed, except that every load of
    a staged view (an entry [e] of [entries]: the input [z] in both phases, the kept [T_i] in phase B) at an
    index [idx] whose slice fact (SameGroupSlice.v) places it in [[CR*r + CD*d, CR*r + CD*d + SZ)] becomes
    two instructions: [t := arith.subi (rename idx) base'] ([gr_sub_op]) and a load of the workgroup view
    [wv] at [t]. [base'] holds the group base [CR*r + CD*d].
    The two memories need only agree on the allocations read through other views ([Reads]) and on the
    staged slice: the source word of [z] at [base + t] equals the workgroup word of [wv] at [t]
    ([zslice]). The main theorem [gr_region_effect] relates two given runs: equal results and a
    [group_effect] on memory (both runs write the same cells; [z] and [wv] are never written).
    Duplicated stores ([dups], phase A of the SK kernel, STATUS resume agent 10 (b)): a store [T[idx] := x] of a
    kept intermediate whose index has a slice fact of the entry [e] becomes three instructions: the renamed
    store, [t := arith.subi (rename idx) base'] and [wv[t] := rename x]. The extra workgroup store is exempt
    from the cell agreement ([Dw], the workgroup allocations of [dups]). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeTypes
  Structured RuntimeStructured StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence LaunchContext AccessEvents OperationalReplay.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.memory Require Import IndexProvenance ElementwiseMemoryHeaders.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import IterationFootprints ScopedStructuredRenaming StructuredEquality RegionComparison.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexLoop SameIndexTransport SameIndexForm SameIndexNest
  InlineRegion SameGroupEffect SameGroupRegion SameGroupCheck SameGroupSlice SameGroupKeepRegion.
From Kcert.Analyses.groupmap Require Import GroupCells GroupPairing.
Import ListNotations.
Open Scope Z_scope.

Lemma nodup_map_same : forall (A B:Type) (f:A->B) l x y, NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros A B f l; induction l as [|a l IH]; intros x y N Ix Iy E; [contradiction|].
  cbn [map] in N; inversion N as [|h t Na Nl]; subst.
  destruct Ix as [<-|Ix]; destruct Iy as [<-|Iy]; auto.
  - exfalso; apply Na; rewrite E; apply in_map; exact Iy.
  - exfalso; apply Na; rewrite <- E; apply in_map; exact Ix.
Qed.

Lemma unwritten_mem_agree : forall D Wr m1 m1' m2 m2' id, group_effect D Wr m1 m1' m2 m2' -> ~ Wr id ->
  mem_agree (fun a => a = id) m1' m1 /\ mem_agree (fun a => a = id) m2' m2.
Proof.
  intros D Wr m1 m1' m2 m2' id [H1 [H2 [F _]]] NW; split; split.
  - exact H1.
  - intros x c Hx; cbv beta in Hx; subst x; exact (proj1 (F id c NW)).
  - exact H2.
  - intros x c Hx; cbv beta in Hx; subst x; exact (proj2 (F id c NW)).
Qed.

(** A store executed only in the second run, to an exempt allocation. *)
Theorem extra_store_group_effect : forall iw cfg ctx m1 m2 m2' binding view args value (D W:nat->Prop),
  runtime_view_layout binding=Some view -> D (view_allocation view) -> W (view_allocation view) ->
  eval_runtime_memref_store iw cfg ctx m2 binding args value=Returned m2' ->
  group_effect D W m1 m1 m2 m2'.
Proof.
  intros iw cfg ctx m1 m2 m2' binding view args value D W Layout InD InW S2.
  destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ Layout S2) as [o2 [a2 [t2 [b2 [O2 [A2 [V2 [_ [_ ->]]]]]]]]].
  set (id:=view_allocation view) in *.
  split;[reflexivity|].
  split;[intros other;apply store_hdr;exact A2|].
  split.
  - intros other z NotW;assert (Diff:other<>id) by (intro E;subst;contradiction).
    rewrite !store_loc_other by exact Diff;split;reflexivity.
  - intros other z NotD;assert (Diff:other<>id) by (intro E;subst;contradiction).
    left;rewrite !store_loc_other by exact Diff;split;reflexivity.
Qed.

(** ** The concrete [arith.subi] on [index] the candidate emits for the slice offset. *)
Definition gr_sub_op : scalar_operation :=
  {| scalar_instruction := Binary Sub; scalar_operands := [Index; Index]; scalar_result := Index;
     scalar_properties := [] |}.

Lemma gr_sub_eval : forall iw x b, 0 <= b <= x -> x < scalar_modulus iw Index ->
  eval_scalar iw gr_sub_op [Bits Index x; Bits Index b] = Returned (Bits Index (x - b)).
Proof.
  intros iw x b Hb Hx; unfold eval_scalar; cbn [validate_scalar_operation gr_sub_op scalar_instruction
    scalar_operands scalar_result scalar_properties scalar_shape_check properties_check literal_check].
  cbn [scalar_type_eqb andb scalar_arguments_check value_type value_wfb].
  assert (Wx : (0 <=? x) && (x <? scalar_modulus iw Index) = true) by (apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
  assert (Wb : (0 <=? b) && (b <? scalar_modulus iw Index) = true) by (apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
  rewrite Wx, Wb; cbn.
  unfold make_bits; rewrite normalize_bits_small by lia; reflexivity.
Qed.

(** Slice offsets do not wrap when the group base and slice lie inside the index range. *)
Lemma gr_sub_spec : forall iw base SZ, 0 <= base -> base + SZ <= scalar_modulus iw Index ->
  forall x, 0 <= x - base < SZ ->
  eval_scalar iw gr_sub_op [Bits Index x; Bits Index base] = Returned (Bits Index (x - base)).
Proof. intros iw base SZ B M x Hx; apply gr_sub_eval; lia. Qed.

(** A staged buffer: source view [ge_view], loaded inside the group slice
    [[ge_cr*r + ge_cd*d, ... + ge_sz)], redirected to the workgroup view [ge_wview]; [ge_base] holds the group
    base in the kernel. *)
Record gr_entry := { ge_view : nat; ge_wview : nat; ge_base : nat; ge_cr : Z; ge_cd : Z; ge_sz : Z }.

Section Redirect.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Context : check_execution_context iw context = Returned tt.
Variables (scope:list nat) (rename:nat->nat) (Lv Sv:nat->bool) (entries dups:list gr_entry) (Rm Dm:Z).

Definition gr_find v := find (fun e => Nat.eqb (ge_view e) v) entries.
Definition gr_dfind v := find (fun e => Nat.eqb (ge_view e) v) dups.

Definition gr_slice e facts idx :=
  match sk_lookup facts idx with
  | Some f => (sk_r f =? ge_cr e) && (sk_d f =? ge_cd e) && (0 <=? sk_lo f) && (sk_hi f <? ge_sz e)
  | None => false end.

Definition gr_view_okb instruction : bool :=
  match instruction with
  | LoadInstruction _ v _ => Lv v
  | StoreInstruction v _ _ => match gr_dfind v with Some _ => false | None => Sv v end
  | _ => true end.

(** The redirected pair for a staged load [res := z[idx]]. *)
Definition gr_redirectb e facts res idx (renamed:structured_region) (k:structured_region -> bool) : bool :=
  match renamed with
  | RegionDo (ScalarInstruction t op [a; b]) (RegionDo (LoadInstruction res' w' [t']) following') =>
      scalar_operation_eqb op gr_sub_op && Nat.eqb a (rename idx) && Nat.eqb b (ge_base e) && Nat.eqb t' t &&
      Nat.eqb res' (rename res) && Nat.eqb w' (ge_wview e) && memb idx scope && memb res scope && gr_slice e facts idx &&
      k following'
  | _ => false end.

Definition gr_staged instruction :=
  match instruction with
  | LoadInstruction _ v [_] => match gr_find v with Some _ => true | None => false end
  | _ => false end.

(** The duplicated triple for a store [T[idx] := x] of a kept intermediate. *)
Definition gr_dupb e facts v x idx (renamed:structured_region) (k:structured_region -> bool) : bool :=
  match renamed with
  | RegionDo (StoreInstruction v' x' [idx'])
      (RegionDo (ScalarInstruction t op [a; b]) (RegionDo (StoreInstruction w' x'' [t']) following')) =>
      Nat.eqb v' (rename v) && Nat.eqb x' (rename x) && Nat.eqb idx' (rename idx) &&
      scalar_operation_eqb op gr_sub_op && Nat.eqb a (rename idx) && Nat.eqb b (ge_base e) &&
      Nat.eqb w' (ge_wview e) && Nat.eqb x'' (rename x) && Nat.eqb t' t &&
      memb v scope && memb x scope && memb idx scope && Sv v && gr_slice e facts idx && k following'
  | _ => false end.

Definition gr_dup instruction :=
  match instruction with
  | StoreInstruction v _ [_] => match gr_dfind v with Some _ => true | None => false end
  | _ => false end.

Fixpoint gr_regionb facts body renamed {struct body} : bool :=
  match body with
  | RegionEnd kind ids =>
      structured_region_equalb renamed (RegionEnd kind (map rename ids)) && forallb (fun x => memb x scope) ids
  | RegionDo instruction following =>
      if gr_staged instruction then
        match instruction with
        | LoadInstruction res v [idx] =>
            match gr_find v with
            | Some e => gr_redirectb e facts res idx renamed (gr_regionb facts following)
            | None => false end
        | _ => false end
      else if gr_dup instruction then
        match instruction with
        | StoreInstruction v x [idx] =>
            match gr_dfind v with
            | Some e => gr_dupb e facts v x idx renamed (gr_regionb facts following)
            | None => false end
        | _ => false end
      else
        match renamed with
        | RegionDo instruction' following' =>
            (match instruction, instruction' with
             | ForInstruction lower upper step induction arguments initial results types nested,
               ForInstruction _ _ _ _ _ _ _ _ nested' =>
                 structured_region_equalb (RegionDo instruction' (RegionEnd YieldExit []))
                   (RegionDo (ForInstruction (rename lower) (rename upper) (rename step) (rename induction)
                      (map rename arguments) (map rename initial) (map rename results) types nested')
                      (RegionEnd YieldExit [])) &&
                 forallb (fun x => memb x scope) (lower :: upper :: step :: induction :: arguments ++ initial ++ results) &&
                 gr_regionb (sk_loop_facts iw Rm Dm facts lower upper induction) nested nested'
             | IfInstruction condition results types yes no, IfInstruction _ _ _ yes' no' =>
                 structured_region_equalb (RegionDo instruction' (RegionEnd YieldExit []))
                   (RegionDo (IfInstruction (rename condition) (map rename results) types yes' no')
                      (RegionEnd YieldExit [])) &&
                 forallb (fun x => memb x scope) (condition :: results) &&
                 gr_regionb facts yes yes' && gr_regionb facts no no'
             | ForInstruction _ _ _ _ _ _ _ _ _, _ => false
             | IfInstruction _ _ _ _ _, _ => false
             | _, _ =>
                 (if certify_scoped_primitive scope rename instruction instruction' then true else false) &&
                 gr_view_okb instruction
             end) && gr_regionb (sk_step iw Rm Dm facts instruction) following following'
        | RegionEnd _ _ => false
        end
  end.

Variables (Etop Etop2:runtime_environment) (Reads Wr:nat->Prop) (r d:Z).
Variable Dw : nat -> Prop.
Let Sc := fun x => In x scope.
Definition ge_base_value e := ge_cr e * r + ge_cd e * d.

Definition gr_in (P:nat->Prop) v :=
  exists b dv, Etop v = Some b /\ runtime_view_layout b = Some dv /\ P (view_allocation dv).

Definition zslice (m1 m2:byte_memory) :=
  forall e, In e entries -> forall bZ bW, Etop (ge_view e) = Some bZ -> Etop2 (ge_wview e) = Some bW ->
  forall t, 0 <= t < ge_sz e ->
    eval_runtime_memref_load iw cfg (execution_access_context context) m1 bZ [Bits Index (ge_base_value e + t)] =
    eval_runtime_memref_load iw cfg (execution_access_context context) m2 bW [Bits Index t].

(** Per-entry binding facts: both views bound with layouts outside [Wr], the base bound to the group base,
    and the slice inside the index range. *)
Definition gr_entry_ok e :=
  exists (bZ:runtime_binding) (dZ:memref_descriptor) (bW:runtime_binding) (dW:memref_descriptor),
    Etop (ge_view e) = Some bZ /\ runtime_view_layout bZ = Some dZ /\ ~ Wr (view_allocation dZ) /\
    Etop2 (ge_wview e) = Some bW /\ runtime_view_layout bW = Some dW /\ ~ Wr (view_allocation dW) /\
    Etop2 (ge_base e) = Some (ScalarBinding (Bits Index (ge_base_value e))) /\
    0 <= ge_base_value e /\ ge_base_value e + ge_sz e <= scalar_modulus iw Index.

Definition rmem m1 m2 := mem_agree Reads m1 m2 /\ zslice m1 m2.

(** Per-duplicated-entry facts: the source view is a store view, the workgroup copy is bound with a layout in
    [Dw] and [Wr], and the base is bound to the group base. *)
Definition gr_dup_ok e :=
  Sv (ge_view e) = true /\
  exists (bW:runtime_binding) (dW:memref_descriptor),
    Etop2 (ge_wview e) = Some bW /\ runtime_view_layout bW = Some dW /\ Dw (view_allocation dW) /\
    Wr (view_allocation dW) /\
    Etop2 (ge_base e) = Some (ScalarBinding (Bits Index (ge_base_value e))) /\
    0 <= ge_base_value e /\ ge_base_value e + ge_sz e <= scalar_modulus iw Index.

Hypothesis Injective : scoped_renaming_injective Sc rename.
Hypothesis LoadViews : forall v, Lv v = true -> gr_in Reads v.
Hypothesis StoreViews : forall v, Sv v = true -> gr_in Wr v.
Hypothesis Entries : forall e, In e entries -> gr_entry_ok e.
Hypothesis Dups : forall e, In e dups -> gr_dup_ok e.
Hypothesis ReadsNotDw : forall id, Reads id -> ~ Dw id.
Hypothesis Rrange : 0 <= r <= Rm.
Hypothesis Drange : 0 <= d <= Dm.

(** ** The SK pairing invariant of the kernel run (phase A). For a duplicated kept intermediate [e] and an
    offset [t] of its slice, the kernel memory either pairs the global word [T[base + t]] with the workgroup
    word [WT[t]] (equal loads), or leaves both loads as they were. The invariant composes sequentially. *)
Definition gr_load (m:byte_memory) b i := eval_runtime_memref_load iw cfg (execution_access_context context) m b [Bits Index i].
Definition dup_pair_at e (m m':byte_memory) t :=
  forall bT bW, Etop (ge_view e) = Some bT -> Etop2 (ge_wview e) = Some bW ->
  gr_load m' bT (ge_base_value e + t) = gr_load m' bW t \/
  (gr_load m' bT (ge_base_value e + t) = gr_load m bT (ge_base_value e + t) /\ gr_load m' bW t = gr_load m bW t).
Definition dup_pairs m m' := forall e, In e dups -> forall t, 0 <= t < ge_sz e -> dup_pair_at e m m' t.
Definition dup_alloc_T e a := exists bT dT, Etop (ge_view e) = Some bT /\ runtime_view_layout bT = Some dT /\ view_allocation dT = a.
Definition dup_alloc_W e a := exists bW dW, Etop2 (ge_wview e) = Some bW /\ runtime_view_layout bW = Some dW /\ view_allocation dW = a.
Definition dup_readable (m:byte_memory) :=
  forall e, In e dups -> forall a, (dup_alloc_T e a \/ dup_alloc_W e a) -> exists x, m a = Some x /\ allocation_readable x = true.

(** Unit-stride layouts of both copies; the global copy is not a workgroup allocation. *)
Hypothesis DupLayouts : forall e, In e dups ->
  exists bT dT bW dW, Etop (ge_view e) = Some bT /\ runtime_view_layout bT = Some dT /\ view_strides dT = [1] /\
    ~ Dw (view_allocation dT) /\ Etop2 (ge_wview e) = Some bW /\ runtime_view_layout bW = Some dW /\ view_strides dW = [1].
Hypothesis DupViews : NoDup (map ge_view dups).
Hypothesis DupSeparate : forall e e' a a', In e dups -> In e' dups -> ge_view e <> ge_view e' ->
  (dup_alloc_T e a -> dup_alloc_T e' a' -> a <> a') /\ (dup_alloc_W e a -> dup_alloc_W e' a' -> a <> a').
(** Every other stored view is separated from the duplicated intermediates and is not a workgroup allocation. *)
Hypothesis StoreSeparate : forall v e a b dv, Sv v = true -> gr_dfind v = None -> In e dups ->
  Etop v = Some b -> runtime_view_layout b = Some dv -> dup_alloc_T e a -> view_allocation dv <> a.
Hypothesis StoreNotDw : forall v b dv, Sv v = true -> Etop v = Some b -> runtime_view_layout b = Some dv ->
  ~ Dw (view_allocation dv).

Lemma dup_pairs_refl : forall m, dup_pairs m m.
Proof. intros m e _ t _ bT bW _ _; right; split; reflexivity. Qed.

Lemma dup_pairs_trans : forall m m' m'', dup_pairs m m' -> dup_pairs m' m'' -> dup_pairs m m''.
Proof.
  intros m m' m'' P Q e In t Ht bT bW ET EW.
  destruct (Q e In t Ht bT bW ET EW) as [Pair|[UT UW]]; [left; exact Pair|].
  destruct (P e In t Ht bT bW ET EW) as [Pair|[UT' UW']].
  - left; rewrite UT, UW; exact Pair.
  - right; split; congruence.
Qed.

Lemma dup_w_in_dw : forall e a, In e dups -> dup_alloc_W e a -> Dw a.
Proof.
  intros e a In [bW [dW [EW [LW <-]]]].
  destruct (Dups e In) as [_ [bW' [dW' [EW' [LW' [D _]]]]]].
  rewrite EW in EW'; injection EW' as <-; rewrite LW in LW'; injection LW' as <-; exact D.
Qed.

Lemma dup_t_not_dw : forall e a, In e dups -> dup_alloc_T e a -> ~ Dw a.
Proof.
  intros e a In [bT [dT [ET [LT <-]]]].
  destruct (DupLayouts e In) as [bT' [dT' [bW [dW [ET' [LT' [_ [ND _]]]]]]]].
  rewrite ET in ET'; injection ET' as <-; rewrite LT in LT'; injection LT' as <-; exact ND.
Qed.

Lemma dup_readable_after : forall m1 m1' m2 m2', group_effect Dw Wr m1 m1' m2 m2' -> dup_readable m2 -> dup_readable m2'.
Proof.
  intros m1 m1' m2 m2' [_ [H2 _]] R e In a A.
  destruct (R e In a A) as [x [Ex Rx]]; specialize (H2 a); unfold mem_hdr in H2; rewrite Ex in H2.
  destruct (m2' a) as [y|]; cbn in H2; [|discriminate].
  injection H2 as Hy; exists y; split; [reflexivity|].
  unfold allocation_header in Hy; congruence.
Qed.

(** A store to an allocation that is neither copy of any duplicated intermediate keeps every pair. *)
Lemma dup_pairs_store_other : forall m b dv args value m',
  runtime_view_layout b = Some dv -> ~ Dw (view_allocation dv) ->
  (forall e a, In e dups -> dup_alloc_T e a -> view_allocation dv <> a) ->
  eval_runtime_memref_store iw cfg (execution_access_context context) m b args value = Returned m' -> dup_pairs m m'.
Proof.
  intros m b dv args value m' Layout NDw Sep Store e In t Ht bT bW ET EW; right.
  destruct (DupLayouts e In) as [bT' [dT [bW' [dW [ET' [LT [_ [_ [EW' [LW _]]]]]]]]]].
  rewrite ET in ET'; injection ET' as <-; rewrite EW in EW'; injection EW' as <-.
  unfold gr_load; split.
  - refine (store_other_allocation_load _ _ _ _ _ _ _ _ _ _ _ _ Layout LT _ Store).
    intro E; apply (Sep e (view_allocation dT) In); [exists bT, dT; auto|symmetry; exact E].
  - refine (store_other_allocation_load _ _ _ _ _ _ _ _ _ _ _ _ Layout LW _ Store).
    intro E; apply NDw; rewrite <- E; exact (dup_w_in_dw e _ In (ex_intro _ bW (ex_intro _ dW (conj EW (conj LW eq_refl))))).
Qed.

Lemma rmem_after : forall m1 m1' m2 m2', rmem m1 m2 -> group_effect Dw Wr m1 m1' m2 m2' -> rmem m1' m2'.
Proof.
  intros m1 m1' m2 m2' [MA ZS] Eff; split.
  - eapply mem_agree_after_effect; [|exact MA|exact Eff]; exact ReadsNotDw.
  - intros e In bZ bW EZ EW t Ht.
    destruct (Entries e In) as [bZ' [dZ [bW' [dW [ZBind [ZLayout [ZnotW [WBind [WLayout [WnotW _]]]]]]]]]].
    rewrite ZBind in EZ; injection EZ as <-; rewrite WBind in EW; injection EW as <-.
    destruct (unwritten_mem_agree _ _ _ _ _ _ _ Eff ZnotW) as [Z1 _].
    destruct (unwritten_mem_agree _ _ _ _ _ _ _ Eff WnotW) as [_ W2].
    rewrite (load_mem_agree _ _ _ _ _ _ _ _ _ ZLayout Z1 eq_refl).
    rewrite (load_mem_agree _ _ _ _ _ _ _ _ _ WLayout W2 eq_refl).
    exact (ZS e In _ _ ZBind WBind t Ht).
Qed.

Lemma gr_binding_lookup : forall P v env b, gr_in P v -> existing_bindings_preserved Etop env ->
  lookup_runtime_view env v = Returned b ->
  exists dv, Etop v = Some b /\ runtime_view_layout b = Some dv /\ P (view_allocation dv).
Proof.
  intros P v env b [b' [dv [E [L Hp]]]] Ext Look.
  rewrite (lookup_runtime_view_layout _ _ _ _ (Ext _ _ E) L) in Look; injection Look as <-.
  exists dv; auto.
Qed.

Lemma gr_slice_sound : forall e facts env idx, gr_slice e facts idx = true -> sk_models iw Rm Dm r d facts env ->
  exists t, env idx = Some (ScalarBinding (Bits Index (ge_base_value e + t))) /\ 0 <= t < ge_sz e.
Proof.
  intros e facts env idx S M; unfold gr_slice in S.
  destruct (sk_lookup facts idx) as [f|] eqn:L; [|discriminate].
  repeat rewrite andb_true_iff in S; destruct S as [[[Er Ed] El] Eh].
  apply Z.eqb_eq in Er, Ed; apply Z.leb_le in El; apply Z.ltb_lt in Eh.
  destruct (M idx f L) as [Wf [t [T E]]].
  exists t; split.
  - rewrite E; unfold sk_value, ge_base_value; rewrite Er, Ed; reflexivity.
  - clear - T El Eh; lia.
Qed.

Lemma gf_env_extend : forall L1 L2 L2', gf_env Sc rename L1 L2 -> existing_bindings_preserved L2 L2' ->
  gf_env Sc rename L1 L2'.
Proof.
  intros L1 L2 L2' E P id S N.
  destruct (L1 id) as [b|] eqn:B; [|contradiction].
  apply P; rewrite (E id S) by congruence; exact B.
Qed.

(** Primitive instructions executed in both runs (no staged load). *)
Lemma gr_primitive_step : forall fuel1 fuel2 run1 run2 instruction instruction' L1 L2 m1 m2 L1a m1a L2a m2a,
  scoped_primitive_ids Sc instruction -> vector_rename_instruction rename instruction = Some instruction' ->
  gr_view_okb instruction = true -> existing_bindings_preserved Etop L1 ->
  gf_env Sc rename L1 L2 -> rmem m1 m2 ->
  eval_instruction_in_context iw cfg context fuel1 run1 instruction L1 m1 = Returned (L1a, m1a) ->
  eval_instruction_in_context iw cfg context fuel2 run2 instruction' L2 m2 = Returned (L2a, m2a) ->
  gf_env Sc rename L1a L2a /\ group_effect Dw Wr m1 m1a m2 m2a /\
  existing_bindings_preserved L1 L1a /\ existing_bindings_preserved L2 L2a /\ dup_pairs m2 m2a.
Proof.
  intros fuel1 fuel2 run1 run2 instruction instruction' L1 L2 m1 m2 L1a m1a L2a m2a
    [ids [Ids Included]] Rename ViewOk Ext Agree [MemAgree ZS] Run1 Run2.
  destruct instruction; cbn [elementwise_instruction_ids] in Ids; try discriminate; injection Ids as <-;
  cbn [vector_rename_instruction] in Rename; injection Rename as <-.
  all: inversion Included as [|head tail Head Tail]; subst.
  all: unfold eval_instruction_in_context in Run1, Run2; rewrite Context in Run1, Run2; cbn [bind_execution] in Run1, Run2.
  - (* scalar *)
    destruct (lookup_scalars L1 operands) as [args|e| |e|e] eqn:La; cbn [bind_execution] in Run1; try discriminate.
    rewrite (gf_lookup_scalars _ _ _ _ _ _ Agree Tail La) in Run2; cbn [bind_execution] in Run2.
    destruct (eval_scalar iw operation args) as [value|e| |e|e]; cbn [bind_execution] in Run1, Run2; try discriminate.
    destruct (bind_fresh L1 result (ScalarBinding value)) as [next|e| |e|e] eqn:B1; cbn [bind_execution] in Run1;
    try discriminate; injection Run1 as <- <-.
    destruct (bind_fresh L2 (rename result) (ScalarBinding value)) as [after|e| |e|e] eqn:B2; cbn [bind_execution] in Run2;
    try discriminate; injection Run2 as <- <-.
    split; [eapply gf_bind_fresh; eassumption|split; [apply group_effect_refl|split; [|split]; [eapply bind_fresh_preserves_existing; eassumption..|apply dup_pairs_refl]]].
  - (* load through a non-staged view *)
    inversion Tail as [|h t View Indices]; subst.
    destruct (lookup_runtime_view L1 view) as [b|e| |e|e] eqn:Lb; cbn [bind_execution] in Run1; try discriminate.
    rewrite (gf_lookup_view _ _ _ _ _ _ Agree View Lb) in Run2; cbn [bind_execution] in Run2.
    destruct (lookup_scalars L1 indices) as [args|e| |e|e] eqn:La; cbn [bind_execution] in Run1; try discriminate.
    rewrite (gf_lookup_scalars _ _ _ _ _ _ Agree Indices La) in Run2; cbn [bind_execution] in Run2.
    cbn [gr_view_okb] in ViewOk.
    destruct (gr_binding_lookup _ _ _ _ (LoadViews view ViewOk) Ext Lb) as [dv [_ [Layout InR]]].
    rewrite <- (load_mem_agree _ _ _ _ _ _ _ _ _ Layout MemAgree InR) in Run2.
    destruct (eval_runtime_memref_load _ _ _ m1 b args) as [value|e| |e|e]; cbn [bind_execution] in Run1, Run2; try discriminate.
    destruct (bind_fresh L1 result value) as [next|e| |e|e] eqn:B1; cbn [bind_execution] in Run1;
    try discriminate; injection Run1 as <- <-.
    destruct (bind_fresh L2 (rename result) value) as [after|e| |e|e] eqn:B2; cbn [bind_execution] in Run2;
    try discriminate; injection Run2 as <- <-.
    split; [exact (gf_bind_fresh _ _ Injective _ _ _ _ _ _ Agree Head B1 B2)|split; [apply group_effect_refl|split; [|split]; [eapply bind_fresh_preserves_existing; eassumption..|apply dup_pairs_refl]]].
  - (* store *)
    inversion Tail as [|h t Value Indices]; subst.
    destruct (lookup_runtime_view L1 view) as [b|e| |e|e] eqn:Lb; cbn [bind_execution] in Run1; try discriminate.
    rewrite (gf_lookup_view _ _ _ _ _ _ Agree Head Lb) in Run2; cbn [bind_execution] in Run2.
    cbn [gr_view_okb] in ViewOk; destruct (gr_dfind view) eqn:DF; [discriminate|].
    destruct (gr_binding_lookup _ _ _ _ (StoreViews view ViewOk) Ext Lb) as [dv [EV [Layout InW]]].
    destruct (lookup_binding L1 value) as [stored|e| |e|e] eqn:Lv1; cbn [bind_execution] in Run1; try discriminate.
    rewrite (gf_lookup_binding _ _ _ _ _ _ Agree Value Lv1) in Run2; cbn [bind_execution] in Run2.
    destruct (lookup_scalars L1 indices) as [args|e| |e|e] eqn:La; cbn [bind_execution] in Run1; try discriminate.
    rewrite (gf_lookup_scalars _ _ _ _ _ _ Agree Indices La) in Run2; cbn [bind_execution] in Run2.
    destruct (eval_runtime_memref_store _ _ _ m1 b args stored) as [s1|e| |e|e] eqn:S1;
    cbn [bind_execution] in Run1; try discriminate; injection Run1 as <- <-.
    destruct (eval_runtime_memref_store _ _ _ m2 b args stored) as [s2|e| |e|e] eqn:S2;
    cbn [bind_execution] in Run2; try discriminate; injection Run2 as <- <-.
    split; [exact Agree|split; [eapply store_group_effect; eassumption|split; [apply preserved_refl|split; [apply preserved_refl|]]]].
    refine (dup_pairs_store_other _ _ _ _ _ _ Layout (StoreNotDw _ _ _ ViewOk EV Layout) _ S2).
    intros e a In A; exact (StoreSeparate _ _ _ _ _ ViewOk DF In EV Layout A).
  - (* floating *)
    destruct (lookup_bindings L1 operands) as [args|e| |e|e] eqn:La; cbn [bind_execution] in Run1; try discriminate.
    rewrite (gf_lookup_bindings _ _ _ _ _ _ Agree Tail La) in Run2; cbn [bind_execution] in Run2.
    destruct (eval_floating_in _ iw operation args) as [value|e| |e|e]; cbn [bind_execution] in Run1, Run2; try discriminate.
    destruct (bind_fresh L1 result value) as [next|e| |e|e] eqn:B1; cbn [bind_execution] in Run1;
    try discriminate; injection Run1 as <- <-.
    destruct (bind_fresh L2 (rename result) value) as [after|e| |e|e] eqn:B2; cbn [bind_execution] in Run2;
    try discriminate; injection Run2 as <- <-.
    split; [eapply gf_bind_fresh; eassumption|split; [apply group_effect_refl|split; [|split]; [eapply bind_fresh_preserves_existing; eassumption..|apply dup_pairs_refl]]].
Qed.

(** A staged load in the source and its redirected pair in the copy. *)
Lemma gr_staged_step : forall e fuel1 fuel2 fuel3 run1 run2a run2b facts res idx t L1 L2 m1 m2 L1a m1a L2a m2a L2b m2b,
  In e entries ->
  memb idx scope = true -> memb res scope = true -> gr_slice e facts idx = true ->
  existing_bindings_preserved Etop L1 -> existing_bindings_preserved Etop2 L2 ->
  sk_models iw Rm Dm r d facts L1 -> gf_env Sc rename L1 L2 -> rmem m1 m2 ->
  eval_instruction_in_context iw cfg context fuel1 run1 (LoadInstruction res (ge_view e) [idx]) L1 m1 = Returned (L1a, m1a) ->
  eval_instruction_in_context iw cfg context fuel2 run2a (ScalarInstruction t gr_sub_op [rename idx; ge_base e]) L2 m2 =
    Returned (L2a, m2a) ->
  eval_instruction_in_context iw cfg context fuel3 run2b (LoadInstruction (rename res) (ge_wview e) [t]) L2a m2a =
    Returned (L2b, m2b) ->
  gf_env Sc rename L1a L2b /\ m1a = m1 /\ m2b = m2 /\
  existing_bindings_preserved L1 L1a /\ existing_bindings_preserved L2 L2b.
Proof.
  intros e fuel1 fuel2 fuel3 run1 run2a run2b facts res idx t L1 L2 m1 m2 L1a m1a L2a m2a L2b m2b
    InE Si Sr Slice Ext1 Ext2 Models Agree [MemAgree ZS] Run1 Run2a Run2b.
  destruct (Entries e InE) as [bZ [dZ [bW [dW [ZBind [ZLayout [_ [WBind [WLayout [_ [BaseBind [B0 BM]]]]]]]]]]]].
  apply memb_sound in Si; apply memb_sound in Sr.
  destruct (gr_slice_sound _ _ _ _ Slice Models) as [u [Eu Hu]].
  unfold eval_instruction_in_context in Run1, Run2a, Run2b; rewrite Context in Run1, Run2a, Run2b;
  cbn [bind_execution] in Run1, Run2a, Run2b.
  (* source load *)
  rewrite (lookup_runtime_view_layout _ _ _ _ (Ext1 _ _ ZBind) ZLayout) in Run1; cbn [bind_execution] in Run1.
  cbn [lookup_scalars] in Run1; try unfold lookup_scalar in Run1; rewrite Eu in Run1; cbn [bind_execution] in Run1.
  (* target subtraction *)
  assert (Ei : L2 (rename idx) = Some (ScalarBinding (Bits Index ((ge_base_value e) + u)))) by exact (gf_env_bound _ _ _ _ _ _ Agree Si Eu).
  cbn [lookup_scalars] in Run2a; try unfold lookup_scalar in Run2a; rewrite Ei, (Ext2 _ _ BaseBind) in Run2a;
  cbn [bind_execution] in Run2a.
  rewrite (gr_sub_eval iw ((ge_base_value e) + u) (ge_base_value e)) in Run2a by (clear - Hu B0 BM; lia); cbn [bind_execution] in Run2a.
  replace ((ge_base_value e) + u - (ge_base_value e)) with u in Run2a by (clear; lia).
  destruct (bind_fresh L2 t (ScalarBinding (Bits Index u))) as [L2t|x| |x|x] eqn:Bt; cbn [bind_execution] in Run2a;
  try discriminate; injection Run2a as <- <-.
  pose proof (bind_fresh_preserves_existing _ _ _ _ Bt) as Pt.
  (* target load *)
  rewrite (lookup_runtime_view_layout _ _ _ _ (Pt _ _ (Ext2 _ _ WBind)) WLayout) in Run2b; cbn [bind_execution] in Run2b.
  cbn [lookup_scalars] in Run2b; try unfold lookup_scalar in Run2b; rewrite (bind_fresh_lookup _ _ _ _ Bt) in Run2b;
  cbn [bind_execution] in Run2b.
  rewrite <- (ZS e InE _ _ ZBind WBind u Hu) in Run2b.
  destruct (eval_runtime_memref_load iw cfg (execution_access_context context) m1 bZ [Bits Index ((ge_base_value e) + u)])
    as [value|x| |x|x]; cbn [bind_execution] in Run1, Run2b; try discriminate.
  destruct (bind_fresh L1 res value) as [next|x| |x|x] eqn:B1; cbn [bind_execution] in Run1;
  try discriminate; injection Run1 as <- <-.
  destruct (bind_fresh L2t (rename res) value) as [after|x| |x|x] eqn:B2; cbn [bind_execution] in Run2b;
  try discriminate; injection Run2b as <- <-.
  split; [|split; [reflexivity|split; [reflexivity|split]]].
  - exact (gf_bind_fresh _ _ Injective _ _ _ _ _ _ (gf_env_extend _ _ _ Agree Pt) Sr B1 B2).
  - eapply bind_fresh_preserves_existing; eassumption.
  - eapply preserved_trans; [exact Pt|eapply bind_fresh_preserves_existing; eassumption].
Qed.

(** A duplicated store in the source and its triple in the copy. *)
Lemma gr_dup_step : forall e fuel1 fuel2 fuel3 fuel4 run1 run2a run2b run2c facts v x idx t L1 L2 m1 m2
    L1a m1a L2a m2a L2b m2b L2c m2c,
  In e dups -> ge_view e = v ->
  memb v scope = true -> memb x scope = true -> memb idx scope = true -> gr_slice e facts idx = true ->
  existing_bindings_preserved Etop L1 -> existing_bindings_preserved Etop2 L2 ->
  sk_models iw Rm Dm r d facts L1 -> gf_env Sc rename L1 L2 ->
  eval_instruction_in_context iw cfg context fuel1 run1 (StoreInstruction v x [idx]) L1 m1 = Returned (L1a, m1a) ->
  eval_instruction_in_context iw cfg context fuel2 run2a (StoreInstruction (rename v) (rename x) [rename idx]) L2 m2 =
    Returned (L2a, m2a) ->
  eval_instruction_in_context iw cfg context fuel3 run2b (ScalarInstruction t gr_sub_op [rename idx; ge_base e]) L2a m2a =
    Returned (L2b, m2b) ->
  eval_instruction_in_context iw cfg context fuel4 run2c (StoreInstruction (ge_wview e) (rename x) [t]) L2b m2b =
    Returned (L2c, m2c) ->
  gf_env Sc rename L1a L2c /\ group_effect Dw Wr m1 m1a m2 m2c /\
  existing_bindings_preserved L1 L1a /\ existing_bindings_preserved L2 L2c.
Proof.
  intros e fuel1 fuel2 fuel3 fuel4 run1 run2a run2b run2c facts v x idx t L1 L2 m1 m2 L1a m1a L2a m2a L2b m2b L2c m2c
    InE Ev Sv' Sx Si Slice Ext1 Ext2 Models Agree Run1 Run2a Run2b Run2c.
  destruct (Dups e InE) as [SvT [bW [dW [WBind [WLayout [WD [WW [BaseBind [B0 BM]]]]]]]]].
  rewrite Ev in SvT.
  apply memb_sound in Sv', Sx, Si.
  destruct (gr_slice_sound _ _ _ _ Slice Models) as [u [Eu Hu]].
  unfold eval_instruction_in_context in Run1, Run2a, Run2b, Run2c; rewrite Context in Run1, Run2a, Run2b, Run2c;
  cbn [bind_execution] in Run1, Run2a, Run2b, Run2c.
  (* both renamed stores *)
  destruct (lookup_runtime_view L1 v) as [b|y| |y|y] eqn:Lb; cbn [bind_execution] in Run1; try discriminate.
  rewrite (gf_lookup_view _ _ _ _ _ _ Agree Sv' Lb) in Run2a; cbn [bind_execution] in Run2a.
  destruct (gr_binding_lookup _ _ _ _ (StoreViews v SvT) Ext1 Lb) as [dv [_ [Layout InW]]].
  destruct (lookup_binding L1 x) as [stored|y| |y|y] eqn:Lx; cbn [bind_execution] in Run1; try discriminate.
  rewrite (gf_lookup_binding _ _ _ _ _ _ Agree Sx Lx) in Run2a; cbn [bind_execution] in Run2a.
  cbn [lookup_scalars] in Run1, Run2a; try unfold lookup_scalar in Run1, Run2a.
  assert (Ei : L2 (rename idx) = Some (ScalarBinding (Bits Index (ge_base_value e + u)))) by exact (gf_env_bound _ _ _ _ _ _ Agree Si Eu).
  rewrite Eu in Run1; rewrite Ei in Run2a; cbn [bind_execution] in Run1, Run2a.
  destruct (eval_runtime_memref_store _ _ _ m1 b _ stored) as [s1|y| |y|y] eqn:S1;
  cbn [bind_execution] in Run1; try discriminate; injection Run1 as <- <-.
  destruct (eval_runtime_memref_store _ _ _ m2 b _ stored) as [s2|y| |y|y] eqn:S2;
  cbn [bind_execution] in Run2a; try discriminate; injection Run2a as <- <-.
  (* subtraction *)
  cbn [lookup_scalars] in Run2b; try unfold lookup_scalar in Run2b; rewrite Ei, (Ext2 _ _ BaseBind) in Run2b;
  cbn [bind_execution] in Run2b.
  rewrite (gr_sub_eval iw (ge_base_value e + u) (ge_base_value e)) in Run2b by (clear - Hu B0 BM; lia);
  cbn [bind_execution] in Run2b.
  destruct (bind_fresh L2 t (ScalarBinding (Bits Index (ge_base_value e + u - ge_base_value e)))) as [L2t|y| |y|y] eqn:Bt;
  cbn [bind_execution] in Run2b; try discriminate; injection Run2b as <- <-.
  pose proof (bind_fresh_preserves_existing _ _ _ _ Bt) as Pt.
  (* workgroup store *)
  rewrite (lookup_runtime_view_layout _ _ _ _ (Pt _ _ (Ext2 _ _ WBind)) WLayout) in Run2c; cbn [bind_execution] in Run2c.
  assert (Ex2 : lookup_binding L2 (rename x) = Returned stored) by exact (gf_lookup_binding _ _ _ _ _ _ Agree Sx Lx).
  unfold lookup_binding in Ex2 |- *.
  destruct (L2 (rename x)) as [bx|] eqn:Bx; [|discriminate].
  unfold lookup_binding in Run2c; rewrite (Pt _ _ Bx) in Run2c; rewrite Ex2 in Run2c; cbn [bind_execution] in Run2c.
  cbn [lookup_scalars] in Run2c; try unfold lookup_scalar in Run2c; rewrite (bind_fresh_lookup _ _ _ _ Bt) in Run2c;
  cbn [bind_execution] in Run2c.
  destruct (eval_runtime_memref_store _ _ _ s2 bW _ stored) as [s3|y| |y|y] eqn:S3;
  cbn [bind_execution] in Run2c; try discriminate; injection Run2c as <- <-.
  split; [exact (gf_env_extend _ _ _ Agree Pt)|split; [|split; [apply preserved_refl|exact Pt]]].
  apply (group_effect_trans Dw Wr m1 s1 s1 m2 s2 s3).
  - exact (store_group_effect _ _ _ _ _ _ _ _ _ _ _ Dw Wr Layout InW S1 S2).
  - exact (extra_store_group_effect _ _ _ s1 _ _ _ _ _ _ Dw Wr WLayout WD WW S3).
Qed.

(** The kernel half of a duplicated triple pairs offset [u] of its entry and keeps every other pair. *)
Lemma gr_dup_pairs_step : forall e fuel2 fuel3 fuel4 run2a run2b run2c facts v x idx t L1 L2 m2
    L2a m2a L2b m2b L2c m2c,
  In e dups -> ge_view e = v ->
  memb v scope = true -> memb x scope = true -> memb idx scope = true -> gr_slice e facts idx = true ->
  existing_bindings_preserved Etop L1 -> existing_bindings_preserved Etop2 L2 ->
  sk_models iw Rm Dm r d facts L1 -> gf_env Sc rename L1 L2 -> dup_readable m2 ->
  eval_instruction_in_context iw cfg context fuel2 run2a (StoreInstruction (rename v) (rename x) [rename idx]) L2 m2 =
    Returned (L2a, m2a) ->
  eval_instruction_in_context iw cfg context fuel3 run2b (ScalarInstruction t gr_sub_op [rename idx; ge_base e]) L2a m2a =
    Returned (L2b, m2b) ->
  eval_instruction_in_context iw cfg context fuel4 run2c (StoreInstruction (ge_wview e) (rename x) [t]) L2b m2b =
    Returned (L2c, m2c) ->
  dup_pairs m2 m2c.
Proof.
  intros e fuel2 fuel3 fuel4 run2a run2b run2c facts v x idx t L1 L2 m2 L2a m2a L2b m2b L2c m2c
    InE Ev Sv' Sx Si Slice Ext1 Ext2 Models Agree Readable Run2a Run2b Run2c.
  destruct (Dups e InE) as [SvT [bW [dW [WBind [WLayout [WD [WW [BaseBind [B0 BM]]]]]]]]].
  destruct (DupLayouts e InE) as [bT [dT [bW' [dW' [TBind [TLayout [TStr [TND [WBind' [WLayout' WStr]]]]]]]]]].
  rewrite WBind in WBind'; injection WBind' as <-; rewrite WLayout in WLayout'; injection WLayout' as <-.
  subst v; apply memb_sound in Sv', Sx, Si.
  destruct (gr_slice_sound _ _ _ _ Slice Models) as [u [Eu Hu]].
  unfold eval_instruction_in_context in Run2a, Run2b, Run2c; rewrite Context in Run2a, Run2b, Run2c;
  cbn [bind_execution] in Run2a, Run2b, Run2c.
  assert (LT : lookup_runtime_view L2 (rename (ge_view e)) = Returned bT).
  { apply (gf_lookup_view _ _ _ _ _ _ Agree Sv'); exact (lookup_runtime_view_layout _ _ _ _ (Ext1 _ _ TBind) TLayout). }
  rewrite LT in Run2a; cbn [bind_execution] in Run2a.
  destruct (lookup_binding L2 (rename x)) as [stored|y| |y|y] eqn:Lx; cbn [bind_execution] in Run2a; try discriminate.
  cbn [lookup_scalars] in Run2a; try unfold lookup_scalar in Run2a.
  assert (Ei : L2 (rename idx) = Some (ScalarBinding (Bits Index (ge_base_value e + u)))) by exact (gf_env_bound _ _ _ _ _ _ Agree Si Eu).
  rewrite Ei in Run2a; cbn [bind_execution] in Run2a.
  destruct (eval_runtime_memref_store _ _ _ m2 bT _ stored) as [s2|y| |y|y] eqn:S2;
  cbn [bind_execution] in Run2a; try discriminate; injection Run2a as <- <-.
  cbn [lookup_scalars] in Run2b; try unfold lookup_scalar in Run2b; rewrite Ei, (Ext2 _ _ BaseBind) in Run2b;
  cbn [bind_execution] in Run2b.
  rewrite (gr_sub_eval iw (ge_base_value e + u) (ge_base_value e)) in Run2b by (clear - Hu B0 BM; lia);
  cbn [bind_execution] in Run2b.
  replace (ge_base_value e + u - ge_base_value e) with u in Run2b by (clear; lia).
  destruct (bind_fresh L2 t (ScalarBinding (Bits Index u))) as [L2t|y| |y|y] eqn:Bt;
  cbn [bind_execution] in Run2b; try discriminate; injection Run2b as <- <-.
  pose proof (bind_fresh_preserves_existing _ _ _ _ Bt) as Pt.
  rewrite (lookup_runtime_view_layout _ _ _ _ (Pt _ _ (Ext2 _ _ WBind)) WLayout) in Run2c; cbn [bind_execution] in Run2c.
  unfold lookup_binding in Lx, Run2c; destruct (L2 (rename x)) as [bx|] eqn:Bx; [|discriminate].
  rewrite (Pt _ _ Bx) in Run2c; rewrite Lx in Run2c; cbn [bind_execution] in Run2c.
  cbn [lookup_scalars] in Run2c; try unfold lookup_scalar in Run2c; rewrite (bind_fresh_lookup _ _ _ _ Bt) in Run2c;
  cbn [bind_execution] in Run2c.
  destruct (eval_runtime_memref_store _ _ _ s2 bW _ stored) as [s3|y| |y|y] eqn:S3;
  cbn [bind_execution] in Run2c; try discriminate; injection Run2c as <- <-.
  assert (TW : view_allocation dW <> view_allocation dT) by (intro E; apply TND; rewrite <- E; exact WD).
  intros e' In' t' Ht' bT' bW' ET' EW'; unfold gr_load.
  destruct (Nat.eq_dec (ge_view e') (ge_view e)) as [Same|Other].
  - pose proof (nodup_map_same _ _ ge_view dups e' e DupViews In' InE Same) as ->.
    rewrite TBind in ET'; injection ET' as <-; rewrite WBind in EW'; injection EW' as <-.
    rewrite (store_other_allocation_load _ _ _ _ _ _ _ _ _ _ _ _ WLayout TLayout (not_eq_sym TW) S3).
    destruct (Z.eq_dec t' u) as [->|Ne]; [left|right].
    + destruct (Readable e InE (view_allocation dT) (or_introl (ex_intro _ bT (ex_intro _ dT (conj TBind (conj TLayout eq_refl))))))
        as [aT [AT RT]].
      destruct (Readable e InE (view_allocation dW) (or_intror (ex_intro _ bW (ex_intro _ dW (conj WBind (conj WLayout eq_refl))))))
        as [aW [AW RW]].
      rewrite (runtime_store_then_load _ _ _ _ _ _ _ _ _ _ TLayout AT RT S2).
      assert (AW2 : s2 (view_allocation dW) = Some aW) by (rewrite (runtime_store_other _ _ _ _ _ _ _ _ _ _ TLayout S2 TW); exact AW).
      rewrite (runtime_store_then_load _ _ _ _ _ _ _ _ _ _ WLayout AW2 RW S3); reflexivity.
    + assert (NeT : ge_base_value e + u <> ge_base_value e + t') by (clear - Ne; lia).
      assert (NeW : u <> t') by (clear - Ne; lia).
      split.
      * exact (unit_stride_store_other _ _ _ _ _ _ _ _ _ _ TLayout TStr NeT S2).
      * rewrite (unit_stride_store_other _ _ _ _ _ _ _ _ _ _ WLayout WStr NeW S3).
        exact (store_other_allocation_load _ _ _ _ _ _ _ _ _ _ _ _ TLayout WLayout TW S2).
  - right.
    destruct (DupLayouts e' In') as [bT2 [dT2 [bW2 [dW2 [TBind2 [TLayout2 [_ [TND2 [WBind2 [WLayout2 _]]]]]]]]]].
    rewrite TBind2 in ET'; injection ET' as <-; rewrite WBind2 in EW'; injection EW' as <-.
    destruct (DupSeparate e' e (view_allocation dT2) (view_allocation dT) In' InE Other) as [STT _].
    destruct (DupSeparate e' e (view_allocation dW2) (view_allocation dW) In' InE Other) as [_ SWW].
    assert (TT : view_allocation dT2 <> view_allocation dT)
      by (apply STT; [exists bT2, dT2|exists bT, dT]; auto).
    assert (WWd : view_allocation dW2 <> view_allocation dW)
      by (apply SWW; [exists bW2, dW2|exists bW, dW]; auto).
    assert (WD2 : Dw (view_allocation dW2))
      by exact (dup_w_in_dw e' _ In' (ex_intro _ bW2 (ex_intro _ dW2 (conj WBind2 (conj WLayout2 eq_refl))))).
    assert (TW2 : view_allocation dT2 <> view_allocation dW) by (intro E; apply TND2; rewrite E; exact WD).
    assert (WT2 : view_allocation dW2 <> view_allocation dT) by (intro E; apply TND; rewrite <- E; exact WD2).
    split.
    + rewrite (store_other_allocation_load _ _ _ _ _ _ _ _ _ _ _ _ WLayout TLayout2 TW2 S3).
      exact (store_other_allocation_load _ _ _ _ _ _ _ _ _ _ _ _ TLayout TLayout2 TT S2).
    + rewrite (store_other_allocation_load _ _ _ _ _ _ _ _ _ _ _ _ WLayout WLayout2 WWd S3).
      exact (store_other_allocation_load _ _ _ _ _ _ _ _ _ _ _ _ TLayout WLayout2 WT2 S2).
Qed.

Theorem gr_region_effect : forall fuel1 fuel2 facts R1 R2 L1 L2 m1 m2 v1 m1' v2 m2' expected types,
  gr_regionb facts R1 R2 = true ->
  existing_bindings_preserved Etop L1 -> existing_bindings_preserved Etop2 L2 ->
  gf_env Sc rename L1 L2 ->
  sk_models iw Rm Dm r d facts L1 ->
  rmem m1 m2 -> dup_readable m2 ->
  eval_region_in_context fuel1 iw cfg context expected types R1 L1 m1 = Returned (v1, m1') ->
  eval_region_in_context fuel2 iw cfg context expected types R2 L2 m2 = Returned (v2, m2') ->
  v1 = v2 /\ group_effect Dw Wr m1 m1' m2 m2' /\ dup_pairs m2 m2'.
Proof.
  induction fuel1 as [|f1 IH];
  intros fuel2 facts R1 R2 L1 L2 m1 m2 v1 m1' v2 m2' expected types
    Rel Ext1 Ext2 Agree Models MemAgree Readable Run1 Run2;
  cbn [eval_region_in_context] in Run1; rewrite Context in Run1; cbn [bind_execution] in Run1; [discriminate|].
  destruct R1 as [kind ids|instruction following].
  - (* end *)
    cbn [gr_regionb] in Rel; apply andb_true_iff in Rel as [Eq ScIds].
    apply structured_region_equalb_spec in Eq; subst R2.
    pose proof (forallb_memb_Forall scope _ ScIds) as Sc'.
    destruct fuel2 as [|f2]; cbn [eval_region_in_context] in Run2; rewrite Context in Run2; cbn [bind_execution] in Run2;
    [discriminate|].
    destruct (exit_eqb kind expected); [|discriminate].
    destruct (lookup_results_end _ _ _ _ _ _ _ Run1) as [V1 ->].
    rewrite (gf_lookup_bindings _ _ _ _ _ _ Agree Sc' V1) in Run2.
    unfold check_runtime_region_result, check_typed_region_result in Run2; cbn [bind_execution] in Run2.
    destruct (runtime_arguments_check iw types v1); cbn [bind_execution] in Run2; [|discriminate].
    injection Run2 as <- <-; split; [reflexivity|split; [apply group_effect_refl|apply dup_pairs_refl]].
  - cbn [gr_regionb] in Rel.
    destruct (gr_staged instruction) eqn:Stg.
    { (* staged load: redirected pair *)
      destruct instruction as [| res v [|idx [|i2 rest]] | | | | | | | | | |]; cbn [gr_staged] in Stg; try discriminate.
      destruct (gr_find v) as [e|] eqn:Fe; [|discriminate]; cbv iota beta in Rel.
      destruct (find_some _ _ Fe) as [InE Ev]; apply Nat.eqb_eq in Ev; subst v.
      unfold gr_redirectb in Rel.
      destruct R2 as [|[t op [|a [|b [|c rest]]]| | | | | | | | | | |] following2]; try discriminate.
      destruct following2 as [|[|res' w' [|t' [|t2 rest']]| | | | | | | | | |] following']; try discriminate.
      repeat rewrite andb_true_iff in Rel.
      destruct Rel as [[[[[[[[[Eop Ea] Eb] Et] Eres] Ew] Si] Sr] Slice] Rest].
      apply scalar_operation_eqb_spec in Eop; apply Nat.eqb_eq in Ea, Eb, Et, Eres, Ew; subst op a b t' res' w'.
      destruct (eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context)
        (LoadInstruction res (ge_view e) [idx]) L1 m1) as [[L1a m1a]|x| |x|x] eqn:I1; cbn [bind_execution] in Run1; try discriminate.
      destruct fuel2 as [|f2]; cbn [eval_region_in_context] in Run2; rewrite Context in Run2; cbn [bind_execution] in Run2;
      [discriminate|].
      destruct (eval_instruction_in_context iw cfg context f2 (eval_region_in_context f2 iw cfg context)
        (ScalarInstruction t gr_sub_op [rename idx; ge_base e]) L2 m2) as [[L2a m2a]|x| |x|x] eqn:I2a;
        cbn [bind_execution] in Run2; try discriminate.
      destruct f2 as [|f3]; cbn [eval_region_in_context] in Run2; rewrite Context in Run2; cbn [bind_execution] in Run2;
      [discriminate|].
      destruct (eval_instruction_in_context iw cfg context f3 (eval_region_in_context f3 iw cfg context)
        (LoadInstruction (rename res) (ge_wview e) [t]) L2a m2a) as [[L2b m2b]|x| |x|x] eqn:I2b;
        cbn [bind_execution] in Run2; try discriminate.
      destruct (gr_staged_step e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InE Si Sr Slice Ext1 Ext2 Models Agree MemAgree I1 I2a I2b)
        as [Agree' [-> [-> [P1 P2]]]].
      exact (IH f3 facts following following' L1a L2b m1 m2 v1 m1' v2 m2' expected types Rest
        (preserved_trans _ _ _ Ext1 P1) (preserved_trans _ _ _ Ext2 P2) Agree'
        (sk_models_preserved iw Rm Dm r d _ _ _ Models P1) MemAgree Readable Run1 Run2). }
    destruct (gr_dup instruction) eqn:Dup.
    { (* duplicated store: renamed store, subtraction, workgroup store *)
      destruct instruction as [| | v x [|idx [|i2 rest]] | | | | | | | | |]; cbn [gr_dup] in Dup; try discriminate.
      destruct (gr_dfind v) as [e|] eqn:Fe; [|discriminate]; cbv iota beta in Rel.
      destruct (find_some _ _ Fe) as [InE Ev]; apply Nat.eqb_eq in Ev.
      unfold gr_dupb in Rel.
      destruct R2 as [|[|res0 w0 l0|v' x' [|idx' [|j2 rest0]]| | | | | | | | |] following2]; try discriminate.
      destruct following2 as [|[t op [|a [|b [|c rest1]]]| | | | | | | | | | |] following3]; try discriminate.
      destruct following3 as [|[|res1 w1 l1|w' x'' [|t' [|t2 rest2]]| | | | | | | | |] following']; try discriminate.
      repeat rewrite andb_true_iff in Rel.
      destruct Rel as [[[[[[[[[[[[[[Ev' Ex'] Ei'] Eop] Ea] Eb] Ew] Ex''] Et] Sv'] Sx] Si] SvB] Slice] Rest].
      apply scalar_operation_eqb_spec in Eop; apply Nat.eqb_eq in Ev', Ex', Ei', Ea, Eb, Ew, Ex'', Et.
      subst op a b w' x'' t' v' x' idx'.
      destruct (eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context)
        (StoreInstruction v x [idx]) L1 m1) as [[L1a m1a]|y| |y|y] eqn:I1; cbn [bind_execution] in Run1; try discriminate.
      destruct fuel2 as [|f2]; cbn [eval_region_in_context] in Run2; rewrite Context in Run2; cbn [bind_execution] in Run2;
      [discriminate|].
      destruct (eval_instruction_in_context iw cfg context f2 (eval_region_in_context f2 iw cfg context)
        (StoreInstruction (rename v) (rename x) [rename idx]) L2 m2) as [[L2a m2a]|y| |y|y] eqn:I2a;
        cbn [bind_execution] in Run2; try discriminate.
      destruct f2 as [|f3]; cbn [eval_region_in_context] in Run2; rewrite Context in Run2; cbn [bind_execution] in Run2;
      [discriminate|].
      destruct (eval_instruction_in_context iw cfg context f3 (eval_region_in_context f3 iw cfg context)
        (ScalarInstruction t gr_sub_op [rename idx; ge_base e]) L2a m2a) as [[L2b m2b]|y| |y|y] eqn:I2b;
        cbn [bind_execution] in Run2; try discriminate.
      destruct f3 as [|f4]; cbn [eval_region_in_context] in Run2; rewrite Context in Run2; cbn [bind_execution] in Run2;
      [discriminate|].
      destruct (eval_instruction_in_context iw cfg context f4 (eval_region_in_context f4 iw cfg context)
        (StoreInstruction (ge_wview e) (rename x) [t]) L2b m2b) as [[L2c m2c]|y| |y|y] eqn:I2c;
        cbn [bind_execution] in Run2; try discriminate.
      destruct (gr_dup_step e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InE Ev Sv' Sx Si Slice Ext1 Ext2
        Models Agree I1 I2a I2b I2c) as [Agree' [E1 [P1 P2]]].
      pose proof (gr_dup_pairs_step e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InE Ev Sv' Sx Si Slice Ext1 Ext2
        Models Agree Readable I2a I2b I2c) as Pr1.
      destruct (IH f4 facts following following' L1a L2c m1a m2c v1 m1' v2 m2' expected types Rest
        (preserved_trans _ _ _ Ext1 P1) (preserved_trans _ _ _ Ext2 P2) Agree'
        (sk_models_preserved iw Rm Dm r d _ _ _ Models P1) (rmem_after _ _ _ _ MemAgree E1) (dup_readable_after _ _ _ _ E1 Readable) Run1 Run2) as [<- [E2 Pr2]].
      split; [reflexivity|split; [eapply group_effect_trans; eassumption|eapply dup_pairs_trans; eassumption]]. }
    cbv iota beta in Rel.
    destruct R2 as [|instruction' following']; [discriminate|].
    apply andb_true_iff in Rel as [Head Rest].
    destruct (eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context) instruction L1 m1)
      as [[L1a m1a]|e| |e|e] eqn:I1; cbn [bind_execution] in Run1; try discriminate.
    destruct fuel2 as [|f2]; cbn [eval_region_in_context] in Run2; rewrite Context in Run2; cbn [bind_execution] in Run2;
    [discriminate|].
    destruct (eval_instruction_in_context iw cfg context f2 (eval_region_in_context f2 iw cfg context) instruction' L2 m2)
      as [[L2a m2a]|e| |e|e] eqn:I2; cbn [bind_execution] in Run2; try discriminate.
    assert (Step : gf_env Sc rename L1a L2a /\ group_effect Dw Wr m1 m1a m2 m2a /\
      existing_bindings_preserved L1 L1a /\ existing_bindings_preserved L2 L2a /\ dup_pairs m2 m2a).
    { destruct instruction as [| | | | | | | |condition results types0 yes no|lower upper step induction arguments initial results types0 nested| |];
      try (destruct instruction' as [| | | | | | | |? ? ? ? ?|? ? ? ? ? ? ? ? ?| |]; try discriminate;
           cbn iota beta in Head; apply andb_true_iff in Head as [Cert Ok];
           destruct (certify_scoped_primitive scope rename _ _) as [[Ids Ren]|]; try discriminate;
           eapply gr_primitive_step; eassumption).
      - (* if *)
        destruct instruction' as [| | | | | | | |condition' results' types' yes0 no0| | |]; try discriminate.
        cbn iota beta in Head; repeat rewrite andb_true_iff in Head; destruct Head as [[[Eq ScH] Yes] No].
        apply structured_region_equalb_spec in Eq; injection Eq as -> -> ->.
        pose proof (forallb_memb_Forall scope _ ScH) as ScH'.
        inversion ScH' as [|h t Hc Hr]; subst.
        unfold eval_instruction_in_context in I1, I2; rewrite Context in I1, I2; cbn [bind_execution] in I1, I2.
        destruct (lookup_scalar L1 condition) as [c|e| |e|e] eqn:Ec; cbn [bind_execution] in I1; try discriminate.
        rewrite (gf_lookup_scalar _ _ _ _ _ _ Agree Hc Ec) in I2; cbn [bind_execution] in I2.
        unfold bind_instruction_results, eval_runtime_if, eval_typed_if in I1, I2.
        destruct (scalar_arguments_check iw [Integer W1] [c]); [|discriminate].
        destruct c as [ty zc|ty]; [|discriminate].
        unfold check_typed_region_result in I1, I2.
        destruct (zc =? 0).
        + destruct (eval_region_in_context f1 iw cfg context YieldExit types0 no L1 m1) as [[w1 t1]|e| |e|e] eqn:B1;
          cbn [bind_execution] in I1; try discriminate.
          destruct (eval_region_in_context f2 iw cfg context YieldExit types0 no0 L2 m2) as [[w2 t2]|e| |e|e] eqn:B2;
          cbn [bind_execution] in I2; try discriminate.
          destruct (IH f2 facts no no0 L1 L2 m1 m2 w1 t1 w2 t2 YieldExit types0 No Ext1 Ext2 Agree Models
            MemAgree Readable B1 B2) as [<- [Eff Pr]].
          destruct (runtime_arguments_check iw types0 w1); cbn [bind_execution] in I1, I2; [|discriminate].
          destruct (bind_runtime_values L1 results w1) as [n1|e| |e|e] eqn:Bn1; cbn [bind_execution] in I1; try discriminate.
          injection I1 as <- <-.
          destruct (bind_runtime_values L2 (map rename results) w1) as [n2|e| |e|e] eqn:Bn2; cbn [bind_execution] in I2;
          try discriminate; injection I2 as <- <-.
          split; [eapply gf_bind_values; eassumption|split; [exact Eff|split; [|split]; [eapply bind_values_preserves; eassumption..|exact Pr]]].
        + destruct (eval_region_in_context f1 iw cfg context YieldExit types0 yes L1 m1) as [[w1 t1]|e| |e|e] eqn:B1;
          cbn [bind_execution] in I1; try discriminate.
          destruct (eval_region_in_context f2 iw cfg context YieldExit types0 yes0 L2 m2) as [[w2 t2]|e| |e|e] eqn:B2;
          cbn [bind_execution] in I2; try discriminate.
          destruct (IH f2 facts yes yes0 L1 L2 m1 m2 w1 t1 w2 t2 YieldExit types0 Yes Ext1 Ext2 Agree Models
            MemAgree Readable B1 B2) as [<- [Eff Pr]].
          destruct (runtime_arguments_check iw types0 w1); cbn [bind_execution] in I1, I2; [|discriminate].
          destruct (bind_runtime_values L1 results w1) as [n1|e| |e|e] eqn:Bn1; cbn [bind_execution] in I1; try discriminate.
          injection I1 as <- <-.
          destruct (bind_runtime_values L2 (map rename results) w1) as [n2|e| |e|e] eqn:Bn2; cbn [bind_execution] in I2;
          try discriminate; injection I2 as <- <-.
          split; [eapply gf_bind_values; eassumption|split; [exact Eff|split; [|split]; [eapply bind_values_preserves; eassumption..|exact Pr]]].
      - (* for *)
        destruct instruction' as [| | | | | | | | |lower' upper' step' induction' arguments' initial' results' types' nested0| |];
          try discriminate.
        cbn iota beta in Head; repeat rewrite andb_true_iff in Head; destruct Head as [[Eq ScH] Body].
        apply structured_region_equalb_spec in Eq; injection Eq as -> -> -> -> -> -> -> ->.
        pose proof (forallb_memb_Forall scope _ ScH) as ScH'.
        inversion ScH' as [|h t Hlo Sc1]; subst; inversion Sc1 as [|h t Hhi Sc2]; subst;
        inversion Sc2 as [|h t Hst Sc3]; subst; inversion Sc3 as [|h t Hj Sc4]; subst.
        apply Forall_app in Sc4 as [Hargs Sc5]; apply Forall_app in Sc5 as [Hinit Hres].
        unfold eval_instruction_in_context in I1, I2; rewrite Context in I1, I2; cbn [bind_execution] in I1, I2.
        destruct (lookup_scalar L1 lower) as [lo|e| |e|e] eqn:Elo; cbn [bind_execution] in I1; try discriminate.
        destruct (lookup_scalar L1 upper) as [hi|e| |e|e] eqn:Ehi; cbn [bind_execution] in I1; try discriminate.
        destruct (lookup_scalar L1 step) as [st|e| |e|e] eqn:Est; cbn [bind_execution] in I1; try discriminate.
        destruct (lookup_bindings L1 initial) as [vals|e| |e|e] eqn:Ein; cbn [bind_execution] in I1; try discriminate.
        rewrite (gf_lookup_scalar _ _ _ _ _ _ Agree Hlo Elo), (gf_lookup_scalar _ _ _ _ _ _ Agree Hhi Ehi),
          (gf_lookup_scalar _ _ _ _ _ _ Agree Hst Est), (gf_lookup_bindings _ _ _ _ _ _ Agree Hinit Ein), !length_map in I2.
        cbn [bind_execution] in I2.
        destruct (Nat.eqb (length arguments) (length types0) && Nat.eqb (length results) (length types0)) eqn:Arity;
        [|discriminate].
        unfold bind_instruction_results in I1, I2.
        match type of I1 with context [eval_runtime_for f1 iw types0 ?b1 lo hi st vals m1] =>
          set (BODY1 := b1) in I1 end.
        match type of I2 with context [eval_runtime_for f2 iw types0 ?b2 lo hi st vals m2] =>
          set (BODY2 := b2) in I2 end.
        destruct (eval_runtime_for f1 iw types0 BODY1 lo hi st vals m1) as [[out1 s1]|e| |e|e] eqn:Loop1;
        cbn [bind_execution] in I1; try discriminate.
        destruct (eval_runtime_for f2 iw types0 BODY2 lo hi st vals m2) as [[out2 s2]|e| |e|e] eqn:Loop2;
        cbn [bind_execution] in I2; try discriminate.
        destruct (eval_runtime_for_related_range (fun c1 c2 => group_effect Dw Wr m1 c1 m2 c2 /\ dup_pairs m2 c2) f1 f2 iw types0 BODY1 BODY2
          lo hi st vals m1 m2 out1 s1 out2 s2) as [<- [Eff Pr]]; [|split; [apply group_effect_refl|apply dup_pairs_refl]|exact Loop1|exact Loop2|].
        { intros i vs c1 c2 w1 t1 w2 t2 Range P B1 B2; unfold BODY1, BODY2 in B1, B2; cbn beta in B1, B2.
          destruct (bind_runtime_values L1 (induction :: arguments) (ScalarBinding (make_bits iw Index i) :: vs))
            as [local1|e| |e|e] eqn:Bl1; cbn [bind_execution] in B1; try discriminate.
          destruct (bind_runtime_values L2 (rename induction :: map rename arguments) (ScalarBinding (make_bits iw Index i) :: vs))
            as [local2|e| |e|e] eqn:Bl2; cbn [bind_execution] in B2; try discriminate.
          pose proof (gf_bind_values _ _ Injective (induction :: arguments) _ _ _ _ _ Agree (Forall_cons (P:=Sc) _ Hj Hargs) Bl1 Bl2) as Rel'.
          pose proof (bind_values_preserves _ _ _ _ Bl1) as P1.
          pose proof (bind_values_preserves _ _ _ _ Bl2) as P2.
          pose proof (rmem_after _ _ _ _ MemAgree (proj1 P)) as MA.
          pose proof (sk_loop_facts_sound iw Rm Dm r d Rrange Drange facts L1 lower upper induction lo hi i local1
            Models Elo Ehi Range P1 (bind_values_head _ _ _ _ _ _ Bl1)) as Models'.
          destruct (IH f2 _ nested nested0 local1 local2 c1 c2 w1 t1 w2 t2 YieldExit types0 Body
            (preserved_trans _ _ _ Ext1 P1) (preserved_trans _ _ _ Ext2 P2) Rel' Models' MA (dup_readable_after _ _ _ _ (proj1 P) Readable) B1 B2) as [<- [Eff' Pr']].
          split; [reflexivity|split; [eapply group_effect_trans; [exact (proj1 P)|exact Eff']|eapply dup_pairs_trans; [exact (proj2 P)|exact Pr']]]. }
        destruct (bind_runtime_values L1 results out1) as [n1|e| |e|e] eqn:Bn1; cbn [bind_execution] in I1; try discriminate.
        injection I1 as <- <-.
        destruct (bind_runtime_values L2 (map rename results) out1) as [n2|e| |e|e] eqn:Bn2; cbn [bind_execution] in I2;
        try discriminate; injection I2 as <- <-.
        split; [eapply gf_bind_values; eassumption|split; [exact Eff|split; [|split]; [eapply bind_values_preserves; eassumption..|exact Pr]]]. }
    destruct Step as [Agree' [E1 [P1 [P2 Pr1]]]].
    destruct (IH f2 (sk_step iw Rm Dm facts instruction) following following' L1a L2a m1a m2a v1 m1' v2 m2'
      expected types Rest (preserved_trans _ _ _ Ext1 P1) (preserved_trans _ _ _ Ext2 P2) Agree'
      (sk_step_sound iw Rm Dm r d Rrange Drange _ _ _ _ _ _ _ _ _ _ Models P1 I1)
      (rmem_after _ _ _ _ MemAgree E1) (dup_readable_after _ _ _ _ E1 Readable) Run1 Run2) as [<- [E2 Pr2]].
    split; [reflexivity|split; [eapply group_effect_trans; eassumption|eapply dup_pairs_trans; eassumption]].
Qed.

(** ** A serial phase: a sequence of [n] iterations of the related bodies. The source runs iteration [o] from
    [s1 o] to [s1 (S o)] and the kernel from [s2 o] to [s2 (S o)] (in the canonical schedule each kernel
    iteration runs in the thread context that owns it; [GroupContext.global_region_context] moves the source
    run to that context). The effects compose, and the memory relation and readability are kept. *)
Theorem gr_phase_run : forall n (s1 s2:nat -> byte_memory) facts R1 R2,
  gr_regionb facts R1 R2 = true ->
  (forall o, (o < n)%nat -> exists L1 L2 f1 f2,
     existing_bindings_preserved Etop L1 /\ existing_bindings_preserved Etop2 L2 /\ gf_env Sc rename L1 L2 /\
     sk_models iw Rm Dm r d facts L1 /\
     eval_region_in_context f1 iw cfg context YieldExit [] R1 L1 (s1 o) = Returned ([], s1 (S o)) /\
     eval_region_in_context f2 iw cfg context YieldExit [] R2 L2 (s2 o) = Returned ([], s2 (S o))) ->
  rmem (s1 0%nat) (s2 0%nat) -> dup_readable (s2 0%nat) ->
  group_effect Dw Wr (s1 0%nat) (s1 n) (s2 0%nat) (s2 n) /\ dup_pairs (s2 0%nat) (s2 n) /\
  rmem (s1 n) (s2 n) /\ dup_readable (s2 n).
Proof.
  induction n as [|n IH]; intros s1 s2 facts R1 R2 Rel Iter M0 Rd0.
  - split; [apply group_effect_refl|split; [apply dup_pairs_refl|split; assumption]].
  - destruct (IH s1 s2 facts R1 R2 Rel (fun o Ho => Iter o ltac:(clear - Ho; lia)) M0 Rd0) as [E [P [M Rd]]].
    destruct (Iter n ltac:(clear; lia)) as [L1 [L2 [f1 [f2 [X1 [X2 [Ag [Mo [Run1 Run2]]]]]]]]].
    destruct (gr_region_effect f1 f2 facts R1 R2 L1 L2 (s1 n) (s2 n) [] (s1 (S n)) [] (s2 (S n)) YieldExit []
      Rel X1 X2 Ag Mo M Rd Run1 Run2) as [_ [E' P']].
    split; [exact (group_effect_trans _ _ _ _ _ _ _ _ E E')|].
    split; [exact (dup_pairs_trans _ _ _ P P')|].
    split; [exact (rmem_after _ _ _ _ M E')|exact (dup_readable_after _ _ _ _ E' Rd)].
Qed.

(** ** Forward simulation: the kernel run exists whenever the source run does (#1639 step 3b, kernel run
    existence). The kernel body binds each identifier at most once ([gr_defs], checked [NoDup]) and none of them is
    bound when it starts ([gr_dfree]); the duplicated workgroup stores succeed in every memory with the reference
    headers [Mh] ([DupStore], from the workgroup declarations). The kernel needs at most three times the source's
    fuel (a staged load becomes two instructions, a duplicated store three). *)
Fixpoint gr_defs (R:structured_region) : list nat :=
  match R with
  | RegionEnd _ _ => []
  | RegionDo i f =>
      (match i with
       | ScalarInstruction x _ _ | FloatingInstruction x _ _ | GpuIdentityInstruction x _ _ | LoadInstruction x _ _ => [x]
       | DimInstruction x _ _ | CastInstruction x _ _ | SubViewInstruction x _ _ _ _ _ => [x]
       | IfInstruction _ res _ yes no => res ++ gr_defs yes ++ gr_defs no
       | ForInstruction _ _ _ ind args _ res _ nested => ind :: args ++ res ++ gr_defs nested
       | _ => [] end) ++ gr_defs f
  end.

Definition gr_dfree (L:runtime_environment) (R:structured_region) := forall x, In x (gr_defs R) -> L x = None.

Lemma gr_defs_head : forall i f, gr_defs (RegionDo i f) = gr_defs (RegionDo i (RegionEnd YieldExit [])) ++ gr_defs f.
Proof. intros; cbn [gr_defs]; rewrite app_nil_r; reflexivity. Qed.

Lemma nodup_app_disjoint : forall (l1 l2:list nat) x, NoDup (l1 ++ l2) -> In x l1 -> ~ In x l2.
Proof.
  induction l1 as [|y l1 IH]; intros l2 x N I; [contradiction|].
  cbn [app] in N; inversion N as [|h t Ny Nl]; subst.
  destruct I as [<-|I]; [intro I2; apply Ny; apply in_or_app; right; exact I2|exact (IH _ _ Nl I)].
Qed.

Lemma bind_fresh_none_ok : forall L x v, L x = None ->
  bind_fresh L x v = Returned (fun o => if Nat.eqb o x then Some v else L o).
Proof. intros L x v N; unfold bind_fresh; rewrite N; reflexivity. Qed.

Lemma bind_values_ok : forall ids L vals, NoDup ids -> (forall x, In x ids -> L x = None) -> length ids = length vals ->
  exists L', bind_runtime_values L ids vals = Returned L'.
Proof.
  induction ids as [|x ids IH]; intros L [|v vals] N F Len; cbn in Len; try discriminate.
  - exists L; reflexivity.
  - inversion N as [|h t Nx Nl]; subst; cbn [bind_runtime_values].
    rewrite (bind_fresh_none_ok _ _ _ (F x (or_introl eq_refl))); cbn [bind_execution].
    apply IH; [exact Nl| |injection Len as Len; exact Len].
    intros y I; destruct (Nat.eqb_spec y x) as [->|Ne]; [contradiction|exact (F y (or_intror I))].
Qed.

Lemma bind_values_len : forall ids L vals L', bind_runtime_values L ids vals = Returned L' -> length ids = length vals.
Proof.
  induction ids as [|x ids IH]; intros L [|v vals] L' B; cbn in B; try discriminate; [reflexivity|].
  destruct (bind_fresh L x v) as [n|y| |y|y]; cbn [bind_execution] in B; try discriminate.
  cbn; f_equal; exact (IH _ _ _ B).
Qed.

Lemma store_transfer : forall m1 m2 b args v s1,
  eval_runtime_memref_store iw cfg (execution_access_context context) m1 b args v = Returned s1 ->
  (forall id, mem_hdr m1 id = mem_hdr m2 id) ->
  exists s2, eval_runtime_memref_store iw cfg (execution_access_context context) m2 b args v = Returned s2.
Proof.
  intros m1 m2 b args v s1 S H.
  destruct (traced_runtime_store_exists _ _ _ _ _ _ _ _ S) as [ev T].
  pose proof (traced_runtime_memref_store_replay _ _ _ _ _ m2 _ _ _ _ T H) as T2.
  exists (apply_event_write m2 ev); unfold eval_runtime_memref_store, erase_access; rewrite T2; reflexivity.
Qed.

Variable Mh : byte_memory.
Definition hdr_ok (m:byte_memory) := forall id, mem_hdr m id = mem_hdr Mh id.
Hypothesis DupStore : forall e m bT argsT v mT m' t, In e dups -> Etop (ge_view e) = Some bT ->
  eval_runtime_memref_store iw cfg (execution_access_context context) m bT argsT v = Returned mT ->
  0 <= t < ge_sz e -> hdr_ok m' ->
  exists bW m'', Etop2 (ge_wview e) = Some bW /\
    eval_runtime_memref_store iw cfg (execution_access_context context) m' bW [Bits Index t] v = Returned m''.

Lemma hdr_ok_effect : forall m1 m1' m2 m2', group_effect Dw Wr m1 m1' m2 m2' -> hdr_ok m2 -> hdr_ok m2'.
Proof. intros m1 m1' m2 m2' [_ [H _]] O id; rewrite H; apply O. Qed.

Lemma gr_primitive_forward : forall fuel1 fuel2 run1 run2 instruction instruction' L1 L2 m1 m2 L1a m1a,
  scoped_primitive_ids Sc instruction -> vector_rename_instruction rename instruction = Some instruction' ->
  gr_view_okb instruction = true -> existing_bindings_preserved Etop L1 ->
  gf_env Sc rename L1 L2 -> rmem m1 m2 -> gr_dfree L2 (RegionDo instruction' (RegionEnd YieldExit [])) ->
  eval_instruction_in_context iw cfg context fuel1 run1 instruction L1 m1 = Returned (L1a, m1a) ->
  exists L2a m2a, eval_instruction_in_context iw cfg context fuel2 run2 instruction' L2 m2 = Returned (L2a, m2a).
Proof.
  intros fuel1 fuel2 run1 run2 instruction instruction' L1 L2 m1 m2 L1a m1a
    [ids [Ids Included]] Rename ViewOk Ext Agree [MemAgree ZS] Free Run1.
  destruct instruction; cbn [elementwise_instruction_ids] in Ids; try discriminate; injection Ids as <-;
  cbn [vector_rename_instruction] in Rename; injection Rename as <-.
  all: inversion Included as [|head tail Head Tail]; subst.
  all: unfold gr_dfree in Free; cbn [gr_defs app] in Free.
  all: unfold eval_instruction_in_context in Run1 |- *; rewrite Context in Run1 |- *; cbn [bind_execution] in Run1 |- *.
  - (* scalar *)
    destruct (lookup_scalars L1 operands) as [args|e| |e|e] eqn:La; cbn [bind_execution] in Run1; try discriminate.
    rewrite (gf_lookup_scalars _ _ _ _ _ _ Agree Tail La); cbn [bind_execution].
    destruct (eval_scalar iw operation args) as [value|e| |e|e]; cbn [bind_execution] in Run1 |- *; try discriminate.
    rewrite (bind_fresh_none_ok _ _ _ (Free _ (or_introl eq_refl))); cbn [bind_execution]; eauto.
  - (* load through a non-staged view *)
    inversion Tail as [|h t View Indices]; subst.
    destruct (lookup_runtime_view L1 view) as [b|e| |e|e] eqn:Lb; cbn [bind_execution] in Run1; try discriminate.
    rewrite (gf_lookup_view _ _ _ _ _ _ Agree View Lb); cbn [bind_execution].
    destruct (lookup_scalars L1 indices) as [args|e| |e|e] eqn:La; cbn [bind_execution] in Run1; try discriminate.
    rewrite (gf_lookup_scalars _ _ _ _ _ _ Agree Indices La); cbn [bind_execution].
    cbn [gr_view_okb] in ViewOk.
    destruct (gr_binding_lookup _ _ _ _ (LoadViews view ViewOk) Ext Lb) as [dv [_ [Layout InR]]].
    rewrite <- (load_mem_agree _ _ _ _ _ _ _ _ _ Layout MemAgree InR).
    destruct (eval_runtime_memref_load _ _ _ m1 b args) as [value|e| |e|e]; cbn [bind_execution] in Run1 |- *; try discriminate.
    rewrite (bind_fresh_none_ok _ _ _ (Free _ (or_introl eq_refl))); cbn [bind_execution]; eauto.
  - (* store *)
    inversion Tail as [|h t Value Indices]; subst.
    destruct (lookup_runtime_view L1 view) as [b|e| |e|e] eqn:Lb; cbn [bind_execution] in Run1; try discriminate.
    rewrite (gf_lookup_view _ _ _ _ _ _ Agree Head Lb); cbn [bind_execution].
    destruct (lookup_binding L1 value) as [stored|e| |e|e] eqn:Lv1; cbn [bind_execution] in Run1; try discriminate.
    rewrite (gf_lookup_binding _ _ _ _ _ _ Agree Value Lv1); cbn [bind_execution].
    destruct (lookup_scalars L1 indices) as [args|e| |e|e] eqn:La; cbn [bind_execution] in Run1; try discriminate.
    rewrite (gf_lookup_scalars _ _ _ _ _ _ Agree Indices La); cbn [bind_execution].
    destruct (eval_runtime_memref_store _ _ _ m1 b args stored) as [s1|e| |e|e] eqn:S1; cbn [bind_execution] in Run1;
      try discriminate.
    destruct (store_transfer _ m2 _ _ _ _ S1 (proj1 MemAgree)) as [s2 S2]; rewrite S2; cbn [bind_execution]; eauto.
  - (* floating *)
    destruct (lookup_bindings L1 operands) as [args|e| |e|e] eqn:La; cbn [bind_execution] in Run1; try discriminate.
    rewrite (gf_lookup_bindings _ _ _ _ _ _ Agree Tail La); cbn [bind_execution].
    destruct (eval_floating_in _ iw operation args) as [value|e| |e|e]; cbn [bind_execution] in Run1 |- *; try discriminate.
    rewrite (bind_fresh_none_ok _ _ _ (Free _ (or_introl eq_refl))); cbn [bind_execution]; eauto.
Qed.

Lemma gr_staged_forward : forall e fuel1 fuel2 fuel3 run1 run2a run2b facts res idx t L1 L2 m1 m2 L1a m1a,
  In e entries -> memb idx scope = true -> gr_slice e facts idx = true ->
  existing_bindings_preserved Etop L1 -> existing_bindings_preserved Etop2 L2 ->
  sk_models iw Rm Dm r d facts L1 -> gf_env Sc rename L1 L2 -> rmem m1 m2 ->
  L2 t = None -> L2 (rename res) = None -> t <> rename res ->
  eval_instruction_in_context iw cfg context fuel1 run1 (LoadInstruction res (ge_view e) [idx]) L1 m1 = Returned (L1a, m1a) ->
  exists L2a m2a,
    eval_instruction_in_context iw cfg context fuel2 run2a (ScalarInstruction t gr_sub_op [rename idx; ge_base e]) L2 m2 =
      Returned (L2a, m2a) /\
    exists L2b m2b,
      eval_instruction_in_context iw cfg context fuel3 run2b (LoadInstruction (rename res) (ge_wview e) [t]) L2a m2a =
        Returned (L2b, m2b).
Proof.
  intros e fuel1 fuel2 fuel3 run1 run2a run2b facts res idx t L1 L2 m1 m2 L1a m1a
    InE Si Slice Ext1 Ext2 Models Agree [MemAgree ZS] Ft Fr Ne Run1.
  destruct (Entries e InE) as [bZ [dZ [bW [dW [ZBind [ZLayout [_ [WBind [WLayout [_ [BaseBind [B0 BM]]]]]]]]]]]].
  apply memb_sound in Si.
  destruct (gr_slice_sound _ _ _ _ Slice Models) as [u [Eu Hu]].
  unfold eval_instruction_in_context in Run1 |- *; rewrite Context in Run1 |- *; cbn [bind_execution] in Run1 |- *.
  rewrite (lookup_runtime_view_layout _ _ _ _ (Ext1 _ _ ZBind) ZLayout) in Run1; cbn [bind_execution] in Run1.
  cbn [lookup_scalars] in Run1; try unfold lookup_scalar in Run1; rewrite Eu in Run1; cbn [bind_execution] in Run1.
  assert (Ei : L2 (rename idx) = Some (ScalarBinding (Bits Index ((ge_base_value e) + u)))) by exact (gf_env_bound _ _ _ _ _ _ Agree Si Eu).
  cbn [lookup_scalars]; try unfold lookup_scalar; rewrite Ei, (Ext2 _ _ BaseBind); cbn [bind_execution].
  rewrite (gr_sub_eval iw ((ge_base_value e) + u) (ge_base_value e)) by (clear - Hu B0 BM; lia); cbn [bind_execution].
  replace ((ge_base_value e) + u - (ge_base_value e)) with u by (clear; lia).
  rewrite (bind_fresh_none_ok _ _ _ Ft); cbn [bind_execution].
  eexists _, _; split; [reflexivity|].
  cbn [bind_execution].
  assert (Nw : ge_wview e <> t) by (intro E; rewrite <- E, (Ext2 _ _ WBind) in Ft; discriminate).
  assert (HL : (fun o => if Nat.eqb o t then Some (ScalarBinding (Bits Index u)) else L2 o) (ge_wview e) = Some bW)
    by (cbn; rewrite (proj2 (Nat.eqb_neq _ _) Nw); exact (Ext2 _ _ WBind)).
  rewrite (lookup_runtime_view_layout _ (ge_wview e) bW dW HL WLayout).
  cbn [bind_execution lookup_scalars]; try unfold lookup_scalar; cbn; rewrite Nat.eqb_refl; cbn [bind_execution].
  rewrite <- (ZS e InE _ _ ZBind WBind u Hu).
  destruct (eval_runtime_memref_load iw cfg (execution_access_context context) m1 bZ [Bits Index ((ge_base_value e) + u)])
    as [value|x| |x|x]; cbn [bind_execution] in Run1 |- *; try discriminate.
  unfold bind_fresh; cbn; rewrite (proj2 (Nat.eqb_neq _ _) (not_eq_sym Ne)), Fr; cbn [bind_execution]; eauto.
Qed.

Lemma gr_dup_forward : forall e fuel1 fuel2 fuel3 fuel4 run1 run2a run2b run2c facts v x idx t L1 L2 m1 m2 L1a m1a,
  In e dups -> ge_view e = v ->
  memb v scope = true -> memb x scope = true -> memb idx scope = true -> gr_slice e facts idx = true ->
  existing_bindings_preserved Etop L1 -> existing_bindings_preserved Etop2 L2 ->
  sk_models iw Rm Dm r d facts L1 -> gf_env Sc rename L1 L2 -> rmem m1 m2 -> hdr_ok m2 -> L2 t = None ->
  eval_instruction_in_context iw cfg context fuel1 run1 (StoreInstruction v x [idx]) L1 m1 = Returned (L1a, m1a) ->
  exists L2a m2a,
    eval_instruction_in_context iw cfg context fuel2 run2a (StoreInstruction (rename v) (rename x) [rename idx]) L2 m2 =
      Returned (L2a, m2a) /\
    exists L2b m2b,
      eval_instruction_in_context iw cfg context fuel3 run2b (ScalarInstruction t gr_sub_op [rename idx; ge_base e]) L2a m2a =
        Returned (L2b, m2b) /\
      exists L2c m2c,
        eval_instruction_in_context iw cfg context fuel4 run2c (StoreInstruction (ge_wview e) (rename x) [t]) L2b m2b =
          Returned (L2c, m2c).
Proof.
  intros e fuel1 fuel2 fuel3 fuel4 run1 run2a run2b run2c facts v x idx t L1 L2 m1 m2 L1a m1a
    InE Ev Sv' Sx Si Slice Ext1 Ext2 Models Agree [MemAgree ZS] Hdr Ft Run1.
  destruct (Dups e InE) as [SvT [bW [dW [WBind [WLayout [WD [WW [BaseBind [B0 BM]]]]]]]]].
  apply memb_sound in Sv', Sx, Si.
  destruct (gr_slice_sound _ _ _ _ Slice Models) as [u [Eu Hu]].
  unfold eval_instruction_in_context in Run1 |- *; rewrite Context in Run1 |- *; cbn [bind_execution] in Run1 |- *.
  destruct (lookup_runtime_view L1 v) as [b|y| |y|y] eqn:Lb; cbn [bind_execution] in Run1; try discriminate.
  rewrite (gf_lookup_view _ _ _ _ _ _ Agree Sv' Lb); cbn [bind_execution].
  destruct (lookup_binding L1 x) as [stored|y| |y|y] eqn:Lx; cbn [bind_execution] in Run1; try discriminate.
  rewrite (gf_lookup_binding _ _ _ _ _ _ Agree Sx Lx); cbn [bind_execution].
  cbn [lookup_scalars] in Run1 |- *; try unfold lookup_scalar in Run1 |- *.
  assert (Ei : L2 (rename idx) = Some (ScalarBinding (Bits Index (ge_base_value e + u)))) by exact (gf_env_bound _ _ _ _ _ _ Agree Si Eu).
  rewrite Eu in Run1; rewrite Ei; cbn [bind_execution] in Run1 |- *.
  destruct (eval_runtime_memref_store _ _ _ m1 b _ stored) as [s1|y| |y|y] eqn:S1; cbn [bind_execution] in Run1; try discriminate.
  destruct (store_transfer _ m2 _ _ _ _ S1 (proj1 MemAgree)) as [s2 S2]; rewrite S2; cbn [bind_execution].
  eexists _, _; split; [reflexivity|].
  cbn [bind_execution].
  cbn [lookup_scalars]; try unfold lookup_scalar; rewrite Ei, (Ext2 _ _ BaseBind); cbn [bind_execution].
  rewrite (gr_sub_eval iw (ge_base_value e + u) (ge_base_value e)) by (clear - Hu B0 BM; lia); cbn [bind_execution].
  replace (ge_base_value e + u - ge_base_value e) with u by (clear; lia).
  rewrite (bind_fresh_none_ok _ _ _ Ft); cbn [bind_execution].
  eexists _, _; split; [reflexivity|].
  cbn [bind_execution].
  assert (Hs2 : hdr_ok s2).
  { intros id; rewrite <- (Hdr id); pose proof (runtime_store_headers _ _ _ _ _ _ _ _ S2 id) as H; unfold mem_hdr; congruence. }
  assert (Eb : Etop (ge_view e) = Some b).
  { rewrite Ev in SvT; destruct (gr_binding_lookup _ _ _ _ (StoreViews v SvT) Ext1 Lb) as [dv [EV _]]; rewrite Ev; exact EV. }
  destruct (DupStore e m1 b _ stored s1 s2 u InE Eb S1 Hu Hs2) as [bW' [m3 [WBind' S3]]].
  rewrite WBind in WBind'; injection WBind' as <-.
  assert (Nw : ge_wview e <> t) by (intro E; rewrite <- E, (Ext2 _ _ WBind) in Ft; discriminate).
  assert (HL : (fun o => if Nat.eqb o t then Some (ScalarBinding (Bits Index u)) else L2 o) (ge_wview e) = Some bW)
    by (cbn; rewrite (proj2 (Nat.eqb_neq _ _) Nw); exact (Ext2 _ _ WBind)).
  rewrite (lookup_runtime_view_layout _ (ge_wview e) bW dW HL WLayout).
  cbn [bind_execution].
  assert (Ex2 : lookup_binding L2 (rename x) = Returned stored) by exact (gf_lookup_binding _ _ _ _ _ _ Agree Sx Lx).
  assert (Nx : rename x <> t) by (intro E; rewrite E in Ex2; unfold lookup_binding in Ex2; rewrite Ft in Ex2; discriminate).
  assert (Ex3 : lookup_binding (fun o => if Nat.eqb o t then Some (ScalarBinding (Bits Index u)) else L2 o) (rename x) =
    Returned stored) by (unfold lookup_binding in Ex2 |- *; rewrite (proj2 (Nat.eqb_neq _ _) Nx); exact Ex2).
  rewrite Ex3; cbn [bind_execution].
  assert (Lt : lookup_scalars (fun o => if Nat.eqb o t then Some (ScalarBinding (Bits Index u)) else L2 o) [t] =
    Returned [Bits Index u]) by (cbn; rewrite Nat.eqb_refl; reflexivity).
  try rewrite Lt; cbn beta; rewrite ?Nat.eqb_refl; cbn iota beta; cbn [bind_execution].
  rewrite S3; cbn [bind_execution]; eauto.
Qed.

Lemma bind_results_frame : forall L ids o L' m' y,
  bind_instruction_results L ids o = Returned (L', m') -> ~ In y ids -> L' y = L y.
Proof.
  intros L ids o L' m' y E N; unfold bind_instruction_results in E.
  destruct o as [[vs m]|x| |x|x]; cbn [bind_execution] in E; try discriminate.
  destruct (bind_runtime_values L ids vs) as [n|x| |x|x] eqn:B; cbn [bind_execution] in E; try discriminate.
  injection E as <- _; exact (bind_runtime_values_frame _ _ _ _ _ B N).
Qed.

Lemma bind_fresh_step_frame : forall L x v (k:runtime_environment -> execution_outcome (runtime_environment * byte_memory)) L' m' y,
  bind_execution (bind_fresh L x v) k = Returned (L', m') -> (forall n, k n = Returned (n, m') \/ True) ->
  y <> x -> (forall n, k n = Returned (L', m') -> n = L') -> L' y = L y.
Proof.
  intros L x v k L' m' y E _ N K.
  destruct (bind_fresh L x v) as [n|z| |z|z] eqn:B; cbn [bind_execution] in E; try discriminate.
  rewrite <- (K n E); exact (bind_fresh_frame _ _ _ _ _ B N).
Qed.

Lemma instruction_defs_frame : forall fuel run i L m L' m' y,
  eval_instruction_in_context iw cfg context fuel run i L m = Returned (L', m') ->
  ~ In y (gr_defs (RegionDo i (RegionEnd YieldExit []))) -> L' y = L y.
Proof.
  intros fuel run i L m L' m' y E N; cbn [gr_defs app] in N; rewrite ?app_nil_r in N.
  unfold eval_instruction_in_context in E; rewrite Context in E; cbn [bind_execution] in E.
  destruct i as [res op ops|res v idx|v x idx|res v dim|res src ty|res src offs sizes steps ty|res op ops|op ops|
      c ids types yes no|lo hi st ind args init ids types body|res op ops|name].
  - destruct (lookup_scalars L ops); cbn [bind_execution] in E; try discriminate.
    destruct (eval_scalar iw op _); cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh L res _) as [n|z| |z|z] eqn:B; cbn [bind_execution] in E; try discriminate.
    injection E as <- _; apply (bind_fresh_frame _ _ _ _ _ B); intro Q; apply N; left; congruence.
  - destruct (lookup_runtime_view L v); cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalars L idx); cbn [bind_execution] in E; try discriminate.
    destruct (eval_runtime_memref_load _ _ _ _ _ _); cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh L res _) as [n|z| |z|z] eqn:B; cbn [bind_execution] in E; try discriminate.
    injection E as <- _; apply (bind_fresh_frame _ _ _ _ _ B); intro Q; apply N; left; congruence.
  - destruct (lookup_runtime_view L v); cbn [bind_execution] in E; try discriminate.
    destruct (lookup_binding L x); cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalars L idx); cbn [bind_execution] in E; try discriminate.
    destruct (eval_runtime_memref_store _ _ _ _ _ _ _); cbn [bind_execution] in E; try discriminate.
    injection E as <- _; reflexivity.
  - destruct (lookup_runtime_view L v); cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalar L dim); cbn [bind_execution] in E; try discriminate.
    destruct (eval_runtime_memref_dim _ _ _); cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh L res _) as [n|z| |z|z] eqn:B; cbn [bind_execution] in E; try discriminate.
    injection E as <- _; apply (bind_fresh_frame _ _ _ _ _ B); intro Q; apply N; left; congruence.
  - unfold bind_binding_result in E.
    destruct (eval_runtime_view_cast _ _ _ _); cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh L res _) as [n|z| |z|z] eqn:B; cbn [bind_execution] in E; try discriminate.
    injection E as <- _; apply (bind_fresh_frame _ _ _ _ _ B); intro Q; apply N; left; congruence.
  - unfold bind_binding_result in E.
    destruct (eval_runtime_view_subview _ _ _ _ _ _ _); cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh L res _) as [n|z| |z|z] eqn:B; cbn [bind_execution] in E; try discriminate.
    injection E as <- _; apply (bind_fresh_frame _ _ _ _ _ B); intro Q; apply N; left; congruence.
  - destruct context as [owner|l c]; [discriminate|].
    destruct (lookup_scalars L ops); cbn [bind_execution] in E; try discriminate.
    destruct (eval_gpu_identity _ _ _ _ _); cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh L res _) as [n|z| |z|z] eqn:B; cbn [bind_execution] in E; try discriminate.
    injection E as <- _; apply (bind_fresh_frame _ _ _ _ _ B); intro Q; apply N; left; congruence.
  - discriminate.
  - destruct (lookup_scalar L c); cbn [bind_execution] in E; try discriminate.
    apply (bind_results_frame _ _ _ _ _ _ E); intro I; apply N; apply in_or_app; left; exact I.
  - destruct (lookup_scalar L lo); cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalar L hi); cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalar L st); cbn [bind_execution] in E; try discriminate.
    destruct (lookup_bindings L init); cbn [bind_execution] in E; try discriminate.
    destruct (Nat.eqb (length args) (length types) && Nat.eqb (length ids) (length types)); [|discriminate].
    apply (bind_results_frame _ _ _ _ _ _ E); intro I; apply N; right; apply in_or_app; right; apply in_or_app; left; exact I.
  - destruct (lookup_bindings L ops); cbn [bind_execution] in E; try discriminate.
    destruct (eval_floating_in _ _ _ _); cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh L res _) as [n|z| |z|z] eqn:B; cbn [bind_execution] in E; try discriminate.
    injection E as <- _; apply (bind_fresh_frame _ _ _ _ _ B); intro Q; apply N; left; congruence.
  - discriminate.
Qed.

Lemma run_typed_for_forward : forall (P:byte_memory->byte_memory->Prop) fuel1 fuel2 check
    (body1 body2:typed_loop_body runtime_binding) lo iv upper step values m1 m2 out1 f1,
  (fuel1 <= fuel2)%nat -> 0 < step -> lo <= iv ->
  (forall i vs c1 c2 v1 s1, lo <= i < upper -> P c1 c2 -> body1 i vs c1 = Returned (v1, s1) ->
     exists s2, body2 i vs c2 = Returned (v1, s2) /\ P s1 s2) ->
  P m1 m2 -> run_typed_for fuel1 iw check body1 iv upper step values m1 = Returned (out1, f1) ->
  exists f2, run_typed_for fuel2 iw check body2 iv upper step values m2 = Returned (out1, f2) /\ P f1 f2.
Proof.
  intros P fuel1; induction fuel1 as [|fuel1 IH]; intros fuel2 check body1 body2 lo iv upper step values m1 m2 out1 f1
    Le Pos Lo Body Start Run; cbn [run_typed_for] in Run |- *.
  - destruct (iv <? upper) eqn:Ei; [discriminate|]; injection Run as <- <-; exists m2.
    destruct fuel2; cbn [run_typed_for]; rewrite Ei; (split; [reflexivity|exact Start]).
  - destruct fuel2 as [|fuel2]; [lia|]; cbn [run_typed_for].
    destruct (iv <? upper) eqn:Ei; [|injection Run as <- <-; exists m2; split; [reflexivity|exact Start]].
    destruct (signed_index_rangeb iw (iv + step)); [|discriminate].
    unfold check_typed_region_result in Run |- *.
    destruct (body1 iv values m1) as [[v s]|x| |x|x] eqn:B1; cbn [bind_execution] in Run; try discriminate.
    apply Z.ltb_lt in Ei.
    destruct (Body iv values m1 m2 v s ltac:(lia) Start B1) as [s2 [B2 Ps]].
    rewrite B2; cbn [bind_execution].
    destruct (check v); cbn [bind_execution] in Run |- *; [|discriminate].
    exact (IH fuel2 check body1 body2 lo (iv + step) upper step v s s2 out1 f1 ltac:(lia) Pos ltac:(lia) Body Ps Run).
Qed.

Lemma gr_regionb_split : forall facts i f i' f', gr_staged i = false -> gr_dup i = false ->
  gr_regionb facts (RegionDo i f) (RegionDo i' f') =
  gr_regionb facts (RegionDo i (RegionEnd YieldExit [])) (RegionDo i' (RegionEnd YieldExit [])) &&
  gr_regionb (sk_step iw Rm Dm facts i) f f'.
Proof.
  intros facts i f i' f' Stg Dup; cbn [gr_regionb]; rewrite Stg, Dup; cbv iota beta.
  cbn [map forallb]; rewrite (proj2 (structured_region_equalb_spec _ _) eq_refl), !andb_true_r; reflexivity.
Qed.

(** The relational step of one non-staged, non-duplicated instruction (the [Step] of [gr_region_effect]). *)
Lemma gr_compound_step : forall f1 f2 facts instruction instruction' L1 L2 m1 m2 L1a m1a L2a m2a,
  gr_staged instruction = false -> gr_dup instruction = false ->
  gr_regionb facts (RegionDo instruction (RegionEnd YieldExit [])) (RegionDo instruction' (RegionEnd YieldExit [])) = true ->
  existing_bindings_preserved Etop L1 -> existing_bindings_preserved Etop2 L2 ->
  gf_env Sc rename L1 L2 -> sk_models iw Rm Dm r d facts L1 -> rmem m1 m2 -> dup_readable m2 ->
  eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context) instruction L1 m1 = Returned (L1a, m1a) ->
  eval_instruction_in_context iw cfg context f2 (eval_region_in_context f2 iw cfg context) instruction' L2 m2 = Returned (L2a, m2a) ->
  gf_env Sc rename L1a L2a /\ group_effect Dw Wr m1 m1a m2 m2a /\
  existing_bindings_preserved L1 L1a /\ existing_bindings_preserved L2 L2a /\ dup_pairs m2 m2a.
Proof.
  intros f1 f2 facts instruction instruction' L1 L2 m1 m2 L1a m1a L2a m2a Stg Dup Rel Ext1 Ext2 Agree Models MemAgree Readable I1 I2.
  cbn [gr_regionb] in Rel; rewrite Stg, Dup in Rel; cbv iota beta in Rel.
  apply andb_true_iff in Rel as [Head _].
 destruct instruction as [| | | | | | | |condition results types0 yes no|lower upper step induction arguments initial results types0 nested| |];
      try (destruct instruction' as [| | | | | | | |? ? ? ? ?|? ? ? ? ? ? ? ? ?| |]; try discriminate;
           cbn iota beta in Head; apply andb_true_iff in Head as [Cert Ok];
           destruct (certify_scoped_primitive scope rename _ _) as [[Ids Ren]|]; try discriminate;
           eapply gr_primitive_step; eassumption).
      - (* if *)
        destruct instruction' as [| | | | | | | |condition' results' types' yes0 no0| | |]; try discriminate.
        cbn iota beta in Head; repeat rewrite andb_true_iff in Head; destruct Head as [[[Eq ScH] Yes] No].
        apply structured_region_equalb_spec in Eq; injection Eq as -> -> ->.
        pose proof (forallb_memb_Forall scope _ ScH) as ScH'.
        inversion ScH' as [|h t Hc Hr]; subst.
        unfold eval_instruction_in_context in I1, I2; rewrite Context in I1, I2; cbn [bind_execution] in I1, I2.
        destruct (lookup_scalar L1 condition) as [c|e| |e|e] eqn:Ec; cbn [bind_execution] in I1; try discriminate.
        rewrite (gf_lookup_scalar _ _ _ _ _ _ Agree Hc Ec) in I2; cbn [bind_execution] in I2.
        unfold bind_instruction_results, eval_runtime_if, eval_typed_if in I1, I2.
        destruct (scalar_arguments_check iw [Integer W1] [c]); [|discriminate].
        destruct c as [ty zc|ty]; [|discriminate].
        unfold check_typed_region_result in I1, I2.
        destruct (zc =? 0).
        + destruct (eval_region_in_context f1 iw cfg context YieldExit types0 no L1 m1) as [[w1 t1]|e| |e|e] eqn:B1;
          cbn [bind_execution] in I1; try discriminate.
          destruct (eval_region_in_context f2 iw cfg context YieldExit types0 no0 L2 m2) as [[w2 t2]|e| |e|e] eqn:B2;
          cbn [bind_execution] in I2; try discriminate.
          destruct (gr_region_effect f1 f2 facts no no0 L1 L2 m1 m2 w1 t1 w2 t2 YieldExit types0 No Ext1 Ext2 Agree Models
            MemAgree Readable B1 B2) as [<- [Eff Pr]].
          destruct (runtime_arguments_check iw types0 w1); cbn [bind_execution] in I1, I2; [|discriminate].
          destruct (bind_runtime_values L1 results w1) as [n1|e| |e|e] eqn:Bn1; cbn [bind_execution] in I1; try discriminate.
          injection I1 as <- <-.
          destruct (bind_runtime_values L2 (map rename results) w1) as [n2|e| |e|e] eqn:Bn2; cbn [bind_execution] in I2;
          try discriminate; injection I2 as <- <-.
          split; [eapply gf_bind_values; eassumption|split; [exact Eff|split; [|split]; [eapply bind_values_preserves; eassumption..|exact Pr]]].
        + destruct (eval_region_in_context f1 iw cfg context YieldExit types0 yes L1 m1) as [[w1 t1]|e| |e|e] eqn:B1;
          cbn [bind_execution] in I1; try discriminate.
          destruct (eval_region_in_context f2 iw cfg context YieldExit types0 yes0 L2 m2) as [[w2 t2]|e| |e|e] eqn:B2;
          cbn [bind_execution] in I2; try discriminate.
          destruct (gr_region_effect f1 f2 facts yes yes0 L1 L2 m1 m2 w1 t1 w2 t2 YieldExit types0 Yes Ext1 Ext2 Agree Models
            MemAgree Readable B1 B2) as [<- [Eff Pr]].
          destruct (runtime_arguments_check iw types0 w1); cbn [bind_execution] in I1, I2; [|discriminate].
          destruct (bind_runtime_values L1 results w1) as [n1|e| |e|e] eqn:Bn1; cbn [bind_execution] in I1; try discriminate.
          injection I1 as <- <-.
          destruct (bind_runtime_values L2 (map rename results) w1) as [n2|e| |e|e] eqn:Bn2; cbn [bind_execution] in I2;
          try discriminate; injection I2 as <- <-.
          split; [eapply gf_bind_values; eassumption|split; [exact Eff|split; [|split]; [eapply bind_values_preserves; eassumption..|exact Pr]]].
      - (* for *)
        destruct instruction' as [| | | | | | | | |lower' upper' step' induction' arguments' initial' results' types' nested0| |];
          try discriminate.
        cbn iota beta in Head; repeat rewrite andb_true_iff in Head; destruct Head as [[Eq ScH] Body].
        apply structured_region_equalb_spec in Eq; injection Eq as -> -> -> -> -> -> -> ->.
        pose proof (forallb_memb_Forall scope _ ScH) as ScH'.
        inversion ScH' as [|h t Hlo Sc1]; subst; inversion Sc1 as [|h t Hhi Sc2]; subst;
        inversion Sc2 as [|h t Hst Sc3]; subst; inversion Sc3 as [|h t Hj Sc4]; subst.
        apply Forall_app in Sc4 as [Hargs Sc5]; apply Forall_app in Sc5 as [Hinit Hres].
        unfold eval_instruction_in_context in I1, I2; rewrite Context in I1, I2; cbn [bind_execution] in I1, I2.
        destruct (lookup_scalar L1 lower) as [lo|e| |e|e] eqn:Elo; cbn [bind_execution] in I1; try discriminate.
        destruct (lookup_scalar L1 upper) as [hi|e| |e|e] eqn:Ehi; cbn [bind_execution] in I1; try discriminate.
        destruct (lookup_scalar L1 step) as [st|e| |e|e] eqn:Est; cbn [bind_execution] in I1; try discriminate.
        destruct (lookup_bindings L1 initial) as [vals|e| |e|e] eqn:Ein; cbn [bind_execution] in I1; try discriminate.
        rewrite (gf_lookup_scalar _ _ _ _ _ _ Agree Hlo Elo), (gf_lookup_scalar _ _ _ _ _ _ Agree Hhi Ehi),
          (gf_lookup_scalar _ _ _ _ _ _ Agree Hst Est), (gf_lookup_bindings _ _ _ _ _ _ Agree Hinit Ein), !length_map in I2.
        cbn [bind_execution] in I2.
        destruct (Nat.eqb (length arguments) (length types0) && Nat.eqb (length results) (length types0)) eqn:Arity;
        [|discriminate].
        unfold bind_instruction_results in I1, I2.
        match type of I1 with context [eval_runtime_for f1 iw types0 ?b1 lo hi st vals m1] =>
          set (BODY1 := b1) in I1 end.
        match type of I2 with context [eval_runtime_for f2 iw types0 ?b2 lo hi st vals m2] =>
          set (BODY2 := b2) in I2 end.
        destruct (eval_runtime_for f1 iw types0 BODY1 lo hi st vals m1) as [[out1 s1]|e| |e|e] eqn:Loop1;
        cbn [bind_execution] in I1; try discriminate.
        destruct (eval_runtime_for f2 iw types0 BODY2 lo hi st vals m2) as [[out2 s2]|e| |e|e] eqn:Loop2;
        cbn [bind_execution] in I2; try discriminate.
        destruct (eval_runtime_for_related_range (fun c1 c2 => group_effect Dw Wr m1 c1 m2 c2 /\ dup_pairs m2 c2) f1 f2 iw types0 BODY1 BODY2
          lo hi st vals m1 m2 out1 s1 out2 s2) as [<- [Eff Pr]]; [|split; [apply group_effect_refl|apply dup_pairs_refl]|exact Loop1|exact Loop2|].
        { intros i vs c1 c2 w1 t1 w2 t2 Range P B1 B2; unfold BODY1, BODY2 in B1, B2; cbn beta in B1, B2.
          destruct (bind_runtime_values L1 (induction :: arguments) (ScalarBinding (make_bits iw Index i) :: vs))
            as [local1|e| |e|e] eqn:Bl1; cbn [bind_execution] in B1; try discriminate.
          destruct (bind_runtime_values L2 (rename induction :: map rename arguments) (ScalarBinding (make_bits iw Index i) :: vs))
            as [local2|e| |e|e] eqn:Bl2; cbn [bind_execution] in B2; try discriminate.
          pose proof (gf_bind_values _ _ Injective (induction :: arguments) _ _ _ _ _ Agree (Forall_cons (P:=Sc) _ Hj Hargs) Bl1 Bl2) as Rel'.
          pose proof (bind_values_preserves _ _ _ _ Bl1) as P1.
          pose proof (bind_values_preserves _ _ _ _ Bl2) as P2.
          pose proof (rmem_after _ _ _ _ MemAgree (proj1 P)) as MA.
          pose proof (sk_loop_facts_sound iw Rm Dm r d Rrange Drange facts L1 lower upper induction lo hi i local1
            Models Elo Ehi Range P1 (bind_values_head _ _ _ _ _ _ Bl1)) as Models'.
          destruct (gr_region_effect f1 f2 _ nested nested0 local1 local2 c1 c2 w1 t1 w2 t2 YieldExit types0 Body
            (preserved_trans _ _ _ Ext1 P1) (preserved_trans _ _ _ Ext2 P2) Rel' Models' MA (dup_readable_after _ _ _ _ (proj1 P) Readable) B1 B2) as [<- [Eff' Pr']].
          split; [reflexivity|split; [eapply group_effect_trans; [exact (proj1 P)|exact Eff']|eapply dup_pairs_trans; [exact (proj2 P)|exact Pr']]]. }
        destruct (bind_runtime_values L1 results out1) as [n1|e| |e|e] eqn:Bn1; cbn [bind_execution] in I1; try discriminate.
        injection I1 as <- <-.
        destruct (bind_runtime_values L2 (map rename results) out1) as [n2|e| |e|e] eqn:Bn2; cbn [bind_execution] in I2;
        try discriminate; injection I2 as <- <-.
        split; [eapply gf_bind_values; eassumption|split; [exact Eff|split; [|split]; [eapply bind_values_preserves; eassumption..|exact Pr]]]. Qed.

Lemma nodup_app_l : forall (l1 l2:list nat), NoDup (l1 ++ l2) -> NoDup l1.
Proof.
  induction l1 as [|x l1 IH]; intros l2 N; [constructor|].
  cbn [app] in N; apply NoDup_cons_iff in N as [Nx Nl].
  constructor; [intro I; apply Nx; apply in_or_app; left; exact I|exact (IH _ Nl)].
Qed.

Lemma nodup_app_r : forall (l1 l2:list nat), NoDup (l1 ++ l2) -> NoDup l2.
Proof.
  induction l1 as [|x l1 IH]; intros l2 N; [exact N|].
  cbn [app] in N; apply NoDup_cons_iff in N as [_ Nl]; exact (IH _ Nl).
Qed.

Lemma gr_dfree_tail : forall L L' i f, NoDup (gr_defs (RegionDo i f)) -> gr_dfree L (RegionDo i f) ->
  (forall y, ~ In y (gr_defs (RegionDo i (RegionEnd YieldExit []))) -> L' y = L y) -> gr_dfree L' f.
Proof.
  intros L L' i f N F Fr x I.
  rewrite gr_defs_head in N.
  assert (NI : ~ In x (gr_defs (RegionDo i (RegionEnd YieldExit [])))) by (intro J; exact (nodup_app_disjoint _ _ _ N J I)).
  rewrite (Fr x NI); apply F; rewrite gr_defs_head; apply in_or_app; right; exact I.
Qed.

Lemma eval_runtime_for_forward : forall (P:byte_memory->byte_memory->Prop) fuel1 fuel2 types
    (body1 body2:typed_loop_body runtime_binding) lower upper step values m1 m2 out1 f1,
  (fuel1 <= fuel2)%nat ->
  (forall i vs c1 c2 v1 s1, loop_value iw lower <= i < loop_value iw upper -> P c1 c2 ->
     body1 i vs c1 = Returned (v1, s1) -> exists s2, body2 i vs c2 = Returned (v1, s2) /\ P s1 s2) ->
  P m1 m2 -> eval_runtime_for fuel1 iw types body1 lower upper step values m1 = Returned (out1, f1) ->
  exists f2, eval_runtime_for fuel2 iw types body2 lower upper step values m2 = Returned (out1, f2) /\ P f1 f2.
Proof.
  intros P fuel1 fuel2 types body1 body2 lower upper step values m1 m2 out1 f1 Le Body Start Run.
  unfold eval_runtime_for, eval_typed_for in Run |- *.
  destruct (scalar_arguments_check iw [Index; Index; Index] [lower; upper; step] && runtime_arguments_check iw types values);
  [|discriminate].
  destruct lower as [tl lo|tl], upper as [tu hi|tu], step as [ts st|ts]; try discriminate.
  destruct (0 <? signed_bits iw Index st) eqn:Positive; [|discriminate].
  apply Z.ltb_lt in Positive.
  exact (run_typed_for_forward P fuel1 fuel2 _ body1 body2 (signed_bits iw Index lo) _ _ _ values m1 m2 out1 f1
    Le Positive (Z.le_refl _) Body Start Run).
Qed.

Lemma eval_region_do_unfold : forall f expected types i next env m,
  eval_region_in_context (S f) iw cfg context expected types (RegionDo i next) env m =
  bind_execution (eval_instruction_in_context iw cfg context f (eval_region_in_context f iw cfg context) i env m)
    (fun '(local, m') => eval_region_in_context f iw cfg context expected types next local m').
Proof. intros; cbn [eval_region_in_context]; rewrite Context; reflexivity. Qed.

(** The kernel region run exists whenever the source run does, with the same results. *)
Theorem gr_region_forward : forall fuel1 fuel2 facts R1 R2 L1 L2 m1 m2 v1 m1' expected types,
  (3 * fuel1 <= fuel2)%nat ->
  gr_regionb facts R1 R2 = true -> NoDup (gr_defs R2) -> gr_dfree L2 R2 ->
  existing_bindings_preserved Etop L1 -> existing_bindings_preserved Etop2 L2 ->
  gf_env Sc rename L1 L2 -> sk_models iw Rm Dm r d facts L1 ->
  rmem m1 m2 -> dup_readable m2 -> hdr_ok m2 ->
  eval_region_in_context fuel1 iw cfg context expected types R1 L1 m1 = Returned (v1, m1') ->
  exists m2', eval_region_in_context fuel2 iw cfg context expected types R2 L2 m2 = Returned (v1, m2').
Proof.
  induction fuel1 as [|f1 IH];
  intros fuel2 facts R1 R2 L1 L2 m1 m2 v1 m1' expected types
    Le Rel Nd Free Ext1 Ext2 Agree Models MemAgree Readable Hdr Run1;
  cbn [eval_region_in_context] in Run1; rewrite Context in Run1; cbn [bind_execution] in Run1; [discriminate|].
  destruct fuel2 as [|f2]; [clear - Le; lia|].
  cbn [eval_region_in_context]; rewrite Context; cbn [bind_execution].
  pose proof Rel as Rel0.
  destruct R1 as [kind ids|instruction following].
  - (* end *)
    cbn [gr_regionb] in Rel; apply andb_true_iff in Rel as [Eq ScIds].
    apply structured_region_equalb_spec in Eq; subst R2.
    pose proof (forallb_memb_Forall scope _ ScIds) as Sc'.
    destruct (exit_eqb kind expected); [|discriminate].
    pose proof Run1 as Run1'.
    destruct (lookup_results_end _ _ _ _ _ _ _ Run1) as [V1 ->].
    rewrite (gf_lookup_bindings _ _ _ _ _ _ Agree Sc' V1); rewrite V1 in Run1'.
    exists m2; unfold check_runtime_region_result, check_typed_region_result in Run1' |- *; cbn [bind_execution] in Run1' |- *.
    destruct (runtime_arguments_check iw types v1); [reflexivity|discriminate].
  - cbn [gr_regionb] in Rel.
    destruct (gr_staged instruction) eqn:Stg.
    { (* staged load: redirected pair *)
      destruct instruction as [| res v [|idx [|i2 rest]] | | | | | | | | | |]; cbn [gr_staged] in Stg; try discriminate.
      destruct (gr_find v) as [e|] eqn:Fe; [|discriminate]; cbv iota beta in Rel.
      destruct (find_some _ _ Fe) as [InE Ev]; apply Nat.eqb_eq in Ev; subst v.
      unfold gr_redirectb in Rel.
      destruct R2 as [|[t op [|a [|b [|c rest]]]| | | | | | | | | | |] following2]; try discriminate.
      destruct following2 as [|[|res' w' [|t' [|t2 rest']]| | | | | | | | | |] following']; try discriminate.
      repeat rewrite andb_true_iff in Rel.
      destruct Rel as [[[[[[[[[Eop Ea] Eb] Et] Eres] Ew] Si] Sr] Slice] Rest].
      apply scalar_operation_eqb_spec in Eop; apply Nat.eqb_eq in Ea, Eb, Et, Eres, Ew; subst op a b t' res' w'.
      destruct (eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context)
        (LoadInstruction res (ge_view e) [idx]) L1 m1) as [[L1a m1a]|x| |x|x] eqn:I1; cbn [bind_execution] in Run1; try discriminate.
      unfold gr_dfree in Free; cbn [gr_defs app] in Free, Nd.
      apply NoDup_cons_iff in Nd as [Nt Nd1]; apply NoDup_cons_iff in Nd1 as [Nr Nd2].
      assert (Ne : t <> rename res) by (intro E; apply Nt; left; symmetry; exact E).
      destruct f2 as [|f3]; [clear - Le; lia|].
      destruct (gr_staged_forward e f1 (S f3) f3 (eval_region_in_context f1 iw cfg context)
        (eval_region_in_context (S f3) iw cfg context) (eval_region_in_context f3 iw cfg context) facts res idx t
        L1 L2 m1 m2 L1a m1a InE Si Slice Ext1 Ext2 Models Agree MemAgree (Free t (or_introl eq_refl))
        (Free (rename res) (or_intror (or_introl eq_refl))) Ne I1) as [L2a [m2a [I2a [L2b [m2b I2b]]]]].
      rewrite I2a; cbn [bind_execution].
      cbn [eval_region_in_context]; rewrite Context; cbn [bind_execution].
      rewrite I2b; cbn [bind_execution].
      assert (FrT : forall y, y <> t -> y <> rename res -> L2b y = L2 y).
      { intros y N1 N2.
        rewrite (instruction_defs_frame _ _ _ _ _ _ _ y I2b) by (cbn [gr_defs app]; intros [E|[]]; congruence).
        exact (instruction_defs_frame _ _ _ _ _ _ _ y I2a ltac:(cbn [gr_defs app]; intros [E|[]]; congruence)). }
      destruct (gr_staged_step e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InE Si Sr Slice Ext1 Ext2 Models Agree MemAgree I1 I2a I2b)
        as [Agree' [-> [-> [P1 P2]]]].
      apply (IH f3 facts following following' L1a L2b m1 m2 v1 m1' expected types ltac:(clear - Le; lia) Rest Nd2).
      + intros y I; rewrite FrT; [apply Free; right; right; exact I| |].
        * intro E; rewrite E in I; apply Nt; right; exact I.
        * intro E; rewrite E in I; exact (Nr I).
      + exact (preserved_trans _ _ _ Ext1 P1).
      + exact (preserved_trans _ _ _ Ext2 P2).
      + exact Agree'.
      + exact (sk_models_preserved iw Rm Dm r d _ _ _ Models P1).
      + exact MemAgree.
      + exact Readable.
      + exact Hdr.
      + exact Run1. }
    destruct (gr_dup instruction) eqn:Dup.
    { (* duplicated store: renamed store, subtraction, workgroup store *)
      destruct instruction as [| | v x [|idx [|i2 rest]] | | | | | | | | |]; cbn [gr_dup] in Dup; try discriminate.
      destruct (gr_dfind v) as [e|] eqn:Fe; [|discriminate]; cbv iota beta in Rel.
      destruct (find_some _ _ Fe) as [InE Ev]; apply Nat.eqb_eq in Ev.
      unfold gr_dupb in Rel.
      destruct R2 as [|[|res0 w0 l0|v' x' [|idx' [|j2 rest0]]| | | | | | | | |] following2]; try discriminate.
      destruct following2 as [|[t op [|a [|b [|c rest1]]]| | | | | | | | | | |] following3]; try discriminate.
      destruct following3 as [|[|res1 w1 l1|w' x'' [|t' [|t2 rest2]]| | | | | | | | |] following']; try discriminate.
      repeat rewrite andb_true_iff in Rel.
      destruct Rel as [[[[[[[[[[[[[[Ev' Ex'] Ei'] Eop] Ea] Eb] Ew] Ex''] Et] Sv'] Sx] Si] SvB] Slice] Rest].
      apply scalar_operation_eqb_spec in Eop; apply Nat.eqb_eq in Ev', Ex', Ei', Ea, Eb, Ew, Ex'', Et.
      subst op a b w' x'' t' v' x' idx'.
      destruct (eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context)
        (StoreInstruction v x [idx]) L1 m1) as [[L1a m1a]|y| |y|y] eqn:I1; cbn [bind_execution] in Run1; try discriminate.
      unfold gr_dfree in Free; cbn [gr_defs app] in Free, Nd.
      apply NoDup_cons_iff in Nd as [Nt Nd1].
      destruct f2 as [|f3]; [clear - Le; lia|]; destruct f3 as [|f4]; [clear - Le; lia|].
      destruct (gr_dup_forward e f1 (S (S f4)) (S f4) f4 (eval_region_in_context f1 iw cfg context)
        (eval_region_in_context (S (S f4)) iw cfg context) (eval_region_in_context (S f4) iw cfg context)
        (eval_region_in_context f4 iw cfg context) facts v x idx t L1 L2 m1 m2 L1a m1a InE Ev Sv' Sx Si Slice
        Ext1 Ext2 Models Agree MemAgree Hdr (Free t (or_introl eq_refl)) I1)
        as [L2a [m2a [I2a [L2b [m2b [I2b [L2c [m2c I2c]]]]]]]].
      rewrite I2a; cbn [bind_execution].
      rewrite eval_region_do_unfold, I2b; cbn [bind_execution].
      rewrite eval_region_do_unfold, I2c; cbn [bind_execution].
      assert (FrT : forall y, y <> t -> L2c y = L2 y).
      { intros y N1.
        rewrite (instruction_defs_frame _ _ _ _ _ _ _ y I2c) by (cbn [gr_defs app]; intros []).
        rewrite (instruction_defs_frame _ _ _ _ _ _ _ y I2b) by (cbn [gr_defs app]; intros [E|[]]; congruence).
        exact (instruction_defs_frame _ _ _ _ _ _ _ y I2a ltac:(cbn [gr_defs app]; intros [])). }
      destruct (gr_dup_step e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InE Ev Sv' Sx Si Slice Ext1 Ext2
        Models Agree I1 I2a I2b I2c) as [Agree' [E1 [P1 P2]]].
      apply (IH f4 facts following following' L1a L2c m1a m2c v1 m1' expected types ltac:(clear - Le; lia) Rest Nd1).
      + intros y I; rewrite FrT; [apply Free; right; exact I|].
        intro E; rewrite E in I; exact (Nt I).
      + exact (preserved_trans _ _ _ Ext1 P1).
      + exact (preserved_trans _ _ _ Ext2 P2).
      + exact Agree'.
      + exact (sk_models_preserved iw Rm Dm r d _ _ _ Models P1).
      + exact (rmem_after _ _ _ _ MemAgree E1).
      + exact (dup_readable_after _ _ _ _ E1 Readable).
      + exact (hdr_ok_effect _ _ _ _ E1 Hdr).
      + exact Run1. }
    cbv iota beta in Rel.
    destruct R2 as [|instruction' following']; [discriminate|].
    apply andb_true_iff in Rel as [Head Rest].
    rewrite (gr_regionb_split facts instruction following instruction' following' Stg Dup) in Rel0.
    apply andb_true_iff in Rel0 as [Single _].
    destruct (eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context) instruction L1 m1)
      as [[L1a m1a]|e| |e|e] eqn:I1; cbn [bind_execution] in Run1; try discriminate.
    assert (Fhead : gr_dfree L2 (RegionDo instruction' (RegionEnd YieldExit []))).
    { intros y I; apply Free; rewrite gr_defs_head; apply in_or_app; left; exact I. }
    assert (Nd2 : NoDup (gr_defs (RegionDo instruction' (RegionEnd YieldExit [])) ++ gr_defs following'))
      by (rewrite <- gr_defs_head; exact Nd).
    pose proof (nodup_app_l _ _ Nd2) as Nhead.
    assert (Ex : exists L2a m2a,
      eval_instruction_in_context iw cfg context f2 (eval_region_in_context f2 iw cfg context) instruction' L2 m2 =
        Returned (L2a, m2a)).
    { destruct instruction as [| | | | | | | |condition results types0 yes no|lower upper step induction arguments initial results types0 nested| |];
      try (destruct instruction' as [| | | | | | | |? ? ? ? ?|? ? ? ? ? ? ? ? ?| |]; try discriminate;
           cbn iota beta in Head; apply andb_true_iff in Head as [Cert Ok];
           destruct (certify_scoped_primitive scope rename _ _) as [[Ids Ren]|]; try discriminate;
           eapply gr_primitive_forward; eassumption).
      - (* if *)
        destruct instruction' as [| | | | | | | |condition' results' types' yes0 no0| | |]; try discriminate.
        cbn iota beta in Head; repeat rewrite andb_true_iff in Head; destruct Head as [[[Eq ScH] Yes] No].
        apply structured_region_equalb_spec in Eq; injection Eq as -> -> ->.
        pose proof (forallb_memb_Forall scope _ ScH) as ScH'.
        inversion ScH' as [|h tl Hc Hr]; subst.
        unfold gr_dfree in Fhead; cbn [gr_defs] in Fhead, Nhead; rewrite app_nil_r in Fhead, Nhead.
        assert (NRes : NoDup (map rename results)) by exact (nodup_app_l _ _ Nhead).
        assert (Nyes : NoDup (gr_defs yes0)) by exact (nodup_app_l _ _ (nodup_app_r _ _ Nhead)).
        assert (Nno : NoDup (gr_defs no0)) by exact (nodup_app_r _ _ (nodup_app_r _ _ Nhead)).
        assert (FRes : forall y, In y (map rename results) -> L2 y = None) by (intros y I; apply Fhead; rewrite !in_app_iff; tauto).
        assert (Fyes : gr_dfree L2 yes0) by (intros y I; apply Fhead; rewrite !in_app_iff; tauto).
        assert (Fno : gr_dfree L2 no0) by (intros y I; apply Fhead; rewrite !in_app_iff; tauto).
        unfold eval_instruction_in_context in I1 |- *; rewrite Context in I1 |- *; cbn [bind_execution] in I1 |- *.
        destruct (lookup_scalar L1 condition) as [c|e| |e|e] eqn:Ec; cbn [bind_execution] in I1; try discriminate.
        rewrite (gf_lookup_scalar _ _ _ _ _ _ Agree Hc Ec); cbn [bind_execution].
        unfold bind_instruction_results, eval_runtime_if, eval_typed_if in I1 |- *.
        destruct (scalar_arguments_check iw [Integer W1] [c]); [|discriminate].
        destruct c as [ty zc|ty]; [|discriminate].
        unfold check_typed_region_result in I1 |- *.
        destruct (zc =? 0).
        + destruct (eval_region_in_context f1 iw cfg context YieldExit types0 no L1 m1) as [[w1 t1]|e| |e|e] eqn:B1;
          cbn [bind_execution] in I1; try discriminate.
          destruct (IH f2 facts no no0 L1 L2 m1 m2 w1 t1 YieldExit types0 ltac:(clear - Le; lia) No Nno Fno Ext1 Ext2 Agree
            Models MemAgree Readable Hdr B1) as [t2 B2].
          rewrite B2; cbn [bind_execution].
          destruct (runtime_arguments_check iw types0 w1); cbn [bind_execution] in I1 |- *; [|discriminate].
          destruct (bind_runtime_values L1 results w1) as [n1|e| |e|e] eqn:Bn1; cbn [bind_execution] in I1; try discriminate.
          destruct (bind_values_ok (map rename results) L2 w1 NRes FRes
            (eq_trans (length_map _ _) (bind_values_len _ _ _ _ Bn1))) as [n2 Bn2].
          rewrite Bn2; cbn [bind_execution]; eauto.
        + destruct (eval_region_in_context f1 iw cfg context YieldExit types0 yes L1 m1) as [[w1 t1]|e| |e|e] eqn:B1;
          cbn [bind_execution] in I1; try discriminate.
          destruct (IH f2 facts yes yes0 L1 L2 m1 m2 w1 t1 YieldExit types0 ltac:(clear - Le; lia) Yes Nyes Fyes Ext1 Ext2 Agree
            Models MemAgree Readable Hdr B1) as [t2 B2].
          rewrite B2; cbn [bind_execution].
          destruct (runtime_arguments_check iw types0 w1); cbn [bind_execution] in I1 |- *; [|discriminate].
          destruct (bind_runtime_values L1 results w1) as [n1|e| |e|e] eqn:Bn1; cbn [bind_execution] in I1; try discriminate.
          destruct (bind_values_ok (map rename results) L2 w1 NRes FRes
            (eq_trans (length_map _ _) (bind_values_len _ _ _ _ Bn1))) as [n2 Bn2].
          rewrite Bn2; cbn [bind_execution]; eauto.
      - (* for *)
        destruct instruction' as [| | | | | | | | |lower' upper' step' induction' arguments' initial' results' types' nested0| |];
          try discriminate.
        cbn iota beta in Head; repeat rewrite andb_true_iff in Head; destruct Head as [[Eq ScH] Body].
        apply structured_region_equalb_spec in Eq; injection Eq as -> -> -> -> -> -> -> ->.
        pose proof (forallb_memb_Forall scope _ ScH) as ScH'.
        inversion ScH' as [|h tl Hlo Sc1]; subst; inversion Sc1 as [|h tl Hhi Sc2]; subst;
        inversion Sc2 as [|h tl Hst Sc3]; subst; inversion Sc3 as [|h tl Hj Sc4]; subst.
        apply Forall_app in Sc4 as [Hargs Sc5]; apply Forall_app in Sc5 as [Hinit Hres].
        unfold gr_dfree in Fhead; cbn [gr_defs] in Fhead, Nhead; rewrite app_nil_r in Fhead, Nhead.
        assert (Nind : NoDup (rename induction :: map rename arguments))
          by exact (nodup_app_l (rename induction :: map rename arguments) _ Nhead).
        assert (NRes : NoDup (map rename results))
          by exact (nodup_app_l _ _ (nodup_app_r (rename induction :: map rename arguments) _ Nhead)).
        assert (Nnest : NoDup (gr_defs nested0))
          by exact (nodup_app_r _ _ (nodup_app_r (rename induction :: map rename arguments) _ Nhead)).
        assert (Disj : forall y, In y (gr_defs nested0) -> ~ In y (rename induction :: map rename arguments)).
        { intros y I J; apply (nodup_app_disjoint (rename induction :: map rename arguments) _ y Nhead J).
          apply in_or_app; right; exact I. }
        assert (FInd : forall y, In y (rename induction :: map rename arguments) -> L2 y = None).
        { intros y I; apply Fhead; destruct I as [E|I]; [left; exact E|right; apply in_or_app; left; exact I]. }
        assert (FRes : forall y, In y (map rename results) -> L2 y = None)
          by (intros y I; apply Fhead; right; rewrite !in_app_iff; tauto).
        assert (Fnest : forall y, In y (gr_defs nested0) -> L2 y = None)
          by (intros y I; apply Fhead; right; rewrite !in_app_iff; tauto).
        unfold eval_instruction_in_context in I1 |- *; rewrite Context in I1 |- *; cbn [bind_execution] in I1 |- *.
        destruct (lookup_scalar L1 lower) as [lo|e| |e|e] eqn:Elo; cbn [bind_execution] in I1; try discriminate.
        destruct (lookup_scalar L1 upper) as [hi|e| |e|e] eqn:Ehi; cbn [bind_execution] in I1; try discriminate.
        destruct (lookup_scalar L1 step) as [st|e| |e|e] eqn:Est; cbn [bind_execution] in I1; try discriminate.
        destruct (lookup_bindings L1 initial) as [vals|e| |e|e] eqn:Ein; cbn [bind_execution] in I1; try discriminate.
        rewrite (gf_lookup_scalar _ _ _ _ _ _ Agree Hlo Elo), (gf_lookup_scalar _ _ _ _ _ _ Agree Hhi Ehi),
          (gf_lookup_scalar _ _ _ _ _ _ Agree Hst Est), (gf_lookup_bindings _ _ _ _ _ _ Agree Hinit Ein), !length_map.
        cbn [bind_execution].
        destruct (Nat.eqb (length arguments) (length types0) && Nat.eqb (length results) (length types0)) eqn:Arity;
        [|discriminate].
        unfold bind_instruction_results in I1 |- *.
        match type of I1 with context [eval_runtime_for f1 iw types0 ?b1 lo hi st vals m1] =>
          set (BODY1 := b1) in I1 end.
        match goal with |- context [eval_runtime_for f2 iw types0 ?b2 lo hi st vals m2] =>
          set (BODY2 := b2) end.
        destruct (eval_runtime_for f1 iw types0 BODY1 lo hi st vals m1) as [[out1 s1]|e| |e|e] eqn:Loop1;
        cbn [bind_execution] in I1; try discriminate.
        destruct (eval_runtime_for_forward (fun c1 c2 => rmem c1 c2 /\ dup_readable c2 /\ hdr_ok c2) f1 f2 types0
          BODY1 BODY2 lo hi st vals m1 m2 out1 s1 ltac:(clear - Le; lia)) as [s2 [Loop2 _]];
          [|split; [exact MemAgree|split; assumption]|exact Loop1|].
        { intros i vs c1 c2 w1 t1 Range [MA [Rd Hd]] B1; unfold BODY1 in B1; cbn beta in B1.
          destruct (bind_runtime_values L1 (induction :: arguments) (ScalarBinding (make_bits iw Index i) :: vs))
            as [local1|e| |e|e] eqn:Bl1; cbn [bind_execution] in B1; try discriminate.
          destruct (bind_values_ok (rename induction :: map rename arguments) L2 (ScalarBinding (make_bits iw Index i) :: vs)
            Nind FInd ltac:(cbn [length]; rewrite length_map; exact (bind_values_len _ _ _ _ Bl1))) as [local2 Bl2].
          pose proof (gf_bind_values _ _ Injective (induction :: arguments) _ _ _ _ _ Agree (Forall_cons (P:=Sc) _ Hj Hargs) Bl1 Bl2) as Rel'.
          pose proof (bind_values_preserves _ _ _ _ Bl1) as P1.
          pose proof (bind_values_preserves _ _ _ _ Bl2) as P2.
          pose proof (sk_loop_facts_sound iw Rm Dm r d Rrange Drange facts L1 lower upper induction lo hi i local1
            Models Elo Ehi Range P1 (bind_values_head _ _ _ _ _ _ Bl1)) as Models'.
          assert (Fl : gr_dfree local2 nested0).
          { intros y I; rewrite (bind_runtime_values_frame _ _ _ _ _ Bl2 (Disj y I)); exact (Fnest y I). }
          destruct (IH f2 _ nested nested0 local1 local2 c1 c2 w1 t1 YieldExit types0 ltac:(clear - Le; lia) Body Nnest Fl
            (preserved_trans _ _ _ Ext1 P1) (preserved_trans _ _ _ Ext2 P2) Rel' Models' MA Rd Hd B1) as [t2 B2].
          destruct (gr_region_effect f1 f2 _ nested nested0 local1 local2 c1 c2 w1 t1 w1 t2 YieldExit types0 Body
            (preserved_trans _ _ _ Ext1 P1) (preserved_trans _ _ _ Ext2 P2) Rel' Models' MA Rd B1 B2) as [_ [Eff _]].
          exists t2; split.
          - unfold BODY2; cbn beta; rewrite Bl2; cbn [bind_execution]; exact B2.
          - split; [exact (rmem_after _ _ _ _ MA Eff)|split; [exact (dup_readable_after _ _ _ _ Eff Rd)|exact (hdr_ok_effect _ _ _ _ Eff Hd)]]. }
        rewrite Loop2; cbn [bind_execution].
        destruct (bind_runtime_values L1 results out1) as [n1|e| |e|e] eqn:Bn1; cbn [bind_execution] in I1; try discriminate.
        destruct (bind_values_ok (map rename results) L2 out1 NRes FRes
          (eq_trans (length_map _ _) (bind_values_len _ _ _ _ Bn1))) as [n2 Bn2].
        rewrite Bn2; cbn [bind_execution]; eauto. }
    destruct Ex as [L2a [m2a I2]].
    destruct (gr_compound_step f1 f2 facts instruction instruction' L1 L2 m1 m2 L1a m1a L2a m2a Stg Dup Single
      Ext1 Ext2 Agree Models MemAgree Readable I1 I2) as [Agree' [E1 [P1 [P2 _]]]].
    rewrite I2; cbn [bind_execution].
    apply (IH f2 (sk_step iw Rm Dm facts instruction) following following' L1a L2a m1a m2a v1 m1' expected types
      ltac:(clear - Le; lia) Rest (nodup_app_r _ _ Nd2)
      (gr_dfree_tail L2 L2a instruction' following' Nd Free (fun y N => instruction_defs_frame _ _ _ _ _ _ _ y I2 N))
      (preserved_trans _ _ _ Ext1 P1) (preserved_trans _ _ _ Ext2 P2) Agree'
      (sk_step_sound iw Rm Dm r d Rrange Drange _ _ _ _ _ _ _ _ _ _ Models P1 I1)
      (rmem_after _ _ _ _ MemAgree E1) (dup_readable_after _ _ _ _ E1 Readable) (hdr_ok_effect _ _ _ _ E1 Hdr) Run1).
Qed.


End Redirect.

