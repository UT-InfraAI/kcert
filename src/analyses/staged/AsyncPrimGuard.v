(** * The AsyncPrim no-sync / no-SMEM guardrail (KCert #1697, review 014 step 1)

    The protocol monitor sees an [AsyncPrim] payload only through
    [lower_prim_actions]: one [ActScalarRegRead] per operand and one
    [ActScalarRegWrite] per result, for each active role.  The monitor never
    sees a barrier, an async copy, an mbarrier, TMA, wgmma, ldmatrix, a vote,
    a fence or a shared-memory access hidden inside an [AsyncPrim], so such a
    payload would be unchecked.  Those operations must stay typed nodes
    ([AsyncNvvm], [AsyncSmemLoad], [AsyncSmemStore], [AsyncBarrier]).

    [async_prim_okb] is the decidable guard that enforces this.  It admits a
    primitive only when

    - it has no regions;
    - its name is in [async_prim_names], a fixed allowlist of GPU identity,
      integer and floating arithmetic, [arith.select], [math.fma],
      [memref.load] / [memref.store] and (review 031 Q1) [math.absf],
      [arith.maximumf], [arith.minui], [arith.maxui];
    - no operand or result type is a workgroup (shared-memory) memref, a
      memref with an [UnsupportedLayout] (free text) or an [UnsupportedType];
    - no attribute is an [UnsupportedAttribute] (free text).

    Proved here:

    - [async_prim_okb_spec]: the guard is equivalent to those four
      conditions.
    - [async_prim_names_no_sync_token]: no allowlisted name contains a
      synchronisation or async-memory token ([barrier], [cp.async],
      [mbarrier], [bulk], [tma], [wgmma], [ldmatrix], [stmatrix], [vote],
      [fence], [nvvm], [llvm], [gpu.return], [scf.]).
    - [async_prim_code_allowed]: every code the decoder table assigns to an
      allowlisted name is a scalar, floating, load, store or identity code;
      in particular never [CodeBarrier] / [CodeGridBarrier].
    - [async_prim_decoded_kind]: whatever [decode_normalized_primitive]
      produces from an admitted primitive is a scalar, floating, load, store
      or GPU identity instruction (never a barrier, loop, conditional,
      subview, cast or dim).
    - [async_prim_no_workgroup_access]: an admitted [memref.load] /
      [memref.store] names no workgroup memref, so it is not a raw SMEM
      access.
    - [lower_prim_actions_scalar_only]: the monitor's lowering of any
      primitive is scalar register actions only, which is faithful exactly
      because of the guard.
    - [stmt_prims_okb_spec]: the statement-level guard [stmt_prims_okb]
      holds iff every [AsyncPrim] in the statement is admitted.

    What stays trusted (review 014, recorded in TRUST_BOUNDARY.md when the
    label lands): the correspondence of admitted [AsyncPrim] bodies to the
    tile machine (swizzle arithmetic, ldmatrix fragment layout, rounding,
    guard predicate, mma.sync operand order, epilogue arithmetic and the
    global stores). *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat NArith.NArith.
From Kcert.Spec.ir Require Import FloatingBits NormalizedTypes NormalizedPrimitive StructuredIR.
From Kcert.Spec.machine Require Import Memref EpochState EpochStep.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncProjection.
Import ListNotations.
Open Scope string_scope.

(** ** The guard *)

Definition async_prim_names : list string :=
  ["gpu.block_id";"gpu.thread_id";"gpu.block_dim";"gpu.grid_dim";
   "arith.constant";"arith.addi";"arith.subi";"arith.muli";"arith.divui";"arith.remui";
   "arith.andi";"arith.ori";"arith.xori";"arith.shli";"arith.shrsi";"arith.shrui";"arith.cmpi";
   "arith.extsi";"arith.extui";"arith.trunci";"arith.index_cast";"arith.index_castui";
   "arith.bitcast";"arith.sitofp";"arith.uitofp";"arith.extf";"arith.truncf";
   "arith.addf";"arith.subf";"arith.mulf";"arith.divf";"math.fma";"arith.cmpf";"arith.select";
   "memref.load";"memref.store";
   (* #1697, review 031 Q1: the Tf32MmaGemm guard and clamp arithmetic *)
   "math.absf";"arith.maximumf";"arith.minui";"arith.maxui";
   (* #1706 Wave 4: scalar math.sqrt for nhwc_bn_stats and arith.divsi for phase conv *)
   "math.sqrt";"arith.divsi"].

Definition async_layout_okb (l : normalized_memref_layout) : bool :=
  match l with UnsupportedLayout _ => false | _ => true end.

Definition async_prim_type_okb (ty : normalized_type) : bool :=
  match ty with
  | NormalizedMemref _ WorkgroupSpace _ _ => false
  | NormalizedFloatingMemref _ WorkgroupSpace _ _ => false
  | NormalizedMemref _ _ _ l | NormalizedFloatingMemref _ _ _ l => async_layout_okb l
  | UnsupportedType _ => false
  | _ => true
  end.

Definition async_prim_attr_okb (attr : normalized_attribute) : bool :=
  match attr with UnsupportedAttribute _ => false | _ => true end.

Definition async_prim_okb (p : normalized_primitive) : bool :=
  Nat.eqb (primitive_region_count p) 0 &&
  existsb (String.eqb (primitive_name p)) async_prim_names &&
  forallb (fun b => async_prim_type_okb (snd b)) (primitive_operands p) &&
  forallb (fun b => async_prim_type_okb (snd b)) (primitive_results p) &&
  forallb (fun a => async_prim_attr_okb (snd a)) (primitive_attributes p).

(** Review 017: a memref layout that is free text ([UnsupportedLayout]) is refused too. *)
Definition async_prim_type_ok (ty : normalized_type) : Prop :=
  (forall w e l, ty <> NormalizedMemref w WorkgroupSpace e l) /\
  (forall f e l, ty <> NormalizedFloatingMemref f WorkgroupSpace e l) /\
  (forall n, ty <> UnsupportedType n) /\
  (forall w sp e x, ty <> NormalizedMemref w sp e (UnsupportedLayout x)) /\
  (forall f sp e x, ty <> NormalizedFloatingMemref f sp e (UnsupportedLayout x)).

Lemma async_prim_type_okb_spec : forall ty,
  async_prim_type_okb ty = true <-> async_prim_type_ok ty.
Proof.
  intros ty; unfold async_prim_type_ok; split.
  - intros H; refine (conj _ (conj _ (conj _ (conj _ _)))); intros; intro E; subst;
      try destruct sp; discriminate H.
  - intros [H1 [H2 [H3 [H4 H5]]]]; destruct ty; try reflexivity.
    + destruct space; [| exfalso; eapply H1; reflexivity |];
        (destruct layout; try reflexivity; exfalso; eapply H4; reflexivity).
    + destruct space; [| exfalso; eapply H2; reflexivity |];
        (destruct layout; try reflexivity; exfalso; eapply H5; reflexivity).
    + exfalso; eapply H3; reflexivity.
Qed.

Lemma existsb_eqb_in : forall n l, existsb (String.eqb n) l = true <-> In n l.
Proof.
  intros n l; rewrite existsb_exists; split.
  - intros [x [Hin Heq]]; apply String.eqb_eq in Heq; subst; exact Hin.
  - intros Hin; exists n; split; [exact Hin | apply String.eqb_refl].
Qed.

Theorem async_prim_okb_spec : forall p,
  async_prim_okb p = true <->
  primitive_region_count p = 0%nat /\ In (primitive_name p) async_prim_names /\
  Forall (fun b => async_prim_type_ok (snd b)) (primitive_operands p) /\
  Forall (fun b => async_prim_type_ok (snd b)) (primitive_results p) /\
  Forall (fun a => forall n, snd a <> UnsupportedAttribute n) (primitive_attributes p).
Proof.
  intros p; unfold async_prim_okb.
  rewrite !andb_true_iff, Nat.eqb_eq, existsb_eqb_in, !forallb_forall, !Forall_forall.
  split.
  - intros [[[[R N] O] Res] A].
    refine (conj R (conj N (conj _ (conj _ _)))).
    + intros b Hb; apply async_prim_type_okb_spec; apply O; exact Hb.
    + intros b Hb; apply async_prim_type_okb_spec; apply Res; exact Hb.
    + intros a Ha n E; specialize (A a Ha); rewrite E in A; discriminate A.
  - intros [R [N [O [Res A]]]].
    refine (conj (conj (conj (conj R N) _) _) _).
    + intros b Hb; apply async_prim_type_okb_spec; apply O; exact Hb.
    + intros b Hb; apply async_prim_type_okb_spec; apply Res; exact Hb.
    + intros a Ha; specialize (A a Ha); unfold async_prim_attr_okb.
      destruct (snd a); try reflexivity; exfalso; eapply A; reflexivity.
Qed.

(** ** No allowlisted name carries a synchronisation token *)

Definition async_forbidden_tokens : list string :=
  ["barrier";"bar.";"cp.async";"mbarrier";"bulk";"tma";"wgmma";"ldmatrix";"stmatrix";
   "vote";"fence";"nvvm";"llvm";"asm";"gpu.return";"scf.";"shared";"workgroup";"dynamic_shared";
   "alloc";"atomic";"shfl";"shuffle";"sync"].

Definition contains_token (token s : string) : bool :=
  match String.index 0 token s with Some _ => true | None => false end.

Theorem async_prim_names_no_sync_token : forall n t,
  In n async_prim_names -> In t async_forbidden_tokens -> contains_token t n = false.
Proof.
  assert (H : forallb (fun n => forallb (fun t => negb (contains_token t n)) async_forbidden_tokens)
                async_prim_names = true) by (vm_compute; reflexivity).
  intros n t Hn Ht; rewrite forallb_forall in H; specialize (H n Hn).
  rewrite forallb_forall in H; specialize (H t Ht); apply negb_true_iff in H; exact H.
Qed.

(** ** The decoder never builds a barrier from an allowlisted name *)

Definition async_prim_code_okb (code : primitive_code) : bool :=
  match code with
  | CodeConstant | CodeBinary _ | CodeCompare | CodeCast _ | CodeSelect
  | CodeLoad | CodeStore | CodeIdentity _ | CodeFloating _ => true
  | CodeDim | CodeViewCast | CodeSubview | CodeBarrier | CodeGridBarrier => false
  end.

Theorem async_prim_code_allowed : forall n code,
  In n async_prim_names -> In (n, code) primitive_codes -> async_prim_code_okb code = true.
Proof.
  assert (H : forallb (fun entry => negb (existsb (String.eqb (fst entry)) async_prim_names) ||
                                    async_prim_code_okb (snd entry)) primitive_codes = true)
    by (vm_compute; reflexivity).
  intros n code Hn Hin; rewrite forallb_forall in H; specialize (H (n, code) Hin).
  change (negb (existsb (String.eqb n) async_prim_names) || async_prim_code_okb code = true) in H.
  apply orb_true_iff in H as [H | H]; [|exact H].
  apply negb_true_iff in H; apply existsb_eqb_in in Hn; rewrite Hn in H; discriminate H.
Qed.

Corollary async_prim_code_not_barrier : forall n code,
  In n async_prim_names -> In (n, code) primitive_codes ->
  code <> CodeBarrier /\ code <> CodeGridBarrier.
Proof.
  intros n code Hn Hin; pose proof (async_prim_code_allowed n code Hn Hin) as H.
  split; intro E; subst; discriminate H.
Qed.

Definition async_prim_instruction_kind (i : structured_instruction) : Prop :=
  match i with
  | ScalarInstruction _ _ _ | FloatingInstruction _ _ _ | LoadInstruction _ _ _
  | StoreInstruction _ _ _ | GpuIdentityInstruction _ _ _ => True
  | _ => False
  end.

Lemma schema_kind : forall iw code attrs site operands inputs results outputs i,
  async_prim_code_okb code = true ->
  primitive_schema_corresponds iw code attrs site operands inputs results outputs i ->
  async_prim_instruction_kind i.
Proof.
  intros iw code attrs site operands inputs results outputs i Hcode Hs.
  inversion Hs; subst; cbn; try exact I; discriminate Hcode.
Qed.

Theorem async_prim_decoded_kind : forall iw env p i final,
  async_prim_okb p = true ->
  decode_normalized_primitive iw env p = Some (i, final) ->
  async_prim_instruction_kind i.
Proof.
  intros iw env p i final Hok Hdec.
  apply async_prim_okb_spec in Hok as [_ [Hn _]].
  destruct (decode_normalized_primitive_sound _ _ _ _ _ Hdec)
    as [_ [code [inputs [outputs [Hin [_ [_ [_ [Hschema _]]]]]]]]].
  exact (schema_kind _ _ _ _ _ _ _ _ _ (async_prim_code_allowed _ _ Hn Hin) Hschema).
Qed.

Corollary async_prim_decoded_not_barrier : forall iw env p i final,
  async_prim_okb p = true ->
  decode_normalized_primitive iw env p = Some (i, final) ->
  forall op operands, i <> BarrierInstruction op operands.
Proof.
  intros iw env p i final Hok Hdec op operands E.
  pose proof (async_prim_decoded_kind _ _ _ _ _ Hok Hdec) as K; subst i; exact K.
Qed.

(** ** No shared-memory access *)

Theorem async_prim_no_workgroup_access : forall p,
  async_prim_okb p = true ->
  forall b, In b (primitive_operands p ++ primitive_results p) ->
  (forall w e l, snd b <> NormalizedMemref w WorkgroupSpace e l) /\
  (forall f e l, snd b <> NormalizedFloatingMemref f WorkgroupSpace e l).
Proof.
  intros p Hok b Hb.
  apply async_prim_okb_spec in Hok as [_ [_ [O [R _]]]].
  rewrite Forall_forall in O, R.
  apply in_app_or in Hb as [Hb | Hb];
    [destruct (O b Hb) as [H1 [H2 _]] | destruct (R b Hb) as [H1 [H2 _]]]; split; assumption.
Qed.

(** ** The monitor's view of a primitive is scalar register traffic only *)

Theorem lower_prim_actions_scalar_only : forall roles p a,
  In a (lower_prim_actions roles p) ->
  exists r x, a = ActScalarRegRead r x \/ a = ActScalarRegWrite r x.
Proof.
  intros roles p a H; unfold lower_prim_actions in H.
  apply in_flat_map in H as [r [_ H]]; apply in_app_or in H as [H | H];
    apply in_map_iff in H as [b [E _]]; exists r, (fst b); [left | right]; symmetry; exact E.
Qed.

(** ** Statement-level guard *)

Fixpoint stmt_prims (s : async_mlir_stmt) : list normalized_primitive :=
  match s with
  | AsyncPrim p => [p]
  | AsyncFor _ _ _ _ _ body => stmt_prims body
  | AsyncRoleIf _ _ _ t e | AsyncBranchIf _ t e =>
      stmt_prims t ++ match e with Some e => stmt_prims e | None => [] end
  | AsyncSeq a b => stmt_prims a ++ stmt_prims b
  | AsyncLocalIf _ body => stmt_prims body
  | AsyncBranchIfV _ _ t e => stmt_prims t ++ stmt_prims e
  | _ => []
  end.

Definition stmt_prims_okb (s : async_mlir_stmt) : bool := forallb async_prim_okb (stmt_prims s).

Theorem stmt_prims_okb_spec : forall s,
  stmt_prims_okb s = true <-> forall p, In p (stmt_prims s) -> async_prim_okb p = true.
Proof. intros s; unfold stmt_prims_okb; apply forallb_forall. Qed.

(** ** The body of a per-thread branch (#1697, review 031 Q4)

    [AsyncLocalIf c body] branches on a per-thread condition.  The monitor
    cannot follow such a branch, so its body may hold only work whose
    monitor view is register traffic: admitted primitives, sequences, skips,
    global vector stores and loops of such work (#1706 Wave 1: the split
    kernel's exact fallback, a K loop per owned output).  [local_body_ok_scalar_only]: the lowered
    actions of an accepted body are register reads and writes only, so the
    [wgmma] register checks still see every register it writes. *)
Fixpoint local_body_ok (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncPrim p => async_prim_okb p
  | AsyncSeq a b => local_body_ok a && local_body_ok b
  | AsyncSkip => true
  | AsyncNvvm (NvvmGlobalVecStore _ _ _ _ _ _ _)
  | AsyncNvvm (NvvmHwExpF32 _ _)
  | AsyncNvvm (NvvmHwDivF32 _ _ _)
  | AsyncNvvm (NvvmGlobalVecLoad _ _ _ _ _ _ _)
  | AsyncNvvm (NvvmGlobalSelectVecLoad4 _ _ _ _ _ _ _ _ _ _ _ _)
  | AsyncNvvm (NvvmGlobalAligned16 _ _ _ _ _)
  | AsyncNvvm (NvvmSqrtRnF _ _)
  | AsyncNvvm NvvmTrap
  | AsyncNvvm (NvvmHwEx2Approx _ _)
  | AsyncNvvm (NvvmHwRcpApprox _ _)
  | AsyncNvvm (NvvmHwTanhApprox _ _)
  | AsyncNvvm (NvvmHwRsqrtApprox _ _)
  | AsyncNvvm (NvvmHwSinF32 _ _)
  | AsyncNvvm (NvvmHwCosF32 _ _) => true
  | AsyncFor _ _ _ _ _ body => local_body_ok body
  | AsyncLocalIf _ body => local_body_ok body
  | _ => false
  end.

Fixpoint stmt_local_ifs_ok (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncLocalIf _ body => local_body_ok body
  | AsyncFor _ _ _ _ _ body => stmt_local_ifs_ok body
  | AsyncRoleIf _ _ _ t e | AsyncBranchIf _ t e =>
      stmt_local_ifs_ok t && match e with Some e => stmt_local_ifs_ok e | None => true end
  | AsyncBranchIfV _ _ t e => stmt_local_ifs_ok t && stmt_local_ifs_ok e
  | AsyncSeq a b => stmt_local_ifs_ok a && stmt_local_ifs_ok b
  | _ => true
  end.

Theorem local_body_ok_scalar_only : forall T bo tc cfg roles el it p s,
  local_body_ok s = true ->
  forall a, In a (stmt_trace T bo tc cfg roles el it p s) ->
  exists r x, a = ActScalarRegRead r x \/ a = ActScalarRegWrite r x.
Proof.
  intros T bo tc cfg roles el. fix IH 3. intros it p s Hs a Ha.
  destruct s; cbn [local_body_ok] in Hs; try discriminate.
  - exact (lower_prim_actions_scalar_only _ _ _ Ha).
  - destruct op; try discriminate.
    + cbn [stmt_trace lower_nvvm_op] in Ha.
      apply in_flat_map in Ha as [r [_ Ha]]. apply in_map_iff in Ha as [x [E _]].
      exists r, x; left; symmetry; exact E.
    + cbn [stmt_trace lower_nvvm_op] in Ha.
      apply in_flat_map in Ha as [r [_ Ha]].
      destruct Ha as [<-|[<-|[]]]; eauto.
    + cbn [stmt_trace lower_nvvm_op] in Ha.
      apply in_flat_map in Ha as [r [_ Ha]].
      destruct Ha as [<-|[<-|[<-|[]]]]; eauto.
    + cbn [stmt_trace lower_nvvm_op] in Ha.
      apply in_flat_map in Ha as [r [_ Ha]].
      destruct Ha as [<-|[<-|[]]]; [exists r, src; left; reflexivity | exists r, dst; right; reflexivity].
    + cbn [stmt_trace lower_nvvm_op] in Ha. destruct Ha.
    + cbn [stmt_trace lower_nvvm_op] in Ha.
      apply in_flat_map in Ha as [r [_ Ha]].
      destruct Ha as [<-|[<-|Ha]].
      * exists r, mref; left; reflexivity.
      * exists r, ix; left; reflexivity.
      * apply in_map_iff in Ha as [x [<- _]]. exists r, x; right; reflexivity.
    + cbn [stmt_trace lower_nvvm_op] in Ha.
      apply in_flat_map in Ha as [r [_ Ha]].
      apply in_app_or in Ha as [Ha|Ha].
      * apply in_map_iff in Ha as [x [<- _]]. exists r, x; left; reflexivity.
      * apply in_map_iff in Ha as [x [<- _]]. exists r, x; right; reflexivity.
    + cbn [stmt_trace lower_nvvm_op] in Ha.
      apply in_flat_map in Ha as [r [_ Ha]].
      destruct Ha as [<-|[<-|[]]]; [exists r, mref; left; reflexivity | exists r, dst; right; reflexivity].
    + cbn [stmt_trace lower_nvvm_op] in Ha.
      apply in_flat_map in Ha as [r [_ [<-|[<-|[]]]]]; eauto.
    + cbn [stmt_trace lower_nvvm_op] in Ha.
      apply in_flat_map in Ha as [r [_ [<-|[<-|[]]]]]; eauto.
    + cbn [stmt_trace lower_nvvm_op] in Ha.
      apply in_flat_map in Ha as [r [_ [<-|[<-|[]]]]]; eauto.
    + cbn [stmt_trace lower_nvvm_op] in Ha.
      apply in_flat_map in Ha as [r [_ [<-|[<-|[]]]]]; eauto.
    + cbn [stmt_trace lower_nvvm_op] in Ha.
      apply in_flat_map in Ha as [r [_ [<-|[<-|[]]]]]; eauto.
    + cbn [stmt_trace lower_nvvm_op] in Ha.
      apply in_flat_map in Ha as [r [_ [<-|[<-|[]]]]]; eauto.
  - cbn [stmt_trace] in Ha. apply in_concat in Ha as [l [Hl Ha]]. apply in_map_iff in Hl as [i [<- _]].
    exact (IH _ _ _ Hs a Ha).
  - apply andb_prop in Hs as [H1 H2]. cbn [stmt_trace] in Ha.
    apply in_app_or in Ha as [Ha|Ha]; [exact (IH _ _ _ H1 a Ha) | exact (IH _ _ _ H2 a Ha)].
  - destruct Ha.
  - cbn [stmt_trace] in Ha. exact (IH _ _ _ Hs a Ha).
Qed.

(** Review 031 Q2/Q3: a global vector store lowers to register reads only, a
    global pointer to register reads and one register write. *)
Theorem global_vec_store_reads_only : forall cfg roles el it t vals m mty mx ix al a,
  In a (lower_nvvm_op cfg roles el it (NvvmGlobalVecStore t vals m mty mx ix al)) ->
  exists r x, a = ActScalarRegRead r x.
Proof.
  intros cfg roles el it t vals m mty mx ix al a H. cbn [lower_nvvm_op] in H.
  apply in_flat_map in H as [r [_ H]]. apply in_map_iff in H as [x [E _]]. exists r, x. symmetry. exact E.
Qed.

Theorem global_ptr_scalar_only : forall cfg roles el it d m mty mx off a,
  In a (lower_nvvm_op cfg roles el it (NvvmGlobalPtr d m mty mx off)) ->
  exists r x, a = ActScalarRegRead r x \/ a = ActScalarRegWrite r x.
Proof.
  intros cfg roles el it d m mty mx off a H. cbn [lower_nvvm_op] in H.
  apply in_flat_map in H as [r [_ H]]. exists r.
  destruct H as [<-|[<-|[<-|[]]]]; eauto.
Qed.

(** An accepted per-thread branch lowers like its body: register traffic only. *)
Corollary local_if_scalar_only : forall T bo tc cfg roles el it p c body,
  local_body_ok body = true ->
  forall a, In a (stmt_trace T bo tc cfg roles el it p (AsyncLocalIf c body)) ->
  exists r x, a = ActScalarRegRead r x \/ a = ActScalarRegWrite r x.
Proof. intros. eapply local_body_ok_scalar_only; eassumption. Qed.

(** ** Refusal examples *)

Definition guard_example (name : string) (ops : list (nat * normalized_type)) (regions : nat) :=
  {| primitive_name := name; primitive_operands := ops; primitive_results := [];
     primitive_attributes := []; primitive_region_count := regions; primitive_static_site := 0%N |}.

Example async_prim_refuses_gpu_barrier : async_prim_okb (guard_example "gpu.barrier" [] 0) = false.
Proof. vm_compute; reflexivity. Qed.
Example async_prim_refuses_grid_barrier : async_prim_okb (guard_example "kcert.grid_barrier" [] 0) = false.
Proof. vm_compute; reflexivity. Qed.
Example async_prim_refuses_nvvm : async_prim_okb (guard_example "nvvm.cp.async.wait.group" [] 0) = false.
Proof. vm_compute; reflexivity. Qed.
Example async_prim_refuses_region : async_prim_okb (guard_example "arith.addi" [] 1) = false.
Proof. vm_compute; reflexivity. Qed.
Example async_prim_refuses_smem_load :
  async_prim_okb (guard_example "memref.load" [(0%nat, NormalizedMemref 32 WorkgroupSpace [None] NormalizedIdentity)] 0) = false.
Proof. vm_compute; reflexivity. Qed.
Example async_prim_refuses_smem_float_store :
  async_prim_okb (guard_example "memref.store" [(1%nat, NormalizedIndex);
    (0%nat, NormalizedFloatingMemref Binary32 WorkgroupSpace [None] NormalizedIdentity)] 0) = false.
Proof. vm_compute; reflexivity. Qed.
Example async_prim_refuses_unsupported_layout :
  async_prim_okb (guard_example "memref.load" [(0%nat, NormalizedMemref 32 GlobalSpace [None] (UnsupportedLayout "affine_map<(d0) -> (d0)>"));
    (1%nat, NormalizedIndex)] 0) = false.
Proof. vm_compute; reflexivity. Qed.
Example async_prim_admits_global_load :
  async_prim_okb (guard_example "memref.load" [(0%nat, NormalizedMemref 32 GlobalSpace [None] NormalizedIdentity);
    (1%nat, NormalizedIndex)] 0) = true.
Proof. vm_compute; reflexivity. Qed.
Example async_prim_admits_q1_names :
  forallb (fun n => async_prim_okb (guard_example n [] 0)) ["math.absf";"arith.maximumf";"arith.minui";"arith.maxui"] = true.
Proof. vm_compute; reflexivity. Qed.
Example local_body_refuses_ldmatrix : forall t d sl l tr,
  local_body_ok (AsyncNvvm (NvvmLdMatrixAt t d sl l tr)) = false.
Proof. reflexivity. Qed.
Example local_body_refuses_barrier : local_body_ok (AsyncBarrier 0%N) = false.
Proof. reflexivity. Qed.
