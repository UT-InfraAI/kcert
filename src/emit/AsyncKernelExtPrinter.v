(** * The gated printer of the async kernel extension (KCert #1697, review 017)

    [print_async_ext] prints a kernel only when the extension validator
    [async_ext_consistent] (analyses/staged/AsyncKernelExt.v) accepts it and
    every [AsyncPrim] renders.  Primitives render in MLIR generic form through
    [normalized_print_plain_operation_with_names] with the primitive value
    names [async_ssa n = "%v<n>"]: [async_prim_render_shape] proves the line
    is [%v<r> = "name"(...)] (or ["name"(...)] without a result), with the
    primitive's own name, which the validator's guard
    ([async_prim_okb], AsyncPrimGuard.v) restricts to the allowlist with no
    synchronisation or shared-memory token.

    This gate does not run a settlement check: no certified composite uses the
    extension yet.  A composite that does proves its protocol theorems on the
    monitor program [ext_flatten prog] and adds its own gate, as the nine of
    emit/AsyncCompositePrinter.v do. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Analyses.staged Require Import
  NvvmOps AsyncProtocolChecker AsyncOpConsistency AsyncPrimGuard AsyncKernelExt.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.

(** Review 031 Q1: the four names the shared plain-operation printer does not
    list render here, in the same generic form. *)
Definition async_q1_names : list string := ["math.absf"; "arith.maximumf"; "arith.minui"; "arith.maxui"; "math.sqrt"; "arith.divsi"].

Definition async_generic_render (p : normalized_primitive) : option string :=
  if Nat.eqb (primitive_region_count p) 0 && existsb (String.eqb (primitive_name p)) async_q1_names then
    match normalized_print_types (primitive_operands p), normalized_print_types (primitive_results p),
      normalized_options (map normalized_print_attribute (primitive_attributes p)) with
    | Some inputs, Some outputs, Some attributes =>
      let result := match primitive_results p with [] => Some "" | [(id, _)] => Some (async_ssa id ++ " = ") | _ => None end in
      match result with
      | Some result => Some ("      " ++ result ++ """" ++ primitive_name p ++ """(" ++
          normalized_join ", " (map (fun binding => async_ssa (fst binding)) (primitive_operands p)) ++ ")" ++
          (match attributes with [] => "" | _ => " <{" ++ normalized_join ", " attributes ++ "}>" end) ++
          " : (" ++ normalized_join ", " inputs ++ ") -> (" ++ normalized_join ", " outputs ++ ")" ++ normalized_newline)
      | None => None
      end
    | _, _, _ => None
    end
  else None.

Definition async_prim_render (p : normalized_primitive) : option string :=
  match normalized_print_plain_operation_with_names async_ssa p with
  | Some t => Some t
  | None => async_generic_render p
  end.

Theorem async_prim_render_shape : forall p t,
  async_prim_render p = Some t ->
  exists res rest, t = "      " ++ res ++ """" ++ primitive_name p ++ """(" ++ rest /\
    ((res = "" /\ primitive_results p = []) \/
     exists id ty, primitive_results p = [(id, ty)] /\ res = async_ssa id ++ " = ").
Proof.
  intros p t H. unfold async_prim_render in H.
  destruct (normalized_print_plain_operation_with_names async_ssa p) as [t'|] eqn:Ep.
  - inversion H; subst t'; clear H. rename Ep into H.
    unfold normalized_print_plain_operation_with_names in H.
    destruct (Nat.eqb (primitive_region_count p) 0 && _); [|discriminate].
    destruct (normalized_print_types (primitive_operands p)); [|discriminate].
    destruct (normalized_print_types (primitive_results p)); [|discriminate].
    destruct (normalized_options _); [|discriminate].
    destruct (primitive_results p) as [|[id ty] [|]] eqn:Er; try discriminate;
      inversion H; subst; clear H.
    + exists ""; eexists. split; [reflexivity|]. left. auto.
    + exists (async_ssa id ++ " = "); eexists. split; [reflexivity|]. right. exists id, ty. auto.
  - unfold async_generic_render in H.
    destruct (Nat.eqb (primitive_region_count p) 0 && _); [|discriminate].
    destruct (normalized_print_types (primitive_operands p)); [|discriminate].
    destruct (normalized_print_types (primitive_results p)); [|discriminate].
    destruct (normalized_options _); [|discriminate].
    destruct (primitive_results p) as [|[id ty] [|]] eqn:Er; try discriminate;
      inversion H; subst; clear H.
    + exists ""; eexists. split; [reflexivity|]. left. auto.
    + exists (async_ssa id ++ " = "); eexists. split; [reflexivity|]. right. exists id, ty. auto.
Qed.

Definition async_prims_renderb (prog : async_mlir_stmt) : bool :=
  forallb (fun p => match async_prim_render p with Some _ => true | None => false end) (stmt_prims prog).

(** Accumulator and branch result types print with the generic-form type
    printer (review 031 Q5: [scf.if] result and [scf.yield] types). *)
Fixpoint stmt_acc_types (s : async_mlir_stmt) : list normalized_type :=
  match s with
  | AsyncFor _ _ _ _ ia body =>
      flat_map (fun a => match a with LaAcc _ _ _ _ ty => [ty] | LaCounter _ _ | LaWgAcc _ _ _ _ _ _ => [] end) ia ++
      stmt_acc_types body
  | AsyncRoleIf _ _ _ t e | AsyncBranchIf _ t e =>
      stmt_acc_types t ++ match e with Some e => stmt_acc_types e | None => [] end
  | AsyncSeq a b => stmt_acc_types a ++ stmt_acc_types b
  | AsyncLocalIf _ body => stmt_acc_types body
  | AsyncBranchIfV _ rs t e => map br_ty rs ++ stmt_acc_types t ++ stmt_acc_types e
  | _ => []
  end.

(** Review 031 Q2/Q3: the memref text a Group 8 op prints is the generic-form
    text of its validated type ([global_memref_okb]), so the printed memref
    is the [GlobalSpace] identity memref the validator checked. *)
Definition op_memref_text (op : nvvm_op) : list (normalized_type * string) :=
  match op with
  | NvvmGlobalPtr _ _ mty mtext _ | NvvmGlobalVecStore _ _ _ mty mtext _ _
  | NvvmGlobalVecLoad _ _ _ mty mtext _ _
  | NvvmGlobalSelectVecLoad4 _ _ _ _ _ _ _ _ mty mtext _ _
  | NvvmGlobalAligned16 _ _ _ mty mtext => [(mty, mtext)]
  | _ => []
  end.

Definition async_memref_texts_okb (prog : async_mlir_stmt) : bool :=
  forallb (fun tx => match normalized_print_type (fst tx) with Some x => String.eqb x (snd tx) | None => false end)
          (flat_map op_memref_text (async_mlir_nvvm_ops prog)).

Definition async_acc_types_renderb (prog : async_mlir_stmt) : bool :=
  forallb (fun t => match normalized_print_type t with Some _ => true | None => false end) (stmt_acc_types prog).

Definition print_async_ext (name : string) (rs : ring_spec) (threads : role_id -> nat) (uc : list string)
    (sig : list (string * string)) (plan : smem_plan) (prog : async_mlir_stmt) : option string :=
  if async_ext_consistent rs threads uc sig plan prog && async_prims_renderb prog && async_acc_types_renderb prog &&
     async_memref_texts_okb prog
  then Some (print_async_kernel_ext async_prim_render normalized_print_type name rs threads sig plan prog)
  else None.

Theorem print_async_ext_sound : forall name rs threads uc sig plan prog text,
  print_async_ext name rs threads uc sig plan prog = Some text ->
  text = print_async_kernel_ext async_prim_render normalized_print_type name rs threads sig plan prog /\
  async_ext_consistent rs threads uc sig plan prog = true /\
  (forall p, In p (stmt_prims prog) ->
    async_prim_okb p = true /\ exists line, async_prim_render p = Some line) /\
  (forall t, In t (stmt_acc_types prog) -> exists x, normalized_print_type t = Some x) /\
  (forall ty x, In (ty, x) (flat_map op_memref_text (async_mlir_nvvm_ops prog)) -> normalized_print_type ty = Some x).
Proof.
  intros name rs threads uc sig plan prog text H. unfold print_async_ext in H.
  destruct (async_ext_consistent rs threads uc sig plan prog) eqn:Ec; [|discriminate].
  destruct (async_prims_renderb prog) eqn:Er; [|discriminate].
  destruct (async_acc_types_renderb prog) eqn:Et; [|discriminate].
  destruct (async_memref_texts_okb prog) eqn:Em; [|discriminate].
  inversion H; subst. split; [reflexivity|]. split; [reflexivity|]. split; [|split].
  - intros p Hp. split.
    + exact (proj1 (proj2 (async_ext_consistent_parts _ _ _ _ _ _ Ec)) p Hp).
    + unfold async_prims_renderb in Er. rewrite forallb_forall in Er. specialize (Er p Hp).
      destruct (async_prim_render p) as [line|]; [exists line; reflexivity|discriminate].
  - intros t Ht. unfold async_acc_types_renderb in Et. rewrite forallb_forall in Et. specialize (Et t Ht).
    destruct (normalized_print_type t) as [x|]; [exists x; reflexivity|discriminate].
  - intros ty x Hin. unfold async_memref_texts_okb in Em. rewrite forallb_forall in Em. specialize (Em _ Hin).
    cbn [fst snd] in Em. destruct (normalized_print_type ty) as [y|]; [|discriminate].
    apply String.eqb_eq in Em. subst. reflexivity.
Qed.

Theorem print_async_ext_refuses : forall name rs threads uc sig plan prog,
  async_ext_consistent rs threads uc sig plan prog = false \/ async_prims_renderb prog = false \/
  async_acc_types_renderb prog = false \/ async_memref_texts_okb prog = false ->
  print_async_ext name rs threads uc sig plan prog = None.
Proof.
  intros name rs threads uc sig plan prog [H|[H|[H|H]]]; unfold print_async_ext; rewrite H;
    rewrite ?andb_false_r; reflexivity.
Qed.

(** The example of AsyncKernelExt.v prints. *)
Definition ext_example_text : option string :=
  print_async_ext "async_ext_example" ExtExample.spec ExtExample.threads [] ExtExample.sig
    ExtExample.plan ExtExample.prog.

Example ext_example_prints : ext_example_text <> None.
Proof. vm_compute. discriminate. Qed.

(** The accumulator examples print: a per-tile sum in the nest and a flat ring loop. *)
Definition ext_acc_example_text : option string :=
  print_async_ext "async_ext_acc_example" ExtExample.spec ExtExample.threads [] ExtExample.sig
    ExtExample.plan ExtExample.acc_prog.
Definition ext_acc_flat_example_text : option string :=
  print_async_ext "async_ext_acc_flat_example" ExtExample.spec ExtExample.threads [] ExtExample.sig
    ExtExample.plan ExtExample.acc_flat_prog.

Example ext_acc_examples_print : ext_acc_example_text <> None /\ ext_acc_flat_example_text <> None.
Proof. split; vm_compute; discriminate. Qed.

(** #1697, review 031: the Group 8 example prints; it is refused when an op's
    memref text is not the printed text of its validated type. *)
Definition ext_g8_example_text : option string :=
  print_async_ext "async_ext_g8_example" ExtExample.spec ExtExample.threads ExtExample.g8_uc ExtExample.g8_sig
    ExtExample.plan2 ExtExample.g8_prog.

Example ext_g8_example_prints : ext_g8_example_text <> None.
Proof. vm_compute. discriminate. Qed.

Example ext_g8_memref_text_refused :
  let sg := (ExtExample.sig_n ++ [("%v5", "memref<?xi32>")])%list in
  let p := ExtExample.nest "%k" (AsyncPrim ExtExample.p_const) (AsyncPrim (ExtExample.p_store 1 3))
             (AsyncSeq (ExtExample.inner_n ExtExample.lines2 "cg")
                (AsyncNvvm (NvvmGlobalPtr 72 5 ExtExample.gmemf "memref<?xi32>" 40))) in
  async_ext_consistent ExtExample.spec ExtExample.threads [] sg ExtExample.plan2 p = true /\
  print_async_ext "x" ExtExample.spec ExtExample.threads [] sg ExtExample.plan2 p = None.
Proof. split; vm_compute; reflexivity. Qed.
