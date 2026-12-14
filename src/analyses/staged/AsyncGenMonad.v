(** * The statement generator of the async composite terms (KCert #1697)

    A state monad over fresh value numbers and the emitted statements, and the typed primitives the composite
    generators print ([Tf32MmaComposite.v], [WgmmaTf32Composite.v]). Shared by the composite families, so editing a
    family's generator does not rebuild the others. Definitions only: no proof unfolds a generated term. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions NormalizedFloating NormalizedTypes NormalizedPrimitive ScalarOps.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency AsyncPrimGuard AsyncKernelExt.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(** ** The generator monad: fresh value numbers and the statements emitted so far (reversed) *)
Record gst : Type := mk_gst { g_nx : nat; g_out : list async_mlir_stmt }.
Definition M (A : Type) : Type := gst -> A * gst.
Definition ret {A : Type} (a : A) : M A := fun s => (a, s).
Definition bind {A B : Type} (m : M A) (f : A -> M B) : M B := fun s => let (a, s') := m s in f a s'.
Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

Definition fresh : M nat := fun s => (g_nx s, mk_gst (S (g_nx s)) (g_out s)).
Definition emit (st : async_mlir_stmt) : M unit := fun s => (tt, mk_gst (g_nx s) (st :: g_out s)).

(** The right-nested sequence of a reversed statement list (G6: printing is linear on it). *)
Definition seq_rev (l : list async_mlir_stmt) : async_mlir_stmt :=
  match l with [] => AsyncSkip | x :: r => fold_left (fun acc y => AsyncSeq y acc) r x end.

Definition region {A : Type} (m : M A) : M (A * async_mlir_stmt) := fun s =>
  let (a, s') := m (mk_gst (g_nx s) []) in ((a, seq_rev (g_out s')), mk_gst (g_nx s') (g_out s)).

Fixpoint mmap {A B : Type} (f : A -> M B) (l : list A) : M (list B) :=
  match l with
  | [] => ret []
  | x :: r => y <- f x ;; ys <- mmap f r ;; ret (y :: ys)
  end.

Definition mfor (n : nat) (f : nat -> M unit) : M unit := _ <- mmap f (seq 0 n) ;; ret tt.

(** ** Primitives *)
Definition idx : normalized_type := NormalizedIndex.
Definition i1t : normalized_type := NormalizedInteger 1 Signless.
Definition i32t : normalized_type := NormalizedInteger 32 Signless.
Definition i64t : normalized_type := NormalizedInteger 64 Signless.
Definition f32t : normalized_type := NormalizedFloating Binary32.

Definition mkp (name : string) (ops res : list (nat * normalized_type)) (attrs : list (string * normalized_attribute))
    : normalized_primitive :=
  {| primitive_name := name; primitive_operands := ops; primitive_results := res;
     primitive_attributes := attrs; primitive_region_count := 0; primitive_static_site := 0%N |}.

Definition op1 (name : string) (ty : normalized_type) (ops : list (nat * normalized_type))
    (attrs : list (string * normalized_attribute)) : M nat :=
  r <- fresh ;; emit (AsyncPrim (mkp name ops [(r, ty)] attrs)) ;;; ret r.

Definition kconst (ty : normalized_type) (v : Z) : M nat := op1 "arith.constant" ty [] [("value"%string, IntegerLiteral v ty)].
(** An index constant; its value [Z.of_N (nvvm_bin v v) = Z.of_nat v] ([kidx_value]) is computed in binary. *)
Definition kidx (v : nat) : M nat := kconst idx (Z.of_N (nvvm_bin v v)).
Lemma kidx_value : forall v, Z.of_N (nvvm_bin v v) = Z.of_nat v.
Proof. intros v. rewrite (nvvm_bin_ok v v (le_n v)). apply nat_N_Z. Qed.
Definition kf32z : M nat := op1 "arith.constant" f32t [] [("value"%string, FloatingAttribute (FloatingLiteral 0 f32t))].
Definition bin (name : string) (ty : normalized_type) (a b : nat) : M nat := op1 name ty [(a, ty); (b, ty)] [].
Definition ib (name : string) (a b : nat) : M nat := bin name idx a b.
Definition imm (name : string) (a v : nat) : M nat := c <- kidx v ;; ib name a c.
Definition cmp (p : integer_predicate) (ty : normalized_type) (a b : nat) : M nat :=
  op1 "arith.cmpi" i1t [(a, ty); (b, ty)] [("predicate"%string, ComparisonPredicate p)].
Definition cmpimm (p : integer_predicate) (a v : nat) : M nat := c <- kidx v ;; cmp p idx a c.
Definition sel (ty : normalized_type) (c a b : nat) : M nat := op1 "arith.select" ty [(c, i1t); (a, ty); (b, ty)] [].
Definition icast (a : nat) (to : normalized_type) : M nat := op1 "arith.index_cast" to [(a, idx)] [].
Definition gpuid (name : string) : M nat := op1 name idx [] [("dimension"%string, DimensionAttribute AxisX)].

(** A fresh SSA name for an inline-asm result. *)
Definition tagq : M string := n <- fresh ;; ret ("%q" ++ nvvm_nat n)%string.
