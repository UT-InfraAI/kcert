(** * The scalar epilogue of the [Tf32MmaGemm] composite (KCert #1697)

    The statements of the source's epilogue for one output (emit/Tf32MmaGemmEpiloguePrinter.v, [tme_epilogue]):
    each instruction of [te_ops] becomes one typed primitive on the values the output names. Those values are the
    accumulator, the row, the column, the output index and the root literals ([te_env]); each instruction's result
    is a fresh value. Definitions only: the composite's gate checks the term the generator builds, and no proof
    unfolds it. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedFloating FloatingConversions.
From Kcert.Analyses.staged Require Import AsyncGenMonad Tf32MmaLayout.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Notation "x <- m ;; k" := (bind m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k)) (at level 61, right associativity).

(** The value of source value [id] under [env] ([0] if unnamed; the gate's checks reject such a term). *)
Fixpoint te_find (id : nat) (env : list (nat * nat)) : nat :=
  match env with [] => 0 | (k, v) :: r => if Nat.eqb k id then v else te_find id r end.

(** The root literals, printed once per tile before the outputs ([tme_literal_text]). *)
Definition te_lit_vals (e : tc_epilogue) : M (list (nat * nat)) :=
  mmap (fun lw => v <- op1 "arith.constant" f32t [] [("value"%string, FloatingAttribute (FloatingLiteral (snd lw) f32t))] ;;
                  ret (fst lw, v)) (te_lits e).

(** The type of a loaded view. *)
Definition te_view_ty (e : tc_epilogue) (view : nat) : normalized_type :=
  match find (fun b => Nat.eqb (fst b) view) (te_views e) with Some (_, (ty, _)) => ty | None => f32t end.

(** One instruction: its result, and [env] extended with it. *)
Definition te_step (e : tc_epilogue) (env : list (nat * nat)) (o : te_op) : M (list (nat * nat)) :=
  let v := fun id => te_find id env in
  match o with
  | TeBin d name a b => r <- op1 name f32t [(v a, f32t); (v b, f32t)] [] ;; ret ((d, r) :: env)
  | TeFma d a b c => r <- op1 "math.fma" f32t [(v a, f32t); (v b, f32t); (v c, f32t)] [] ;; ret ((d, r) :: env)
  | TeCmp d p a b =>
      r <- op1 "arith.cmpf" i1t [(v a, f32t); (v b, f32t)] [("predicate"%string, FloatingAttribute (FloatingPredicate p))] ;;
      ret ((d, r) :: env)
  | TeSel d k a b => r <- op1 "arith.select" f32t [(v k, i1t); (v a, f32t); (v b, f32t)] [] ;; ret ((d, r) :: env)
  | TeLoad d view pos => r <- op1 "memref.load" f32t [(view, te_view_ty e view); (v pos, idx)] [] ;; ret ((d, r) :: env)
  end.

Fixpoint te_steps (e : tc_epilogue) (env : list (nat * nat)) (ops : list te_op) : M (list (nat * nat)) :=
  match ops with [] => ret env | o :: r => env' <- te_step e env o ;; te_steps e env' r end.

(** The epilogue of one output: accumulator [acc], row [row], column [col] and output index [gi]; the stored
    value. *)
Definition te_output (e : tc_epilogue) (lits : list (nat * nat)) (acc row col gi : nat) : M nat :=
  let env0 := (te_dot e, acc) :: (te_row e, row) :: (te_col e, col) :: map (fun o => (o, gi)) (te_outs e) ++ lits in
  env <- te_steps e env0 (te_ops e) ;;
  ret (te_find (te_stored e) env).
