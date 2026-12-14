(** A decoded packet component uses the existing single-word template.
    This lemma is independent of its lane or packet position and consumes
    the actual readonly execution facts, not an assumed arithmetic model. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes
 FloatingValue FloatingOps RuntimeMemory StructuredIR NormalizedOrderedTree.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref.
From Kcert.Analyses.reduction Require Import ReadonlyFloatingFacts.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldEvent.
From Kcert.Analyses.warprow Require Import WarpRowTail WarpRowTailRun WarpRowSingleFold.
Import ListNotations.
Open Scope Z_scope.

Theorem wrp_component_word:forall kind exponential maximum s c cfg context snapshot local base column view carry mword,
 (forall instruction,In instruction(wrs_component_code kind exponential maximum s c)->
  complete_readonly_fact Index64 cfg context snapshot local instruction)->
 scalar_instruction(wc_add c)=Binary Add->scalar_result(wc_add c)=Index->
 local(ws_step_base s)=Some(ScalarBinding(Bits Index base))->
 local(wc_column c)=Some(ScalarBinding(Bits Index column))->
 local(ws_view s)=Some(FloatingMemrefBinding Binary32 view)->
 local(wc_carry c)=Some(warp_fold_decode carry)->
 (kind=WrsSum->local maximum=Some(warp_fold_decode mword))->
 (kind=WrsSum->floating_operation_hardware exponential=false /\floating_operation_result exponential=FloatingType Binary32)->
 0<=base+column<4611686018427387904->
 local(wc_result c)=Some(warp_fold_decode(wrs_step_word kind exponential mword carry
  (wrs_load_word cfg context snapshot(FloatingMemrefBinding Binary32 view)(base+column)))).
Proof.
 intros kind exponential maximum s c cfg context snapshot local base column view carry mword
  Fact AddOp AddResult Base Column View Carry Maximum Software Address.
 destruct(proj1(Fact _(or_introl eq_refl)))as[ivalues[ivalue[IArgs[IEval IBound]]]].
 cbn[lookup_scalars]in IArgs;rewrite Base,Column in IArgs;cbn[bind_execution]in IArgs;injection IArgs as <-.
 rewrite(wf_index_add_value _ _ _ _ AddOp AddResult IEval),wrs_small in IBound by exact Address.
 destruct(proj1(Fact _(or_intror(or_introl eq_refl))))as[lbinding[lvalues[lvalue[LView[LArgs[LLoad LBound]]]]]].
 unfold lookup_runtime_view in LView;rewrite View in LView;injection LView as <-.
 cbn[lookup_scalars]in LArgs;rewrite IBound in LArgs;cbn[bind_execution]in LArgs;injection LArgs as <-.
 pose proof(wrs_load_typed _ _ _ _ _ _ _ LLoad eq_refl)as LoadTyped.
 assert(Loaded:local(wc_value c)=Some(warp_fold_decode(wrs_load_word cfg context snapshot
  (FloatingMemrefBinding Binary32 view)(base+column)))).
 { unfold wrs_load_word;rewrite LLoad,LoadTyped;exact LBound. }
 unfold wrs_step_word;rewrite wrs_decode_normal.
 destruct kind.
 - apply(wr_max_sound local(wrs_max_node c));[|exact Carry|exact Loaded].
   apply Forall_forall;intros instruction Inside;apply(proj2(Fact instruction(or_intror(or_intror Inside)))).
 - destruct(Software eq_refl)as[Soft ExpResult].
   pose proof(Maximum eq_refl)as MaxBound.
   pose proof(proj2(Fact _(or_intror(or_intror(or_introl eq_refl)))))as Difference.
   pose proof(proj2(Fact _(or_intror(or_intror(or_intror(or_introl eq_refl))))))as Exponential.
   pose proof(proj2(Fact _(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))))as Sum.
   unfold floating_instruction_fact in Difference,Exponential,Sum;rewrite Soft in Exponential.
   cbn[floating_operation_hardware wr_subtract_operation wr_add_operation]in Difference,Sum.
   destruct Difference as[da[dv[DA[DE DB]]]];cbn[lookup_bindings]in DA;rewrite Loaded,MaxBound in DA;
    cbn[bind_execution]in DA;injection DA as <-.
   destruct Exponential as[ea[ev[EA[EE EB]]]];cbn[lookup_bindings]in EA;rewrite DB in EA;cbn[bind_execution]in EA;injection EA as <-.
   assert(ExpWord:local(wc_second c)=Some(warp_fold_decode(wrs_exp_word exponential mword
    (wrs_load_word cfg context snapshot(FloatingMemrefBinding Binary32 view)(base+column))))).
   { rewrite EB;unfold wrs_exp_word;rewrite(wr_eval_returned _ _ _ DE),(wr_eval_returned _ _ _ EE).
     f_equal;symmetry;eapply wr_f32_round;[exact ExpResult|exact EE]. }
   apply(wr_add_sound local{|ordered_node_result:=wc_result c;ordered_node_left:=wc_carry c;ordered_node_right:=wc_second c|});
    [exact Sum|exact Carry|exact ExpWord].
Qed.

(** A packet is an SSA carry chain. Each source word is executed in order;
    only the first carry and final result are loop-carried. *)
Fixpoint wrp_chain(carry result:nat)(components:list wrs_component):Prop:=match components with
 | []=>carry=result
 | c::rest=>wc_carry c=carry /\wrp_chain(wc_result c)result rest end.
Fixpoint wrp_chain_checkb(carry result:nat)(components:list wrs_component):bool:=match components with
 | []=>Nat.eqb carry result
 | c::rest=>Nat.eqb(wc_carry c)carry&&wrp_chain_checkb(wc_result c)result rest end.
Theorem wrp_chain_checkb_sound:forall components carry result,
 wrp_chain_checkb carry result components=true->wrp_chain carry result components.
Proof.
 induction components as[|c rest IH];intros carry result Checked;cbn in Checked|-*.
 - apply Nat.eqb_eq;exact Checked.
 - apply Bool.andb_true_iff in Checked as[Head Tail];split;[apply Nat.eqb_eq;exact Head|apply IH;exact Tail].
Qed.

Definition wrp_components_word kind exponential cfg context snapshot binding base maximum
 (columns:list Z)(seed:Z):Z:=
 fold_left(fun carry column=>wrs_step_word kind exponential maximum carry
  (wrs_load_word cfg context snapshot binding(base+column)))columns seed.

Theorem wrp_component_chain_words:forall kind exponential maximum s cfg context snapshot local base view mword components,
 (forall c,In c components->forall instruction,In instruction(wrs_component_code kind exponential maximum s c)->
  complete_readonly_fact Index64 cfg context snapshot local instruction)->
 (forall c,In c components->scalar_instruction(wc_add c)=Binary Add /\scalar_result(wc_add c)=Index)->
 local(ws_step_base s)=Some(ScalarBinding(Bits Index base))->
 local(ws_view s)=Some(FloatingMemrefBinding Binary32 view)->
 (kind=WrsSum->local maximum=Some(warp_fold_decode mword))->
 (kind=WrsSum->floating_operation_hardware exponential=false /\floating_operation_result exponential=FloatingType Binary32)->
 forall columns carry result seed,
 Forall2(fun c column=>local(wc_column c)=Some(ScalarBinding(Bits Index column)) /\
  0<=base+column<4611686018427387904)components columns->
 wrp_chain carry result components->local carry=Some(warp_fold_decode seed)->
 local result=Some(warp_fold_decode(wrp_components_word kind exponential cfg context snapshot
  (FloatingMemrefBinding Binary32 view)base mword columns seed)).
Proof.
 intros kind exponential maximum s cfg context snapshot local base view mword components.
 induction components as[|c rest IH];intros Facts Adds Base View Maximum Software columns carry result seed Coordinates Chain Carry.
 - inversion Coordinates;subst;cbn in Chain;subst result;exact Carry.
 - inversion Coordinates as[|first column others following[Column Range]Tail];subst.
   cbn in Chain;destruct Chain as[Head Chain].
   assert(Word:local(wc_result c)=Some(warp_fold_decode(wrs_step_word kind exponential mword seed
    (wrs_load_word cfg context snapshot(FloatingMemrefBinding Binary32 view)(base+column))))).
   { eapply wrp_component_word;try eassumption.
     - intros instruction Inside;apply(Facts c(or_introl eq_refl)instruction Inside).
     - exact(proj1(Adds c(or_introl eq_refl))).
     - exact(proj2(Adds c(or_introl eq_refl))).
     - rewrite Head;exact Carry. }
   unfold wrp_components_word;cbn[fold_left].
   apply IH with(carry:=wc_result c);try assumption.
   + intros component Member;apply Facts;right;exact Member.
   + intros component Member;apply Adds;right;exact Member.
Qed.
