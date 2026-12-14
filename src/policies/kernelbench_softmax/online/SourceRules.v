(** Partial-correctness rules for the serial source evaluator. The loop rule
    follows the actual carried values and byte memory through every iteration. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome
  RuntimeBinding RuntimeTypes RuntimeMemory FloatingOps Structured RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
Import ListNotations.
Open Scope Z_scope.

Definition assigned (env : runtime_environment) id value : runtime_environment :=
  fun other => if Nat.eqb other id then Some value else env other.
Fixpoint assigned_list env ids values :=
  match ids, values with
  | id :: rest, value :: tail => assigned_list (assigned env id value) rest tail
  | _, _ => env
  end.

Lemma fresh_assign : forall env id value local,
  bind_fresh env id value = Returned local -> local = assigned env id value.
Proof. intros env key v local H; unfold bind_fresh in H; destruct (env key); [discriminate|injection H as <-; reflexivity]. Qed.

Lemma list_assign : forall ids values env local,
  bind_runtime_values env ids values = Returned local -> local = assigned_list env ids values.
Proof.
  induction ids as [|key ids IH]; destruct values as [|v vs]; intros env local H; cbn in H; try discriminate.
  - injection H as <-; reflexivity.
  - destruct (bind_fresh env key v) eqn:Fresh; try discriminate.
    apply fresh_assign in Fresh; subst. apply IH; exact H.
Qed.

Local Opaque bind_fresh lookup_bindings lookup_scalars lookup_runtime_view eval_runtime_memref_load eval_runtime_memref_store eval_scalar eval_floating_in.
Definition region_post (cfg : byte_memory_config) (ctx : thread_execution_context) exit types body env memory
    (post : list runtime_binding -> byte_memory -> Prop) :=
  forall fuel vs next,
    eval_region_in_context fuel Index64 cfg ctx exit types body env memory = Returned (vs,next) ->
    post vs next.

Lemma region_end : forall cfg ctx exit types ids env memory values (post : list runtime_binding -> byte_memory -> Prop),
  lookup_bindings env ids = Returned values -> post values memory ->
  region_post cfg ctx exit types (RegionEnd exit ids) env memory post.
Proof.
  intros * Lookup P [|fuel] vs next H; cbn [eval_region_in_context] in H;
  destruct (check_execution_context _ _) as [[]| | | |]; try discriminate.
  destruct exit; cbn [bind_execution exit_eqb check_runtime_region_result check_typed_region_result] in H;
    rewrite Lookup in H; cbn [bind_execution] in H;
    unfold check_runtime_region_result,check_typed_region_result in H; cbn [bind_execution] in H;
    destruct (runtime_arguments_check Index64 types values); try discriminate; injection H as <- <-; assumption.
Qed.

Lemma region_cons : forall cfg ctx exit types op tail env memory post,
  (forall fuel local next, eval_instruction_in_context Index64 cfg ctx fuel
     (eval_region_in_context fuel Index64 cfg ctx) op env memory = Returned (local,next) ->
     region_post cfg ctx exit types tail local next post) ->
  region_post cfg ctx exit types (RegionDo op tail) env memory post.
Proof.
  intros * K [|fuel] vs final H; cbn [eval_region_in_context] in H;
    destruct (check_execution_context _ _) as [[]| | | |]; try discriminate.
  cbn [bind_execution] in H.
  destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[local next]| | | |] eqn:Step; try discriminate.
  eapply K; eassumption.
Qed.

Lemma scalar_cons : forall cfg ctx exit types id op ids tail env memory post args value,
  lookup_scalars env ids = Returned args -> eval_scalar Index64 op args = Returned value ->
  region_post cfg ctx exit types tail (assigned env id (ScalarBinding value)) memory post ->
  region_post cfg ctx exit types (RegionDo (ScalarInstruction id op ids) tail) env memory post.
Proof.
  intros * Lookup Eval K. apply region_cons; intros * H. unfold eval_instruction_in_context in H.
  destruct (check_execution_context _ _) as [[]| | | |]; try discriminate.
  cbn [bind_execution] in H; rewrite Lookup in H; cbn [bind_execution] in H; rewrite Eval in H; cbn [bind_execution] in H.
  destruct (bind_fresh _ _ _) eqn:F; try discriminate. inversion H; subst. apply fresh_assign in F; subst; exact K.
Qed.

Lemma floating_cons : forall cfg ctx exit types id op ids tail env memory post args value,
  lookup_bindings env ids = Returned args -> eval_floating_in (config_hardware cfg) Index64 op args = Returned value ->
  region_post cfg ctx exit types tail (assigned env id value) memory post ->
  region_post cfg ctx exit types (RegionDo (FloatingInstruction id op ids) tail) env memory post.
Proof.
  intros * Lookup Eval K. apply region_cons; intros * H. unfold eval_instruction_in_context in H.
  destruct (check_execution_context _ _) as [[]| | | |]; try discriminate.
  cbn [bind_execution] in H; rewrite Lookup in H; cbn [bind_execution] in H; rewrite Eval in H; cbn [bind_execution] in H.
  destruct (bind_fresh _ _ _) eqn:F; try discriminate. inversion H; subst. apply fresh_assign in F; subst; exact K.
Qed.

Lemma load_cons : forall cfg ctx exit types id view ids tail env memory post descriptor args,
  lookup_runtime_view env view = Returned descriptor -> lookup_scalars env ids = Returned args ->
  (forall value, eval_runtime_memref_load Index64 cfg (execution_access_context ctx) memory descriptor args = Returned value ->
   region_post cfg ctx exit types tail (assigned env id value) memory post) ->
  region_post cfg ctx exit types (RegionDo (LoadInstruction id view ids) tail) env memory post.
Proof.
  intros * View Lookup K. apply region_cons; intros * H. unfold eval_instruction_in_context in H.
  destruct (check_execution_context _ _) as [[]| | | |]; try discriminate.
  cbn [bind_execution] in H; rewrite View in H; cbn [bind_execution] in H; rewrite Lookup in H; cbn [bind_execution] in H.
  destruct (eval_runtime_memref_load _ _ _ _ _ _) eqn:L; try discriminate. cbn [bind_execution] in H.
  destruct (bind_fresh _ _ _) eqn:F; try discriminate. inversion H; subst. apply fresh_assign in F; subst; auto.
Qed.

Lemma store_cons : forall cfg ctx exit types view id ids tail env memory post descriptor args value,
  lookup_runtime_view env view = Returned descriptor -> lookup_binding env id = Returned value ->
  lookup_scalars env ids = Returned args ->
  (forall next, eval_runtime_memref_store Index64 cfg (execution_access_context ctx) memory descriptor args value = Returned next ->
   region_post cfg ctx exit types tail env next post) ->
  region_post cfg ctx exit types (RegionDo (StoreInstruction view id ids) tail) env memory post.
Proof.
  intros * View Value Lookup K. apply region_cons; intros * H. unfold eval_instruction_in_context in H.
  destruct (check_execution_context _ _) as [[]| | | |]; try discriminate.
  cbn [bind_execution] in H; rewrite View in H; cbn [bind_execution] in H; rewrite Value in H; cbn [bind_execution] in H;
    rewrite Lookup in H; cbn [bind_execution] in H.
  destruct (eval_runtime_memref_store _ _ _ _ _ _ _) eqn:S; try discriminate. inversion H; subst; auto.
Qed.

Lemma unit_loop_invariant : forall fuel types body hi (inv : Z -> list runtime_binding -> byte_memory -> Prop),
  (forall i vs m out next, 0 <= i < hi -> inv i vs m ->
    body i vs m = Returned (out,next) -> inv (i+1) out next) ->
  forall i vs m out next, 0 <= i <= hi -> inv i vs m ->
    run_runtime_for fuel Index64 types body i hi 1 vs m = Returned (out,next) -> inv hi out next.
Proof.
  induction fuel as [|fuel IH]; intros types body hi inv Step i vs m out next Range Inv H;
    cbn [run_runtime_for run_typed_for] in H;
    destruct (Z.ltb_spec i hi); try discriminate; try (inversion H; subst; replace hi with i by lia; assumption).
  destruct (signed_index_rangeb _ _) eqn:Signed; try discriminate.
  unfold check_typed_region_result in H.
  destruct (body i vs m) as [[v' m']| | | |] eqn:B; try discriminate.
  cbn [bind_execution] in H; destruct (runtime_arguments_check _ _ _) eqn:Check; try discriminate.
  eapply IH with (i:=i+1); [exact Step|lia|eapply Step; eauto; lia|exact H].
Qed.

Lemma signed_small_index : forall i, 0 <= i < 9223372036854775808 -> signed_bits Index64 Index i = i.
Proof.
  intros i Range; unfold signed_bits, normalize_bits.
  change (scalar_modulus Index64 Index) with 18446744073709551616.
  change (scalar_half Index64 Index) with 9223372036854775808.
  rewrite Z.mod_small by lia. destruct (Z.geb_spec i 9223372036854775808); lia.
Qed.

Lemma unit_for_cons : forall cfg ctx exit types lo hi step induction args initial ids carried body tail env memory post
  bound values (inv : Z -> list runtime_binding -> byte_memory -> Prop),
  lookup_scalar env lo = Returned (Bits Index 0) -> lookup_scalar env hi = Returned (Bits Index bound) ->
  lookup_scalar env step = Returned (Bits Index 1) -> lookup_bindings env initial = Returned values ->
  0 <= bound < 9223372036854775808 -> inv 0 values memory ->
  (forall i vs m, 0 <= i < bound -> inv i vs m ->
    region_post cfg ctx YieldExit carried body (assigned_list env (induction::args) (ScalarBinding (Bits Index i)::vs)) m
      (inv (i+1))) ->
  (forall vs m, inv bound vs m -> region_post cfg ctx exit types tail (assigned_list env ids vs) m post) ->
  region_post cfg ctx exit types (RegionDo (ForInstruction lo hi step induction args initial ids carried body) tail) env memory post.
Proof.
  intros * Lo Hi Step Init Bound Start Body Tail. apply region_cons; intros fuel local next H.
  unfold eval_instruction_in_context in H; destruct (check_execution_context _ _) as [[]| | | |]; try discriminate.
  cbn [bind_execution] in H; rewrite Lo,Hi,Step,Init in H; cbn [bind_execution] in H.
  destruct (_ && _)%bool; try discriminate.
  unfold bind_instruction_results, eval_runtime_for, eval_typed_for in H.
  destruct (_ && _)%bool; try discriminate.
  rewrite (signed_small_index bound Bound) in H.
  change (signed_bits Index64 Index 1) with 1 in H. change (signed_bits Index64 Index 0) with 0 in H.
  change (0 <? 1) with true in H; cbn [bind_execution] in H.
  destruct (run_typed_for _ _ _ _ _ _ _ _ _) as [[vs m]| | | |] eqn:Run; try discriminate.
  cbn [bind_execution] in H; destruct (bind_runtime_values _ _ _) eqn:Bind; try discriminate.
  inversion H; subst. apply list_assign in Bind; subst. apply Tail.
  eapply unit_loop_invariant with (i:=0) (vs:=values) (m:=memory) (types:=carried); [|lia|exact Start|exact Run].
  intros i inputs before outputs after Range Inv B.
  cbv beta in B. unfold make_bits,normalize_bits in B.
  rewrite Z.mod_small in B by (change (scalar_modulus Index64 Index) with 18446744073709551616; lia).
  destruct (bind_runtime_values env (induction::args) (ScalarBinding (Bits Index i)::inputs)) eqn:Local; try discriminate.
  apply list_assign in Local; subst.
  exact (Body i inputs before Range Inv fuel outputs after B).
Qed.
