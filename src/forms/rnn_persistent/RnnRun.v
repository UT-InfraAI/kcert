(** * Straight-line thread runs over specified environments (milestone 7, generic part)

    A thread of the persistent RNN kernel binds every SSA id at most once, and the value it binds is a closed
    form of the thread's coordinates and the memory words it read. [senv V env0 ids] is the environment after
    binding [ids], in order, to their specified values [V id] on top of the launch environment [env0]: exactly
    the term the machine builds ([bind_fresh] extends the environment the same way), so a run that binds the
    ids of [ids] ends in [senv V env0 ids] up to [=] (no extensionality). Lookups are [senv_in] / [senv_out];
    freshness of the next id is [~ In r ids] plus [env0 r = None].

    The step lemmas give one instruction as a [code_run] from [senv V env0 ids] to [senv V env0 (ids ++ [r])]
    (or to the same environment for stores and guarded blocks), with its exact observation. Index arithmetic
    is the exact (non-wrapping) [Index64] arithmetic of [phases/ScalarSteps]. *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingOps ExecutionOutcome RuntimeTypes
  RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps ViewAccess WordMemory.
From Kcert.Forms.row_scan_stage Require Import StagedThread StagedSteps StagedControl.
From Kcert.Forms.rnn_persistent Require Import RnnKernel.
Import ListNotations.
Open Scope Z_scope.

(** ** Specified environments *)
Section Env.
Variable V : nat -> runtime_binding.

Definition senv (env0 : runtime_environment) (ids : list nat) : runtime_environment :=
  fold_left (fun e id => extend e id (V id)) ids env0.

Lemma senv_app : forall env0 a b, senv env0 (a ++ b) = senv (senv env0 a) b.
Proof. intros; unfold senv; rewrite fold_left_app; reflexivity. Qed.
Lemma senv_snoc : forall env0 ids r, senv env0 (ids ++ [r]) = extend (senv env0 ids) r (V r).
Proof. intros; rewrite senv_app; reflexivity. Qed.
Lemma senv_nil : forall env0, senv env0 [] = env0.
Proof. reflexivity. Qed.

Lemma senv_lookup : forall ids env0 x, senv env0 ids x = if in_dec Nat.eq_dec x ids then Some (V x) else env0 x.
Proof.
  intros ids; induction ids as [|id ids IH] using rev_ind; intros env0 x; [reflexivity|].
  rewrite senv_snoc; unfold extend; destruct (Nat.eqb_spec x id) as [->|Different].
  - destruct (in_dec Nat.eq_dec id (ids ++ [id])) as [_|Out]; [reflexivity|].
    exfalso; apply Out; apply in_or_app; right; left; reflexivity.
  - rewrite IH; destruct (in_dec Nat.eq_dec x ids) as [In1|Out1];
      destruct (in_dec Nat.eq_dec x (ids ++ [id])) as [In2|Out2]; try reflexivity.
    + exfalso; apply Out2; apply in_or_app; left; exact In1.
    + apply in_app_or in In2 as [M|[E|[]]]; [contradiction|congruence].
Qed.
Lemma senv_in : forall ids env0 x, In x ids -> senv env0 ids x = Some (V x).
Proof. intros ids env0 x Inside; rewrite senv_lookup; destruct (in_dec Nat.eq_dec x ids); [reflexivity|contradiction]. Qed.
Lemma senv_out : forall ids env0 x, ~ In x ids -> senv env0 ids x = env0 x.
Proof. intros ids env0 x Out; rewrite senv_lookup; destruct (in_dec Nat.eq_dec x ids); [contradiction|reflexivity]. Qed.
Lemma senv_fresh : forall ids env0 r, ~ In r ids -> env0 r = None -> senv env0 ids r = None.
Proof. intros; rewrite senv_out; assumption. Qed.
Lemma bind_senv : forall ids env0 r, ~ In r ids -> env0 r = None ->
  bind_fresh (senv env0 ids) r (V r) = Returned (senv env0 (ids ++ [r])).
Proof. intros ids env0 r Out Fresh; rewrite senv_snoc; apply bind_fresh_extend; apply senv_fresh; assumption. Qed.

(** Binding several results at once (the results of a conditional). *)
Lemma bind_values_senv : forall results ids env0, NoDup results ->
  (forall r, In r results -> ~ In r ids /\ env0 r = None) ->
  bind_runtime_values (senv env0 ids) results (map V results) = Returned (senv env0 (ids ++ results)).
Proof.
  intros results; induction results as [|r results IH]; intros ids env0 Unique Fresh.
  - rewrite app_nil_r; reflexivity.
  - cbn [map bind_runtime_values]; inversion Unique as [|? ? Out Rest]; subst.
    destruct (Fresh r (or_introl eq_refl)) as [Out1 Fresh1]; rewrite (bind_senv _ _ _ Out1 Fresh1); cbn [bind_execution].
    replace (ids ++ r :: results) with ((ids ++ [r]) ++ results) by (rewrite <- app_assoc; reflexivity).
    apply IH; [exact Rest|]; intros x Inside; destruct (Fresh x (or_intror Inside)) as [O F]; split; [|exact F].
    intros Member; apply in_app_or in Member as [M|[E|[]]]; [contradiction|subst; contradiction].
Qed.

Lemma lookup_bindings_senv : forall ids env0 xs, (forall x, In x xs -> In x ids) ->
  lookup_bindings (senv env0 ids) xs = Returned (map V xs).
Proof.
  intros ids env0 xs; induction xs as [|x xs IH]; intros Inside; [reflexivity|].
  cbn [lookup_bindings map]; rewrite (senv_in _ _ _ (Inside x (or_introl eq_refl))).
  rewrite IH by (intros y M; apply Inside; right; exact M); reflexivity.
Qed.
End Env.

(** ** Index arithmetic *)
Definition idx (v : Z) := ScalarBinding (Bits Index v).
Definition flagb (b : bool) := ScalarBinding (Bits (Integer W1) (flag_value b)).
Definition wordb (w : Z) := FloatingBinding (FloatBits Binary32 w).

Local Notation modulus := (scalar_modulus Index64 Index).

Lemma eval_index_divu : forall left right, 0 <= left < 2^64 -> 0 < right < 2^64 ->
  eval_scalar Index64 (index_binary DivU) [Bits Index left; Bits Index right] = Returned (Bits Index (left / right)).
Proof.
  intros left right Left Right; unfold eval_scalar; cbn [validate_scalar_operation scalar_arguments_check index_binary
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_index left), (value_wfb_index right) by (rewrite modulus_value; lia).
  cbn.
  rewrite (proj2 (Z.eqb_neq right 0)) by lia; cbn.
  unfold make_bits, normalize_bits; rewrite Z.mod_small; [reflexivity|].
  change (scalar_modulus Index64 Index) with (2^64); split; [apply Z.div_pos; lia|].
  apply (Z.le_lt_trans _ left); [apply Z.div_le_upper_bound; nia|lia].
Qed.
Lemma eval_index_remu : forall left right, 0 <= left < 2^64 -> 0 < right < 2^64 ->
  eval_scalar Index64 (index_binary RemU) [Bits Index left; Bits Index right] = Returned (Bits Index (left mod right)).
Proof.
  intros left right Left Right; unfold eval_scalar; cbn [validate_scalar_operation scalar_arguments_check index_binary
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_index left), (value_wfb_index right) by (rewrite modulus_value; lia).
  cbn.
  rewrite (proj2 (Z.eqb_neq right 0)) by lia; cbn.
  unfold make_bits, normalize_bits; rewrite Z.mod_small; [reflexivity|].
  change (scalar_modulus Index64 Index) with (2^64); pose proof (Z.mod_pos_bound left right ltac:(lia)); lia.
Qed.
Lemma eval_index_sub_wrap : forall left right, 0 <= left < 2^64 -> 0 <= right < 2^64 ->
  eval_scalar Index64 (index_binary Sub) [Bits Index left; Bits Index right] = Returned (Bits Index ((left - right) mod 2^64)).
Proof. intros left right Left Right; exact (eval_index_step_wrap true left right Left Right). Qed.
Lemma eval_index_cmp : forall p left right, 0 <= left < 2^64 -> 0 <= right < 2^64 ->
  eval_scalar Index64 (index_compare p) [Bits Index left; Bits Index right] =
    Returned (Bits (Integer W1) (flag_value (compare_bits Index64 Index p left right))).
Proof.
  intros p left right Left Right; unfold eval_scalar.
  replace (validate_scalar_operation Index64 (index_compare p)) with true by (destruct p; reflexivity).
  cbn [scalar_arguments_check index_compare scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_index left), (value_wfb_index right) by (rewrite modulus_value; lia).
  cbn [scalar_type_eqb andb]; unfold eval_scalar_payload, index_compare; cbn [scalar_instruction scalar_result].
  unfold eval_compare_payload; cbn [payload_of value_type bind_execution].
  destruct (compare_bits Index64 Index p left right); reflexivity.
Qed.
Lemma compare_eq : forall a b, compare_bits Index64 Index Eq a b = (a =? b). Proof. reflexivity. Qed.
Lemma compare_ne : forall a b, compare_bits Index64 Index Ne a b = negb (a =? b). Proof. reflexivity. Qed.
Lemma compare_ult : forall a b, compare_bits Index64 Index ULt a b = (a <? b). Proof. reflexivity. Qed.

(** ** One instruction from a specified environment *)
Section Steps.
Variable V : nat -> runtime_binding.
Variable cfg : byte_memory_config.
Variable limits : launch_limits.
Variable launch : launch_context.
Local Notation context := (PhysicalContext limits launch).
Hypothesis checked : check_execution_context Index64 context = Returned tt.
Hypothesis width : launch_index_width limits = Index64.
Variable env0 : runtime_environment.
Local Notation run := (code_run Index64 cfg context).
Local Notation E := (senv V env0).

Lemma run_scalar : forall expected types memory ids r op operands args v,
  lookup_scalars (E ids) operands = Returned args -> eval_scalar Index64 op args = Returned v -> V r = ScalarBinding v ->
  ~ In r ids -> env0 r = None ->
  run expected types [ScalarInstruction r op operands] (E ids) memory [None] (E (ids ++ [r])) memory.
Proof.
  intros expected types memory ids r op operands args v Lookup Eval Value Out Fresh; apply code_run_single; intros rest.
  eapply segment_scalar; [exact checked|exact Lookup|exact Eval|]; rewrite <- Value; apply bind_senv; assumption.
Qed.

Lemma run_index_const : forall expected types memory ids r c,
  0 <= c < 2^64 -> V r = idx c -> ~ In r ids -> env0 r = None ->
  run expected types [i_const r c] (E ids) memory [None] (E (ids ++ [r])) memory.
Proof.
  intros expected types memory ids r c Range Vr Out Fresh.
  eapply run_scalar; [reflexivity|apply eval_index_constant; rewrite modulus_value; exact Range|exact Vr|exact Out|exact Fresh].
Qed.

Lemma run_index_bin : forall expected types memory ids code r a b va vb v,
  In a ids -> In b ids -> V a = idx va -> V b = idx vb ->
  eval_scalar Index64 (index_binary code) [Bits Index va; Bits Index vb] = Returned (Bits Index v) -> V r = idx v ->
  ~ In r ids -> env0 r = None ->
  run expected types [i_bin code r a b] (E ids) memory [None] (E (ids ++ [r])) memory.
Proof.
  intros expected types memory ids code r a b va vb v Ia Ib Va Vb Eval Vr Out Fresh.
  eapply run_scalar; [cbn [lookup_scalars]; rewrite (senv_in _ _ _ _ Ia), (senv_in _ _ _ _ Ib), Va, Vb; reflexivity
    |exact Eval|exact Vr|exact Out|exact Fresh].
Qed.

Lemma run_index_cmp : forall expected types memory ids p r a b va vb,
  In a ids -> In b ids -> V a = idx va -> V b = idx vb -> 0 <= va < 2^64 -> 0 <= vb < 2^64 ->
  V r = flagb (compare_bits Index64 Index p va vb) -> ~ In r ids -> env0 r = None ->
  run expected types [i_cmp p r a b] (E ids) memory [None] (E (ids ++ [r])) memory.
Proof.
  intros expected types memory ids p r a b va vb Ia Ib Va Vb Ra Rb Vr Out Fresh.
  eapply run_scalar; [cbn [lookup_scalars]; rewrite (senv_in _ _ _ _ Ia), (senv_in _ _ _ _ Ib), Va, Vb; reflexivity
    |apply eval_index_cmp; assumption|exact Vr|exact Out|exact Fresh].
Qed.

Lemma run_index_select : forall expected types memory ids r c a b (fc : bool) va vb,
  In c ids -> In a ids -> In b ids -> V c = flagb fc -> V a = idx va -> V b = idx vb -> 0 <= va < 2^64 -> 0 <= vb < 2^64 ->
  V r = idx (if fc then va else vb) -> ~ In r ids -> env0 r = None ->
  run expected types [ScalarInstruction r index_select [c; a; b]] (E ids) memory [None] (E (ids ++ [r])) memory.
Proof.
  intros expected types memory ids r c a b fc va vb Ic Ia Ib Vc Va Vb Ra Rb Vr Out Fresh.
  eapply run_scalar;
    [cbn [lookup_scalars]; rewrite (senv_in _ _ _ _ Ic), (senv_in _ _ _ _ Ia), (senv_in _ _ _ _ Ib), Vc, Va, Vb; reflexivity
    |apply eval_index_select; rewrite modulus_value; assumption|exact Vr|exact Out|exact Fresh].
Qed.

Lemma run_identity : forall expected types memory ids r kind,
  V r = idx (gpu_identity_value launch kind AxisX) -> ~ In r ids -> env0 r = None ->
  run expected types [GpuIdentityInstruction r {| identity_kind := kind; identity_axis := AxisX; identity_result := Index;
      identity_operands := []; identity_properties := [] |} []] (E ids) memory [None] (E (ids ++ [r])) memory.
Proof.
  intros expected types memory ids r kind Vr Out Fresh; apply code_run_single; intros rest.
  apply segment_query; [exact checked|exact width|]; unfold idx in Vr; rewrite <- Vr; apply bind_senv; assumption.
Qed.

Lemma run_float_constant : forall expected types memory ids r raw,
  floating_raw_validb Binary32 raw = true -> V r = wordb raw -> ~ In r ids -> env0 r = None ->
  run expected types [FloatingInstruction r (FloatConstant Binary32 raw) []] (E ids) memory [None] (E (ids ++ [r])) memory.
Proof.
  intros expected types memory ids r raw Raw Vr Out Fresh; apply code_run_single; intros rest.
  apply segment_float_constant; [exact checked|exact Raw|]; unfold wordb in Vr; rewrite <- Vr; apply bind_senv; assumption.
Qed.

Lemma run_floating : forall expected types memory ids r op operands,
  (forall x, In x operands -> In x ids) -> eval_floating Index64 op (map V operands) = Returned (V r) ->
  ~ In r ids -> env0 r = None ->
  run expected types [FloatingInstruction r op operands] (E ids) memory [None] (E (ids ++ [r])) memory.
Proof.
  intros expected types memory ids r op operands Inside Eval Out Fresh; apply code_run_single; intros rest.
  eapply segment_floating; [exact checked|apply lookup_bindings_senv; exact Inside|exact Eval|apply bind_senv; assumption].
Qed.

Local Notation owner := (execution_access_context context).

Lemma run_word_load : forall expected types memory ids r view index descriptor extent domain base position bytes,
  view_at Index64 cfg owner ReadAccess memory descriptor extent domain base -> 0 <= position < extent ->
  ~ In view ids -> env0 view = Some (FloatingMemrefBinding Binary32 descriptor) ->
  In index ids -> V index = idx position ->
  word_at memory (view_allocation descriptor) position bytes -> V r = flat_load_binding Index64 cfg bytes ->
  ~ In r ids -> env0 r = None ->
  run expected types [LoadInstruction r view [index]] (E ids) memory
    [Some (word_event owner ReadAccess (view_allocation descriptor) domain base position (flat_load_value Index64 cfg bytes) bytes)]
    (E (ids ++ [r])) memory.
Proof.
  intros expected types memory ids r view index descriptor extent domain base position bytes Ready Range Vout View Iin Vi Word Vr
    Out Fresh; apply code_run_single; intros rest.
  eapply segment_word_load; [exact checked|exact Ready|exact Range| | |exact Word|].
  - rewrite senv_out by exact Vout; exact View.
  - rewrite senv_in by exact Iin; rewrite Vi; reflexivity.
  - rewrite <- Vr; apply bind_senv; assumption.
Qed.

Lemma run_word_store : forall expected types memory ids view value index descriptor extent domain base position raw,
  view_at Index64 cfg owner WriteAccess memory descriptor extent domain base -> 0 <= position < extent -> 0 <= raw < 2^32 ->
  ~ In view ids -> env0 view = Some (FloatingMemrefBinding Binary32 descriptor) ->
  In index ids -> V index = idx position -> In value ids -> V value = wordb raw ->
  run expected types [StoreInstruction view value [index]] (E ids) memory
    [Some (word_event owner WriteAccess (view_allocation descriptor) domain base position (Bits (Integer W32) raw)
      (flat_store_bytes cfg raw))]
    (E ids) (store_word memory (view_allocation descriptor) position (flat_store_bytes cfg raw)).
Proof.
  intros expected types memory ids view value index descriptor extent domain base position raw Ready Range Raw Vout View Iin Vi
    Vin Vv; apply code_run_single; intros rest.
  eapply segment_word_store; [exact checked|exact Ready|exact Range|exact Raw| | |].
  - rewrite senv_out by exact Vout; exact View.
  - rewrite senv_in by exact Iin; rewrite Vi; reflexivity.
  - rewrite senv_in by exact Vin; rewrite Vv; reflexivity.
Qed.

(** A family of index constants. *)
Lemma run_const_map : forall expected types memory (f : nat -> nat) (c : nat -> Z) l ids,
  (forall x, In x l -> 0 <= c x < 2^64 /\ V (f x) = idx (c x) /\ ~ In (f x) ids /\ env0 (f x) = None) ->
  NoDup (map f l) ->
  run expected types (map (fun x => i_const (f x) (c x)) l) (E ids) memory (map (fun _ => None) l) (E (ids ++ map f l)) memory.
Proof.
  intros expected types memory f c l; induction l as [|x l IH]; intros ids Each Unique.
  - rewrite app_nil_r; apply code_run_nil.
  - cbn [map] in Unique |- *; inversion Unique as [|? ? Out Rest]; subst.
    destruct (Each x (or_introl eq_refl)) as [Range [Vx [Fx Zx]]].
    pose proof (IH (ids ++ [f x])) as Run; specialize (Run ltac:(
      intros y Inside; destruct (Each y (or_intror Inside)) as [R [Vy [Fy Zy]]]; split; [exact R|split; [exact Vy|split; [|exact Zy]]];
      intros Member; apply in_app_or in Member as [M|[E|[]]]; [contradiction|];
      apply Out; rewrite E; apply in_map; exact Inside) Rest).
    replace (ids ++ f x :: map f l) with ((ids ++ [f x]) ++ map f l) by (rewrite <- app_assoc; reflexivity).
    exact (code_run_app _ _ _ _ _ [_] _ _ _ _ _ _ _ _ _ (run_index_const _ _ _ _ _ _ Range Vx Fx Zx) Run).
Qed.
Lemma run_events_none : forall (A : Type) (l : list A), run_events (map (fun _ => None) l) = [].
Proof. intros A l; induction l as [|x l IH]; [reflexivity|exact IH]. Qed.

(** A conditional without results on a bound flag: the taken branch's code runs (its own bindings are local). *)
Lemma run_guarded : forall expected types memory ids c (fc : bool) code steps local final_memory,
  In c ids -> V c = flagb fc ->
  (fc = true -> code_run Index64 cfg context YieldExit [] code (E ids) memory steps local final_memory) ->
  (fc = false -> steps = [] /\ final_memory = memory) ->
  run expected types [guarded c code] (E ids) memory (None :: steps ++ [None]) (E ids) final_memory.
Proof.
  intros expected types memory ids c fc code steps local final_memory Ic Vc Yes No; apply code_run_single; intros rest.
  unfold guarded; destruct fc.
  - eapply segment_guard with (flag := true); [exact checked|rewrite senv_in by exact Ic; rewrite Vc; reflexivity|].
    unfold block; apply (Yes eq_refl).
  - destruct (No eq_refl) as [-> ->].
    eapply segment_guard with (flag := false); [exact checked|rewrite senv_in by exact Ic; rewrite Vc; reflexivity|].
    apply segment_refl.
Qed.

(** A conditional with results on a bound flag: each branch runs to its yield; the results are bound to
    their specified values. *)
Lemma run_choice : forall expected types memory ids c (fc : bool) results branch_types yes no steps branch_env yielded final_memory,
  In c ids -> V c = flagb fc ->
  segment_run Index64 cfg context YieldExit branch_types (if fc then yes else no) (E ids) memory steps
    (RegionEnd YieldExit yielded) branch_env final_memory ->
  lookup_bindings branch_env yielded = Returned (map V results) ->
  runtime_arguments_check Index64 branch_types (map V results) = true ->
  NoDup results -> (forall r, In r results -> ~ In r ids /\ env0 r = None) ->
  run expected types [IfInstruction c results branch_types yes no] (E ids) memory (None :: steps ++ [None])
    (E (ids ++ results)) final_memory.
Proof.
  intros expected types memory ids c fc results branch_types yes no steps branch_env yielded final_memory Ic Vc Branch Lookup Typed
    Unique Fresh; apply code_run_single; intros rest.
  eapply segment_if; [exact checked| |apply (flag_branch_check fc)| |exact Lookup|exact Typed|].
  - unfold lookup_scalar; rewrite senv_in by exact Ic; rewrite Vc; reflexivity.
  - rewrite flag_branch_select; exact Branch.
  - apply bind_values_senv; assumption.
Qed.
End Steps.

(** A block of code ending in a yield, as a segment run of the branch region. *)
Lemma block_yield_run : forall iw cfg context types code env memory steps local final_memory ids,
  code_run iw cfg context YieldExit types code env memory steps local final_memory ->
  segment_run iw cfg context YieldExit types (block code (yield ids)) env memory steps (RegionEnd YieldExit ids) local final_memory.
Proof. intros; unfold block, yield; apply H. Qed.

(** ** Sequencing over specified environments *)
Section Seq.
Variables (V : nat -> runtime_binding) (iw : index_width) (cfg : byte_memory_config) (context : thread_execution_context).
Variables (expected : region_exit) (types : list runtime_type) (env0 : runtime_environment).
Local Notation run := (code_run iw cfg context expected types).
Local Notation E := (senv V env0).

Lemma run_cons_snoc : forall i rest ids r more M s1 M1 s2 M2,
  run [i] (E ids) M s1 (E (ids ++ [r])) M1 -> run rest (E (ids ++ [r])) M1 s2 (E ((ids ++ [r]) ++ more)) M2 ->
  run (i :: rest) (E ids) M (s1 ++ s2) (E (ids ++ r :: more)) M2.
Proof.
  intros i rest ids r more M s1 M1 s2 M2 First Rest.
  replace (ids ++ r :: more) with ((ids ++ [r]) ++ more) by (rewrite <- app_assoc; reflexivity).
  exact (code_run_app _ _ _ _ _ [i] rest _ _ _ _ _ _ _ _ First Rest).
Qed.
Lemma run_cons_same : forall i rest ids more M s1 M1 s2 M2,
  run [i] (E ids) M s1 (E ids) M1 -> run rest (E ids) M1 s2 (E (ids ++ more)) M2 ->
  run (i :: rest) (E ids) M (s1 ++ s2) (E (ids ++ more)) M2.
Proof. intros i rest ids more M s1 M1 s2 M2 First Rest; exact (code_run_app _ _ _ _ _ [i] rest _ _ _ _ _ _ _ _ First Rest). Qed.
Lemma run_nil_end : forall ids M, run [] (E ids) M [] (E (ids ++ [])) M.
Proof. intros; rewrite app_nil_r; apply code_run_nil. Qed.
Lemma run_app_ids : forall a b ids ia ib M s1 M1 s2 M2,
  run a (E ids) M s1 (E (ids ++ ia)) M1 -> run b (E (ids ++ ia)) M1 s2 (E ((ids ++ ia) ++ ib)) M2 ->
  run (a ++ b) (E ids) M (s1 ++ s2) (E (ids ++ ia ++ ib)) M2.
Proof.
  intros a b ids ia ib M s1 M1 s2 M2 First Second; rewrite app_assoc; exact (code_run_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ First Second).
Qed.
End Seq.

(** The ids a top-level instruction binds in its enclosing environment. *)
Definition instr_results (i : structured_instruction) : list nat :=
  match i with
  | ScalarInstruction r _ _ | LoadInstruction r _ _ | GpuIdentityInstruction r _ _ | FloatingInstruction r _ _ => [r]
  | IfInstruction _ results _ _ _ => results
  | _ => []
  end.
Definition results_of (code : list structured_instruction) : list nat := flat_map instr_results code.
Lemma results_of_app : forall a b, results_of (a ++ b) = results_of a ++ results_of b.
Proof. intros; unfold results_of; apply flat_map_app. Qed.

(** A pure (memory-silent) code family over consecutive indices: item [x] runs after the items before it. *)
Lemma run_flat_seq : forall V iw cfg context expected types env0 (code : nat -> list structured_instruction) (res : nat -> list nat)
    a n ids M,
  (forall x, (a <= x < a + n)%nat -> exists steps,
    code_run iw cfg context expected types (code x) (senv V env0 (ids ++ flat_map res (seq a (x - a)))) M steps
      (senv V env0 ((ids ++ flat_map res (seq a (x - a))) ++ res x)) M /\ run_events steps = []) ->
  exists steps, code_run iw cfg context expected types (flat_map code (seq a n)) (senv V env0 ids) M steps
    (senv V env0 (ids ++ flat_map res (seq a n))) M /\ run_events steps = [].
Proof.
  intros V iw cfg context expected types env0 code res a n ids M Each; induction n as [|n IH].
  - exists []; cbn; rewrite app_nil_r; split; [apply code_run_nil|reflexivity].
  - destruct IH as [steps [Run Events]]; [intros x Range; apply Each; lia|].
    destruct (Each (a + n)%nat ltac:(lia)) as [more [Last LastEvents]].
    replace (a + n - a)%nat with n in Last by lia.
    exists (steps ++ more); rewrite seq_S, !flat_map_app; cbn [flat_map]; rewrite !app_nil_r.
    split; [|rewrite run_events_app, Events, LastEvents; reflexivity].
    rewrite app_assoc; exact (code_run_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Last).
Qed.
Lemma results_of_flat_map : forall (A : Type) (f : A -> list structured_instruction) l,
  results_of (flat_map f l) = flat_map (fun x => results_of (f x)) l.
Proof. intros A f l; induction l as [|x l IH]; [reflexivity|]; cbn [flat_map]; rewrite results_of_app, IH; reflexivity. Qed.

(** A code family over consecutive indices whose items only read memory, with their events. *)
Lemma run_flat_seq_ev : forall V iw cfg context expected types env0 (code : nat -> list structured_instruction) (res : nat -> list nat)
    (ev : nat -> list byte_access_event) a n ids M,
  (forall x, (a <= x < a + n)%nat -> exists steps,
    code_run iw cfg context expected types (code x) (senv V env0 (ids ++ flat_map res (seq a (x - a)))) M steps
      (senv V env0 ((ids ++ flat_map res (seq a (x - a))) ++ res x)) M /\ run_events steps = ev x) ->
  exists steps, code_run iw cfg context expected types (flat_map code (seq a n)) (senv V env0 ids) M steps
    (senv V env0 (ids ++ flat_map res (seq a n))) M /\ run_events steps = flat_map ev (seq a n).
Proof.
  intros V iw cfg context expected types env0 code res ev a n ids M Each; induction n as [|n IH].
  - exists []; cbn; rewrite app_nil_r; split; [apply code_run_nil|reflexivity].
  - destruct IH as [steps [Run Events]]; [intros x Range; apply Each; lia|].
    destruct (Each (a + n)%nat ltac:(lia)) as [more [Last LastEvents]].
    replace (a + n - a)%nat with n in Last by lia.
    exists (steps ++ more); rewrite seq_S, !flat_map_app; cbn [flat_map]; rewrite !app_nil_r.
    split; [|rewrite run_events_app, Events, LastEvents; reflexivity].
    rewrite app_assoc; exact (code_run_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Last).
Qed.

Lemma words_typed : forall (V : nat -> runtime_binding) l,
  (forall x, In x l -> exists w, floating_raw_validb Binary32 w = true /\ V x = wordb w) ->
  runtime_arguments_check Index64 (map (fun _ => FloatingType Binary32) l) (map V l) = true.
Proof.
  intros V l Each; induction l as [|x l IH]; [reflexivity|]; cbn [map runtime_arguments_check].
  destruct (Each x (or_introl eq_refl)) as [w [Valid Vx]]; rewrite Vx; unfold wordb; rewrite floating_check_bits by exact Valid.
  apply IH; intros y Inside; apply Each; right; exact Inside.
Qed.
Lemma load_binding_word : forall cfg bytes, exists w, floating_raw_validb Binary32 w = true /\
  flat_load_binding Index64 cfg bytes = wordb w.
Proof. intros cfg bytes; eexists; split; [apply normalized_word_valid|reflexivity]. Qed.
