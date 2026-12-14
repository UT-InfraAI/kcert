(** * Names bound by one instruction, symbolically and concretely
    An accepted instruction binds exactly its result names: the symbolic
    environment and the concrete one both keep their old names and add those. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat FSets.FMapPositive Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeTypes RuntimeBinding RuntimeMemory FloatingOps
  Structured StructuredIR RuntimeStructured StaticStructured.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext.
From Kcert.Analyses Require Import warpsymbolic.SymbolicTable warpsymbolic.SymbolicRun warpsymbolic.SymbolicMeaning warpsymbolic.SymbolicScalar warpsymbolic.SymbolicStep warpsymbolic.SymbolicSource.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

Definition sy_results instruction := match instruction with
  | ScalarInstruction id _ _ | LoadInstruction id _ _ | DimInstruction id _ _ | CastInstruction id _ _ | SubViewInstruction id _ _ _ _ _
  | GpuIdentityInstruction id _ _ | FloatingInstruction id _ _=>[id]
  | IfInstruction _ results _ _ _ | ForInstruction _ _ _ _ _ _ results _ _=>results
  | _=>[] end.

Definition sy_keeps (first second:sy_environment) := forall id value,sy_get first id=Some value -> sy_get second id=Some value.
Definition sy_adds (first second:sy_environment) ids := forall id,sy_get second id<>None -> sy_get first id<>None \/ In id ids.
Definition sy_binds_all (second:sy_environment) ids := forall id,In id ids -> sy_get second id<>None.
Lemma sy_keeps_refl : forall env,sy_keeps env env. Proof. intros env id value Found;exact Found. Qed.
Lemma sy_keeps_trans : forall a b c,sy_keeps a b -> sy_keeps b c -> sy_keeps a c.
Proof. intros a b c First Second id value Found;exact (Second _ _ (First _ _ Found)). Qed.

Lemma sy_bind_names : forall geo env id value next,sy_bind geo env id value=Some next ->
  sy_keeps env next /\ sy_adds env next [id] /\ sy_binds_all next [id].
Proof.
  intros geo env id value next Bind;unfold sy_bind in Bind;destruct (sy_get env id) eqn:Free;[discriminate|];injection Bind as <-.
  split;[|split].
  - intros other found Found;rewrite sy_get_set;destruct (Nat.eqb_spec other id) as [->|_];[congruence|exact Found].
  - intros other Bound;rewrite sy_get_set in Bound;destruct (Nat.eqb_spec other id) as [Same|_];[right;left;congruence|left;exact Bound].
  - intros other [->|[]];rewrite sy_get_set,Nat.eqb_refl;discriminate.
Qed.
Lemma sy_binds_names : forall geo ids env values next,sy_binds geo env ids values=Some next ->
  sy_keeps env next /\ sy_adds env next ids /\ sy_binds_all next ids.
Proof.
  intros geo ids;induction ids as [|id ids IH];intros env values next Binds;destruct values as [|value values];try discriminate;cbn [sy_binds] in Binds.
  - injection Binds as <-;split;[apply sy_keeps_refl|split;[intros other Bound;left;exact Bound|intros other []]].
  - destruct (sy_bind geo env id value) as [middle|] eqn:One;[|discriminate].
    destruct (sy_bind_names _ _ _ _ _ One) as [Keep [Add All]];destruct (IH _ _ _ Binds) as [Keep' [Add' All']].
    split;[exact (sy_keeps_trans _ _ _ Keep Keep')|split].
    + intros other Bound;destruct (Add' _ Bound) as [Old|New];[destruct (Add _ Old) as [Older|[<-|[]]];[left;exact Older|right;left;reflexivity]|right;right;exact New].
    + intros other [->|Member];[|exact (All' _ Member)].
      destruct (sy_get middle other) as [found|] eqn:Here;[rewrite (Keep' _ _ Here);discriminate|exfalso;exact (All _ (or_introl eq_refl) Here)].
Qed.
Lemma sy_pure_results : forall geo table env instruction next id value,sy_pure geo table env instruction=Some (next,(id,value)) ->
  sy_results instruction=[id].
Proof.
  intros geo table env instruction next id value Pure.
  destruct instruction as [result' operation operands|result' view indices|view stored indices|result' view dimension|result' source ty|
    result' source offsets sizes steps ty|result' operation operands|operation operands|condition results types yes no|
    lower upper step induction arguments initial results types body|result' operation operands|name];cbn [sy_pure] in Pure;try discriminate.
  - destruct (sy_gets _ _);[|discriminate];destruct (sy_scalar _ _ _ _) as [[]|];cbn [option_map] in Pure;[|discriminate];injection Pure as _ <- _;reflexivity.
  - destruct indices as [|index [|]];try discriminate;destruct (sy_get _ view) as [[| | | | | | | | | |]|];try discriminate;destruct (sy_get _ index);[|discriminate].
    destruct (Nat.eqb _ _);[discriminate|];destruct (_&&_);[|discriminate];destruct (sy_node _ _ _) as [[]|];[|discriminate].
    destruct (sy_loaded _ _);cbn [option_map] in Pure;[|discriminate];injection Pure as _ <- _;reflexivity.
  - destruct (sy_get _ view) as [[| | | | | | | | | |]|];try discriminate;destruct (sy_get _ dimension) as [[[|] | | | | | | | | | |]|];try discriminate.
    destruct (sy_node _ _ _) as [[]|];cbn [option_map] in Pure;[|discriminate];injection Pure as _ <- _;reflexivity.
  - destruct operands;[|discriminate];destruct (_||_);[discriminate|].
    destruct (identity_kind operation),(identity_axis operation);try discriminate;injection Pure as _ <- _;reflexivity.
  - destruct (sy_gets _ _);[|discriminate];destruct (sy_floating _ _ _) as [[]|];cbn [option_map] in Pure;[|discriminate];injection Pure as _ <- _;reflexivity.
Qed.

Theorem sy_instruction_names : forall geo instruction state env after next,sy_instruction geo instruction state env=Some (after,next) ->
  sy_keeps env next /\ sy_adds env next (sy_results instruction) /\ sy_binds_all next (sy_results instruction).
Proof.
  intros geo instruction state env after next Step.
  destruct instruction as [result operation operands|result view indices|view stored indices|result view dimension|result source ty|
    result source offsets sizes steps ty|result operation operands|operation operands|condition results types yes no|
    lower upper step induction arguments initial results types body|result operation operands|name];cbn [sy_instruction] in Step;
  try (cbn [sy_pure] in Step;discriminate);
  try (destruct (sy_pure geo (fst state) env _) as [[grown [id value]]|] eqn:Pure;[|discriminate];
    destruct (sy_bind geo env id value) as [bound|] eqn:Bind;cbn [option_map] in Step;[|discriminate];injection Step as _ <-;
    pose proof (sy_pure_results _ _ _ _ _ _ _ Pure) as Results;cbn [sy_results] in Results |- *;injection Results as Same;subst;
    exact (sy_bind_names _ _ _ _ _ Bind)).
  - destruct indices as [|index [|]];[cbn [sy_pure] in Step;discriminate| |cbn [sy_pure] in Step;discriminate].
    sy_crush Step;split;[apply sy_keeps_refl|split;[intros other Bound;left;exact Bound|intros other []]].
  - destruct (sy_get env condition) as [[[[]|] bits| | | | | | | | | |]|];try discriminate.
    destruct (if bits=?0 then _ else _) as [[middle values]|];[|discriminate].
    destruct (sy_binds geo env results values) as [bound|] eqn:Binds;cbn [option_map] in Step;[|discriminate];injection Step as _ <-.
    exact (sy_binds_names _ _ _ _ _ Binds).
  - destruct (sy_get env lower) as [[[|] lo| | | | | | | | | |]|];try discriminate.
    destruct (sy_get env upper) as [[[|] hi| | | | | | | | | |]|];try discriminate.
    destruct (sy_get env step) as [[[|] delta| | | | | | | | | |]|];try discriminate.
    destruct (sy_gets env initial) as [values|];try discriminate;destruct (_&&_);[|discriminate].
    destruct (sy_loop _ _ _ _ _ _ _) as [[middle out]|];[|discriminate].
    destruct (sy_binds geo env results out) as [bound|] eqn:Binds;cbn [option_map] in Step;[|discriminate];injection Step as _ <-.
    exact (sy_binds_names _ _ _ _ _ Binds).
Qed.

(** Concrete names. *)
Definition sy_grows (first second:runtime_environment) := forall id binding,first id=Some binding -> second id=Some binding.
Definition sy_new (first second:runtime_environment) ids := forall id,second id<>None -> first id<>None \/ In id ids.
Definition sy_bound (second:runtime_environment) ids := forall id,In id ids -> second id<>None.
Definition sy_fresh (first:runtime_environment) ids := forall id,In id ids -> first id=None.
Lemma sy_grows_refl : forall env,sy_grows env env. Proof. intros env id binding Found;exact Found. Qed.
Lemma sy_grows_trans : forall a b c,sy_grows a b -> sy_grows b c -> sy_grows a c.
Proof. intros a b c First Second id binding Found;exact (Second _ _ (First _ _ Found)). Qed.
Lemma sy_fresh_names : forall env id binding local,bind_fresh env id binding=Returned local -> sy_grows env local /\ sy_new env local [id] /\ sy_bound local [id] /\ sy_fresh env [id].
Proof.
  intros env id binding local Bind;unfold bind_fresh in Bind;destruct (env id) eqn:Free;[discriminate|];injection Bind as <-.
  split;[|split;[|split]].
  - intros other found Found;cbn beta;destruct (Nat.eqb_spec other id) as [->|_];[congruence|exact Found].
  - intros other Bound;cbn beta in Bound;destruct (Nat.eqb_spec other id) as [Same|_];[right;left;congruence|left;exact Bound].
  - intros other [->|[]];cbn beta;rewrite Nat.eqb_refl;discriminate.
  - intros other [->|[]];exact Free.
Qed.
Lemma sy_runtime_names : forall ids env values local,bind_runtime_values env ids values=Returned local -> sy_grows env local /\ sy_new env local ids /\ sy_bound local ids /\ sy_fresh env ids.
Proof.
  induction ids as [|id ids IH];intros env values local Bind;destruct values as [|value values];try discriminate;cbn [bind_runtime_values] in Bind.
  - injection Bind as <-;split;[apply sy_grows_refl|split;[intros other Bound;left;exact Bound|split;intros other []]].
  - destruct (bind_fresh env id value) as [middle|r| |r|r] eqn:One;cbn [bind_execution] in Bind;try discriminate.
    destruct (sy_fresh_names _ _ _ _ One) as [Keep [Add [All Fresh]]];destruct (IH _ _ _ Bind) as [Keep' [Add' [All' Fresh']]].
    split;[exact (sy_grows_trans _ _ _ Keep Keep')|split;[|split]].
    + intros other Bound;destruct (Add' _ Bound) as [Old|New];[destruct (Add _ Old) as [Older|[<-|[]]];[left;exact Older|right;left;reflexivity]|right;right;exact New].
    + intros other [->|Member];[|exact (All' _ Member)].
      destruct (middle other) as [found|] eqn:Here;[rewrite (Keep' _ _ Here);discriminate|exfalso;exact (All _ (or_introl eq_refl) Here)].
    + intros other [->|Member];[exact (Fresh _ (or_introl eq_refl))|].
      destruct (env other) as [found|] eqn:Here;[|reflexivity];pose proof (Keep _ _ Here) as Bad;rewrite (Fresh' _ Member) in Bad;discriminate.
Qed.

Theorem sy_eval_names : forall instruction iw cfg context fuel run env memory local final,
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) ->
  sy_grows env local /\ sy_new env local (sy_results instruction) /\ sy_bound local (sy_results instruction) /\ sy_fresh env (sy_results instruction).
Proof.
  intros instruction iw cfg context fuel run env memory local final Eval.
  unfold eval_instruction_in_context in Eval;destruct (check_execution_context iw context) as [[]|r| |r|r];cbn [bind_execution] in Eval;try discriminate.
  assert (Fresh:forall id binding,bind_execution (bind_fresh env id binding) (fun next=>Returned (next,memory))=Returned (local,final) ->
    sy_grows env local /\ sy_new env local [id] /\ sy_bound local [id] /\ sy_fresh env [id]).
  { intros id binding Bind;destruct (bind_fresh env id binding) as [bound|r| |r|r] eqn:One;cbn [bind_execution] in Bind;try discriminate.
    injection Bind as <- _;exact (sy_fresh_names _ _ _ _ One). }
  assert (Results:forall ids outcome,bind_instruction_results env ids outcome=Returned (local,final) ->
    sy_grows env local /\ sy_new env local ids /\ sy_bound local ids /\ sy_fresh env ids).
  { intros ids outcome Bind;unfold bind_instruction_results in Bind;destruct outcome as [[values m]|r| |r|r];cbn [bind_execution] in Bind;try discriminate.
    destruct (bind_runtime_values env ids values) as [bound|r| |r|r] eqn:One;cbn [bind_execution] in Bind;try discriminate.
    injection Bind as <- _;exact (sy_runtime_names _ _ _ _ One). }
  destruct instruction as [result operation operands|result view indices|view stored indices|result view dimension|result source ty|
    result source offsets sizes steps ty|result operation operands|operation operands|condition results types yes no|
    lower upper step induction arguments initial results types body|result operation operands|name];cbn [sy_results].
  - destruct (lookup_scalars env operands);cbn [bind_execution] in Eval;try discriminate;destruct (eval_scalar _ _ _);cbn [bind_execution] in Eval;try discriminate.
    exact (Fresh _ _ Eval).
  - destruct (lookup_runtime_view env view);cbn [bind_execution] in Eval;try discriminate;destruct (lookup_scalars env indices);cbn [bind_execution] in Eval;try discriminate.
    destruct (eval_runtime_memref_load _ _ _ _ _ _);cbn [bind_execution] in Eval;try discriminate;exact (Fresh _ _ Eval).
  - destruct (lookup_runtime_view env view);cbn [bind_execution] in Eval;try discriminate;destruct (lookup_binding env stored);cbn [bind_execution] in Eval;try discriminate.
    destruct (lookup_scalars env indices);cbn [bind_execution] in Eval;try discriminate.
    destruct (eval_runtime_memref_store _ _ _ _ _ _ _);cbn [bind_execution] in Eval;try discriminate;injection Eval as <- _.
    split;[apply sy_grows_refl|split;[intros other Bound;left;exact Bound|split;intros other []]].
  - destruct (lookup_runtime_view env view);cbn [bind_execution] in Eval;try discriminate;destruct (lookup_scalar env dimension);cbn [bind_execution] in Eval;try discriminate.
    destruct (eval_runtime_memref_dim _ _ _);cbn [bind_execution] in Eval;try discriminate;exact (Fresh _ _ Eval).
  - unfold bind_binding_result in Eval;destruct (eval_runtime_view_cast _ _ _ _);cbn [bind_execution] in Eval;try discriminate;exact (Fresh _ _ Eval).
  - unfold bind_binding_result in Eval;destruct (eval_runtime_view_subview _ _ _ _ _ _ _);cbn [bind_execution] in Eval;try discriminate;exact (Fresh _ _ Eval).
  - destruct context;[discriminate|];destruct (lookup_scalars env operands);cbn [bind_execution] in Eval;try discriminate.
    destruct (eval_gpu_identity _ _ _ _ _);cbn [bind_execution] in Eval;try discriminate;exact (Fresh _ _ Eval).
  - discriminate.
  - destruct (lookup_scalar env condition);cbn [bind_execution] in Eval;try discriminate;exact (Results _ _ Eval).
  - destruct (lookup_scalar env lower);cbn [bind_execution] in Eval;try discriminate;destruct (lookup_scalar env upper);cbn [bind_execution] in Eval;try discriminate.
    destruct (lookup_scalar env step);cbn [bind_execution] in Eval;try discriminate;destruct (lookup_bindings env initial);cbn [bind_execution] in Eval;try discriminate.
    destruct (_&&_);[exact (Results _ _ Eval)|discriminate].
  - destruct (lookup_bindings env operands);cbn [bind_execution] in Eval;try discriminate;destruct (eval_floating_in _ _ _ _);cbn [bind_execution] in Eval;try discriminate.
    exact (Fresh _ _ Eval).
  - discriminate.
Qed.

Lemma sy_concrete_names : forall geo instruction state symbolic after next iw cfg context fuel run env memory local final,
  sy_instruction geo instruction state symbolic=Some (after,next) ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) ->
  sy_grows env local /\ sy_new env local (sy_results instruction) /\ sy_bound local (sy_results instruction) /\ sy_fresh env (sy_results instruction).
Proof. intros geo instruction state symbolic after next iw cfg context fuel run env memory local final _ Eval;exact (sy_eval_names _ _ _ _ _ _ _ _ _ _ Eval). Qed.

(** ** Tables only grow *)
Lemma sy_node_extends : forall grow table definition next node,sy_node grow table definition=Some (next,node) -> sy_extends table next.
Proof.
  intros grow table definition next node Node;unfold sy_node in Node;destruct (sy_lookup table definition);[injection Node as <- _;apply sy_extends_refl|].
  destruct grow;[|discriminate];destruct (sy_definition_tree table definition);[|discriminate].
  destruct (PositiveMap.find (sy_next table) (sy_trees table)) eqn:Free;[discriminate|];injection Node as <- _.
  intros other tree Found;cbn [sy_trees];rewrite PositiveMap.gso;[exact Found|intros ->;congruence].
Qed.
Ltac sy_grow H := sy_crush H;first [apply sy_extends_refl|eapply sy_node_extends;eassumption|idtac].
Lemma sy_scale_extends : forall table node offset factor next value,sy_scale table node offset factor=Some (next,value) -> sy_extends table next.
Proof.
  intros table node offset factor next value Scale;unfold sy_scale in Scale;destruct (factor=?1);[injection Scale as <- _;apply sy_extends_refl|].
  destruct (sy_node true table (DefScale node factor)) as [[grown scaled]|] eqn:Node;cbn [option_map] in Scale;[|discriminate].
  injection Scale as <- _;exact (sy_node_extends _ _ _ _ _ Node).
Qed.
Lemma sy_binary_extends : forall geo table opcode first second next value,sy_binary geo table opcode first second=Some (next,value) -> sy_extends table next.
Proof.
  intros geo table opcode first second next value Binary;unfold sy_binary in Binary.
  destruct opcode,first,second;try discriminate;sy_crush Binary;try apply sy_extends_refl;try (eapply sy_node_extends;eassumption);
    eapply sy_scale_extends;eassumption.
Qed.
Lemma sy_scalar_node_extends : forall table operation args next value,sy_scalar_node table operation args=Some (next,value) -> sy_extends table next.
Proof.
  intros table operation args next value Node;unfold sy_scalar_node in Node;destruct (_&&_);[|discriminate].
  destruct (sy_node true table (DefScalar operation args)) as [[grown node]|] eqn:Grown;cbn [option_map] in Node;[|discriminate].
  injection Node as <- _;exact (sy_node_extends _ _ _ _ _ Grown).
Qed.
Ltac sy_grown := first [apply sy_extends_refl|eapply sy_node_extends;eassumption|eapply sy_scale_extends;eassumption
  |eapply sy_binary_extends;eassumption|eapply sy_scalar_node_extends;eassumption].
Lemma sy_scalar_extends : forall geo table operation args next value,sy_scalar geo table operation args=Some (next,value) -> sy_extends table next.
Proof. intros geo table operation args next value Scalar;unfold sy_scalar in Scalar;sy_crush Scalar;sy_grown. Qed.
Lemma sy_floating_extends : forall table operation args next value,sy_floating table operation args=Some (next,value) -> sy_extends table next.
Proof. intros table operation args next value Floating;unfold sy_floating,sy_float_node in Floating;sy_crush Floating;sy_grown. Qed.
Lemma sy_pure_extends : forall geo table env instruction next result,sy_pure geo table env instruction=Some (next,result) -> sy_extends table next.
Proof.
  intros geo table env instruction next result Pure;destruct instruction;cbn [sy_pure] in Pure;try discriminate Pure;sy_crush Pure;
    first [sy_grown|eapply sy_scalar_extends;eassumption|eapply sy_floating_extends;eassumption].
Qed.
Lemma sy_loop_extends : forall (body:sy_state->Z->list sy_value->option (sy_state*list sy_value)),
  (forall state iv values after out,body state iv values=Some (after,out) -> sy_extends (fst state) (fst after)) ->
  forall count state iv upper step values after out,sy_loop body count state iv upper step values=Some (after,out) -> sy_extends (fst state) (fst after).
Proof.
  intros body Body;induction count as [|count IH];intros state iv upper step values after out Loop;cbn [sy_loop] in Loop.
  - destruct (iv<?upper);[discriminate|injection Loop as <- _;apply sy_extends_refl].
  - destruct (iv<?upper);[|injection Loop as <- _;apply sy_extends_refl].
    destruct (signed_index_rangeb _ _);[|discriminate].
    destruct (body state iv values) as [[middle vals]|] eqn:Step;[|discriminate].
    exact (sy_extends_trans _ _ _ (Body _ _ _ _ _ Step) (IH _ _ _ _ _ _ _ Loop)).
Qed.
Theorem sy_tables_grow : forall geo,
  (forall region expected types state env after values,sy_region geo expected types region state env=Some (after,values) -> sy_extends (fst state) (fst after)) /\
  (forall instruction state env after local,sy_instruction geo instruction state env=Some (after,local) -> sy_extends (fst state) (fst after)).
Proof.
  intros geo;apply structured_static_ind.
  all:try (intros;cbn [sy_instruction] in H;
    destruct (sy_pure geo (fst state) env _) as [[grown [id value]]|] eqn:Pure;[|discriminate];
    destruct (sy_bind geo env id value);cbn [option_map] in H;[|discriminate];injection H as <- _;exact (sy_pure_extends _ _ _ _ _ _ Pure)).
  - intros kind ids expected types state env after values Run;cbn [sy_region] in Run;sy_crush Run;apply sy_extends_refl.
  - intros instruction IHi next IHn expected types state env after values Run;cbn [sy_region] in Run.
    destruct (sy_instruction geo instruction state env) as [[middle local]|] eqn:Step;[|discriminate].
    exact (sy_extends_trans _ _ _ (IHi _ _ _ _ Step) (IHn _ _ _ _ _ _ Run)).
  - intros view stored indices state env after local H;cbn [sy_instruction] in H;destruct indices as [|index [|]];[cbn [sy_pure] in H;discriminate| |cbn [sy_pure] in H;discriminate].
    sy_crush H;apply sy_extends_refl.
  - intros condition results types yes IHy no IHn state env after local Run;cbn [sy_instruction] in Run.
    destruct (sy_get env condition) as [[[[]|] bits| | | | | | | | | |]|];try discriminate.
    destruct (if bits=?0 then sy_region geo YieldExit types no state env else sy_region geo YieldExit types yes state env) as [[middle values]|] eqn:Branch;[|discriminate].
    destruct (sy_binds geo env results values);cbn [option_map] in Run;[|discriminate];injection Run as <- _.
    destruct (bits=?0);[exact (IHn _ _ _ _ _ _ Branch)|exact (IHy _ _ _ _ _ _ Branch)].
  - intros lower upper step induction arguments initial results types body IHb state env after local Run;cbn [sy_instruction] in Run.
    destruct (sy_get env lower) as [[[|] lo| | | | | | | | | |]|];try discriminate.
    destruct (sy_get env upper) as [[[|] hi| | | | | | | | | |]|];try discriminate.
    destruct (sy_get env step) as [[[|] delta| | | | | | | | | |]|];try discriminate.
    destruct (sy_gets env initial) as [values|];try discriminate;destruct (_&&_);[|discriminate].
    destruct (sy_loop _ _ _ _ _ _ _) as [[middle out]|] eqn:Loop;[|discriminate].
    destruct (sy_binds geo env results out);cbn [option_map] in Run;[|discriminate];injection Run as <- _.
    eapply sy_loop_extends;[|exact Loop].
    intros state' iv values' after' out' Body;cbv beta in Body.
    match type of Body with context [sy_binds ?g ?e ?i ?v]=>destruct (sy_binds g e i v) as [inner|] eqn:B;try rewrite B in Body end;
      [exact (IHb _ _ _ _ _ _ Body)|discriminate].
Qed.

(** ** Straight code and the column body *)
Fixpoint sy_prepend code rest := match code with [] => rest | instruction::code=>RegionDo instruction (sy_prepend code rest) end.
Lemma sy_take_prepend : forall accept region code rest,sy_take accept region=(code,rest) -> region=sy_prepend code rest.
Proof.
  intros accept region;induction region as [kind ids|instruction next IH];intros code rest Take;cbn [sy_take] in Take.
  - injection Take as <- <-;reflexivity.
  - destruct (accept instruction);[|injection Take as <- <-;reflexivity].
    destruct (sy_take accept next) as [inner later] eqn:Inner;injection Take as <- <-;cbn [sy_prepend];f_equal;exact (IH _ _ eq_refl).
Qed.

Section Nest.
Variables (cfg:byte_memory_config) (snapshot:byte_memory) (entry:runtime_environment) (atoms:nat->Z) (block group width groups:Z).
Variable source_context:thread_execution_context.
Local Notation owner:=(execution_access_context source_context).
Local Notation means:=(sy_means cfg owner snapshot entry atoms block group width groups).
Local Notation good:=(sy_good cfg owner snapshot entry atoms).
Local Notation placed:=(sy_placed cfg owner snapshot entry atoms block group width groups).
Local Notation agrees:=(sy_agrees cfg snapshot entry atoms block group width groups source_context).
Variable memory:byte_memory.
Variables forbidden output:nat.
Hypothesis checked:check_execution_context Index64 source_context=Returned tt.
Hypothesis agree:forall id,id<>forbidden -> snapshot id=memory id.
Hypothesis global:forall id allocation,memory id=Some allocation -> allocation_domain allocation=GlobalDomain.
Hypothesis apart:forall parameter binding layout,parameter<>output -> entry parameter=Some binding -> runtime_view_layout binding=Some layout ->
  view_allocation layout<>forbidden.
Local Notation step_ok:=(fun fuel=>sy_instruction_source cfg snapshot entry atoms block group width groups source_context memory forbidden output checked agree global apart fuel
  (sy_region_source cfg snapshot entry atoms block group width groups source_context memory forbidden output checked agree global apart fuel)).

Definition sy_dom (symbolic:sy_environment) (env:runtime_environment) := forall id,sy_get symbolic id<>None -> env id<>None.

Lemma sy_step_names : forall geo instruction state symbolic after next fuel run env local final,sy_instruction geo instruction state symbolic=Some (after,next) ->
  eval_instruction_in_context Index64 cfg source_context fuel run instruction env memory=Returned (local,final) -> sy_dom symbolic env -> sy_dom next local.
Proof.
  intros geo instruction state symbolic after next fuel run env local final Step Eval Dom id Bound.
  destruct (sy_instruction_names _ _ _ _ _ _ Step) as [_ [Adds _]];destruct (sy_concrete_names _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step Eval) as [Grows [_ [All _]]].
  destruct (Adds _ Bound) as [Old|New];[|exact (All _ New)].
  destruct (env id) as [binding|] eqn:Here;[rewrite (Grows _ _ Here);discriminate|exfalso;exact (Dom _ Old Here)].
Qed.

Theorem sy_known_source : forall geo code fuel table symbolic env expected types rest result next later,
  sy_known geo code table symbolic=(next,later,[]) ->
  eval_region_in_context fuel Index64 cfg source_context expected types (sy_prepend code rest) env memory=Returned result ->
  placed geo table -> good table -> agrees table symbolic env -> sy_dom symbolic env -> output=geo_output geo -> geo_loads geo=true ->
  exists fuel' env',eval_region_in_context fuel' Index64 cfg source_context expected types rest env' memory=Returned result /\
    good next /\ sy_extends table next /\ agrees next later env' /\ sy_dom later env' /\ sy_grows env env'.
Proof.
  intros geo code;induction code as [|instruction code IH];intros fuel table symbolic env expected types rest result next later Known Run Placed Good Agrees Dom Output Loads;
    cbn [sy_known sy_prepend] in Known,Run.
  - injection Known as <- <-;exists fuel,env;split;[exact Run|split;[exact Good|split;[apply sy_extends_refl|split;[exact Agrees|split;[exact Dom|apply sy_grows_refl]]]]].
  - destruct (sy_instruction geo instruction (table,[]) symbolic) as [[[middle [|write writes]] local]|] eqn:Step;
      [|destruct (sy_known geo code table symbolic) as [[? ?] ?];discriminate..].
    destruct fuel as [|fuel];cbn [eval_region_in_context] in Run;rewrite checked in Run;cbn [bind_execution] in Run;[discriminate|].
    destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[clocal cmemory]|r| |r|r] eqn:Eval;cbn [bind_execution] in Run;try discriminate.
    destruct (step_ok fuel _ _ _ _ _ _ _ _ _ _ Step Eval Placed Good Agrees Output Loads) as [-> [Good' [Extends Agrees']]].
    pose proof (sy_step_names _ _ _ _ _ _ _ _ _ _ _ Step Eval Dom) as Dom'.
    destruct (sy_concrete_names _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step Eval) as [Grows _].
    destruct (IH _ _ _ _ _ _ _ _ _ _ Known Run (sy_placed_extends _ _ _ _ _ _ _ _ _ _ _ _ Extends Placed) Good' Agrees' Dom' Output Loads)
      as [fuel' [env' [Rest [Good'' [Extends' [Agrees'' [Dom'' Grows']]]]]]].
    exists fuel',env';split;[exact Rest|split;[exact Good''|split;[exact (sy_extends_trans _ _ _ Extends Extends')|split;[exact Agrees''|split;[exact Dom''|]]]]].
    exact (sy_grows_trans _ _ _ Grows Grows').
Qed.

End Nest.
