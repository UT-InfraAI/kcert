(** * The symbolic run of source code means the concrete run
    [sy_source_region]: if [sy_region] runs a region without writes and the
    concrete region returns, the concrete memory is unchanged and the symbolic
    results mean the concrete ones. The table stays good: every node that the
    run adds denotes a value. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat FSets.FMapPositive Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ScalarTotality ExecutionOutcome RuntimeTypes RuntimeBinding RuntimeMemory FloatingOps
  FloatingBits FloatingBitcast FloatingTransportTotality FloatingArithmeticTotality StaticTypes Structured StructuredIR RuntimeStructured StaticStructured.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory TypedStorage Memref LaunchContext ThreadStep.
From Kcert.Analyses Require Import warpsymbolic.SymbolicTable warpsymbolic.SymbolicRun warpsymbolic.SymbolicMeaning warpsymbolic.SymbolicScalar
  warpsymbolic.SymbolicStep.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(** ** Writes only grow *)
Lemma sy_loop_writes : forall (body:sy_state->Z->list sy_value->option (sy_state*list sy_value)),
  (forall state iv values after out,body state iv values=Some (after,out) -> exists new,snd after=new++snd state) ->
  forall count state iv upper step values after out,sy_loop body count state iv upper step values=Some (after,out) -> exists new,snd after=new++snd state.
Proof.
  intros body Body;induction count as [|count IH];intros state iv upper step values after out Loop;cbn [sy_loop] in Loop.
  - destruct (iv<?upper);[discriminate|injection Loop as <- _;exists [];reflexivity].
  - destruct (iv<?upper);[|injection Loop as <- _;exists [];reflexivity].
    destruct (signed_index_rangeb _ _);[|discriminate].
    destruct (body state iv values) as [[middle vals]|] eqn:Step;[|discriminate].
    destruct (Body _ _ _ _ _ Step) as [first First];destruct (IH _ _ _ _ _ _ _ Loop) as [second Second].
    exists (second++first);rewrite Second,First,app_assoc;reflexivity.
Qed.

Lemma sy_some_inj : forall (A:Type) (a b:A),Some a=Some b -> a=b. Proof. intros A a b Same;injection Same as Same;exact Same. Qed.
Ltac sy_crush H := repeat match type of H with
  | _=>progress (cbv beta iota in H)
  | Some _=Some _=>apply sy_some_inj in H
  | (_,_)=(_,_)=>injection H;clear H;intros;subst
  | option_map _ ?x=Some _=>let E:=fresh "E" in destruct x eqn:E;cbn [option_map] in H;[|discriminate H]
  | context [match ?x with _=>_ end]=>let E:=fresh "E" in destruct x eqn:E;try discriminate H
  | _=>progress subst
  end.

Theorem sy_writes_grow : forall geo,
  (forall region expected types state env after values,sy_region geo expected types region state env=Some (after,values) -> exists new,snd after=new++snd state) /\
  (forall instruction state env after local,sy_instruction geo instruction state env=Some (after,local) -> exists new,snd after=new++snd state).
Proof.
  intros geo;apply structured_static_ind.
  - intros kind ids expected types state env after values Run;cbn [sy_region] in Run;sy_crush Run;exists [];reflexivity.
  - intros instruction IHi next IHn expected types state env after values Run;cbn [sy_region] in Run.
    destruct (sy_instruction geo instruction state env) as [[middle local]|] eqn:Step;[|discriminate].
    destruct (IHi _ _ _ _ Step) as [first First];destruct (IHn _ _ _ _ _ _ Run) as [second Second].
    exists (second++first);rewrite Second,First,app_assoc;reflexivity.
  - intros;cbn [sy_instruction] in H;sy_crush H;exists [];reflexivity.
  - intros;cbn [sy_instruction] in H;sy_crush H;exists [];reflexivity.
  - intros;cbn [sy_instruction] in H;sy_crush H;first[exists [];reflexivity|eexists [_];reflexivity].
  - intros;cbn [sy_instruction] in H;sy_crush H;exists [];reflexivity.
  - intros;cbn [sy_instruction] in H;sy_crush H;exists [];reflexivity.
  - intros;cbn [sy_instruction] in H;sy_crush H;exists [];reflexivity.
  - intros;cbn [sy_instruction] in H;sy_crush H;exists [];reflexivity.
  - intros;cbn [sy_instruction] in H;sy_crush H;exists [];reflexivity.
  - intros condition results types yes IHy no IHn state env after local Run;cbn [sy_instruction] in Run.
    destruct (sy_get env condition) as [[[[]|] bits| | | | | | | | | |]|];try discriminate.
    destruct (if bits=?0 then sy_region geo YieldExit types no state env else sy_region geo YieldExit types yes state env) as [[middle values]|] eqn:Branch;[|discriminate].
    destruct (sy_binds geo env results values);cbn [option_map] in Run;[|discriminate];injection Run as <- _.
    destruct (bits=?0);[exact (IHn _ _ _ _ _ _ Branch)|exact (IHy _ _ _ _ _ _ Branch)].
  - intros lower upper step induction arguments initial results types body IHb state env after local Run;cbn [sy_instruction] in Run.
    sy_crush Run;eapply sy_loop_writes;[|eassumption].
    intros state' iv values' after' out Body;cbv beta in Body.
    match type of Body with context [sy_binds ?g ?e ?i ?v]=>destruct (sy_binds g e i v) as [inner|] eqn:B;try rewrite B in Body end;[exact (IHb _ _ _ _ _ _ Body)|discriminate].
  - intros;cbn [sy_instruction] in H;sy_crush H;exists [];reflexivity.
  - intros;cbn [sy_instruction] in H;sy_crush H;exists [];reflexivity.
Qed.

Lemma sy_writes_same : forall (writes middle new first:sy_writes),middle=new++writes -> writes=first++middle -> middle=writes.
Proof.
  intros writes middle new first Middle Final;subst middle;assert (Length:=f_equal (@List.length _) Final).
  rewrite !length_app in Length;destruct new;[reflexivity|cbn in Length;lia].
Qed.
Lemma sy_store_not_same : forall (write:sy_value*sy_value) writes,write::writes<>writes.
Proof. intros write writes Same;assert (Length:=f_equal (@List.length _) Same);cbn in Length;lia. Qed.

(** The straight instructions do not use the fuel or the nested runner. *)
Lemma sy_pure_runner : forall geo table symbolic instruction result,sy_pure geo table symbolic instruction=Some result ->
  forall iw cfg context fuel run other_fuel other_run env memory,
  eval_instruction_in_context iw cfg context fuel run instruction env memory=eval_instruction_in_context iw cfg context other_fuel other_run instruction env memory.
Proof. intros geo table symbolic instruction result Pure;destruct instruction;try discriminate;reflexivity. Qed.

Lemma sy_lookup_bindings_bound : forall env ids values,lookup_bindings env ids=Returned values -> forall id,In id ids -> env id<>None.
Proof.
  intros env ids;induction ids as [|id ids IH];intros values Lookup other Member;[destruct Member|];cbn [lookup_bindings] in Lookup;destruct Member as [<-|Member].
  - destruct (env id);[discriminate|discriminate].
  - destruct (env id);[|discriminate];destruct (lookup_bindings env ids) eqn:Rest;try discriminate;exact (IH _ eq_refl _ Member).
Qed.
Lemma sy_lookup_scalars_bound : forall env ids values,lookup_scalars env ids=Returned values -> forall id,In id ids -> env id<>None.
Proof.
  intros env ids;induction ids as [|id ids IH];intros values Lookup other Member;[destruct Member|];cbn [lookup_scalars] in Lookup;destruct Member as [<-|Member].
  - destruct (env id);[discriminate|discriminate].
  - destruct (env id) as [[]|];try discriminate;destruct (lookup_scalars env ids) eqn:Rest;try discriminate;exact (IH _ eq_refl _ Member).
Qed.
Lemma sy_reads_bound : forall geo table symbolic instruction result,sy_pure geo table symbolic instruction=Some result ->
  forall iw cfg context fuel run env memory outcome,eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned outcome ->
  forall id,In id (sy_reads instruction) -> env id<>None.
Proof.
  intros geo table symbolic instruction result Pure iw cfg context fuel run env memory outcome Eval.
  unfold eval_instruction_in_context in Eval;destruct (check_execution_context iw context) as [[]|r| |r|r];cbn [bind_execution] in Eval;try discriminate.
  destruct instruction as [result' operation operands|result' view indices|view stored indices|result' view dimension|result' source ty|
    result' source offsets sizes steps ty|result' operation operands|operation operands|condition results types yes no|
    lower upper step induction arguments initial results types body|result' operation operands|name];cbn [sy_pure] in Pure;try discriminate;cbn [sy_reads].
  - destruct (lookup_scalars env operands) eqn:Lookup;cbn [bind_execution] in Eval;try discriminate;exact (sy_lookup_scalars_bound _ _ _ Lookup).
  - destruct (lookup_runtime_view env view) eqn:View;cbn [bind_execution] in Eval;try discriminate.
    destruct (lookup_scalars env indices) eqn:Lookup;cbn [bind_execution] in Eval;try discriminate.
    intros id [->|Member];[unfold lookup_runtime_view in View;destruct (env id);discriminate|exact (sy_lookup_scalars_bound _ _ _ Lookup _ Member)].
  - destruct (lookup_runtime_view env view) eqn:View;cbn [bind_execution] in Eval;try discriminate.
    destruct (lookup_scalar env dimension) eqn:Dimension;cbn [bind_execution] in Eval;try discriminate.
    intros id [->|[->|[]]];[unfold lookup_runtime_view in View|unfold lookup_scalar in Dimension];destruct (env id);discriminate.
  - intros id [].
  - destruct (lookup_bindings env operands) eqn:Lookup;cbn [bind_execution] in Eval;try discriminate;exact (sy_lookup_bindings_bound _ _ _ Lookup).
Qed.
Lemma sy_pure_free : forall geo table symbolic instruction next id value,sy_pure geo table symbolic instruction=Some (next,(id,value)) ->
  forall iw cfg context fuel run env memory result,eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned result -> env id=None.
Proof.
  intros geo table symbolic instruction next id value Pure iw cfg context fuel run env memory result Eval.
  assert (Fresh:forall binding,bind_execution (bind_fresh env id binding) (fun next=>Returned (next,memory))=Returned result -> env id=None)
    by (intros binding Bind;unfold bind_fresh in Bind;destruct (env id);[discriminate|reflexivity]).
  unfold eval_instruction_in_context in Eval;destruct (check_execution_context iw context) as [[]|r| |r|r];cbn [bind_execution] in Eval;try discriminate.
  destruct instruction as [result' operation operands|result' view indices|view stored indices|result' view dimension|result' source ty|
    result' source offsets sizes steps ty|result' operation operands|operation operands|condition results types yes no|
    lower upper step induction arguments initial results types body|result' operation operands|name];cbn [sy_pure] in Pure;try discriminate.
  - destruct (sy_gets _ _);[|discriminate];destruct (sy_scalar _ _ _ _) as [[]|];cbn [option_map] in Pure;[|discriminate];injection Pure as _ <- _.
    destruct (lookup_scalars _ _);cbn [bind_execution] in Eval;try discriminate;destruct (eval_scalar _ _ _);cbn [bind_execution] in Eval;try discriminate;exact (Fresh _ Eval).
  - destruct indices as [|index [|]];try discriminate;destruct (sy_get _ view) as [[| | | | | | | | | |]|];try discriminate;destruct (sy_get _ index);[|discriminate].
    destruct (Nat.eqb _ _);[discriminate|];destruct (_&&_);[|discriminate];destruct (sy_node _ _ _) as [[]|];[|discriminate].
    destruct (sy_loaded _ _);cbn [option_map] in Pure;[|discriminate];injection Pure as _ <- _.
    destruct (lookup_runtime_view _ _);cbn [bind_execution] in Eval;try discriminate;destruct (lookup_scalars _ _);cbn [bind_execution] in Eval;try discriminate.
    destruct (eval_runtime_memref_load _ _ _ _ _ _);cbn [bind_execution] in Eval;try discriminate;exact (Fresh _ Eval).
  - destruct (sy_get _ view) as [[| | | | | | | | | |]|];try discriminate;destruct (sy_get _ dimension) as [[[|] | | | | | | | | | |]|];try discriminate.
    destruct (sy_node _ _ _) as [[]|];cbn [option_map] in Pure;[|discriminate];injection Pure as _ <- _.
    destruct (lookup_runtime_view _ _);cbn [bind_execution] in Eval;try discriminate;destruct (lookup_scalar _ _);cbn [bind_execution] in Eval;try discriminate.
    destruct (eval_runtime_memref_dim _ _ _);cbn [bind_execution] in Eval;try discriminate;exact (Fresh _ Eval).
  - destruct operands;[|discriminate];destruct (_||_);[discriminate|].
    assert (Same:id=result') by (destruct (identity_kind operation),(identity_axis operation);try discriminate;injection Pure as _ <- _;reflexivity);subst id.
    destruct context;[discriminate|];cbn [lookup_scalars bind_execution] in Eval.
    destruct (eval_gpu_identity _ _ _ _ _);cbn [bind_execution] in Eval;try discriminate;exact (Fresh _ Eval).
  - destruct (sy_gets _ _);[|discriminate];destruct (sy_floating _ _ _) as [[]|];cbn [option_map] in Pure;[|discriminate];injection Pure as _ <- _.
    destruct (lookup_bindings _ _);cbn [bind_execution] in Eval;try discriminate;destruct (eval_floating_in _ _ _ _);cbn [bind_execution] in Eval;try discriminate;exact (Fresh _ Eval).
Qed.

Section Source.
Variables (cfg:byte_memory_config) (snapshot:byte_memory) (entry:runtime_environment) (atoms:nat->Z) (block group width groups:Z).
Variable source_context:thread_execution_context.
Local Notation owner:=(execution_access_context source_context).
Local Notation means:=(sy_means cfg owner snapshot entry atoms block group width groups).
Local Notation good:=(sy_good cfg owner snapshot entry atoms).
Local Notation placed:=(sy_placed cfg owner snapshot entry atoms block group width groups).
Variable memory:byte_memory.
Variables forbidden output:nat.
Hypothesis checked:check_execution_context Index64 source_context=Returned tt.
Hypothesis agree:forall id,id<>forbidden -> snapshot id=memory id.
Hypothesis global:forall id allocation,memory id=Some allocation -> allocation_domain allocation=GlobalDomain.
Hypothesis apart:forall parameter binding layout,parameter<>output -> entry parameter=Some binding -> runtime_view_layout binding=Some layout ->
  view_allocation layout<>forbidden.

(** Where both have a binding, the symbolic one means the concrete one. *)
Definition sy_agrees table (symbolic:sy_environment) (env:runtime_environment) :=
  forall id value binding,sy_get symbolic id=Some value -> env id=Some binding -> means table value binding.
Lemma sy_agrees_extends : forall first second symbolic env,sy_extends first second -> sy_agrees first symbolic env -> sy_agrees second symbolic env.
Proof. intros first second symbolic env Extends Agrees id value binding Found Here;eapply sy_means_extends;[exact Extends|exact (Agrees _ _ _ Found Here)]. Qed.
Lemma sy_agrees_reads : forall table symbolic env ids,sy_agrees table symbolic env -> (forall id,In id ids -> env id<>None) ->
  sy_reads_related cfg snapshot entry atoms block group width groups source_context table symbolic env ids.
Proof.
  intros table symbolic env ids Agrees Bound id value Member Found;destruct (env id) as [binding|] eqn:Here;[|destruct (Bound _ Member Here)].
  exists binding;split;[reflexivity|exact (Agrees _ _ _ Found Here)].
Qed.
Lemma sy_agrees_bind : forall table symbolic env id value binding local,sy_agrees table symbolic env ->
  bind_fresh env id binding=Returned local -> means table value binding -> sy_agrees table (sy_set symbolic id value) local.
Proof.
  intros table symbolic env id value binding local Agrees Bind Means other found bound Found Here;rewrite sy_get_set in Found.
  unfold bind_fresh in Bind;destruct (env id) eqn:Free;[discriminate|];injection Bind as <-;cbn beta in Here.
  destruct (Nat.eqb_spec other id) as [->|Other];[congruence|exact (Agrees _ _ _ Found Here)].
Qed.
Lemma sy_agrees_known : forall table symbolic env id value binding local,sy_agrees table symbolic env ->
  bind_fresh env id binding=Returned local -> sy_get symbolic id=Some value -> means table value binding -> sy_agrees table symbolic local.
Proof.
  intros table symbolic env id value binding local Agrees Bind Known Means other found bound Found Here.
  unfold bind_fresh in Bind;destruct (env id) eqn:Free;[discriminate|];injection Bind as <-;cbn beta in Here.
  destruct (Nat.eqb_spec other id) as [->|Other];[congruence|exact (Agrees _ _ _ Found Here)].
Qed.
Lemma sy_agrees_binds : forall geo table symbolic env ids values bindings local next,sy_agrees table symbolic env ->
  sy_binds geo symbolic ids values=Some next -> bind_runtime_values env ids bindings=Returned local -> Forall2 (means table) values bindings ->
  sy_agrees table next local.
Proof.
  intros geo table symbolic env ids;revert symbolic env;induction ids as [|id ids IH];intros symbolic env values bindings local next Agrees Binds Bind Means;
    destruct values as [|value values];try discriminate;inversion Means as [|? binding ? rest Head Tail];subst;cbn [sy_binds bind_runtime_values] in *.
  - injection Binds as <-;injection Bind as <-;exact Agrees.
  - destruct (sy_bind geo symbolic id value) as [middle|] eqn:One;[|discriminate].
    destruct (bind_fresh env id binding) as [bound|r| |r|r] eqn:Fresh;cbn [bind_execution] in Bind;try discriminate.
    unfold sy_bind in One;destruct (sy_get symbolic id);[discriminate|];injection One as <-.
    exact (IH _ _ _ _ _ _ (sy_agrees_bind _ _ _ _ _ _ _ Agrees Fresh Head) Binds Bind Tail).
Qed.
Lemma sy_gets_agree : forall table symbolic env ids args bindings,sy_agrees table symbolic env -> sy_gets symbolic ids=Some args ->
  lookup_bindings env ids=Returned bindings -> Forall2 (means table) args bindings.
Proof.
  intros table symbolic env ids;induction ids as [|id ids IH];intros args bindings Agrees Gets Lookup;cbn [sy_gets lookup_bindings] in *.
  - injection Gets as <-;injection Lookup as <-;constructor.
  - destruct (sy_get symbolic id) as [value|] eqn:Value;[|discriminate];destruct (sy_gets symbolic ids) as [rest|] eqn:Rest;[|discriminate].
    destruct (env id) as [binding|] eqn:Here;[|discriminate];destruct (lookup_bindings env ids) as [tail|r| |r|r] eqn:Tail;try discriminate.
    injection Gets as <-;injection Lookup as <-;constructor;[exact (Agrees _ _ _ Value Here)|exact (IH _ _ Agrees eq_refl eq_refl)].
Qed.
Lemma sy_const_scalar : forall table symbolic env id ty bits value,sy_agrees table symbolic env -> sy_get symbolic id=Some (SyConst ty bits) ->
  lookup_scalar env id=Returned value -> value=Bits ty bits.
Proof.
  intros table symbolic env id ty bits value Agrees Found Lookup;unfold lookup_scalar in Lookup;destruct (env id) as [[]|] eqn:Here;try discriminate.
  injection Lookup as ->;destruct (sy_means_const _ _ _ _ _ _ _ _ _ _ _ _ _ (Agrees _ _ _ Found Here)) as [Same _];congruence.
Qed.

Definition sy_region_ok fuel := forall geo expected types region table writes symbolic env next values cvalues final,
  sy_region geo expected types region (table,writes) symbolic=Some ((next,writes),values) ->
  eval_region_in_context fuel Index64 cfg source_context expected types region env memory=Returned (cvalues,final) ->
  placed geo table -> good table -> sy_agrees table symbolic env -> output=geo_output geo -> geo_loads geo=true ->
  final=memory /\ good next /\ sy_extends table next /\ Forall2 (means next) values cvalues.
Definition sy_instruction_ok fuel := forall geo instruction table writes symbolic env next later local final,
  sy_instruction geo instruction (table,writes) symbolic=Some ((next,writes),later) ->
  eval_instruction_in_context Index64 cfg source_context fuel (eval_region_in_context fuel Index64 cfg source_context) instruction env memory=Returned (local,final) ->
  placed geo table -> good table -> sy_agrees table symbolic env -> output=geo_output geo -> geo_loads geo=true ->
  final=memory /\ good next /\ sy_extends table next /\ sy_agrees next later local.

(** A pure step, from its concrete run. *)
Lemma sy_pure_source : forall geo table symbolic env instruction grown id value fuel run local final,
  placed geo table -> good table -> sy_agrees table symbolic env -> output=geo_output geo -> geo_loads geo=true ->
  sy_pure geo table symbolic instruction=Some (grown,(id,value)) ->
  eval_instruction_in_context Index64 cfg source_context fuel run instruction env memory=Returned (local,final) ->
  final=memory /\ env id=None /\ exists binding,bind_fresh env id binding=Returned local /\ good grown /\ sy_extends table grown /\ means grown value binding.
Proof.
  intros geo table symbolic env instruction grown id value fuel run local final Placed Good Agrees Output Loads Pure Eval.
  pose proof (sy_pure_free _ _ _ _ _ _ _ Pure _ _ _ _ _ _ _ _ Eval) as Free.
  destruct (sy_pure_sound _ _ _ _ _ _ _ _ _ source_context memory forbidden output checked agree global apart geo table symbolic env _ grown id value
    Placed Good (sy_agrees_reads _ _ _ _ Agrees (sy_reads_bound _ _ _ _ _ Pure _ _ _ _ _ _ _ _ Eval)) Output Pure Free
    (fun _ fuel' run'=>ex_intro _ _ (eq_trans (sy_pure_runner _ _ _ _ _ Pure _ _ _ fuel' run' fuel _ env memory) Eval))
    (fun Bad=>ltac:(congruence))) as [binding [bound_env [Run [Fresh [Good' [Extends Means]]]]]].
  rewrite (Run fuel run) in Eval;injection Eval as <- <-.
  split;[reflexivity|split;[exact Free|exists binding;auto]].
Qed.

Section Loop.
Variable fuel:nat.
Hypothesis region_ok:sy_region_ok fuel.
Variables (geo:sy_geometry) (symbolic:sy_environment) (env:runtime_environment) (induction:nat) (arguments:list nat) (types:list runtime_type)
  (body:structured_region).
Hypothesis output_is:output=geo_output geo.
Hypothesis loads:geo_loads geo=true.
Definition sy_loop_body state iv values := match sy_binds geo symbolic (induction::arguments) (SyConst Index (normalize_bits Index64 Index iv)::values) with
  | Some local=>sy_region geo YieldExit types body state local | None=>None end.
Definition sy_concrete_body iv carried m :=
  bind_execution (bind_runtime_values env (induction::arguments) (ScalarBinding (make_bits Index64 Index iv)::carried))
    (fun local=>eval_region_in_context fuel Index64 cfg source_context YieldExit types body local m).
Lemma sy_loop_source : forall count loop_fuel table writes iv upper step values cvalues next out cout final,
  sy_loop sy_loop_body count (table,writes) iv upper step values=Some ((next,writes),out) ->
  run_typed_for loop_fuel Index64 (runtime_arguments_check Index64 types) sy_concrete_body iv upper step cvalues memory=Returned (cout,final) ->
  placed geo table -> good table -> sy_agrees table symbolic env -> Forall2 (means table) values cvalues ->
  final=memory /\ good next /\ sy_extends table next /\ Forall2 (means next) out cout.
Proof.
  induction count as [|count IH];intros loop_fuel table writes iv upper step values cvalues next out cout final Loop Run Placed Good Agrees Means;
    cbn [sy_loop] in Loop.
  - destruct (Z.ltb_spec iv upper) as [Below|Above];[discriminate|injection Loop as <- <-].
    rewrite run_typed_for_zero_iterations in Run by exact Above;injection Run as <- <-.
    split;[reflexivity|split;[exact Good|split;[apply sy_extends_refl|exact Means]]].
  - destruct (Z.ltb_spec iv upper) as [Below|Above].
    2:{ injection Loop as <- <-;rewrite run_typed_for_zero_iterations in Run by exact Above;injection Run as <- <-.
        split;[reflexivity|split;[exact Good|split;[apply sy_extends_refl|exact Means]]]. }
    destruct (signed_index_rangeb Index64 (iv+step)) eqn:Range;[|discriminate].
    destruct (sy_loop_body (table,writes) iv values) as [[[middle middle_writes] yielded]|] eqn:Step;[|discriminate].
    pose proof (proj1 (sy_writes_grow geo)) as Grow.
    assert (BodyGrow:forall state iv values after out,sy_loop_body state iv values=Some (after,out) -> exists new,snd after=new++snd state).
    { intros state' iv' values' after' out' Body;unfold sy_loop_body in Body;destruct (sy_binds _ _ _ _);[exact (Grow _ _ _ _ _ _ _ Body)|discriminate]. }
    assert (Same:middle_writes=writes).
    { destruct (BodyGrow _ _ _ _ _ Step) as [new New];destruct (sy_loop_writes _ BodyGrow _ _ _ _ _ _ _ _ Loop) as [later Later].
      exact (sy_writes_same writes middle_writes new later New Later). }
    subst middle_writes.
    destruct loop_fuel as [|loop_fuel];cbn [run_typed_for] in Run;rewrite (proj2 (Z.ltb_lt _ _) Below) in Run;[discriminate|];rewrite Range in Run.
    destruct (sy_concrete_body iv cvalues memory) as [[cyielded middle_memory]|r| |r|r] eqn:Body;cbn [check_typed_region_result bind_execution] in Run;try discriminate.
    destruct (runtime_arguments_check Index64 types cyielded);[|discriminate];cbn [bind_execution] in Run.
    unfold sy_loop_body in Step;destruct (sy_binds geo symbolic (induction::arguments) (SyConst Index (normalize_bits Index64 Index iv)::values)) as [local|] eqn:Binds;[|discriminate].
    unfold sy_concrete_body in Body;destruct (bind_runtime_values _ _ _) as [clocal|r| |r|r] eqn:Bind;cbn [bind_execution] in Body;try discriminate.
    assert (Iv:means table (SyConst Index (normalize_bits Index64 Index iv)) (ScalarBinding (make_bits Index64 Index iv))).
    { apply sy_const_means;apply value_wfb_spec;cbn;apply normalize_bits_range. }
    pose proof (sy_agrees_binds _ _ _ _ _ _ _ _ _ Agrees Binds Bind (Forall2_cons _ _ Iv Means)) as Inner.
    destruct (region_ok _ _ _ _ _ _ _ _ _ _ _ _ Step Body Placed Good Inner output_is loads) as [-> [Good' [Extends Yielded]]].
    destruct (IH _ _ _ _ _ _ _ _ _ _ _ _ Loop Run (sy_placed_extends _ _ _ _ _ _ _ _ _ _ _ _ Extends Placed) Good'
      (sy_agrees_extends _ _ _ _ Extends Agrees) Yielded) as [Final [Good'' [Extends' Out]]].
    split;[exact Final|split;[exact Good''|split;[eapply sy_extends_trans;eassumption|exact Out]]].
Qed.
End Loop.

Lemma sy_instruction_source : forall fuel,sy_region_ok fuel -> sy_instruction_ok fuel.
Proof.
  intros fuel Region geo instruction table writes symbolic env next later local final Step Eval Placed Good Agrees Output Loads.
  assert (Default:forall grown id value,sy_pure geo table symbolic instruction=Some (grown,(id,value)) ->
    option_map (pair (grown,writes)) (sy_bind geo symbolic id value)=Some ((next,writes),later) ->
    final=memory /\ good next /\ sy_extends table next /\ sy_agrees next later local).
  { intros grown id value Pure Bind;destruct (sy_bind geo symbolic id value) as [bound|] eqn:One;cbn [option_map] in Bind;[|discriminate].
    injection Bind as <- <-;unfold sy_bind in One;destruct (sy_get symbolic id);[discriminate|];injection One as <-.
    destruct (sy_pure_source _ _ _ _ _ _ _ _ _ _ _ _ Placed Good Agrees Output Loads Pure Eval) as [-> [_ [binding [Fresh [Good' [Extends Means]]]]]].
    split;[reflexivity|split;[exact Good'|split;[exact Extends|]]].
    exact (sy_agrees_bind _ _ _ _ _ _ _ (sy_agrees_extends _ _ _ _ Extends Agrees) Fresh Means). }
  destruct instruction as [result operation operands|result view indices|view stored indices|result view dimension|result source ty|
    result source offsets sizes steps ty|result operation operands|operation operands|condition results types yes no|
    lower upper step induction arguments initial results types body|result operation operands|name].
  all:try (cbn [sy_instruction fst snd] in Step;destruct (sy_pure geo table symbolic _) as [[grown [id value]]|] eqn:Pure;[|discriminate];
    first [exact (Default _ _ _ Pure Step)|exact (Default _ _ _ eq_refl Step)]).
  - (* store *)
    cbn [sy_instruction] in Step;destruct indices as [|index [|]].
    + cbn [sy_pure] in Step;discriminate.
    + sy_crush Step;exfalso;eapply sy_store_not_same;eassumption.
    + cbn [sy_pure] in Step;discriminate.
  - (* if *)
    cbn [sy_instruction] in Step.
    destruct (sy_get symbolic condition) as [[[[]|] bits| | | | | | | | | |]|] eqn:Condition;try discriminate.
    destruct (if bits=?0 then sy_region geo YieldExit types no (table,writes) symbolic else sy_region geo YieldExit types yes (table,writes) symbolic)
      as [[[middle middle_writes] values]|] eqn:Branch;[|discriminate].
    destruct (sy_binds geo symbolic results values) as [bound|] eqn:Binds;cbn [option_map] in Step;[|discriminate];injection Step as -> -> <-.
    unfold eval_instruction_in_context in Eval;rewrite checked in Eval;cbn [bind_execution] in Eval.
    destruct (lookup_scalar env condition) as [cv|r| |r|r] eqn:Cv;cbn [bind_execution] in Eval;try discriminate.
    rewrite (sy_const_scalar _ _ _ _ _ _ _ Agrees Condition Cv) in Eval.
    unfold bind_instruction_results,eval_runtime_if,eval_typed_if in Eval.
    destruct (scalar_arguments_check _ _ _);[|discriminate].
    destruct (bits=?0);
    (match type of Eval with context [check_typed_region_result _ ?run]=>destruct run as [[cvalues branch_memory]|r| |r|r] eqn:Concrete end;
      cbn [check_typed_region_result bind_execution] in Eval;try discriminate;
    destruct (runtime_arguments_check Index64 types cvalues);[|discriminate];cbn [bind_execution] in Eval;
    destruct (bind_runtime_values env results cvalues) as [clocal|r| |r|r] eqn:Bind;cbn [bind_execution] in Eval;try discriminate;injection Eval as <- <-;
    destruct (Region _ _ _ _ _ _ _ _ _ _ _ _ Branch Concrete Placed Good Agrees Output Loads) as [-> [Good' [Extends Values]]];
    split;[reflexivity|split;[exact Good'|split;[exact Extends|]]];
    exact (sy_agrees_binds _ _ _ _ _ _ _ _ _ (sy_agrees_extends _ _ _ _ Extends Agrees) Binds Bind Values)).
  - (* for *)
    cbn [sy_instruction] in Step.
    destruct (sy_get symbolic lower) as [[[|] lo| | | | | | | | | |]|] eqn:Lower;try discriminate.
    destruct (sy_get symbolic upper) as [[[|] hi| | | | | | | | | |]|] eqn:Upper;try discriminate.
    destruct (sy_get symbolic step) as [[[|] delta| | | | | | | | | |]|] eqn:Delta;try discriminate.
    destruct (sy_gets symbolic initial) as [values|] eqn:Initial;try discriminate.
    destruct (_&&_) eqn:Checks;[|discriminate].
    destruct (sy_loop _ _ _ _ _ _ _) as [[[middle middle_writes] out]|] eqn:Loop;[|discriminate].
    destruct (sy_binds geo symbolic results out) as [bound|] eqn:Binds;cbn [option_map] in Step;[|discriminate];injection Step as -> -> <-.
    unfold eval_instruction_in_context in Eval;rewrite checked in Eval;cbn [bind_execution] in Eval.
    destruct (lookup_scalar env lower) as [clo|r| |r|r] eqn:CLower;cbn [bind_execution] in Eval;try discriminate.
    destruct (lookup_scalar env upper) as [chi|r| |r|r] eqn:CUpper;cbn [bind_execution] in Eval;try discriminate.
    destruct (lookup_scalar env step) as [cdelta|r| |r|r] eqn:CDelta;cbn [bind_execution] in Eval;try discriminate.
    destruct (lookup_bindings env initial) as [cvalues|r| |r|r] eqn:Lookup;cbn [bind_execution] in Eval;try discriminate.
    rewrite (sy_const_scalar _ _ _ _ _ _ _ Agrees Lower CLower),(sy_const_scalar _ _ _ _ _ _ _ Agrees Upper CUpper),
      (sy_const_scalar _ _ _ _ _ _ _ Agrees Delta CDelta) in Eval.
    pose proof (sy_gets_agree _ _ _ _ _ _ Agrees Initial Lookup) as Means.
    unfold bind_instruction_results,eval_runtime_for,eval_typed_for in Eval.
    do 3 (match type of Eval with context [if ?c then _ else _]=>destruct c;[|discriminate Eval] end).
    destruct (run_typed_for _ _ _ _ _ _ _ _ _) as [[cout loop_memory]|r| |r|r] eqn:Run;cbn [bind_execution] in Eval;try discriminate.
    destruct (bind_runtime_values env results cout) as [clocal|r| |r|r] eqn:Bind;cbn [bind_execution] in Eval;try discriminate;injection Eval as <- <-.
    destruct (sy_loop_source fuel Region geo symbolic env induction arguments types body Output Loads _ _ _ _ _ _ _ _ _ _ _ _ _ Loop Run Placed Good Agrees Means)
      as [-> [Good' [Extends Out]]].
    split;[reflexivity|split;[exact Good'|split;[exact Extends|]]].
    exact (sy_agrees_binds _ _ _ _ _ _ _ _ _ (sy_agrees_extends _ _ _ _ Extends Agrees) Binds Bind Out).
Qed.

Theorem sy_region_source : forall fuel,sy_region_ok fuel.
Proof.
  induction fuel as [|fuel IH];intros geo expected types region table writes symbolic env next values cvalues final Step Eval Placed Good Agrees Output Loads;
    cbn [eval_region_in_context] in Eval;rewrite checked in Eval;cbn [bind_execution] in Eval;[discriminate|].
  destruct region as [kind ids|instruction rest];cbn [sy_region] in Step.
  - destruct (exit_eqb kind expected);[|discriminate].
    destruct (sy_gets symbolic ids) as [found|] eqn:Gets;[|discriminate];destruct (_&&_);[|discriminate];injection Step as <- <-.
    destruct (lookup_bindings env ids) as [bindings|r| |r|r] eqn:Lookup;cbn [check_runtime_region_result check_typed_region_result bind_execution] in Eval;try discriminate.
    destruct (runtime_arguments_check Index64 types bindings);[|discriminate];injection Eval as <- <-.
    split;[reflexivity|split;[exact Good|split;[apply sy_extends_refl|exact (sy_gets_agree _ _ _ _ _ _ Agrees Gets Lookup)]]].
  - destruct (sy_instruction geo instruction (table,writes) symbolic) as [[[middle middle_writes] local]|] eqn:First;[|discriminate].
    assert (Same:middle_writes=writes).
    { destruct (proj2 (sy_writes_grow geo) _ _ _ _ _ First) as [new New];destruct (proj1 (sy_writes_grow geo) _ _ _ _ _ _ _ Step) as [later Later].
      exact (sy_writes_same writes middle_writes new later New Later). }
    subst middle_writes.
    destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[clocal middle_memory]|r| |r|r] eqn:Concrete;cbn [bind_execution] in Eval;try discriminate.
    destruct (sy_instruction_source fuel IH _ _ _ _ _ _ _ _ _ _ First Concrete Placed Good Agrees Output Loads) as [-> [Good' [Extends Later]]].
    destruct (IH _ _ _ _ _ _ _ _ _ _ _ _ Step Eval (sy_placed_extends _ _ _ _ _ _ _ _ _ _ _ _ Extends Placed) Good' Later Output Loads) as [Final [Good'' [Extends' Values]]].
    split;[exact Final|split;[exact Good''|split;[eapply sy_extends_trans;eassumption|exact Values]]].
Qed.
End Source.
