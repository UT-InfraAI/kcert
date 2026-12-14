(** * One straight instruction of the symbolic checker is one concrete step
    [sy_pure_sound]: if [sy_pure] binds a value, the concrete instruction
    returns, does not touch memory, and binds a value that the symbolic one
    means. A load or a dimension that adds a node needs the concrete step to
    return; a lookup needs nothing. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat FSets.FMapPositive Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ScalarTotality ExecutionOutcome RuntimeTypes RuntimeBinding RuntimeMemory FloatingOps
  FloatingBits FloatingBitcast FloatingTransportTotality FloatingArithmeticTotality StaticTypes Structured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory TypedStorage Memref LaunchContext ThreadStep.
From Kcert.Analyses Require Import warpsymbolic.SymbolicTable warpsymbolic.SymbolicRun warpsymbolic.SymbolicMeaning warpsymbolic.SymbolicScalar
  warpexchange.CodeTransport.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(** ** Keys of names *)
Lemma sy_pos_fuel_zero : forall fuel,sy_pos_fuel fuel 0=1%positive.
Proof. intros [|fuel];reflexivity. Qed.
Lemma sy_pos_fuel_inj : forall first second a b,(a<=first)%nat -> (b<=second)%nat -> sy_pos_fuel first a=sy_pos_fuel second b -> a=b.
Proof.
  induction first as [|first IH];intros second a b A B Same.
  - assert (a=0%nat) by lia;subst a;cbn [sy_pos_fuel] in Same;destruct second as [|second];[lia|].
    cbn [sy_pos_fuel] in Same;destruct (Nat.eqb_spec b 0);[lia|];destruct (Nat.eqb (b mod 2) 0);discriminate.
  - destruct second as [|second].
    + assert (b=0%nat) by lia;subst b;cbn [sy_pos_fuel] in Same;destruct (Nat.eqb_spec a 0);[lia|];destruct (Nat.eqb (a mod 2) 0);discriminate.
    + cbn [sy_pos_fuel] in Same;destruct (Nat.eqb_spec a 0) as [Za|Za],(Nat.eqb_spec b 0) as [Zb|Zb];[lia| | |].
      * destruct (Nat.eqb (b mod 2) 0);discriminate.
      * destruct (Nat.eqb (a mod 2) 0);discriminate.
      * pose proof (Nat.div_mod a 2 ltac:(lia)) as SplitA;pose proof (Nat.div_mod b 2 ltac:(lia)) as SplitB.
        pose proof (Nat.mod_upper_bound a 2 ltac:(lia));pose proof (Nat.mod_upper_bound b 2 ltac:(lia)).
        assert (HalfA:(a/2<=first)%nat) by (apply Nat.lt_succ_r;apply Nat.lt_le_trans with a;[apply Nat.div_lt;lia|exact A]).
        assert (HalfB:(b/2<=second)%nat) by (apply Nat.lt_succ_r;apply Nat.lt_le_trans with b;[apply Nat.div_lt;lia|exact B]).
        destruct (Nat.eqb_spec (a mod 2) 0) as [Ea|Ea],(Nat.eqb_spec (b mod 2) 0) as [Eb|Eb];try discriminate;injection Same as Same;
          pose proof (IH _ _ _ HalfA HalfB Same);lia.
Qed.
Lemma sy_pos_inj : forall a b,sy_pos a=sy_pos b -> a=b.
Proof. intros a b Same;exact (sy_pos_fuel_inj a b a b (Nat.le_refl _) (Nat.le_refl _) Same). Qed.
Lemma sy_get_set : forall env id value other,sy_get (sy_set env id value) other=if Nat.eqb other id then Some value else sy_get env other.
Proof.
  intros env id value other;unfold sy_get,sy_set;destruct (Nat.eqb_spec other id) as [->|Other];[apply PositiveMap.gss|].
  rewrite PositiveMap.gso;[reflexivity|intros Same;apply Other,sy_pos_inj,Same].
Qed.

Section Step.
Variables (cfg:byte_memory_config) (snapshot:byte_memory) (entry:runtime_environment) (atoms:nat->Z) (block group width groups:Z).
(** The source context: its owner reads [snapshot]. *)
Variable source_context:thread_execution_context.
Local Notation owner:=(execution_access_context source_context).
Local Notation means:=(sy_means cfg owner snapshot entry atoms block group width groups).
Local Notation denote:=(sy_denote cfg owner snapshot entry atoms).
Local Notation good:=(sy_good cfg owner snapshot entry atoms).

(** ** Environments: every symbolic name has a concrete binding that it means *)
Definition sy_related table (symbolic:sy_environment) (env:runtime_environment) :=
  forall id value,sy_get symbolic id=Some value -> exists binding,env id=Some binding /\ means table value binding.
Lemma sy_related_extends : forall first second symbolic env,sy_extends first second -> sy_related first symbolic env -> sy_related second symbolic env.
Proof.
  intros first second symbolic env Extends Related id value Found;destruct (Related _ _ Found) as [binding [Here Means]].
  exists binding;split;[exact Here|eapply sy_means_extends;eassumption].
Qed.
Lemma sy_related_bind : forall table symbolic env id value binding local next,sy_related table symbolic env ->
  bind_fresh env id binding=Returned local -> means table value binding -> sy_bind next symbolic id value=Some (sy_set symbolic id value) ->
  sy_related table (sy_set symbolic id value) local.
Proof.
  intros table symbolic env id value binding local next Related Bind Means _ other found Found;rewrite sy_get_set in Found.
  unfold bind_fresh in Bind;destruct (env id) eqn:Free;[discriminate|];injection Bind as <-.
  cbn beta;destruct (Nat.eqb_spec other id) as [->|Other];[injection Found as <-;exists binding;auto|].
  exact (Related _ _ Found).
Qed.

Lemma sy_gets_related : forall table symbolic env ids args,sy_related table symbolic env -> sy_gets symbolic ids=Some args ->
  exists bindings,lookup_bindings env ids=Returned bindings /\ Forall2 (means table) args bindings.
Proof.
  intros table symbolic env ids;induction ids as [|id ids IH];intros args Related Gets;cbn [sy_gets] in Gets.
  - injection Gets as <-;exists [];split;[reflexivity|constructor].
  - destruct (sy_get symbolic id) as [value|] eqn:Value;[|discriminate];destruct (sy_gets symbolic ids) as [rest|] eqn:Rest;[|discriminate].
    injection Gets as <-;destruct (Related _ _ Value) as [binding [Here Means]];destruct (IH _ Related eq_refl) as [bindings [Lookup All]].
    exists (binding::bindings);split;[cbn [lookup_bindings];rewrite Here,Lookup;reflexivity|constructor;assumption].
Qed.
Definition sy_reads_related table (symbolic:sy_environment) (env:runtime_environment) ids :=
  forall id value,In id ids -> sy_get symbolic id=Some value -> exists binding,env id=Some binding /\ means table value binding.
Lemma sy_related_reads : forall table symbolic env ids,sy_related table symbolic env -> sy_reads_related table symbolic env ids.
Proof. intros table symbolic env ids Related id value _ Found;exact (Related _ _ Found). Qed.
Lemma sy_gets_reads : forall table symbolic env ids args,sy_reads_related table symbolic env ids -> sy_gets symbolic ids=Some args ->
  exists bindings,lookup_bindings env ids=Returned bindings /\ Forall2 (means table) args bindings.
Proof.
  intros table symbolic env ids;induction ids as [|id ids IH];intros args Related Gets;cbn [sy_gets] in Gets.
  - injection Gets as <-;exists [];split;[reflexivity|constructor].
  - destruct (sy_get symbolic id) as [value|] eqn:Value;[|discriminate];destruct (sy_gets symbolic ids) as [rest|] eqn:Rest;[|discriminate].
    injection Gets as <-;destruct (Related _ _ (or_introl eq_refl) Value) as [binding [Here Means]].
    destruct (IH _ (fun id' value' Member=>Related id' value' (or_intror Member)) eq_refl) as [bindings [Lookup All]].
    exists (binding::bindings);split;[cbn [lookup_bindings];rewrite Here,Lookup;reflexivity|constructor;assumption].
Qed.
Definition sy_reads instruction := match instruction with
  | ScalarInstruction _ _ operands | FloatingInstruction _ _ operands=>operands
  | LoadInstruction _ view indices=>view::indices
  | DimInstruction _ view dimension=>[view;dimension]
  | _=>[] end.
Lemma sy_lookup_scalars : forall env ids values,lookup_bindings env ids=Returned (map ScalarBinding values) -> lookup_scalars env ids=Returned values.
Proof.
  intros env ids;induction ids as [|id ids IH];intros values Lookup;cbn [lookup_bindings lookup_scalars] in *.
  - injection Lookup as Same;destruct values;[reflexivity|discriminate].
  - destruct (env id) as [binding|];[|discriminate];destruct (lookup_bindings env ids) as [rest|r| |r|r] eqn:Rest;try discriminate.
    injection Lookup as Same;destruct values as [|value values];[discriminate|];injection Same as -> Tail;subst rest.
    rewrite (IH _ eq_refl);reflexivity.
Qed.

(** ** Loads and dimensions read only the snapshot, outside the output *)
Variable context:thread_execution_context.
Variable memory:byte_memory.
Variable forbidden:nat.
Variable output:nat.
Hypothesis checked:check_execution_context Index64 context=Returned tt.
Hypothesis agree:forall id,id<>forbidden -> snapshot id=memory id.
Hypothesis global:forall id allocation,memory id=Some allocation -> allocation_domain allocation=GlobalDomain.
Hypothesis apart:forall parameter binding layout,parameter<>output -> entry parameter=Some binding -> runtime_view_layout binding=Some layout ->
  view_allocation layout<>forbidden.

Lemma sy_view_means : forall table parameter element binding,means table (SyView parameter element) binding ->
  entry parameter=Some binding /\ sy_element element binding /\ runtime_view_layout binding<>None /\
  forall env id,env id=Some binding -> lookup_runtime_view env id=Returned binding.
Proof.
  intros table parameter element binding [Raw Element];cbn [sy_raw] in Raw;split;[exact Raw|split;[exact Element|]].
  destruct binding;cbn [sy_element] in Element;try contradiction;split;try discriminate;intros env id Found;unfold lookup_runtime_view;rewrite Found;reflexivity.
Qed.
Lemma sy_load_snapshot : forall parameter binding args,parameter<>output -> entry parameter=Some binding -> runtime_view_layout binding<>None ->
  eval_runtime_memref_load Index64 cfg owner snapshot binding args=eval_runtime_memref_load Index64 cfg (execution_access_context context) memory binding args.
Proof.
  intros parameter binding args Other Entry Layout;destruct (runtime_view_layout binding) as [layout|] eqn:Found;[|contradiction].
  exact (ct_load_context cfg source_context context snapshot memory forbidden agree global binding args layout Found (apart _ _ _ Other Entry Found)).
Qed.
Lemma sy_memref_load_bits : forall ctx m d args value,eval_memref_load Index64 cfg ctx m d args=Returned value ->
  exists bits,value=Bits (storage_type (view_element d)) bits /\ value_wfb Index64 value=true.
Proof.
  intros ctx m d args value Load;unfold eval_memref_load in Load.
  destruct (admit_descriptor _ _ _ _) as [[]|r| |r|r];cbn [bind_execution] in Load;try discriminate.
  destruct (resolve_memref_access _ _ _) as [offset|r| |r|r];cbn [bind_execution] in Load;try discriminate.
  pose proof (eval_byte_load_safe _ _ _ _ _ _ _ _ Load) as [_ [_ [_ [_ [_ [_ [_ [_ Wf]]]]]]]].
  unfold eval_byte_load in Load;destruct (m (view_allocation d));[|discriminate].
  destruct (allocation_validb _ _);[|discriminate];destruct (byte_access_check _ _ _ _ _ _);[|discriminate].
  destruct (read_bytes _ _ _);cbn [bind_execution] in Load;try discriminate;injection Load as <-.
  eexists;split;[reflexivity|apply value_wfb_spec;exact Wf].
Qed.
Lemma sy_loaded_means : forall next node element binding parameter args loaded value,
  entry parameter=Some binding -> sy_element element binding ->
  eval_runtime_memref_load Index64 cfg owner snapshot binding args=Returned loaded -> sy_loaded node element=Some value ->
  (exists tree,PositiveMap.find node (sy_trees next)=Some tree /\ denote tree=Some loaded) -> means next value loaded.
Proof.
  intros next node element binding parameter args loaded value _ Element Load Loaded [tree [Found Denote]].
  destruct binding as [|descriptor| |format descriptor];cbn [sy_element] in Element;try contradiction;subst element.
  - rewrite runtime_integer_load_compatibility in Load;destruct (eval_memref_load _ _ _ _ _ _) as [scalar|r| |r|r] eqn:Scalar;
      cbn [bind_execution] in Load;try discriminate;injection Load as <-.
    destruct (sy_memref_load_bits _ _ _ _ _ Scalar) as [bits [-> Wf]].
    destruct (storage_type (view_element descriptor)) as [w|] eqn:Ty;cbn [sy_loaded] in Loaded;[|discriminate];injection Loaded as <-.
    split;[cbn [sy_raw sy_tree_of];rewrite Found;exact Denote|cbn [sy_type defined_runtime_value];split;[reflexivity|apply value_wfb_spec;exact Wf]].
  - destruct (runtime_floating_load_bits _ _ _ _ _ _ _ _ Load) as [raw [-> [Valid _]]].
    cbn [sy_loaded] in Loaded;injection Loaded as <-.
    split;[cbn [sy_raw sy_tree_of];rewrite Found;exact Denote|cbn [sy_type defined_runtime_value];split;[reflexivity|exact Valid]].
Qed.

(** ** Identities of a native thread *)
Inductive sy_thread geo : Prop := SyThreadAt : forall limits launch,
  context=PhysicalContext limits launch -> launch_index_width limits=Index64 -> check_launch_context limits launch=Returned tt ->
  gpu_identity_value launch GpuBlockId AxisX=block -> gpu_identity_value launch GpuThreadId AxisX=group*width+geo_lane geo ->
  0<=geo_lane geo<width -> 0<=block<modulus /\ 0<=group*width+geo_lane geo<modulus -> sy_thread geo.

(** ** The step *)
Theorem sy_pure_sound : forall geo table symbolic env instruction next id value,
  sy_placed cfg owner snapshot entry atoms block group width groups geo table -> good table -> sy_reads_related table symbolic env (sy_reads instruction) ->
  output=geo_output geo -> sy_pure geo table symbolic instruction=Some (next,(id,value)) -> env id=None ->
  (geo_loads geo=true -> forall fuel run,exists result,eval_instruction_in_context Index64 cfg context fuel run instruction env memory=Returned result) ->
  (geo_loads geo=false -> sy_thread geo) ->
  exists binding local,(forall fuel run,eval_instruction_in_context Index64 cfg context fuel run instruction env memory=Returned (local,memory)) /\
    bind_fresh env id binding=Returned local /\ good next /\ sy_extends table next /\ means next value binding.
Proof.
  intros geo table symbolic env instruction next id value Placed Good Related Output Pure Free Returns Thread.
  assert (Fresh:forall binding,bind_fresh env id binding=Returned (fun other=>if Nat.eqb other id then Some binding else env other))
    by (intros binding;unfold bind_fresh;rewrite Free;reflexivity).
  destruct instruction as [result operation operands|result view indices|view stored indices|result view dimension|result source ty|
    result source offsets sizes steps ty|result operation operands|operation operands|condition results types yes no|
    lower upper step induction arguments initial results types body|result operation operands|name];cbn [sy_pure] in Pure;try discriminate;
    cbn [sy_reads] in Related.
  - (* scalar *)
    destruct (sy_gets symbolic operands) as [args|] eqn:Args;[|discriminate].
    destruct (sy_scalar geo table operation args) as [[grown scalar]|] eqn:Scalar;cbn [option_map] in Pure;[|discriminate];injection Pure as <- <- <-.
    destruct (sy_gets_reads _ _ _ _ _ Related Args) as [bindings [Lookup Means]].
    destruct (sy_scalar_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Placed Good Means Scalar) as [values [scalar' [-> [Eval [Good' [Extends Result]]]]]].
    exists (ScalarBinding scalar'),(fun other=>if Nat.eqb other result then Some (ScalarBinding scalar') else env other).
    split;[|split;[apply Fresh|auto]].
    intros fuel run;unfold eval_instruction_in_context;rewrite checked;cbn [bind_execution].
    rewrite (sy_lookup_scalars _ _ _ Lookup);cbn [bind_execution];rewrite Eval;cbn [bind_execution];rewrite Fresh;reflexivity.
  - (* load *)
    destruct indices as [|index [|]];try discriminate.
    destruct (sy_get symbolic view) as [[| | | | |parameter element| | | | |]|] eqn:View;try discriminate.
    destruct (sy_get symbolic index) as [place|] eqn:Place;[|discriminate].
    destruct (Nat.eqb_spec parameter (geo_output geo)) as [_|Other];[discriminate|].
    destruct (runtime_type_eqb (sy_type place) (ScalarType Index) && sy_plainb place) eqn:Typed;[|discriminate].
    apply Bool.andb_true_iff in Typed as [Typed Plain].
    destruct (sy_node (geo_loads geo) table (DefLoad parameter place)) as [[grown node]|] eqn:Node;[|discriminate].
    destruct (sy_loaded node element) as [loaded_value|] eqn:Loaded;cbn [option_map] in Pure;[|discriminate];injection Pure as <- <- <-.
    destruct (Related _ _ (or_introl eq_refl) View) as [descriptor [HereView MeansView]].
    destruct (sy_view_means _ _ _ _ MeansView) as [Entry [Element [Layout Lookup]]].
    destruct (Related _ _ (or_intror (or_introl eq_refl)) Place) as [index_binding [HereIndex MeansIndex]].
    pose proof (sy_means_typed _ _ _ _ _ _ _ _ _ _ _ _ _ MeansIndex Typed ltac:(destruct place;try exact I;discriminate)) as Defined.
    destruct index_binding as [[ty bits|ty]| | |];cbn [defined_runtime_value] in Defined;try contradiction;destruct Defined as [-> Wf].
    destruct (sy_means_tree _ _ _ _ _ _ _ _ _ _ _ _ MeansIndex Plain) as [index_tree [IndexTree IndexDenote]].
    assert (Snapshot:=sy_load_snapshot _ _ [Bits Index bits] ltac:(rewrite Output;exact Other) Entry Layout).
    assert (Args:lookup_scalars env [index]=Returned [Bits Index bits]) by (cbn [lookup_scalars];rewrite HereIndex;reflexivity).
    assert (Exists:exists loaded,eval_runtime_memref_load Index64 cfg owner snapshot descriptor [Bits Index bits]=Returned loaded /\
      exists tree,sy_definition_tree table (DefLoad parameter place)=Some tree /\ PositiveMap.find node (sy_trees grown)=Some tree /\
        denote tree=Some loaded /\ good grown /\ sy_extends table grown).
    { assert (Tree:sy_definition_tree table (DefLoad parameter place)=Some (TreeLoad parameter index_tree))
        by (cbn [sy_definition_tree];rewrite IndexTree;reflexivity).
      assert (Denote:forall loaded,eval_runtime_memref_load Index64 cfg owner snapshot descriptor [Bits Index bits]=Returned loaded ->
        denote (TreeLoad parameter index_tree)=Some loaded) by (intros loaded Load;cbn [sy_denote];rewrite Entry,IndexDenote,Load;reflexivity).
      destruct (geo_loads geo) eqn:Loads.
      - destruct (Returns eq_refl 0%nat no_nested_runner) as [[local final] Step].
        unfold eval_instruction_in_context in Step;rewrite checked in Step;cbn [bind_execution] in Step.
        rewrite (Lookup _ _ HereView),Args in Step;cbn [bind_execution] in Step;rewrite <-Snapshot in Step.
        destruct (eval_runtime_memref_load _ _ _ _ _ _) as [loaded|r| |r|r] eqn:Load;cbn [bind_execution] in Step;try discriminate.
        assert (Defined:true=true -> forall tree,sy_definition_tree table (DefLoad parameter place)=Some tree -> exists binding,denote tree=Some binding)
          by (intros _ tree Same;rewrite Tree in Same;injection Same as <-;exists loaded;exact (Denote _ eq_refl)).
        destruct (sy_node_sound _ _ _ _ _ _ _ _ _ _ Good Node Defined) as [Good' [Extends [tree [binding [Same [Found Value]]]]]].
        rewrite Tree in Same;injection Same as <-;rewrite (Denote _ eq_refl) in Value;injection Value as <-.
        exists loaded;split;[reflexivity|exists (TreeLoad parameter index_tree);auto].
      - destruct (sy_node_sound _ _ _ _ _ _ _ _ _ _ Good Node (fun Bad=>ltac:(discriminate))) as [Good' [Extends [tree [binding [Same [Found Value]]]]]].
        rewrite Tree in Same;injection Same as <-;cbn [sy_denote] in Value;rewrite Entry,IndexDenote in Value.
        exists binding;split;[unfold sy_returned in Value;destruct (eval_runtime_memref_load _ _ _ _ _ _);try discriminate;injection Value as ->;reflexivity|].
        exists (TreeLoad parameter index_tree);split;[exact Tree|split;[exact Found|split;[|auto]]].
        cbn [sy_denote];rewrite Entry,IndexDenote;exact Value. }
    destruct Exists as [loaded [Load [tree [_ [Found [Denote [Good' Extends]]]]]]].
    exists loaded,(fun other=>if Nat.eqb other result then Some loaded else env other);split;[|split;[apply Fresh|split;[exact Good'|split;[exact Extends|]]]].
    + intros fuel run;unfold eval_instruction_in_context;rewrite checked;cbn [bind_execution].
      rewrite (Lookup _ _ HereView),Args;cbn [bind_execution];rewrite <-Snapshot,Load;cbn [bind_execution];rewrite Fresh;reflexivity.
    + exact (sy_loaded_means grown node element descriptor parameter _ loaded loaded_value Entry Element Load Loaded
        (ex_intro _ tree (conj Found Denote))).
  - (* dimension *)
    destruct (sy_get symbolic view) as [[| | | | |parameter element| | | | |]|] eqn:View;try discriminate.
    destruct (sy_get symbolic dimension) as [[[w|] bits| | | | | | | | | |]|] eqn:Dimension;try discriminate.
    destruct (sy_node (geo_loads geo) table (DefDim parameter bits)) as [[grown node]|] eqn:Node;cbn [option_map] in Pure;[|discriminate].
    injection Pure as <- <- <-.
    destruct (Related _ _ (or_introl eq_refl) View) as [descriptor [HereView MeansView]].
    destruct (sy_view_means _ _ _ _ MeansView) as [Entry [Element [Layout Lookup]]].
    destruct (Related _ _ (or_intror (or_introl eq_refl)) Dimension) as [dimension_binding [HereDimension MeansDimension]].
    destruct (sy_means_const _ _ _ _ _ _ _ _ _ _ _ _ _ MeansDimension) as [-> Wf].
    assert (Scalar:lookup_scalar env dimension=Returned (Bits Index bits)) by (unfold lookup_scalar;rewrite HereDimension;reflexivity).
    assert (Tree:sy_definition_tree table (DefDim parameter bits)=Some (TreeDim parameter bits)) by reflexivity.
    assert (Exists:exists extent,eval_runtime_memref_dim Index64 descriptor (Bits Index bits)=Returned extent /\
      PositiveMap.find node (sy_trees grown)=Some (TreeDim parameter bits) /\ good grown /\ sy_extends table grown).
    { destruct (geo_loads geo) eqn:Loads.
      - destruct (Returns eq_refl 0%nat no_nested_runner) as [[local final] Step].
        unfold eval_instruction_in_context in Step;rewrite checked in Step;cbn [bind_execution] in Step.
        rewrite (Lookup _ _ HereView),Scalar in Step;cbn [bind_execution] in Step.
        destruct (eval_runtime_memref_dim _ _ _) as [extent|r| |r|r] eqn:Dim;cbn [bind_execution] in Step;try discriminate.
        assert (Denote:denote (TreeDim parameter bits)=Some (ScalarBinding extent)) by (cbn [sy_denote];rewrite Entry,Dim;reflexivity).
        assert (Defined:true=true -> forall tree,sy_definition_tree table (DefDim parameter bits)=Some tree -> exists binding,denote tree=Some binding)
          by (intros _ tree Same;rewrite Tree in Same;injection Same as <-;eexists;exact Denote).
        destruct (sy_node_sound _ _ _ _ _ _ _ _ _ _ Good Node Defined) as [Good' [Extends [tree [binding [Same [Found Value]]]]]].
        rewrite Tree in Same;injection Same as <-;exists extent;auto.
      - destruct (sy_node_sound _ _ _ _ _ _ _ _ _ _ Good Node (fun Bad=>ltac:(discriminate))) as [Good' [Extends [tree [binding [Same [Found Value]]]]]].
        rewrite Tree in Same;injection Same as <-;cbn [sy_denote] in Value;rewrite Entry in Value.
        destruct (eval_runtime_memref_dim _ _ _) as [extent|r| |r|r] eqn:Dim;cbn [sy_returned option_map] in Value;try discriminate.
        exists extent;auto. }
    destruct Exists as [extent [Dim [Found [Good' Extends]]]].
    assert (Extent:exists v,extent=Bits Index (v mod modulus)).
    { unfold eval_runtime_memref_dim in Dim;destruct (runtime_view_check descriptor);[|discriminate].
      destruct (runtime_view_layout descriptor) as [layout|];[|discriminate];unfold eval_memref_dim in Dim.
      destruct (descriptor_shape_check _ _);[|discriminate];destruct (value_wfb _ _);[|discriminate].
      destruct (_&&_);[|discriminate];destruct (nth_error _ _) as [size|];[|discriminate];injection Dim as <-;exists size;reflexivity. }
    destruct Extent as [v ->].
    exists (ScalarBinding (Bits Index (v mod modulus))),(fun other=>if Nat.eqb other result then Some (ScalarBinding (Bits Index (v mod modulus))) else env other).
    split;[|split;[apply Fresh|split;[exact Good'|split;[exact Extends|]]]].
    + intros fuel run;unfold eval_instruction_in_context;rewrite checked;cbn [bind_execution].
      rewrite (Lookup _ _ HereView),Scalar;cbn [bind_execution];rewrite Dim;cbn [bind_execution];rewrite Fresh;reflexivity.
    + change (SyIndex node 0) with (sy_shift node 0).
      assert (Same:Bits Index (v mod modulus)=Bits Index ((v mod modulus+0) mod modulus)) by (rewrite Z.add_0_r,Z.mod_mod by lia;reflexivity).
      rewrite Same;apply (sy_shift_means _ _ _ _ _ _ _ _ _ grown node (TreeDim parameter bits) (v mod modulus) 0 Found).
      cbn [sy_denote];rewrite Entry,Dim;reflexivity.
  - (* identity *)
    destruct operands;[|discriminate].
    destruct (geo_loads geo || negb (identity_declaration_check operation)) eqn:Allowed;[discriminate|].
    apply Bool.orb_false_iff in Allowed as [Loads Declared];apply Bool.negb_false_iff in Declared.
    destruct (Thread Loads) as [limits launch Context Width Launch Block X Lane Range].
    assert (Identity:forall kind axis,identity_kind operation=kind -> identity_axis operation=axis ->
      eval_gpu_identity Index64 limits launch operation []=Returned (Bits Index (gpu_identity_value launch kind axis))).
    { intros kind axis Kind Axis;unfold eval_gpu_identity;rewrite Declared,Width;cbn [andb index_width_eqb];rewrite Launch,Kind,Axis;reflexivity. }
    destruct (identity_kind operation) eqn:Kind,(identity_axis operation) eqn:Axis;try discriminate;injection Pure as <- <- <-;[|].
    all:assert (Step:forall scalar,eval_gpu_identity Index64 limits launch operation []=Returned scalar -> forall fuel run,
      eval_instruction_in_context Index64 cfg context fuel run (GpuIdentityInstruction result operation []) env memory=
        Returned ((fun other=>if Nat.eqb other result then Some (ScalarBinding scalar) else env other),memory))
      by (intros scalar Eval fuel run;unfold eval_instruction_in_context;rewrite checked;cbn [bind_execution];rewrite Context;cbn [lookup_scalars bind_execution];
        rewrite Eval;cbn [bind_execution];rewrite Fresh;reflexivity).
    all:swap 1 2.
    + exists (ScalarBinding (Bits Index block)),(fun other=>if Nat.eqb other result then Some (ScalarBinding (Bits Index block)) else env other).
      split;[intros;apply Step;rewrite <-Block;exact (Identity _ _ eq_refl eq_refl)|split;[apply Fresh|split;[exact Good|split;[apply sy_extends_refl|]]]].
      split;[reflexivity|cbn [sy_type defined_runtime_value];split;[reflexivity|cbn;change (scalar_modulus Index64 Index) with modulus;lia]].
    + exists (ScalarBinding (Bits Index (group*width+geo_lane geo))),
        (fun other=>if Nat.eqb other result then Some (ScalarBinding (Bits Index (group*width+geo_lane geo))) else env other).
      split;[intros;apply Step;rewrite <-X;exact (Identity _ _ eq_refl eq_refl)|split;[apply Fresh|split;[exact Good|split;[apply sy_extends_refl|]]]].
      split;[reflexivity|split;[exact Lane|cbn [sy_type defined_runtime_value];split;[reflexivity|cbn;change (scalar_modulus Index64 Index) with modulus;lia]]].
  - (* floating *)
    destruct (sy_gets symbolic operands) as [args|] eqn:Args;[|discriminate].
    destruct (sy_floating table operation args) as [[grown floating]|] eqn:Floating;cbn [option_map] in Pure;[|discriminate];injection Pure as <- <- <-.
    destruct (sy_gets_reads _ _ _ _ _ Related Args) as [bindings [Lookup Means]].
    destruct (sy_floating_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Good Means Floating) as [floating' [Eval [Good' [Extends Result]]]].
    exists floating',(fun other=>if Nat.eqb other result then Some floating' else env other).
    split;[|split;[apply Fresh|auto]].
    intros fuel run;unfold eval_instruction_in_context;rewrite checked;cbn [bind_execution].
    rewrite Lookup;cbn [bind_execution];rewrite Eval;cbn [bind_execution];rewrite Fresh;reflexivity.
Qed.
End Step.
