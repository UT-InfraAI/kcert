(** * A native lane runs as its symbolic run says
    [sy_native_region]: if [sy_region] runs a region of one lane, the concrete
    thread runs it as thread steps. Its values mean the symbolic ones, it reads
    outside the output, and it writes exactly the symbolic writes, in order. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat FSets.FMapPositive Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeTypes RuntimeBinding RuntimeMemory FloatingOps
  Structured StructuredIR RuntimeStructured StaticStructured StaticTypes FloatingTransportTotality.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace MemoryEquivalence AddressBinding OperationalReplay.
From Kcert.Analyses Require Import phases.PhaseRun phases.SegmentRun
  warpsymbolic.SymbolicTable warpsymbolic.SymbolicRun warpsymbolic.SymbolicMeaning warpsymbolic.SymbolicScalar
  warpsymbolic.SymbolicStep warpsymbolic.SymbolicSource warpsymbolic.SymbolicNest warpsymbolic.SymbolicCells.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(** The size of a region, for induction over nested regions. *)
Fixpoint sy_rsize region := match region with
  | RegionEnd _ _=>1%nat
  | RegionDo instruction next=>(sy_isize instruction+sy_rsize next)%nat end
with sy_isize instruction := match instruction with
  | IfInstruction _ _ _ yes no=>S (sy_rsize yes+sy_rsize no)
  | ForInstruction _ _ _ _ _ _ _ _ body=>S (sy_rsize body)
  | _=>1%nat end.
Lemma sy_rsize_pos : forall region,(1<=sy_rsize region)%nat.
Proof. intros [kind ids|instruction next];cbn;[lia|destruct instruction;cbn;lia]. Qed.

Definition sy_is_write event := match event_mode event with WriteAccess=>true | ReadAccess=>false end.
(** Native memory: the snapshot outside the output, with the snapshot's headers. *)
Definition sy_native_ok snapshot forbidden memory := sy_memory_ok snapshot forbidden memory /\ memory_headers_equal snapshot memory.

Section Thread.
Variables (cfg:byte_memory_config) (snapshot:byte_memory) (entry:runtime_environment) (atoms:nat->Z) (block group width groups:Z).
Variable source_context:thread_execution_context.
Local Notation owner:=(execution_access_context source_context).
Local Notation means:=(sy_means cfg owner snapshot entry atoms block group width groups).
Local Notation good:=(sy_good cfg owner snapshot entry atoms).
Local Notation placed:=(sy_placed cfg owner snapshot entry atoms block group width groups).
Variable context:thread_execution_context.
Local Notation native:=(execution_access_context context).
Variables (forbidden output:nat) (target:runtime_binding).
Hypothesis checked:check_execution_context Index64 context=Returned tt.
Hypothesis apart:forall parameter binding layout,parameter<>output -> entry parameter=Some binding -> runtime_view_layout binding=Some layout ->
  view_allocation layout<>forbidden.
Hypothesis output_entry:entry output=Some target.
Hypothesis output_layout:forall layout,runtime_view_layout target=Some layout -> view_allocation layout=forbidden.

(** Every symbolic name has a concrete binding it means, and the concrete names are symbolic names. *)
Definition sy_exact table symbolic env := sy_related cfg snapshot entry atoms block group width groups source_context table symbolic env /\
  forall id,env id<>None -> sy_get symbolic id<>None.
(** The events: reads outside the output, and the writes. *)
Definition sy_events steps writes := filter sy_is_write (run_events steps)=writes /\
  Forall (fun event=>sy_is_write event=true \/ (event_mode event=ReadAccess /\ event_allocation event<>forbidden)) (run_events steps).
(** Stores of the native thread into the output, in order, with their events. *)
Inductive sy_nwrites : byte_memory -> list (Z*runtime_binding) -> list byte_access_event -> byte_memory -> Prop :=
  | SyNWritesNil : forall memory,sy_nwrites memory [] [] memory
  | SyNWritesCons : forall memory place stored middle event writes events final,
    traced_runtime_memref_store Index64 cfg native memory target [Bits Index place] stored=Returned (middle,event) ->
    sy_nwrites middle writes events final -> sy_nwrites memory ((place,stored)::writes) (event::events) final.
Lemma sy_nwrites_app : forall first writes events middle more others final,sy_nwrites first writes events middle -> sy_nwrites middle more others final ->
  sy_nwrites first (writes++more) (events++others) final.
Proof.
  intros first writes events middle more others final Writes;revert more others final;
    induction Writes as [memory|memory place stored next event writes events last Store Rest IH];intros more others final Later;
    [exact Later|cbn [app];econstructor;[exact Store|exact (IH _ _ _ Later)]].
Qed.
Lemma sy_events_app : forall first second a b,sy_events first a -> sy_events second b -> sy_events (first++second) (a++b).
Proof.
  intros first second a b [A ReadsA] [B ReadsB];unfold sy_events;rewrite run_events_app,filter_app,A,B;split;[reflexivity|apply Forall_app;auto].
Qed.
Lemma sy_events_nil : sy_events [] [].
Proof. split;[reflexivity|constructor]. Qed.
Lemma sy_events_none : forall steps writes,sy_events steps writes -> sy_events (None::steps) writes.
Proof. intros steps writes Events;exact Events. Qed.

(** ** A pure instruction is one thread step that reads outside the output *)
Lemma sy_pure_primitive : forall geo table symbolic instruction result,sy_pure geo table symbolic instruction=Some result ->
  primitive_instruction instruction=true.
Proof.
  intros geo table symbolic instruction result Pure;destruct instruction;cbn [sy_pure] in Pure;try discriminate;reflexivity.
Qed.

Lemma sy_pure_native : forall geo table symbolic env instruction grown id value memory expected types rest,
  placed geo table -> good table -> sy_exact table symbolic env -> output=geo_output geo -> geo_loads geo=false -> sy_thread block group width context geo ->
  sy_memory_ok snapshot forbidden memory -> sy_pure geo table symbolic instruction=Some (grown,(id,value)) -> sy_get symbolic id=None ->
  exists binding local observation,segment_run Index64 cfg context expected types (RegionDo instruction rest) env memory [observation] rest local memory /\
    bind_fresh env id binding=Returned local /\ good grown /\ sy_extends table grown /\ means grown value binding /\
    sy_events [observation] [].
Proof.
  intros geo table symbolic env instruction grown id value memory expected types rest Placed Good [Related Names] Output Loads Thread [Agree Global] Pure Fresh.
  assert (Free:env id=None) by (destruct (env id) eqn:Here;[exfalso;apply (Names id);[rewrite Here;discriminate|exact Fresh]|reflexivity]).
  destruct (sy_pure_sound cfg snapshot entry atoms block group width groups source_context context memory forbidden output checked Agree Global apart
    geo table symbolic env instruction grown id value Placed Good (sy_related_reads _ _ _ _ _ _ _ _ _ _ _ _ _ Related) Output Pure Free
    (fun Bad=>ltac:(congruence)) (fun _=>Thread)) as [binding [local [Run [Bind [Good' [Extends Means]]]]]].
  assert (Access:exists observation,(forall continuation,thread_access Index64 cfg context (ThreadRunning expected types (RegionDo instruction rest) env continuation) memory=
    Returned observation) /\ sy_events [observation] []).
  { destruct instruction as [result operation operands|result view indices|view stored indices|result view dimension|result source ty|
      result source offsets sizes steps ty|result operation operands|operation operands|condition results ts yes no|
      lower upper step induction arguments initial results ts body|result operation operands|name];cbn [sy_pure] in Pure;try discriminate;
      try (exists None;split;[reflexivity|exact sy_events_nil]).
    pose proof (Run 0%nat no_nested_runner) as Load;unfold eval_instruction_in_context in Load;rewrite checked in Load;cbn [bind_execution] in Load.
    destruct (lookup_runtime_view env view) as [d|r| |r|r] eqn:View;cbn [bind_execution] in Load;try discriminate.
    destruct (lookup_scalars env indices) as [args|r| |r|r] eqn:Args;cbn [bind_execution] in Load;try discriminate.
    unfold eval_runtime_memref_load,erase_access in Load.
    destruct (traced_runtime_memref_load Index64 cfg native memory d args) as [[loaded event]|r| |r|r] eqn:Traced;cbn [bind_execution] in Load;try discriminate.
    exists (Some event);split;[intros continuation;cbn [thread_access];rewrite View;cbn [bind_execution];rewrite Args;cbn [bind_execution];rewrite Traced;reflexivity|].
    destruct indices as [|index [|]];try discriminate.
    destruct (sy_get symbolic view) as [[| | | | |parameter element| | | | |]|] eqn:ViewFound;try discriminate.
    destruct (sy_get symbolic index);[|discriminate];destruct (Nat.eqb_spec parameter (geo_output geo)) as [_|Other];[discriminate|].
    destruct (Related _ _ ViewFound) as [b [Here [Raw _]]];cbn [sy_raw] in Raw.
    unfold lookup_runtime_view in View;rewrite Here in View.
    unfold traced_runtime_memref_load in Traced;destruct (runtime_view_check d);[|discriminate].
    destruct (runtime_view_layout d) as [layout|] eqn:Layout;[|discriminate].
    destruct (traced_memref_load _ _ _ _ _ _) as [[container e]|r| |r|r] eqn:Inner;cbn [bind_execution] in Traced;try discriminate.
    destruct (runtime_load_value _ _);cbn [bind_execution] in Traced;try discriminate;injection Traced as _ <-.
    destruct (traced_memref_load_faithful _ _ _ _ _ _ _ _ Inner) as [_ [[Mode _] [_ [Allocation _]]]].
    assert (Same:b=d) by (destruct b;try discriminate;injection View as <-;reflexivity);subst b.
    split;[cbn;unfold sy_is_write;rewrite Mode;reflexivity|].
    constructor;[right;split;[exact Mode|rewrite Allocation;exact (apart _ _ _ ltac:(rewrite Output;exact Other) Raw Layout)]|constructor]. }
  destruct Access as [observation [Access Events]].
  exists binding,local,observation;split;[|split;[exact Bind|split;[exact Good'|split;[exact Extends|split;[exact Means|exact Events]]]]].
  exact (segment_primitive Index64 cfg context expected types instruction rest env memory local memory observation
    (sy_pure_primitive _ _ _ _ _ Pure) checked (Run 0%nat no_nested_runner) Access).
Qed.

(** ** Environments *)
Lemma sy_exact_extends : forall first second symbolic env,sy_extends first second -> sy_exact first symbolic env -> sy_exact second symbolic env.
Proof. intros first second symbolic env Extends [Related Names];split;[exact (sy_related_extends _ _ _ _ _ _ _ _ _ _ _ _ _ Extends Related)|exact Names]. Qed.
Lemma sy_bind_exact : forall geo table symbolic env id value binding next,sy_bind geo symbolic id value=Some next -> means table value binding ->
  sy_exact table symbolic env -> exists local,bind_fresh env id binding=Returned local /\ sy_exact table next local.
Proof.
  intros geo table symbolic env id value binding next Bind Means [Related Names];unfold sy_bind in Bind.
  destruct (sy_get symbolic id) eqn:Bound;[discriminate|];injection Bind as <-.
  assert (Free:env id=None) by (destruct (env id) eqn:Here;[exfalso;apply (Names id);[rewrite Here;discriminate|exact Bound]|reflexivity]).
  unfold bind_fresh;rewrite Free;eexists;split;[reflexivity|split].
  - intros other v Found;rewrite sy_get_set in Found;destruct (Nat.eqb other id);[injection Found as <-;exists binding;split;[reflexivity|exact Means]|exact (Related _ _ Found)].
  - intros other Here;rewrite sy_get_set;destruct (Nat.eqb other id);[discriminate|exact (Names _ Here)].
Qed.
Lemma sy_binds_exact : forall geo table ids symbolic env values bindings next,sy_binds geo symbolic ids values=Some next -> Forall2 (means table) values bindings ->
  sy_exact table symbolic env -> exists local,bind_runtime_values env ids bindings=Returned local /\ sy_exact table next local.
Proof.
  intros geo table ids;induction ids as [|id ids IH];intros symbolic env values bindings next Binds Means Exact;
    destruct Means as [|value binding values bindings Head Tail];cbn [sy_binds] in Binds;try discriminate.
  - injection Binds as <-;exists env;split;[reflexivity|exact Exact].
  - destruct (sy_bind geo symbolic id value) as [middle|] eqn:One;[|discriminate].
    destruct (sy_bind_exact _ _ _ _ _ _ _ _ One Head Exact) as [local [Fresh Exact']].
    destruct (IH _ _ _ _ _ Binds Tail Exact') as [final [Rest Exact'']].
    exists final;split;[cbn [bind_runtime_values];rewrite Fresh;exact Rest|exact Exact''].
Qed.
Lemma sy_gets_exact : forall table symbolic env ids values,sy_exact table symbolic env -> sy_gets symbolic ids=Some values ->
  exists bindings,lookup_bindings env ids=Returned bindings /\ Forall2 (means table) values bindings.
Proof. intros table symbolic env ids values [Related _] Gets;exact (sy_gets_related _ _ _ _ _ _ _ _ _ _ _ _ _ _ Related Gets). Qed.
Lemma sy_typed_check : forall table types values bindings,sy_typed types values=true -> Forall2 (means table) values bindings ->
  runtime_arguments_check Index64 types bindings=true.
Proof.
  intros table types values bindings Typed Means;pose proof (sy_typed_defined _ _ _ _ _ _ _ _ _ _ _ _ _ Typed Means) as Defined.
  clear Typed Means;induction Defined as [|ty binding types bindings Head Tail IH];[reflexivity|].
  cbn [runtime_arguments_check];rewrite (defined_runtime_value_checked _ _ _ Head),IH;reflexivity.
Qed.

(** ** Concrete writes that the symbolic writes mean *)
Definition sy_cwrites table (writes:sy_writes) (cwrites:list (Z*runtime_binding)) :=
  Forall2 (fun w c=>means table (fst w) (ScalarBinding (Bits Index (fst c))) /\ means table (snd w) (snd c)) writes cwrites.
Lemma sy_cwrites_extends : forall first second writes cwrites,sy_extends first second -> sy_cwrites first writes cwrites -> sy_cwrites second writes cwrites.
Proof.
  intros first second writes cwrites Extends Writes;unfold sy_cwrites in *;eapply Forall2_impl;[|exact Writes].
  intros w c [P V];split;eapply sy_means_extends;eassumption.
Qed.
Lemma sy_cwrites_app : forall table a b ca cb,sy_cwrites table a ca -> sy_cwrites table b cb -> sy_cwrites table (a++b) (ca++cb).
Proof. intros;apply Forall2_app;assumption. Qed.
Lemma sy_events_tail : forall steps writes,sy_events steps writes -> sy_events (steps++[None]) writes.
Proof. intros steps writes Events;rewrite <-(app_nil_r writes);apply sy_events_app;[exact Events|split;[reflexivity|cbn;constructor]]. Qed.

(** ** A store writes one output cell *)
Variable allowed:sy_value*sy_value -> Prop.
Variable last:sy_table.
Hypothesis storable:forall table place stored p v memory,sy_extends table last -> allowed (place,stored) -> means table place (ScalarBinding (Bits Index p)) -> means table stored v ->
  sy_native_ok snapshot forbidden memory -> exists next,eval_runtime_memref_store Index64 cfg native memory target [Bits Index p] v=Returned next.

Lemma sy_plain_typed : forall table value binding ty,means table value binding -> sy_plainb value=true -> runtime_type_eqb (sy_type value) ty=true ->
  defined_runtime_value Index64 ty binding.
Proof. intros table value binding ty Means Plain Same;apply (sy_means_typed _ _ _ _ _ _ _ _ _ _ _ _ _ Means Same);destruct value;try discriminate;exact I. Qed.

Lemma sy_store_native : forall geo table writes symbolic env view value index after later memory expected types rest,
  sy_instruction geo (StoreInstruction view value [index]) (table,writes) symbolic=Some (after,later) ->
  sy_exact table symbolic env -> output=geo_output geo -> sy_native_ok snapshot forbidden memory ->
  (forall place stored,after=(table,(place,stored)::writes) -> sy_extends table last /\ allowed (place,stored)) ->
  exists place stored p v event final,after=(table,(place,stored)::writes) /\ later=symbolic /\
    means table place (ScalarBinding (Bits Index p)) /\ means table stored v /\
    segment_run Index64 cfg context expected types (RegionDo (StoreInstruction view value [index]) rest) env memory [Some event] rest env final /\
    sy_nwrites memory [(p,v)] [event] final /\ sy_events [Some event] [event] /\ sy_native_ok snapshot forbidden final.
Proof.
  intros geo table writes symbolic env view value index after later memory expected types rest Step [Related Names] Output Memory Allowed.
  cbn [sy_instruction] in Step.
  destruct (sy_get symbolic view) as [[| | | | |parameter element| | | | |]|] eqn:ViewFound;try discriminate.
  destruct (sy_get symbolic value) as [stored|] eqn:StoredFound;[|discriminate].
  destruct (sy_get symbolic index) as [place|] eqn:PlaceFound;[|discriminate].
  destruct (_&&_) eqn:Checks;[|discriminate];injection Step as <- <-.
  repeat rewrite Bool.andb_true_iff in Checks;destruct Checks as [[[[IsOutput Element] PlainStored] PlainPlace] PlaceType].
  apply Nat.eqb_eq in IsOutput;subst parameter;rewrite <-Output in ViewFound.
  destruct (Related _ _ ViewFound) as [b [ViewHere [Raw ElementOk]]];cbn [sy_raw] in Raw;rewrite output_entry in Raw;injection Raw as <-.
  destruct (Related _ _ StoredFound) as [v [StoredHere StoredMeans]].
  destruct (Related _ _ PlaceFound) as [bp [PlaceHere PlaceMeans]].
  pose proof (sy_plain_typed _ _ _ _ PlaceMeans PlainPlace PlaceType) as PlaceDefined.
  destruct bp as [[ty p|ty]| | |];cbn [defined_runtime_value] in PlaceDefined;try contradiction;destruct PlaceDefined as [-> PRange].
  cbn [value_well_formed] in PRange;change (scalar_modulus Index64 Index) with modulus in PRange.
  destruct (Allowed _ _ eq_refl) as [Last Allowed'];destruct (storable _ _ _ _ _ _ Last Allowed' PlaceMeans StoredMeans Memory) as [final Store].
  pose proof Store as Erased;unfold eval_runtime_memref_store,erase_access in Erased.
  destruct (traced_runtime_memref_store Index64 cfg native memory target [Bits Index p] v) as [[final' event]|r| |r|r] eqn:Traced;
    cbn [bind_execution] in Erased;try discriminate;injection Erased as ->.
  assert (View:lookup_runtime_view env view=Returned target).
  { unfold lookup_runtime_view;rewrite ViewHere;destruct target;cbn [sy_element] in ElementOk;try contradiction;reflexivity. }
  assert (Stored:lookup_binding env value=Returned v).
  { pose proof (sy_plain_typed _ _ _ _ StoredMeans PlainStored Element) as Defined.
    unfold lookup_binding;rewrite StoredHere;destruct element;destruct v;cbn [defined_runtime_value] in Defined;try contradiction;reflexivity. }
  assert (Places:lookup_scalars env [index]=Returned [Bits Index p]) by (cbn [lookup_scalars];rewrite PlaceHere;reflexivity).
  assert (Faithful:sy_is_write event=true /\ True).
  { unfold traced_runtime_memref_store in Traced;destruct (runtime_view_check target);[|discriminate].
    destruct (runtime_view_layout target) as [layout|];[|discriminate].
    destruct (runtime_store_value _ _) as [scalar|r| |r|r];cbn [bind_execution] in Traced;try discriminate.
    destruct (traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Traced) as [_ [[Mode _] _]].
    split;[unfold sy_is_write;rewrite Mode;reflexivity|exact I]. }
  exists place,stored,p,v,event,final;split;[reflexivity|split;[reflexivity|split;[exact PlaceMeans|split;[exact StoredMeans|]]]].
  split.
  - apply segment_primitive with (observation:=Some event);[reflexivity|exact checked| |].
    + unfold eval_instruction_in_context;rewrite checked;cbn [bind_execution];rewrite View;cbn [bind_execution];rewrite Stored;cbn [bind_execution].
      rewrite Places;cbn [bind_execution];rewrite Store;reflexivity.
    + intros continuation;cbn [thread_access];rewrite View;cbn [bind_execution];rewrite Stored;cbn [bind_execution];rewrite Places;cbn [bind_execution].
      rewrite Traced;reflexivity.
  - split;[econstructor;[exact Traced|constructor]|].
    split;[split;[cbn;rewrite (proj1 Faithful);reflexivity|constructor;[left;exact (proj1 Faithful)|constructor]]|].
    split;[exact (sy_store_memory _ _ _ _ _ _ _ _ _ _ Store output_layout (proj1 Memory))|].
    pose proof (traced_runtime_memref_store_replay _ _ _ _ _ _ _ _ _ _ Traced (fun id=>eq_refl)) as Replay;rewrite Traced in Replay;injection Replay as Final.
    eapply memory_headers_equal_trans';[exact (proj2 Memory)|].
    pose proof (write_event_headers memory event) as Headers;unfold write_event in Headers;unfold sy_is_write in Faithful.
    destruct (event_mode event);[discriminate (proj1 Faithful)|rewrite Final;exact Headers].
Qed.

(** ** Regions, instructions and loops *)
Lemma sy_new_nil : forall (new writes:sy_writes),writes=new++writes -> new=[].
Proof. intros new writes Same;assert (Length:=f_equal (@List.length _) Same);rewrite length_app in Length;destruct new;[reflexivity|cbn in Length;lia]. Qed.
Lemma sy_new_split : forall (new first second writes:sy_writes),new++writes=second++first++writes -> new=second++first.
Proof. intros new first second writes Same;rewrite app_assoc in Same;exact (app_inv_tail _ _ _ Same). Qed.
Lemma sy_isize_pos : forall instruction,(1<=sy_isize instruction)%nat.
Proof. intros instruction;destruct instruction;cbn;lia. Qed.
Lemma sy_const_lookup : forall table symbolic env id ty bits,sy_exact table symbolic env -> sy_get symbolic id=Some (SyConst ty bits) ->
  lookup_scalar env id=Returned (Bits ty bits) /\ value_wfb Index64 (Bits ty bits)=true.
Proof.
  intros table symbolic env id ty bits [Related _] Found;destruct (Related _ _ Found) as [b [Here Means]].
  destruct (sy_means_const _ _ _ _ _ _ _ _ _ _ _ _ _ Means) as [-> Wf];unfold lookup_scalar;rewrite Here;split;[reflexivity|exact Wf].
Qed.

Definition sy_native_region_ok n := forall geo expected types region table writes symbolic env memory next new values,
  (sy_rsize region<=n)%nat ->
  sy_region geo expected types region (table,writes) symbolic=Some ((next,new++writes),values) -> sy_extends next last ->
  placed geo table -> good table -> sy_exact table symbolic env -> output=geo_output geo -> geo_loads geo=false -> sy_thread block group width context geo ->
  sy_native_ok snapshot forbidden memory -> Forall allowed new ->
  exists steps ids local final cvalues cwrites events,segment_run Index64 cfg context expected types region env memory steps (RegionEnd expected ids) local final /\
    lookup_bindings local ids=Returned cvalues /\ runtime_arguments_check Index64 types cvalues=true /\ Forall2 (means next) values cvalues /\
    good next /\ sy_extends table next /\ sy_cwrites next (rev new) cwrites /\ sy_nwrites memory cwrites events final /\ sy_events steps events /\
    sy_native_ok snapshot forbidden final.
Definition sy_native_instruction_ok n := forall geo instruction rest expected types table writes symbolic env memory next new later,
  (sy_isize instruction<=n)%nat ->
  sy_instruction geo instruction (table,writes) symbolic=Some ((next,new++writes),later) -> sy_extends next last ->
  placed geo table -> good table -> sy_exact table symbolic env -> output=geo_output geo -> geo_loads geo=false -> sy_thread block group width context geo ->
  sy_native_ok snapshot forbidden memory -> Forall allowed new ->
  exists steps local final cwrites events,segment_run Index64 cfg context expected types (RegionDo instruction rest) env memory steps rest local final /\
    sy_exact next later local /\ good next /\ sy_extends table next /\ sy_cwrites next (rev new) cwrites /\ sy_nwrites memory cwrites events final /\
    sy_events steps events /\ sy_native_ok snapshot forbidden final.

Definition sy_lane_body geo symbolic induction arguments types body (state:sy_state) iv values :=
  match sy_binds geo symbolic (induction::arguments) (SyConst Index (normalize_bits Index64 Index iv)::values) with
  | Some local=>sy_region geo YieldExit types body state local | None=>None end.

Section Loop.
Variable n:nat.
Hypothesis region_ok:sy_native_region_ok n.
Variables (geo:sy_geometry) (symbolic:sy_environment) (env:runtime_environment) (induction:nat) (arguments:list nat) (types:list runtime_type)
  (body:structured_region) (parent:region_resume) (upper step:Z).
Hypothesis small:(sy_rsize body<=n)%nat.
Hypothesis parent_env:resume_environment parent=env.
Hypothesis output_is:output=geo_output geo.
Hypothesis loads:geo_loads geo=false.
Hypothesis thread:sy_thread block group width context geo.
Lemma sy_loop_native : forall count table writes iv values cvalues memory next new out,
  sy_loop (sy_lane_body geo symbolic induction arguments types body) count (table,writes) iv upper step values=Some ((next,new++writes),out) ->
  sy_extends next last -> placed geo table -> good table -> sy_exact table symbolic env -> Forall2 (means table) values cvalues -> runtime_arguments_check Index64 types cvalues=true ->
  sy_native_ok snapshot forbidden memory -> Forall allowed new ->
  exists steps cout final cwrites events,loop_iterations Index64 cfg context parent induction arguments types body upper step iv cvalues memory steps cout final /\
    Forall2 (means next) out cout /\ good next /\ sy_extends table next /\ sy_cwrites next (rev new) cwrites /\ sy_nwrites memory cwrites events final /\
    sy_events steps events /\ sy_native_ok snapshot forbidden final.
Proof.
  assert (Exit:forall table writes iv values cvalues memory next new out,upper<=iv -> Some ((table,writes),values)=Some ((next,new++writes),out) ->
    good table -> Forall2 (means table) values cvalues -> runtime_arguments_check Index64 types cvalues=true -> sy_native_ok snapshot forbidden memory ->
    exists steps cout final cwrites events,loop_iterations Index64 cfg context parent induction arguments types body upper step iv cvalues memory steps cout final /\
    Forall2 (means next) out cout /\ good next /\ sy_extends table next /\ sy_cwrites next (rev new) cwrites /\ sy_nwrites memory cwrites events final /\
    sy_events steps events /\ sy_native_ok snapshot forbidden final).
  { intros table writes iv values cvalues memory next new out Above Same Good Means Typed Memory;injection Same as <- Writes <-.
    rewrite (sy_new_nil _ _ Writes);exists [],cvalues,memory,[],[].
    split;[exact (LoopExit _ _ _ _ _ _ _ _ _ _ _ _ _ Above Typed)|].
    split;[exact Means|split;[exact Good|split;[apply sy_extends_refl|split;[constructor|split;[constructor|split;[exact sy_events_nil|exact Memory]]]]]]. }
  induction count as [|count IH];intros table writes iv values cvalues memory next new out Loop Last Placed Good Exact Means Typed Memory Allowed;
    cbn [sy_loop] in Loop.
  - destruct (Z.ltb_spec iv upper) as [Below|Above];[discriminate|exact (Exit _ _ _ _ _ _ _ _ _ Above Loop Good Means Typed Memory)].
  - destruct (Z.ltb_spec iv upper) as [Below|Above];[|exact (Exit _ _ _ _ _ _ _ _ _ Above Loop Good Means Typed Memory)].
    destruct (signed_index_rangeb Index64 (iv+step)) eqn:Range;[|discriminate].
    destruct (sy_lane_body geo symbolic induction arguments types body (table,writes) iv values) as [[[middle middle_writes] yielded]|] eqn:Step;[|discriminate].
    assert (BodyGrow:forall state iv values after out,sy_lane_body geo symbolic induction arguments types body state iv values=Some (after,out) ->
      exists new,snd after=new++snd state).
    { intros state' iv' values' after' out' Body;unfold sy_lane_body in Body;destruct (sy_binds _ _ _ _);[exact (proj1 (sy_writes_grow geo) _ _ _ _ _ _ _ Body)|discriminate]. }
    destruct (BodyGrow _ _ _ _ _ Step) as [first First];cbn [snd] in First;subst middle_writes.
    destruct (sy_loop_writes _ BodyGrow _ _ _ _ _ _ _ _ Loop) as [second Second];cbn [snd] in Second.
    assert (BodyExt:forall state iv values after out,sy_lane_body geo symbolic induction arguments types body state iv values=Some (after,out) ->
      sy_extends (fst state) (fst after))
      by (intros state' iv' values' after' out' Body;unfold sy_lane_body in Body;destruct (sy_binds _ _ _ _);[exact (proj1 (sy_tables_grow geo) _ _ _ _ _ _ _ Body)|discriminate]).
    pose proof (sy_extends_trans _ _ _ (sy_loop_extends _ BodyExt _ _ _ _ _ _ _ _ Loop) Last) as MidLast;cbn [fst] in MidLast.
    rewrite Second in Loop;rewrite (sy_new_split _ _ _ _ Second) in Allowed|-*;apply Forall_app in Allowed;destruct Allowed as [AllowedSecond AllowedFirst].
    unfold sy_lane_body in Step;destruct (sy_binds geo symbolic (induction::arguments) (SyConst Index (normalize_bits Index64 Index iv)::values)) as [local|] eqn:Binds;[|discriminate].
    assert (Iv:means table (SyConst Index (normalize_bits Index64 Index iv)) (ScalarBinding (make_bits Index64 Index iv))).
    { apply sy_const_means;apply value_wfb_spec;cbn;apply normalize_bits_range. }
    destruct (sy_binds_exact _ _ _ _ _ _ _ _ Binds (Forall2_cons _ _ Iv Means) Exact) as [clocal [Bind Inner]].
    destruct (region_ok _ _ _ _ _ _ _ _ _ _ _ _ small Step MidLast Placed Good Inner output_is loads thread Memory AllowedFirst)
      as [steps [ids [body_env [middle_memory [cyielded [cwrites [events [Run [Lookup [Yielded [YMeans [Good' [Extends [CW [NW [Events Memory']]]]]]]]]]]]]]]].
    destruct (IH _ _ _ _ _ _ _ _ _ Loop Last (sy_placed_extends _ _ _ _ _ _ _ _ _ _ _ _ Extends Placed) Good' (sy_exact_extends _ _ _ _ Extends Exact)
      YMeans Yielded Memory' AllowedSecond)
      as [rest [cout [final [cwrites' [events' [Later [Out [Good'' [Extends' [CW' [NW' [Events' Memory'']]]]]]]]]]]].
    exists (steps++None::rest),cout,final,(cwrites++cwrites'),(events++events').
    split;[eapply LoopIteration;[exact Below|exact Typed|exact Range|rewrite parent_env;exact Bind|exact Run|exact Lookup|exact Yielded|exact Later]|].
    split;[exact Out|split;[exact Good''|split;[eapply sy_extends_trans;eassumption|]]].
    split;[rewrite rev_app_distr;apply sy_cwrites_app;[exact (sy_cwrites_extends _ _ _ _ Extends' CW)|exact CW']|].
    split;[exact (sy_nwrites_app _ _ _ _ _ _ _ NW NW')|split;[exact (sy_events_app _ _ _ _ Events (sy_events_none _ _ Events'))|exact Memory'']].
Qed.
End Loop.

Lemma sy_instruction_native : forall n,sy_native_region_ok n -> sy_native_instruction_ok (S n).
Proof.
  intros n Region geo instruction rest expected types table writes symbolic env memory next new later Size Step Last Placed Good Exact Output Loads Thread Memory Allowed.
  assert (Default:forall grown id value,sy_pure geo table symbolic instruction=Some (grown,(id,value)) ->
    option_map (pair (grown,writes)) (sy_bind geo symbolic id value)=Some ((next,new++writes),later) ->
    exists steps local final cwrites events,segment_run Index64 cfg context expected types (RegionDo instruction rest) env memory steps rest local final /\
    sy_exact next later local /\ good next /\ sy_extends table next /\ sy_cwrites next (rev new) cwrites /\ sy_nwrites memory cwrites events final /\
    sy_events steps events /\ sy_native_ok snapshot forbidden final).
  { intros grown id value Pure Bind;destruct (sy_bind geo symbolic id value) as [bound|] eqn:One;cbn [option_map] in Bind;[|discriminate].
    injection Bind as <- Writes <-;rewrite (sy_new_nil _ _ Writes).
    assert (Fresh:sy_get symbolic id=None) by (unfold sy_bind in One;destruct (sy_get symbolic id);[discriminate|reflexivity]).
    destruct (sy_pure_native _ _ _ _ _ _ _ _ memory expected types rest Placed Good Exact Output Loads Thread (proj1 Memory) Pure Fresh)
      as [binding [local [observation [Run [Bind [Good' [Extends [Means Events]]]]]]]].
    destruct (sy_bind_exact _ _ _ _ _ _ _ _ One Means (sy_exact_extends _ _ _ _ Extends Exact)) as [local' [Bind' Exact']].
    rewrite Bind in Bind';injection Bind' as <-.
    exists [observation],local,memory,[],[];split;[exact Run|split;[exact Exact'|split;[exact Good'|split;[exact Extends|]]]].
    split;[constructor|split;[constructor|split;[exact Events|exact Memory]]]. }
  destruct instruction as [result operation operands|result view indices|view stored indices|result view dimension|result source ty|
    result source offsets sizes steps ty|result operation operands|operation operands|condition results branch_types yes no|
    lower upper step induction arguments initial results loop_types body|result operation operands|name].
  all:try (cbn [sy_instruction fst snd] in Step;destruct (sy_pure geo table symbolic _) as [[grown [id value]]|] eqn:Pure;[|discriminate];
    first [exact (Default _ _ _ Pure Step)|exact (Default _ _ _ eq_refl Step)]).
  - (* store *)
    destruct indices as [|index [|]];[cbn [sy_instruction sy_pure] in Step;discriminate| |cbn [sy_instruction sy_pure] in Step;discriminate].
    assert (AllowedStore:forall place value,(next,new++writes)=(table,(place,value)::writes) -> sy_extends table last /\ allowed (place,value)).
    { intros place value Same;injection Same as Tab Writes;rewrite (app_inv_tail writes new [(place,value)] Writes) in Allowed.
      split;[rewrite <-Tab;exact Last|inversion Allowed;assumption]. }
    destruct (sy_store_native _ _ _ _ _ _ _ _ _ _ memory expected types rest Step Exact Output Memory AllowedStore)
      as [place [value [p [v [event [final [Same [-> [PlaceMeans [ValueMeans [Run [NW [Events Memory']]]]]]]]]]]]].
    injection Same as -> Writes;rewrite (app_inv_tail writes new [(place,value)] Writes).
    exists [Some event],env,final,[(p,v)],[event];split;[exact Run|split;[exact Exact|split;[exact Good|split;[apply sy_extends_refl|]]]].
    split;[constructor;[split;assumption|constructor]|split;[exact NW|split;[exact Events|exact Memory']]].
  - (* if *)
    cbn [sy_instruction] in Step.
    destruct (sy_get symbolic condition) as [[[[]|] bits| | | | | | | | | |]|] eqn:Condition;try discriminate.
    destruct (if bits=?0 then sy_region geo YieldExit branch_types no (table,writes) symbolic else sy_region geo YieldExit branch_types yes (table,writes) symbolic)
      as [[[middle middle_writes] values]|] eqn:Branch;[|discriminate].
    destruct (sy_binds geo symbolic results values) as [bound|] eqn:Binds;cbn [option_map] in Step;[|discriminate];injection Step as -> Writes <-.
    assert (Branch':sy_region geo YieldExit branch_types (if bits=?0 then no else yes) (table,writes) symbolic=Some ((next,new++writes),values))
      by (rewrite <-Writes;destruct (bits=?0);exact Branch).
    assert (Small:(sy_rsize (if (bits=?0)%Z then no else yes)<=n)%nat) by (cbn [sy_isize] in Size;destruct (bits=?0)%Z;lia).
    destruct (Region _ _ _ _ _ _ _ _ _ _ _ _ Small Branch' Last Placed Good Exact Output Loads Thread Memory Allowed)
      as [steps [ids [branch_env [final [cvalues [cwrites [events [Run [Lookup [Typed [Values [Good' [Extends [CW [NW [Events Memory']]]]]]]]]]]]]]]].
    destruct (sy_binds_exact _ _ _ _ _ _ _ _ Binds Values (sy_exact_extends _ _ _ _ Extends Exact)) as [local [Bind Exact']].
    destruct (sy_const_lookup _ _ _ _ _ _ Exact Condition) as [Cv Wf].
    exists (None::steps++[None]),local,final,cwrites,events.
    split;[apply (segment_if Index64 cfg context expected types condition results branch_types yes no rest env memory bits steps branch_env ids cvalues final local
      checked Cv);[cbn [scalar_arguments_check value_type];rewrite Wf;reflexivity|exact Run|exact Lookup|exact Typed|exact Bind]|].
    split;[exact Exact'|split;[exact Good'|split;[exact Extends|split;[exact CW|split;[exact NW|]]]]].
    split;[apply sy_events_none,sy_events_tail;exact Events|exact Memory'].
  - (* for *)
    cbn [sy_instruction] in Step.
    destruct (sy_get symbolic lower) as [[[|] lo| | | | | | | | | |]|] eqn:Lower;try discriminate.
    destruct (sy_get symbolic upper) as [[[|] hi| | | | | | | | | |]|] eqn:Upper;try discriminate.
    destruct (sy_get symbolic step) as [[[|] delta| | | | | | | | | |]|] eqn:Delta;try discriminate.
    destruct (sy_gets symbolic initial) as [values|] eqn:Initial;try discriminate.
    destruct (_&&_) eqn:Checks;[|discriminate].
    destruct (sy_loop _ _ _ _ _ _ _) as [[[middle middle_writes] out]|] eqn:Loop;[|discriminate].
    destruct (sy_binds geo symbolic results out) as [bound|] eqn:Binds;cbn [option_map] in Step;[|discriminate];injection Step as -> Writes <-.
    rewrite Writes in Loop.
    repeat rewrite Bool.andb_true_iff in Checks;destruct Checks as [[[[Positive Typed] ArgLength] ResultLength] _].
    destruct (sy_const_lookup _ _ _ _ _ _ Exact Lower) as [CLower WfL].
    destruct (sy_const_lookup _ _ _ _ _ _ Exact Upper) as [CUpper WfH].
    destruct (sy_const_lookup _ _ _ _ _ _ Exact Delta) as [CDelta WfD].
    destruct (sy_gets_exact _ _ _ _ _ Exact Initial) as [cvalues [Lookup Means]].
    pose proof (sy_typed_check _ _ _ _ Typed Means) as CTyped.
    set (parent:={|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=rest;resume_environment:=env|}).
    assert (Small:(sy_rsize body<=n)%nat) by (cbn [sy_isize] in Size;lia).
    destruct (sy_loop_native n Region geo symbolic env induction arguments loop_types body parent (sy_signed hi) (sy_signed delta) Small eq_refl Output Loads Thread
      _ _ _ _ _ _ _ _ _ _ Loop Last Placed Good Exact Means CTyped Memory Allowed)
      as [steps [cout [final [cwrites [events [Iterations [Out [Good' [Extends [CW [NW [Events Memory']]]]]]]]]]]].
    destruct (sy_binds_exact _ _ _ _ _ _ _ _ Binds Out (sy_exact_extends _ _ _ _ Extends Exact)) as [local [Bind Exact']].
    exists (None::steps),local,final,cwrites,events.
    split;[apply (segment_for Index64 cfg context expected types lower upper step induction arguments initial results loop_types body rest env memory
      lo hi delta cvalues steps cout final local checked CLower CUpper CDelta Lookup);
      [rewrite ArgLength,ResultLength;reflexivity|cbn [scalar_arguments_check value_type];rewrite WfL,WfH,WfD;reflexivity|exact CTyped|
       apply Z.ltb_lt;exact Positive|exact Iterations|exact Bind]|].
    split;[exact Exact'|split;[exact Good'|split;[exact Extends|split;[exact CW|split;[exact NW|split;[apply sy_events_none;exact Events|exact Memory']]]]]].
Qed.

Theorem sy_region_native : forall n,sy_native_region_ok n.
Proof.
  induction n as [|n IH];intros geo expected types region table writes symbolic env memory next new values Size Step Last Placed Good Exact Output Loads Thread Memory Allowed.
  - pose proof (sy_rsize_pos region);lia.
  - destruct region as [kind ids|instruction rest];cbn [sy_region] in Step.
    + destruct (exit_eqb kind expected) eqn:Kind;[|discriminate].
      assert (Same:kind=expected) by (destruct kind,expected;try discriminate;reflexivity);subst kind.
      destruct (sy_gets symbolic ids) as [found|] eqn:Gets;[|discriminate];destruct (_&&_) eqn:Checks;[|discriminate];injection Step as <- Writes <-.
      rewrite (sy_new_nil _ _ Writes);apply andb_prop in Checks;destruct Checks as [Typed _].
      destruct (sy_gets_exact _ _ _ _ _ Exact Gets) as [cvalues [Lookup Means]].
      exists [],ids,env,memory,cvalues,[],[];split;[apply segment_refl|split;[exact Lookup|split;[exact (sy_typed_check _ _ _ _ Typed Means)|]]].
      split;[exact Means|split;[exact Good|split;[apply sy_extends_refl|split;[constructor|split;[constructor|split;[exact sy_events_nil|exact Memory]]]]]].
    + destruct (sy_instruction geo instruction (table,writes) symbolic) as [[[middle middle_writes] local]|] eqn:First;[|discriminate].
      destruct (proj2 (sy_writes_grow geo) _ _ _ _ _ First) as [first Grow];cbn [snd] in Grow;subst middle_writes.
      destruct (proj1 (sy_writes_grow geo) _ _ _ _ _ _ _ Step) as [second Second];cbn [snd] in Second.
      rewrite Second in Step;rewrite (sy_new_split _ _ _ _ Second) in Allowed|-*;apply Forall_app in Allowed;destruct Allowed as [AllowedSecond AllowedFirst].
      cbn [sy_rsize] in Size;pose proof (sy_isize_pos instruction);pose proof (sy_rsize_pos rest).
      assert (SmallI:(sy_isize instruction<=S n)%nat) by lia;assert (SmallR:(sy_rsize rest<=n)%nat) by lia.
      pose proof (sy_extends_trans _ _ _ (proj1 (sy_tables_grow geo) _ _ _ _ _ _ _ Step) Last) as MidLast;cbn [fst] in MidLast.
      destruct (sy_instruction_native n IH _ _ rest expected types _ _ _ _ _ _ _ _ SmallI First MidLast Placed Good Exact Output Loads Thread Memory AllowedFirst)
        as [steps [clocal [middle_memory [cwrites [events [Run [Exact' [Good' [Extends [CW [NW [Events Memory']]]]]]]]]]]].
      destruct (IH _ _ _ _ _ _ _ _ _ _ _ _ SmallR Step Last (sy_placed_extends _ _ _ _ _ _ _ _ _ _ _ _ Extends Placed) Good' Exact' Output Loads Thread Memory' AllowedSecond)
        as [steps' [ids [final_env [final [cvalues [cwrites' [events' [Run' [Lookup [Typed [Values [Good'' [Extends' [CW' [NW' [Events' Memory'']]]]]]]]]]]]]]]].
      exists (steps++steps'),ids,final_env,final,cvalues,(cwrites++cwrites'),(events++events').
      split;[exact (segment_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Run')|split;[exact Lookup|split;[exact Typed|split;[exact Values|]]]].
      split;[exact Good''|split;[eapply sy_extends_trans;eassumption|]].
      split;[rewrite rev_app_distr;apply sy_cwrites_app;[exact (sy_cwrites_extends _ _ _ _ Extends' CW)|exact CW']|].
      split;[exact (sy_nwrites_app _ _ _ _ _ _ _ NW NW')|split;[exact (sy_events_app _ _ _ _ Events Events')|exact Memory'']].
Qed.

End Thread.
