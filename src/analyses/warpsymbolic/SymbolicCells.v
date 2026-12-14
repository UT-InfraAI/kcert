(** * The source loop nest writes one meant value per cell
    For each accepted row (and column, for folds), the concrete source run of
    the prefix and the column body stores, at flat index [row*columns+column],
    a value that the matching symbolic cell means. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat FSets.FMapPositive Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeTypes RuntimeBinding RuntimeMemory FloatingOps
  Structured StructuredIR RuntimeStructured StaticStructured WarpProgram.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext.
From Kcert.Analyses Require Import warpsymbolic.SymbolicTable warpsymbolic.SymbolicRun warpsymbolic.SymbolicMeaning warpsymbolic.SymbolicScalar
  warpsymbolic.SymbolicStep warpsymbolic.SymbolicSource warpsymbolic.SymbolicNest execution.StoreViewFrame.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(** ** Memory that differs from the snapshot only in the output allocation *)
Definition sy_memory_ok (snapshot:byte_memory) forbidden (memory:byte_memory) :=
  (forall id,id<>forbidden -> snapshot id=memory id) /\ (forall id allocation,memory id=Some allocation -> allocation_domain allocation=GlobalDomain).
Lemma sy_store_memory : forall iw cfg ctx memory binding args value next snapshot forbidden,
  eval_runtime_memref_store iw cfg ctx memory binding args value=Returned next ->
  (forall layout,runtime_view_layout binding=Some layout -> view_allocation layout=forbidden) ->
  sy_memory_ok snapshot forbidden memory -> sy_memory_ok snapshot forbidden next.
Proof.
  intros iw cfg ctx memory binding args value next snapshot forbidden Store Output [Agree Global].
  rewrite runtime_store_erasure_equation in Store;destruct (runtime_view_check binding);[|discriminate].
  destruct (runtime_view_layout binding) as [layout|] eqn:Layout;[|discriminate].
  destruct (runtime_store_value binding value) as [scalar|r| |r|r];cbn [bind_execution] in Store;try discriminate.
  pose proof (Output _ eq_refl) as Same.
  assert (Frame:forall other,other<>forbidden -> next other=memory other) by (intros other Other;eapply eval_memref_store_frame_other;[exact Store|congruence]).
  split;[intros id Other;rewrite Frame by exact Other;exact (Agree _ Other)|].
  intros id allocation Found;destruct (Nat.eq_dec id forbidden) as [->|Other];[|rewrite Frame in Found by exact Other;exact (Global _ _ Found)].
  unfold eval_memref_store in Store;destruct (admit_descriptor _ _ _ _) as [[]|r| |r|r];cbn [bind_execution] in Store;try discriminate.
  destruct (resolve_memref_access _ _ _) as [offset|r| |r|r];cbn [bind_execution] in Store;try discriminate.
  unfold eval_byte_store in Store;destruct scalar as [ty bits|ty];[|discriminate];destruct (_&&_);[|discriminate].
  rewrite Same in Store;destruct (memory forbidden) as [old|] eqn:Old;[|discriminate].
  destruct (allocation_validb _ _);[|discriminate];destruct (byte_access_check _ _ _ _ _ _);[|discriminate];injection Store as <-.
  rewrite replace_allocation_same in Found;injection Found as <-;cbn [allocation_domain with_cells];exact (Global _ _ Old).
Qed.

(** The store instruction that ends a column body. *)
Lemma sy_store_run : forall cfg context fuel env memory result view value index,
  eval_region_in_context fuel Index64 cfg context YieldExit [] (RegionDo (StoreInstruction view value [index]) (RegionEnd YieldExit [])) env memory=
    Returned result ->
  exists binding stored place next,env view=Some binding /\ env value=Some stored /\ env index=Some (ScalarBinding place) /\
    eval_runtime_memref_store Index64 cfg (execution_access_context context) memory binding [place] stored=Returned next /\ result=([],next).
Proof.
  intros cfg context fuel env memory result view value index Run.
  destruct fuel as [|fuel];cbn [eval_region_in_context] in Run;destruct (check_execution_context Index64 context) as [[]|r| |r|r];
    cbn [bind_execution] in Run;try discriminate.
  unfold eval_instruction_in_context in Run;destruct (check_execution_context Index64 context) as [[]|r| |r|r];cbn [bind_execution] in Run;try discriminate.
  destruct (lookup_runtime_view env view) as [binding|r| |r|r] eqn:View;cbn [bind_execution] in Run;try discriminate.
  destruct (lookup_binding env value) as [stored|r| |r|r] eqn:Value;cbn [bind_execution] in Run;try discriminate.
  cbn [lookup_scalars] in Run;destruct (env index) as [[place| | |]|] eqn:Index;cbn [bind_execution] in Run;try discriminate.
  destruct (eval_runtime_memref_store Index64 cfg (execution_access_context context) memory binding [place] stored) as [next|r| |r|r] eqn:Store;cbn [bind_execution] in Run;try discriminate.
  destruct fuel as [|fuel];cbn [eval_region_in_context] in Run;destruct (check_execution_context Index64 context) as [[]|r| |r|r];
    cbn [bind_execution] in Run;try discriminate;cbn [exit_eqb lookup_bindings bind_execution] in Run.
  unfold check_runtime_region_result,check_typed_region_result in Run;cbn in Run.
  injection Run as <-;exists binding,stored,place,next;split;[|split;[|split;[|split;[exact Store|reflexivity]]]].
  - unfold lookup_runtime_view in View;destruct (env view) as [[]|];try discriminate;injection View as <-;reflexivity.
  - unfold lookup_binding in Value;destruct (env value) as [[]|];try discriminate;injection Value as <-;reflexivity.
  - first [exact Index|reflexivity].
Qed.

(** An index plus a constant. *)
Lemma sy_add_const_means : forall cfg owner snapshot entry atoms block group width groups geo table base b ty y next place,
  sy_means cfg owner snapshot entry atoms block group width groups table base (ScalarBinding (Bits Index b)) ->
  sy_binary geo table Add base (SyConst ty y)=Some (next,place) ->
  next=table /\ sy_means cfg owner snapshot entry atoms block group width groups table place (ScalarBinding (Bits Index ((b+y) mod modulus))).
Proof.
  intros cfg owner snapshot entry atoms block group width groups geo table base b ty y next place Means Binary.
  destruct base;cbn [sy_binary] in Binary;try discriminate;injection Binary as <- <-;split;[reflexivity|].
  destruct (sy_means_index_value _ _ _ _ _ _ _ _ _ _ _ _ _ Means) as [tree [v [Found [Denote Same]]]];injection Same as ->.
  replace (((v+offset) mod modulus+y) mod modulus) with ((v+(offset+y)) mod modulus) by (rewrite Zplus_mod_idemp_l;f_equal;lia).
  eapply sy_shift_means;eassumption.
Qed.

(** ** Names *)
Lemma sy_agrees_grows : forall cfg snapshot entry atoms block group width groups context table symbolic env env',
  sy_agrees cfg snapshot entry atoms block group width groups context table symbolic env -> sy_dom symbolic env -> sy_grows env env' ->
  sy_agrees cfg snapshot entry atoms block group width groups context table symbolic env'.
Proof.
  intros cfg snapshot entry atoms block group width groups context table symbolic env env' Agrees Dom Grows id value binding Found Here.
  destruct (env id) as [old|] eqn:Old;[rewrite (Grows _ _ Old) in Here;injection Here as <-;exact (Agrees _ _ _ Found Old)|].
  exfalso;exact (Dom _ ltac:(rewrite Found;discriminate) Old).
Qed.
Lemma sy_dom_grows : forall symbolic env env',sy_dom symbolic env -> sy_grows env env' -> sy_dom symbolic env'.
Proof. intros symbolic env env' Dom Grows id Bound;destruct (env id) as [old|] eqn:Old;[rewrite (Grows _ _ Old);discriminate|exfalso;exact (Dom _ Bound Old)]. Qed.


Lemma sy_body_keeps : forall geo code table symbolic next later,sy_body geo code table symbolic=Some (next,later) -> sy_keeps symbolic later.
Proof.
  intros geo code;induction code as [|instruction code IH];intros table symbolic next later Body;cbn [sy_body] in Body.
  - injection Body as _ <-;apply sy_keeps_refl.
  - destruct (sy_instruction geo instruction (table,[]) symbolic) as [[[middle [|write writes]] local]|] eqn:Step;try discriminate.
    exact (sy_keeps_trans _ _ _ (proj1 (sy_instruction_names _ _ _ _ _ _ Step)) (IH _ _ _ _ Body)).
Qed.

Definition sy_atoms (row column:Z) : nat -> Z := fun n=>match n with O=>row | S _=>column end.
Fixpoint sy_range (first:Z) (count:nat) := match count with O=>[] | S count=>first::sy_range (first+1) count end.

Lemma sy_arguments_nil : forall values,runtime_arguments_check Index64 [] values=true -> values=[].
Proof. intros [|value values] Check;[reflexivity|discriminate]. Qed.

Lemma sy_body_known : forall geo code table symbolic next later,sy_body geo code table symbolic=Some (next,later) -> sy_known geo code table symbolic=(next,later,[]).
Proof.
  intros geo code;induction code as [|instruction code IH];intros table symbolic next later Body;cbn [sy_body sy_known] in Body|-*.
  - injection Body as <- <-;reflexivity.
  - destruct (sy_instruction geo instruction (table,[]) symbolic) as [[[middle [|write writes]] local]|];try discriminate;exact (IH _ _ _ _ Body).
Qed.

Lemma sy_known_keeps : forall geo code table symbolic next later rest,sy_known geo code table symbolic=(next,later,rest) -> sy_keeps symbolic later.
Proof.
  intros geo code;induction code as [|instruction code IH];intros table symbolic next later rest Known;cbn [sy_known] in Known.
  - injection Known as _ <- _;apply sy_keeps_refl.
  - destruct (sy_instruction geo instruction (table,[]) symbolic) as [[[middle [|write writes]] local]|] eqn:Step.
    + exact (sy_keeps_trans _ _ _ (proj1 (sy_instruction_names _ _ _ _ _ _ Step)) (IH _ _ _ _ _ Known)).
    + destruct (sy_known geo code table symbolic) as [[t l] r] eqn:Inner;injection Known as _ <- _;exact (IH _ _ _ _ _ Inner).
    + destruct (sy_known geo code table symbolic) as [[t l] r] eqn:Inner;injection Known as _ <- _;exact (IH _ _ _ _ _ Inner).
Qed.
Lemma sy_signed_small : forall bits,0<=bits<9223372036854775808 -> signed_bits Index64 Index bits=bits.
Proof.
  intros bits Range;unfold signed_bits;rewrite normalize_bits_small by (change (scalar_modulus Index64 Index) with modulus;lia).
  change (scalar_half Index64 Index) with 9223372036854775808;destruct (Z.geb_spec bits 9223372036854775808);[lia|reflexivity].
Qed.
Lemma sy_make_index : forall value,0<=value<modulus -> make_bits Index64 Index value=Bits Index value.
Proof. intros value Range;unfold make_bits;rewrite normalize_bits_small;[reflexivity|change (scalar_modulus Index64 Index) with modulus;lia]. Qed.

Lemma sy_signed_cases : forall bits,0<=bits<modulus -> (bits<9223372036854775808 /\ signed_bits Index64 Index bits=bits) \/ signed_bits Index64 Index bits<0.
Proof.
  intros bits Range;unfold signed_bits;rewrite normalize_bits_small by (change (scalar_modulus Index64 Index) with modulus;lia).
  change (scalar_half Index64 Index) with 9223372036854775808;change (scalar_modulus Index64 Index) with modulus.
  destruct (Z.geb_spec bits 9223372036854775808);[right;lia|left;split;[lia|reflexivity]].
Qed.

(** ** The source shape the parser accepts *)
Definition sy_inner source := sy_prepend (src_body source)
  (RegionDo (StoreInstruction (src_view source) (src_value source) [src_index source]) (RegionEnd YieldExit [])).
Definition sy_outer source := sy_prepend (src_prefix source)
  (RegionDo (ForInstruction (src_low source) (src_columns source) (src_step source) (src_column source) [] [] [] [] (sy_inner source))
    (RegionEnd YieldExit [])).
Definition sy_whole source := sy_prepend (src_root source)
  (RegionDo (ForInstruction (src_zero source) (src_rows source) (src_one source) (src_row source) [] [] [] [] (sy_outer source))
    (RegionEnd ReturnExit [])).
Lemma sy_parse_shape : forall region source,sy_parse region=Some source -> region=sy_whole source.
Proof.
  intros region source Parse;unfold sy_parse in Parse.
  repeat match goal with
    | H:match ?x with _=>_ end=Some _ |- _=>destruct x eqn:?;try discriminate H end.
  injection Parse as <-;unfold sy_whole,sy_outer,sy_inner;cbn [src_root src_zero src_rows src_one src_row src_prefix src_low src_columns src_step src_column
    src_body src_view src_value src_index].
  repeat match goal with H:sy_take _ _=(_,_) |- _=>apply sy_take_prepend in H end.
  subst;reflexivity.
Qed.

(** ** What a successful check computed *)
Record sy_trace fold width groups output parameters original exchanges native (columns:Z) := {
  tr_source:sy_source; tr_parse:sy_parse original=Some tr_source;
  tr_t1:sy_table; tr_row:positive; tr_atom0:sy_node true sy_empty (DefAtom 0)=Some (tr_t1,tr_row);
  tr_t2:sy_table; tr_column:positive; tr_atom1:sy_node true tr_t1 (DefAtom 1)=Some (tr_t2,tr_column);
  tr_t3:sy_table; tr_entry:sy_environment; tr_parameters:sy_parameters parameters tr_t2 (PositiveMap.empty _)=Some (tr_t3,tr_entry);
  tr_t4:sy_table; tr_root:sy_environment;
  tr_known_root:sy_known (sy_geo fold width groups output tr_row tr_column SyBlock 0 false true) (src_root tr_source) tr_t3 tr_entry=(tr_t4,tr_root,[]);
  tr_zero:sy_get tr_root (src_zero tr_source)=Some (SyConst Index 0);
  tr_one:sy_get tr_root (src_one tr_source)=Some (SyConst Index 1);
  tr_low:sy_get tr_root (src_low tr_source)=Some (SyConst Index 0);
  tr_step:sy_get tr_root (src_step tr_source)=Some (SyConst Index 1);
  tr_rows:sy_value; tr_rows_found:sy_get tr_root (src_rows tr_source)=Some tr_rows;
  tr_columns:sy_get tr_root (src_columns tr_source)=Some (SyConst Index columns);
  tr_view_type:runtime_type; tr_view:sy_get tr_root (src_view tr_source)=Some (SyView output tr_view_type);
  tr_t5:sy_table; tr_limit:sy_value;
  tr_limit_of:sy_limit_of fold (sy_geo fold width groups output tr_row tr_column SyBlock 0 false true) tr_t4 tr_rows columns=Some (tr_t5,tr_limit);
  tr_idle_table:sy_table; tr_idle:list sy_lane; tr_idle_log:list (wp_exchange*list sy_value);
  tr_idle_run:sy_lockstep (sy_geo fold width groups output tr_row tr_column tr_limit columns false false) exchanges native tr_t5 (repeat (tr_entry,[]) width)=
    Some (tr_idle_table,tr_idle,tr_idle_log);
  tr_idle_quiet:forallb (fun lane=>match snd lane with []=>true | _=>false end) tr_idle=true;
  tr_idle_results:sy_same_results tr_idle_log exchanges=true;
  tr_columns_range:0<columns<2147483648;
  tr_t6:sy_table; tr_base:sy_value; tr_scale:sy_scale tr_t5 tr_row 0 columns=Some (tr_t6,tr_base);
  tr_t7:sy_table; tr_prefix:sy_environment;
  tr_known_prefix:sy_known (sy_geo fold width groups output tr_row tr_column tr_limit columns true true) (src_prefix tr_source) tr_t6
    (sy_set tr_root (src_row tr_source) (SyIndex tr_row 0))=(tr_t7,tr_prefix,[]);
  tr_t8:sy_table; tr_first:sy_value; tr_cells:PositiveMap.t (sy_value*sy_value);
  tr_cells_of:sy_cells_of fold (sy_geo fold width groups output tr_row tr_column tr_limit columns true true) tr_source tr_t7 tr_prefix tr_base columns=
    Some (tr_t8,tr_first,tr_cells);
  tr_busy_table:sy_table; tr_busy:list sy_lane; tr_busy_log:list (wp_exchange*list sy_value);
  tr_busy_run:sy_lockstep (sy_geo fold width groups output tr_row tr_column tr_limit columns true false) exchanges native tr_t8 (repeat (tr_entry,[]) width)=
    Some (tr_busy_table,tr_busy,tr_busy_log);
  tr_busy_results:sy_same_results tr_busy_log exchanges=true;
  tr_unused:PositiveMap.t (sy_value*sy_value); tr_match:sy_match tr_first (flat_map snd tr_busy) tr_cells=Some tr_unused;
  tr_all_used:PositiveMap.is_empty tr_unused=true;
  tr_plain:sy_cells_plainb tr_cells=true;
  tr_limit_plain:sy_plainb tr_limit=true }.
Lemma sy_checkb_trace : forall fold width groups output parameters original exchanges native columns,
  sy_checkb fold width groups output parameters original exchanges native=Some columns ->
  sy_trace fold width groups output parameters original exchanges native columns.
Proof.
  intros fold width groups output parameters original exchanges native columns Check;unfold sy_checkb in Check;cbv beta zeta in Check.
  repeat match goal with
    | H:match ?x with _=>_ end=Some _ |- _=>destruct x eqn:?;try discriminate H end.
  injection Check as ->.
  repeat match goal with H:_&&_=true |- _=>apply Bool.andb_true_iff in H as [? ?] end.
  repeat match goal with H:Nat.eqb _ _=true |- _=>apply Nat.eqb_eq in H;subst end.
  repeat match goal with H:(_<?_)=true |- _=>apply Z.ltb_lt in H end.
  econstructor;try eassumption;lia.
Qed.

Lemma sy_scale_index : forall table node offset factor next value,sy_scale table node offset factor=Some (next,value) -> exists node offset,value=SyIndex node offset.
Proof.
  intros table node offset factor next value Scale;unfold sy_scale in Scale;destruct (factor=?1).
  - injection Scale as _ <-;eexists;eexists;reflexivity.
  - destruct (sy_node true table (DefScale node factor)) as [[t n]|];cbn [option_map] in Scale;[injection Scale as _ <-;eexists;eexists;reflexivity|discriminate].
Qed.
Lemma sy_fold_atoms : forall r c columns,0<=c<columns -> (r*columns+c)/columns=r /\ (r*columns+c) mod columns=c.
Proof. intros r c columns Range;split;[symmetry;apply (Z.div_unique _ _ _ c);lia|symmetry;apply (Z.mod_unique _ _ r);lia]. Qed.

Definition sy_param_ok ty binding := match ty with
  | ScalarType Index=>exists v,binding=ScalarBinding (Bits Index v) /\ 0<=v<modulus
  | FloatingMemrefType format _=>sy_element (FloatingType format) binding
  | MemrefType constraints=>sy_element (ScalarType (storage_type (constraint_element constraints))) binding
  | _=>True end.

Lemma sy_get_empty : forall id,sy_get (PositiveMap.empty sy_value) id=None.
Proof. intros id;unfold sy_get;apply PositiveMap.gempty. Qed.

Section Cells.
Variables (cfg:byte_memory_config) (snapshot:byte_memory) (entry:runtime_environment) (width groups:Z).
Variable source_context:thread_execution_context.
Local Notation owner:=(execution_access_context source_context).
Variables (forbidden output:nat) (target:runtime_binding).
Hypothesis checked:check_execution_context Index64 source_context=Returned tt.
Hypothesis apart:forall parameter binding layout,parameter<>output -> entry parameter=Some binding -> runtime_view_layout binding=Some layout ->
  view_allocation layout<>forbidden.
Hypothesis output_entry:entry output=Some target.
Hypothesis output_layout:forall layout,runtime_view_layout target=Some layout -> view_allocation layout=forbidden.

Inductive sy_stores : byte_memory -> list (scalar_value*runtime_binding) -> byte_memory -> Prop :=
  | SyStoresNil : forall memory,sy_stores memory [] memory
  | SyStoresCons : forall memory place stored middle writes final,
    eval_runtime_memref_store Index64 cfg owner memory target [place] stored=Returned middle ->
    sy_stores middle writes final -> sy_stores memory ((place,stored)::writes) final.
Lemma sy_stores_app : forall first middle final second third,sy_stores first middle second -> sy_stores second final third -> sy_stores first (middle++final) third.
Proof.
  intros first middle final second third Stores;revert third;induction Stores as [memory|memory place stored next writes last Store Rest IH];intros third Final;
    [exact Final|cbn [app];econstructor;[exact Store|exact (IH _ Final)]].
Qed.

(** ** A loop whose every iteration stores: the writes of the iterations, in order *)
Lemma sy_loop_stores : forall (body:Z->list runtime_binding->byte_memory->execution_outcome (typed_region_result runtime_binding))
  (each:Z->list (scalar_value*runtime_binding)->Prop) upper,
  (forall iv memory values final,0<=iv<upper -> sy_memory_ok snapshot forbidden memory -> body iv [] memory=Returned (values,final) ->
    values=[] /\ exists writes,sy_stores memory writes final /\ sy_memory_ok snapshot forbidden final /\ each iv writes) ->
  forall count iv fuel memory out final,
  run_typed_for fuel Index64 (runtime_arguments_check Index64 []) body iv upper 1 [] memory=Returned (out,final) ->
  count=Z.to_nat (upper-iv) -> 0<=iv -> sy_memory_ok snapshot forbidden memory ->
  out=[] /\ exists blocks,Forall2 each (sy_range iv count) blocks /\ sy_stores memory (concat blocks) final /\ sy_memory_ok snapshot forbidden final.
Proof.
  intros body each upper Each count;induction count as [|count IH];intros iv fuel memory out final Run Count Low Memory;cbn [sy_range].
  - rewrite run_typed_for_zero_iterations in Run by lia;injection Run as <- <-.
    split;[reflexivity|exists [];split;[constructor|split;[constructor|exact Memory]]].
  - assert (Ranged:iv<upper) by lia.
    destruct fuel as [|fuel];cbn [run_typed_for] in Run;rewrite (proj2 (Z.ltb_lt _ _) Ranged) in Run;[discriminate|].
    destruct (signed_index_rangeb Index64 (iv+1));[|discriminate].
    destruct (body iv [] memory) as [[values middle]|r| |r|r] eqn:Body;cbn [check_typed_region_result bind_execution] in Run;try discriminate.
    destruct (runtime_arguments_check Index64 [] values) eqn:Check;[|discriminate];cbn [bind_execution] in Run.
    apply sy_arguments_nil in Check;subst values.
    destruct (Each iv memory [] middle ltac:(lia) Memory Body) as [_ [writes [Stores [MemoryM This]]]].
    destruct (IH (iv+1) fuel middle out final Run ltac:(lia) ltac:(lia) MemoryM) as [Out [blocks [Rest [StoresR MemoryN]]]].
    split;[exact Out|exists (writes::blocks);split;[constructor;[exact This|exact Rest]|split;[cbn [concat];exact (sy_stores_app _ _ _ _ _ Stores StoresR)|exact MemoryN]]].
Qed.


(** ** Straight code, for a set of valuations at once *)
Local Notation means_at atoms o:=(sy_means cfg owner snapshot entry atoms 0 o width groups).
Local Notation good_at atoms:=(sy_good cfg owner snapshot entry atoms).
Local Notation placed_at atoms o:=(sy_placed cfg owner snapshot entry atoms 0 o width groups).
Local Notation agrees_at atoms o:=(sy_agrees cfg snapshot entry atoms 0 o width groups source_context).
(** ** The parameters: every bound value means the entry's binding *)
Lemma sy_parameters_sound : forall parameters table env0 next env',sy_parameters parameters table env0=Some (next,env') ->
  (forall id ty,In (id,ty) parameters -> exists binding,entry id=Some binding /\ sy_param_ok ty binding) ->
  sy_extends table next /\ (sy_dom env0 entry -> sy_dom env' entry) /\
  forall atoms o,good_at atoms table -> agrees_at atoms o table env0 entry -> good_at atoms next /\ agrees_at atoms o next env' entry.
Proof.
  intros parameters;induction parameters as [|[id ty] parameters IH];intros table env0 next env' Run Params;cbn [sy_parameters] in Run.
  - injection Run as <- <-;split;[exact (sy_extends_refl _)|split;[auto|auto]].
  - destruct (Params id ty (or_introl eq_refl)) as [binding [Here Ok]].
    assert (Rest:forall id ty,In (id,ty) parameters -> exists binding,entry id=Some binding /\ sy_param_ok ty binding) by (intros i t In;exact (Params i t (or_intror In))).
    assert (DomStep:forall value,sy_dom env0 entry -> sy_dom (sy_set env0 id value) entry).
    { intros value Dom;unfold sy_dom;intros other Bound;rewrite sy_get_set in Bound;destruct (Nat.eqb_spec other id) as [E|_];[subst other;rewrite Here;discriminate|exact (Dom _ Bound)]. }
    assert (AgreeStep:forall atoms o table value,agrees_at atoms o table env0 entry -> means_at atoms o table value binding ->
      agrees_at atoms o table (sy_set env0 id value) entry).
    { intros atoms o t value Agrees Means other v b Found There;rewrite sy_get_set in Found;destruct (Nat.eqb_spec other id) as [E|_].
      - subst other;injection Found as <-;rewrite Here in There;injection There as <-;exact Means.
      - exact (Agrees _ _ _ Found There). }
    destruct ty as [[w|]|constraints|format|format constraints];try discriminate.
    + destruct (sy_node true table (DefParameter id)) as [[t1 node]|] eqn:Node;[|discriminate].
      destruct Ok as [v [-> Range]].
      destruct (IH _ _ _ _ Run Rest) as [ExtR [DomR GoodR]].
      assert (Each:forall atoms,good_at atoms table -> good_at atoms t1 /\ sy_extends table t1 /\ PositiveMap.find node (sy_trees t1)=Some (TreeParameter id)).
      { intros atoms Good;destruct (sy_node_sound _ _ _ _ _ _ _ _ _ _ Good Node ltac:(intros _ tree Tree;cbn [sy_definition_tree] in Tree;injection Tree as <-;
          exists (ScalarBinding (Bits Index v));exact Here)) as [Good1 [Ext1 [tree [b [Tree [Found _]]]]]].
        cbn [sy_definition_tree] in Tree;injection Tree as <-;split;[exact Good1|split;[exact Ext1|exact Found]]. }
      assert (Ext1:sy_extends table t1).
      { unfold sy_node in Node;destruct (sy_lookup table (DefParameter id));[injection Node as <- _;apply sy_extends_refl|].
        destruct (sy_definition_tree table (DefParameter id));[|discriminate];destruct (PositiveMap.find (sy_next table) (sy_trees table)) eqn:Free;[discriminate|].
        injection Node as <- _;intros key tree Found;cbn [sy_trees];rewrite PositiveMap.gso;[exact Found|intros Same;subst key;congruence]. }
      split;[exact (sy_extends_trans _ _ _ Ext1 ExtR)|split;[intros Dom;exact (DomR (DomStep _ Dom))|]].
      intros atoms o Good Agrees;destruct (Each atoms Good) as [Good1 [_ Found]].
      apply GoodR;[exact Good1|apply AgreeStep;[exact (sy_agrees_extends _ _ _ _ _ _ _ _ _ _ _ _ _ Ext1 Agrees)|]].
      change (SyIndex node 0) with (sy_shift node 0).
      pose proof (sy_shift_means cfg owner snapshot entry atoms 0 o width groups t1 node (TreeParameter id) v 0 Found ltac:(cbn [sy_denote];exact Here)) as Means.
      rewrite Z.add_0_r,Z.mod_small in Means by lia;exact Means.
    + destruct (IH _ _ _ _ Run Rest) as [ExtR [DomR GoodR]].
      split;[exact ExtR|split;[intros Dom;exact (DomR (DomStep _ Dom))|]].
      intros atoms o Good Agrees;apply GoodR;[exact Good|apply AgreeStep;[exact Agrees|split;[exact Here|exact Ok]]].
    + destruct (IH _ _ _ _ Run Rest) as [ExtR [DomR GoodR]].
      split;[exact ExtR|split;[intros Dom;exact (DomR (DomStep _ Dom))|]].
      intros atoms o Good Agrees;apply GoodR;[exact Good|apply AgreeStep;[exact Agrees|split;[exact Here|exact Ok]]].
Qed.

Theorem sy_known_source_all : forall (valid:(nat->Z)->Z->Prop) memory geo code fuel table symbolic env expected types rest result next later,
  sy_memory_ok snapshot forbidden memory -> (exists atoms o,valid atoms o) ->
  sy_known geo code table symbolic=(next,later,[]) ->
  eval_region_in_context fuel Index64 cfg source_context expected types (sy_prepend code rest) env memory=Returned result ->
  (forall atoms o,valid atoms o -> placed_at atoms o geo table /\ good_at atoms table /\ agrees_at atoms o table symbolic env) ->
  sy_dom symbolic env -> output=geo_output geo -> geo_loads geo=true ->
  exists fuel' env',eval_region_in_context fuel' Index64 cfg source_context expected types rest env' memory=Returned result /\
    sy_extends table next /\ sy_dom later env' /\ sy_grows env env' /\
    forall atoms o,valid atoms o -> good_at atoms next /\ agrees_at atoms o next later env'.
Proof.
  intros valid memory geo code;induction code as [|instruction code IH];
    intros fuel table symbolic env expected types rest result next later Memory Some_valid Known Run Each Dom Output Loads;
    cbn [sy_known sy_prepend] in Known,Run;destruct Memory as [Agree Global].
  - injection Known as <- <-;exists fuel,env;split;[exact Run|split;[apply sy_extends_refl|split;[exact Dom|split;[apply sy_grows_refl|]]]].
    intros atoms o Valid;destruct (Each _ _ Valid) as [_ [Good Agrees]];split;assumption.
  - destruct (sy_instruction geo instruction (table,[]) symbolic) as [[[middle [|write writes]] local]|] eqn:Step;
      [|destruct (sy_known geo code table symbolic) as [[? ?] ?];discriminate..].
    destruct fuel as [|fuel];cbn [eval_region_in_context] in Run;rewrite checked in Run;cbn [bind_execution] in Run;[discriminate|].
    destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[clocal cmemory]|r| |r|r] eqn:Eval;cbn [bind_execution] in Run;try discriminate.
    pose proof (fun atoms o (Valid:valid atoms o)=>
      let '(conj Placed (conj Good Agrees)):=Each _ _ Valid in
      sy_instruction_source cfg snapshot entry atoms 0 o width groups source_context memory forbidden output checked Agree Global apart fuel
        (sy_region_source cfg snapshot entry atoms 0 o width groups source_context memory forbidden output checked Agree Global apart fuel)
        _ _ _ _ _ _ _ _ _ _ Step Eval Placed Good Agrees Output Loads) as Steps.
    destruct Some_valid as [atoms0 [o0 Valid0]];destruct (Steps _ _ Valid0) as [-> _].
    pose proof (proj2 (sy_tables_grow geo) _ _ _ _ _ Step) as Extends;cbn [fst] in Extends.
    destruct (sy_instruction_names _ _ _ _ _ _ Step) as [_ [Adds _]];destruct (sy_eval_names _ _ _ _ _ _ _ _ _ _ Eval) as [Grows [_ [All _]]].
    assert (Dom':sy_dom local clocal).
    { intros id Bound;destruct (Adds _ Bound) as [Old|New];[|exact (All _ New)].
      destruct (env id) as [binding|] eqn:Here;[rewrite (Grows _ _ Here);discriminate|exfalso;exact (Dom _ Old Here)]. }
    assert (Each':forall atoms o,valid atoms o -> placed_at atoms o geo middle /\ good_at atoms middle /\ agrees_at atoms o middle local clocal).
    { intros atoms o Valid;destruct (Steps _ _ Valid) as [_ [Good' [_ Agrees']]];split;[|split;[exact Good'|exact Agrees']].
      exact (sy_placed_extends _ _ _ _ _ _ _ _ _ _ _ _ Extends (proj1 (Each _ _ Valid))). }
    destruct (IH _ _ _ _ _ _ _ _ _ _ (conj Agree Global) (ex_intro _ atoms0 (ex_intro _ o0 Valid0)) Known Run Each' Dom' Output Loads)
      as [fuel' [env' [Rest [Extends' [Dom'' [Grows' After]]]]]].
    exists fuel',env';split;[exact Rest|split;[exact (sy_extends_trans _ _ _ Extends Extends')|split;[exact Dom''|split;[exact (sy_grows_trans _ _ _ Grows Grows')|exact After]]]].
Qed.

(** ** The first pass of the column body
    A row evaluates, once, every body instruction whose operands are known without the column ([sy_known] in [sy_cells_of]);
    each column runs the rest. Concretely every column runs the whole body; the first-pass values hold there, since those
    instructions read the same values. [sy_first_good]: the first-pass table is good (from any one column's run);
    [sy_split_source]: one column's concrete run of the whole body agrees with the rest's symbolic run. *)
Lemma sy_store_freeb_spec : forall code,sy_store_freeb code=true -> forall instruction,In instruction code -> instruction_store_views instruction=[].
Proof.
  intros code Free instruction Member;unfold sy_store_freeb in Free;rewrite forallb_forall in Free;specialize (Free _ Member).
  destruct (instruction_store_views instruction);[reflexivity|discriminate].
Qed.
Lemma sy_known_extends_any : forall geo code table env next later rest,sy_known geo code table env=(next,later,rest) -> sy_extends table next.
Proof.
  intros geo code;induction code as [|instruction code IH];intros table env next later rest Known;cbn [sy_known] in Known.
  - injection Known as <- _ _;apply sy_extends_refl.
  - destruct (sy_instruction geo instruction (table,[]) env) as [[[middle [|w ws]] local]|] eqn:Step.
    + exact (sy_extends_trans _ _ _ (proj2 (sy_tables_grow geo) _ _ _ _ _ Step) (IH _ _ _ _ _ Known)).
    + destruct (sy_known geo code table env) as [[t e] r] eqn:Inner;injection Known as <- _ _;exact (IH _ _ _ _ _ Inner).
    + destruct (sy_known geo code table env) as [[t e] r] eqn:Inner;injection Known as <- _ _;exact (IH _ _ _ _ _ Inner).
Qed.
Lemma sy_known_adds : forall geo code table symbolic next later rest,sy_known geo code table symbolic=(next,later,rest) ->
  sy_adds symbolic later (flat_map sy_results code).
Proof.
  intros geo code;induction code as [|instruction code IH];intros table symbolic next later rest Known;cbn [sy_known flat_map] in Known|-*.
  - injection Known as _ <- _;intros id Bound;left;exact Bound.
  - destruct (sy_instruction geo instruction (table,[]) symbolic) as [[[middle [|w ws]] local]|] eqn:Step.
    + destruct (sy_instruction_names _ _ _ _ _ _ Step) as [_ [Adds _]];intros id Bound.
      destruct (IH _ _ _ _ _ Known id Bound) as [Old|New];[destruct (Adds _ Old) as [Older|Here];[left;exact Older|right;apply in_or_app;left;exact Here]|
        right;apply in_or_app;right;exact New].
    + destruct (sy_known geo code table symbolic) as [[t l] r] eqn:Inner;injection Known as _ <- _;intros id Bound.
      destruct (IH _ _ _ _ _ Inner id Bound) as [Old|New];[left;exact Old|right;apply in_or_app;right;exact New].
    + destruct (sy_known geo code table symbolic) as [[t l] r] eqn:Inner;injection Known as _ <- _;intros id Bound.
      destruct (IH _ _ _ _ _ Inner id Bound) as [Old|New];[left;exact Old|right;apply in_or_app;right;exact New].
Qed.
Lemma sy_run_fresh : forall code fuel memory expected types rest env result,
  eval_region_in_context fuel Index64 cfg source_context expected types (sy_prepend code rest) env memory=Returned result ->
  forall id,In id (flat_map sy_results code) -> env id=None.
Proof.
  induction code as [|instruction code IH];intros fuel memory expected types rest env result Run id Member;cbn [flat_map] in Member;[contradiction|].
  cbn [sy_prepend] in Run;destruct fuel as [|fuel];cbn [eval_region_in_context] in Run;rewrite checked in Run;cbn [bind_execution] in Run;[discriminate|].
  destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[clocal cmemory]|r| |r|r] eqn:Eval;cbn [bind_execution] in Run;try discriminate.
  destruct (sy_eval_names _ _ _ _ _ _ _ _ _ _ Eval) as [Grows [_ [_ Fresh]]].
  apply in_app_or in Member as [Here|Later];[exact (Fresh _ Here)|].
  destruct (env id) as [binding|] eqn:Found;[|reflexivity].
  pose proof (IH _ _ _ _ _ _ _ Run _ Later) as Unbound;rewrite (Grows _ _ Found) in Unbound;discriminate.
Qed.

Theorem sy_first_good : forall atoms o memory geo code t0 s0 t1 s1 rest,
  sy_known geo code t0 s0=(t1,s1,rest) ->
  forall fuel env expected types tail result,
  sy_memory_ok snapshot forbidden memory ->
  eval_region_in_context fuel Index64 cfg source_context expected types (sy_prepend code tail) env memory=Returned result ->
  placed_at atoms o geo t0 -> good_at atoms t0 -> agrees_at atoms o t0 s0 env -> sy_dom s0 env ->
  (forall instruction,In instruction code -> instruction_store_views instruction=[]) ->
  output=geo_output geo -> geo_loads geo=true -> good_at atoms t1.
Proof.
  intros atoms o memory geo code;revert memory;induction code as [|instruction code IH];
    intros memory t0 s0 t1 s1 rest First fuel env expected types tail result Memory Run Placed0 Good0 Agrees0 Dom0 Free Output Loads;
    cbn [sy_known sy_prepend] in First,Run;pose proof Memory as [Agree Global].
  - injection First as <- _ _;exact Good0.
  - destruct fuel as [|fuel];cbn [eval_region_in_context] in Run;rewrite checked in Run;cbn [bind_execution] in Run;[discriminate|].
    destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[clocal cmemory]|r| |r|r] eqn:Eval;cbn [bind_execution] in Run;try discriminate.
    destruct (sy_eval_names _ _ _ _ _ _ _ _ _ _ Eval) as [Grows [New [Bound Fresh]]].
    assert (FreeRest:forall instruction,In instruction code -> instruction_store_views instruction=[]) by (intros i Member;exact (Free i (or_intror Member))).
    destruct (sy_instruction geo instruction (t0,[]) s0) as [[[middle [|w ws]] local]|] eqn:Step.
    1:{ destruct (sy_instruction_source cfg snapshot entry atoms 0 o width groups source_context memory forbidden output checked Agree Global apart fuel
          (sy_region_source cfg snapshot entry atoms 0 o width groups source_context memory forbidden output checked Agree Global apart fuel)
          _ _ _ _ _ _ _ _ _ _ Step Eval Placed0 Good0 Agrees0 Output Loads) as [-> [Good0' [_ Agrees0']]].
      pose proof (proj2 (sy_tables_grow geo) _ _ _ _ _ Step) as Ext0;cbn [fst] in Ext0.
      destruct (sy_instruction_names _ _ _ _ _ _ Step) as [_ [Adds0 _]].
      assert (Dom0':sy_dom local clocal).
      { intros id Present;destruct (Adds0 _ Present) as [Old|Here];[|exact (Bound _ Here)].
        destruct (env id) as [binding|] eqn:Before;[rewrite (Grows _ _ Before);discriminate|exfalso;exact (Dom0 _ Old Before)]. }
      exact (IH _ _ _ _ _ _ First _ _ _ _ _ _ Memory Run (sy_placed_extends _ _ _ _ _ _ _ _ _ _ _ _ Ext0 Placed0) Good0' Agrees0' Dom0' FreeRest Output Loads). }
    all:destruct (sy_known geo code t0 s0) as [[t1' s1'] rest'] eqn:Inner;injection First as <- _ _;
      assert (Views:store_views_bound env (instruction_store_views instruction) (fun _=>False)) by (rewrite (Free _ (or_introl eq_refl));intros view []);
      pose proof (instruction_store_frame _ _ _ _ _ _ _ (fun _=>False) memory memory _ _ Views (fun id _=>eq_refl)
        (fun expected' types' body env' current values state Views' Frame E=>region_store_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Views' Frame E) Eval) as Same;
      assert (Memory':sy_memory_ok snapshot forbidden cmemory)
        by (split;[intros id Other;rewrite (Same id (fun Bad=>Bad));exact (Agree _ Other)|intros id allocation Found;rewrite (Same id (fun Bad=>Bad)) in Found;exact (Global _ _ Found)]);
      assert (Agrees0':agrees_at atoms o t0 s0 clocal) by (intros id v b Found There;destruct (env id) as [b'|] eqn:Before;
        [rewrite (Grows _ _ Before) in There;injection There as <-;exact (Agrees0 _ _ _ Found Before)|
         exfalso;exact (Dom0 id ltac:(rewrite Found;discriminate) Before)]);
      assert (Dom0':sy_dom s0 clocal) by (intros id Present;destruct (env id) as [b'|] eqn:Before;
        [rewrite (Grows _ _ Before);discriminate|exfalso;exact (Dom0 _ Present Before)]);
      exact (IH _ _ _ _ _ _ Inner _ _ _ _ _ _ Memory' Run Placed0 Good0 Agrees0' Dom0' FreeRest Output Loads).
Qed.

Theorem sy_split_source : forall atoms o memory geo code t0 s0 t1 s1 rest,
  sy_known geo code t0 s0=(t1,s1,rest) ->
  forall fuel table symbolic env expected types tail result next later,
  sy_memory_ok snapshot forbidden memory ->
  sy_known geo rest table symbolic=(next,later,[]) ->
  eval_region_in_context fuel Index64 cfg source_context expected types (sy_prepend code tail) env memory=Returned result ->
  placed_at atoms o geo t0 -> good_at atoms t0 -> agrees_at atoms o t0 s0 env -> sy_dom s0 env ->
  placed_at atoms o geo table -> good_at atoms table -> sy_extends t1 table -> agrees_at atoms o table symbolic env -> sy_keeps s1 symbolic ->
  output=geo_output geo -> geo_loads geo=true ->
  exists fuel' env',eval_region_in_context fuel' Index64 cfg source_context expected types tail env' memory=Returned result /\
    good_at atoms next /\ sy_extends table next /\ agrees_at atoms o next later env'.
Proof.
  intros atoms o memory geo code;induction code as [|instruction code IH];
    intros t0 s0 t1 s1 rest First fuel table symbolic env expected types tail result next later Memory Known Run Placed0 Good0 Agrees0 Dom0
      Placed Good Extends Agrees Keeps Output Loads;
    cbn [sy_known sy_prepend] in First,Run;pose proof Memory as [Agree Global].
  - injection First as <- <- <-;cbn [sy_known] in Known;injection Known as <- <-.
    exists fuel,env;split;[exact Run|split;[exact Good|split;[apply sy_extends_refl|exact Agrees]]].
  - destruct fuel as [|fuel];cbn [eval_region_in_context] in Run;rewrite checked in Run;cbn [bind_execution] in Run;[discriminate|].
    destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[clocal cmemory]|r| |r|r] eqn:Eval;cbn [bind_execution] in Run;try discriminate.
    destruct (sy_eval_names _ _ _ _ _ _ _ _ _ _ Eval) as [Grows [New [Bound Fresh]]].
    destruct (sy_instruction geo instruction (t0,[]) s0) as [[[middle [|w ws]] local]|] eqn:Step.
    1:{ destruct (sy_instruction_source cfg snapshot entry atoms 0 o width groups source_context memory forbidden output checked Agree Global apart fuel
          (sy_region_source cfg snapshot entry atoms 0 o width groups source_context memory forbidden output checked Agree Global apart fuel)
          _ _ _ _ _ _ _ _ _ _ Step Eval Placed0 Good0 Agrees0 Output Loads) as [-> [Good0' [_ Agrees0']]].
      pose proof (proj2 (sy_tables_grow geo) _ _ _ _ _ Step) as Ext0;cbn [fst] in Ext0.
      destruct (sy_instruction_names _ _ _ _ _ _ Step) as [_ [Adds0 Binds0]].
      pose proof (sy_known_keeps _ _ _ _ _ _ _ First) as Keeps1.
      pose proof (sy_known_extends_any _ _ _ _ _ _ _ First) as Ext1.
      assert (Dom0':sy_dom local clocal).
      { intros id Present;destruct (Adds0 _ Present) as [Old|Here];[|exact (Bound _ Here)].
        destruct (env id) as [binding|] eqn:Before;[rewrite (Grows _ _ Before);discriminate|exfalso;exact (Dom0 _ Old Before)]. }
      assert (Agrees':agrees_at atoms o table symbolic clocal).
      { intros id v b Found There;destruct (env id) as [b'|] eqn:Before.
        - rewrite (Grows _ _ Before) in There;injection There as <-;exact (Agrees _ _ _ Found Before).
        - destruct (New id ltac:(rewrite There;discriminate)) as [Bad|Here];[contradiction|].
          destruct (sy_get local id) as [v0|] eqn:Local;[|exfalso;exact (Binds0 _ Here Local)].
          pose proof (Keeps _ _ (Keeps1 _ _ Local)) as Same;rewrite Found in Same;injection Same as ->.
          exact (sy_means_extends _ _ _ _ _ _ _ _ _ _ _ _ _ (sy_extends_trans _ _ _ Ext1 Extends) (Agrees0' _ _ _ Local There)). }
      exact (IH _ _ _ _ _ First _ _ _ _ _ _ _ _ _ _ Memory Known Run (sy_placed_extends _ _ _ _ _ _ _ _ _ _ _ _ Ext0 Placed0) Good0' Agrees0' Dom0'
        Placed Good Extends Agrees' Keeps Output Loads). }
    all:destruct (sy_known geo code t0 s0) as [[t1' s1'] rest'] eqn:Inner;injection First as <- <- <-;cbn [sy_known] in Known;
      (destruct (sy_instruction geo instruction (table,[]) symbolic) as [[[middle' [|w' ws']] local']|] eqn:Step';
        [|destruct (sy_known geo rest' table symbolic) as [[? ?] ?];discriminate..]);
      destruct (sy_instruction_source cfg snapshot entry atoms 0 o width groups source_context memory forbidden output checked Agree Global apart fuel
          (sy_region_source cfg snapshot entry atoms 0 o width groups source_context memory forbidden output checked Agree Global apart fuel)
          _ _ _ _ _ _ _ _ _ _ Step' Eval Placed Good Agrees Output Loads) as [-> [Good' [_ Agrees']]];
      pose proof (proj2 (sy_tables_grow geo) _ _ _ _ _ Step') as Ext';cbn [fst] in Ext';
      assert (Agrees0':agrees_at atoms o t0 s0 clocal) by (intros id v b Found There;destruct (env id) as [b'|] eqn:Before;
        [rewrite (Grows _ _ Before) in There;injection There as <-;exact (Agrees0 _ _ _ Found Before)|
         exfalso;exact (Dom0 id ltac:(rewrite Found;discriminate) Before)]);
      assert (Dom0':sy_dom s0 clocal) by (intros id Present;destruct (env id) as [b'|] eqn:Before;
        [rewrite (Grows _ _ Before);discriminate|exfalso;exact (Dom0 _ Present Before)]);
      destruct (IH _ _ _ _ _ Inner _ _ _ _ _ _ _ _ _ _ Memory Known Run Placed0 Good0 Agrees0' Dom0'
        (sy_placed_extends _ _ _ _ _ _ _ _ _ _ _ _ Ext' Placed) Good' (sy_extends_trans _ _ _ Extends Ext')
        Agrees' (sy_keeps_trans _ _ _ Keeps (proj1 (sy_instruction_names _ _ _ _ _ _ Step'))) Output Loads) as [fuel' [env' [Tail [GoodN [ExtN AgreesN]]]]];
      exists fuel',env';split;[exact Tail|split;[exact GoodN|split;[exact (sy_extends_trans _ _ _ Ext' ExtN)|exact AgreesN]]].
Qed.

(** ** The columns of one row *)
Section Row.
Variable row:Z.
Local Notation atoms:=(sy_atoms row 0).
Local Notation means:=(sy_means cfg owner snapshot entry atoms 0 row width groups).
Local Notation good:=(sy_good cfg owner snapshot entry atoms).
Local Notation placed:=(sy_placed cfg owner snapshot entry atoms 0 row width groups).
Local Notation agrees:=(sy_agrees cfg snapshot entry atoms 0 row width groups source_context).
Variables (geo:sy_geometry) (source:sy_source) (whole code:list structured_instruction) (row_table first_table:sy_table) (row_env prefix:sy_environment)
  (local:runtime_environment) (base:sy_value) (start:Z) (fuel:nat) (upper:Z) (view_type:runtime_type).
Hypothesis whole_free:sy_store_freeb whole=true.
Hypothesis first_pass:sy_known geo whole row_table row_env=(first_table,prefix,code).
Hypothesis row_placed:placed geo row_table.
Hypothesis row_good:good row_table.
Hypothesis prefix_agrees:agrees row_table row_env local.
Hypothesis prefix_dom:sy_dom row_env local.
Hypothesis base_means:means first_table base (ScalarBinding (Bits Index start)).
Hypothesis view_known:sy_get row_env (src_view source)=Some (SyView output view_type).
Hypothesis output_is:output=geo_output geo.
Hypothesis loads:geo_loads geo=true.
Hypothesis upper_range:upper<modulus.
Let body iv carried memory:=bind_execution (bind_runtime_values local [src_column source] (ScalarBinding (make_bits Index64 Index iv)::carried))
  (fun inner=>eval_region_in_context fuel Index64 cfg source_context YieldExit []
    (sy_prepend whole (RegionDo (StoreInstruction (src_view source) (src_value source) [src_index source]) (RegionEnd YieldExit []))) inner memory).

Lemma sy_row_columns : forall count column table cells next found loop_fuel memory out final,
  sy_columns geo source code prefix base count column table cells=Some (next,found) ->
  run_typed_for loop_fuel Index64 (runtime_arguments_check Index64 []) body column upper 1 [] memory=Returned (out,final) ->
  count=Z.to_nat (upper-column) -> 0<=column ->
  placed geo table -> good table \/ (table=first_table /\ (0<count)%nat) -> sy_extends first_table table -> sy_memory_ok snapshot forbidden memory ->
  exists writes,sy_stores memory writes final /\ sy_memory_ok snapshot forbidden final /\ good next /\ sy_extends table next /\
    (forall key,Z.pos key<=column -> PositiveMap.find key found=PositiveMap.find key cells) /\
    Forall2 (fun column write=>fst write=Bits Index ((start+column) mod modulus) /\
      exists index value,PositiveMap.find (Z.to_pos (column+1)) found=Some (index,value) /\ means next index (ScalarBinding (fst write)) /\ means next value (snd write)) (sy_range column count) writes.
Proof.
  induction count as [|count IH];intros column table cells next found loop_fuel memory out final Columns Run Count Low Placed Good Extends Memory;
    cbn [sy_columns sy_range] in Columns|-*.
  - injection Columns as <- <-;rewrite run_typed_for_zero_iterations in Run by lia;injection Run as _ <-.
    exists [];split;[constructor|split;[exact Memory|split;[destruct Good as [Good|[_ Bad]];[exact Good|lia]|split;[apply sy_extends_refl|split;[reflexivity|constructor]]]]].
  - destruct (sy_binary geo table Add base (SyConst Index column)) as [[table1 place]|] eqn:Place;[|discriminate].
    destruct (sy_stored geo source code table1 (sy_set prefix (src_column source) (SyConst Index column))) as [[table2 [index value]]|] eqn:Stored;[|discriminate].
    destruct (sy_value_eqb index place) eqn:Same;[|discriminate];apply sy_value_eqb_spec in Same;subst index.
    unfold sy_stored in Stored;destruct (sy_body geo code table1 (sy_set prefix (src_column source) (SyConst Index column))) as [[table3 later]|] eqn:Rest;[|discriminate].
    destruct (sy_get later (src_index source)) as [index|] eqn:IndexFound;[|discriminate];destruct (sy_get later (src_value source)) as [stored|] eqn:Value;[|discriminate].
    injection Stored as <- -> <-;pose proof (sy_body_known _ _ _ _ _ _ Rest) as Known.
    assert (Ranged:column<upper) by lia.
    destruct loop_fuel as [|loop_fuel];cbn [run_typed_for] in Run;rewrite (proj2 (Z.ltb_lt _ _) Ranged) in Run;[discriminate|].
    destruct (signed_index_rangeb Index64 (column+1));[|discriminate].
    destruct (body column [] memory) as [[values middle]|r| |r|r] eqn:Body;cbn [check_typed_region_result bind_execution] in Run;try discriminate.
    destruct (runtime_arguments_check Index64 [] values) eqn:Check;[|discriminate];cbn [bind_execution] in Run.
    apply sy_arguments_nil in Check;subst values.
    unfold body in Body;cbn [bind_runtime_values] in Body;unfold bind_fresh in Body.
    destruct (local (src_column source)) as [old|] eqn:Free;cbn [bind_execution] in Body;[discriminate|].
    set (inner:=fun other=>if Nat.eqb other (src_column source) then Some (ScalarBinding (make_bits Index64 Index column)) else local other) in Body.
    assert (ColumnValue:make_bits Index64 Index column=Bits Index column)
      by (unfold make_bits;rewrite normalize_bits_small;[reflexivity|change (scalar_modulus Index64 Index) with modulus;lia]).
    pose proof Memory as [Agree Global].
    destruct (sy_add_const_means _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sy_means_extends _ _ _ _ _ _ _ _ _ _ _ _ _ Extends base_means) Place) as [-> PlaceMeans].
    set (symbolic:=sy_set prefix (src_column source) (SyConst Index column)) in Rest,Known.
    pose proof (sy_known_keeps _ _ _ _ _ _ _ first_pass) as KeepsF;pose proof (sy_known_adds _ _ _ _ _ _ _ first_pass) as AddsF.
    pose proof (sy_known_extends_any _ _ _ _ _ _ _ first_pass) as ExtF.
    pose proof (sy_run_fresh _ _ _ _ _ _ _ _ Body) as FreshF.
    assert (Inner:forall id,id<>src_column source -> inner id=local id) by (intros id Other;unfold inner;rewrite (proj2 (Nat.eqb_neq _ _) Other);reflexivity).
    assert (Prefix:forall id v b,sy_get prefix id=Some v -> inner id=Some b -> id<>src_column source /\ sy_get row_env id=Some v).
    { intros id v b Found Here;destruct (AddsF id ltac:(rewrite Found;discriminate)) as [Old|New];[|rewrite (FreshF _ New) in Here;discriminate].
      destruct (sy_get row_env id) as [v'|] eqn:Row';[|exfalso;exact (Old eq_refl)].
      rewrite (KeepsF _ _ Row') in Found;injection Found as <-;split;[|reflexivity].
      intros ->;exact (prefix_dom (src_column source) ltac:(rewrite Row';discriminate) Free). }
    assert (ColumnFree:sy_get prefix (src_column source)=None).
    { destruct (sy_get prefix (src_column source)) as [v|] eqn:Found;[|reflexivity].
      destruct (Prefix _ _ (ScalarBinding (make_bits Index64 Index column)) Found ltac:(unfold inner;rewrite Nat.eqb_refl;reflexivity)) as [Bad _];contradiction. }
    assert (AgreesS:agrees table symbolic inner).
    { intros id v b Found Here;unfold symbolic in Found;rewrite sy_get_set in Found.
      destruct (Nat.eqb_spec id (src_column source)) as [->|Other].
      - injection Found as <-;unfold inner in Here;rewrite Nat.eqb_refl in Here;injection Here as <-;rewrite ColumnValue;apply sy_const_means;apply value_wfb_spec;cbn;lia.
      - destruct (Prefix _ _ _ Found Here) as [_ Row'];rewrite (Inner _ Other) in Here.
        exact (sy_means_extends _ _ _ _ _ _ _ _ _ _ _ _ _ (sy_extends_trans _ _ _ ExtF Extends) (prefix_agrees _ _ _ Row' Here)). }
    assert (Agrees0:agrees row_table row_env inner).
    { intros id v b Found Here;destruct (Nat.eqb_spec id (src_column source)) as [->|Other].
      - exfalso;exact (prefix_dom (src_column source) ltac:(rewrite Found;discriminate) Free).
      - rewrite (Inner _ Other) in Here;exact (prefix_agrees _ _ _ Found Here). }
    assert (Dom0:sy_dom row_env inner).
    { intros id Bound;destruct (Nat.eqb_spec id (src_column source)) as [->|Other];[unfold inner;rewrite Nat.eqb_refl;discriminate|].
      rewrite (Inner _ Other);exact (prefix_dom _ Bound). }
    assert (KeepsS:sy_keeps prefix symbolic).
    { intros id v Found;unfold symbolic;rewrite sy_get_set;destruct (Nat.eqb_spec id (src_column source)) as [->|_];[congruence|exact Found]. }
    assert (Good':good table).
    { destruct Good as [Good|[-> _]];[exact Good|].
      exact (sy_first_good atoms row memory geo whole row_table row_env first_table prefix code first_pass _ _ _ _ _ _ Memory Body
        row_placed row_good Agrees0 Dom0 (sy_store_freeb_spec _ whole_free) output_is loads). }
    destruct (sy_split_source atoms row memory geo whole row_table row_env first_table prefix code first_pass _ _ _ _ _ _ _ _ _ _ Memory Known Body
      row_placed row_good Agrees0 Dom0 Placed Good' Extends AgreesS KeepsS output_is loads) as [fuel' [env' [Store [Good3 [Ext3 Agrees3]]]]].
    destruct (sy_store_run _ _ _ _ _ _ _ _ _ Store) as [binding [stored' [place' [middle' [View' [Value' [Index' [StoreM Result]]]]]]]].
    injection Result as <-.
    assert (ViewLater:sy_get later (src_view source)=Some (SyView output view_type)).
    { apply (sy_body_keeps _ _ _ _ _ _ Rest);unfold symbolic;rewrite sy_get_set.
      destruct (Nat.eqb_spec (src_view source) (src_column source)) as [Same|_];[|exact (KeepsF _ _ view_known)].
      exfalso;apply (prefix_dom (src_view source));[rewrite view_known;discriminate|rewrite Same;exact Free]. }
    destruct (Agrees3 _ _ _ ViewLater View') as [Raw _];cbn [sy_raw] in Raw;rewrite output_entry in Raw;injection Raw as <-.
    pose proof (Agrees3 _ _ _ IndexFound Index') as IndexMeans.
    injection (sy_means_unique _ _ _ _ _ _ _ _ _ _ _ _ _ IndexMeans (sy_means_extends _ _ _ _ _ _ _ _ _ _ _ _ _ Ext3 PlaceMeans)) as ->.
    pose proof (Agrees3 _ _ _ Value Value') as ValueMeans.
    pose proof (sy_store_memory _ _ _ _ _ _ _ _ _ _ StoreM output_layout Memory) as Memory'.
    destruct (IH _ _ _ _ _ _ _ _ _ Columns Run ltac:(lia) ltac:(lia) (sy_placed_extends _ _ _ _ _ _ _ _ _ _ _ _ Ext3 Placed) (or_introl Good3)
      (sy_extends_trans _ _ _ Extends Ext3) Memory') as [writes [Stores [MemoryN [GoodN [ExtN [Keep Cells]]]]]].
    assert (Key:Z.pos (Z.to_pos (column+1))=column+1) by (apply Z2Pos.id;lia).
    exists ((Bits Index ((start+column) mod modulus),stored')::writes);split;[econstructor;[exact StoreM|exact Stores]|].
    split;[exact MemoryN|split;[exact GoodN|split;[exact (sy_extends_trans _ _ _ Ext3 ExtN)|split]]].
    + intros key Below;rewrite (Keep key ltac:(lia)),PositiveMap.gso;[reflexivity|intros Bad;subst key;lia].
    + constructor;[split;[reflexivity|eexists _,_;split]|exact Cells].
      * rewrite (Keep (Z.to_pos (column+1)) ltac:(lia));apply PositiveMap.gss.
      * split;[exact (sy_means_extends _ _ _ _ _ _ _ _ _ _ _ _ _ ExtN (sy_means_extends _ _ _ _ _ _ _ _ _ _ _ _ _ Ext3 PlaceMeans))|
          exact (sy_means_extends _ _ _ _ _ _ _ _ _ _ _ _ _ ExtN ValueMeans)].
Qed.
End Row.

Lemma sy_add_index_means : forall atoms o geo table a x b y next place,good_at atoms table ->
  means_at atoms o table a (ScalarBinding (Bits Index x)) -> means_at atoms o table b (ScalarBinding (Bits Index y)) ->
  (exists node offset,a=SyIndex node offset) -> (exists node offset,b=SyIndex node offset) -> sy_binary geo table Add a b=Some (next,place) ->
  good_at atoms next /\ sy_extends table next /\ means_at atoms o next place (ScalarBinding (Bits Index ((x+y) mod modulus))).
Proof.
  intros atoms o geo table a x b y next place Good First Second [na [xa ->]] [nb [xb ->]] Binary;cbn [sy_binary] in Binary.
  destruct (sy_node true table (DefAdd na nb)) as [[grown added]|] eqn:Grown;[|discriminate];cbn [option_map] in Binary;injection Binary as <- <-.
  destruct (sy_means_index_value _ _ _ _ _ _ _ _ _ _ _ _ _ First) as [ta [va [FoundA [DenoteA Same]]]];injection Same as ->.
  destruct (sy_means_index_value _ _ _ _ _ _ _ _ _ _ _ _ _ Second) as [tb [vb [FoundB [DenoteB Same]]]];injection Same as ->.
  assert (Tree:sy_definition_tree table (DefAdd na nb)=Some (TreeAdd ta tb)) by (cbn [sy_definition_tree];rewrite FoundA,FoundB;reflexivity).
  assert (Value:sy_denote cfg owner snapshot entry atoms (TreeAdd ta tb)=Some (ScalarBinding (Bits Index ((va+vb) mod modulus))))
    by (cbn [sy_denote];rewrite DenoteA,DenoteB;reflexivity).
  assert (Defined:true=true -> forall tree,sy_definition_tree table (DefAdd na nb)=Some tree -> exists binding,sy_denote cfg owner snapshot entry atoms tree=Some binding)
    by (intros _ tree Same;rewrite Tree in Same;injection Same as <-;eexists;exact Value).
  destruct (sy_node_sound _ _ _ _ _ _ _ _ _ _ Good Grown Defined) as [Good' [Extends [tree [binding [Same [Found _]]]]]].
  rewrite Tree in Same;injection Same as <-.
  split;[exact Good'|split;[exact Extends|]].
  replace (((va+xa) mod modulus+(vb+xb) mod modulus) mod modulus) with (((va+vb) mod modulus+(xa+xb)) mod modulus)
    by (rewrite <-Zplus_mod,Zplus_mod_idemp_l;f_equal;lia).
  eapply sy_shift_means;eassumption.
Qed.

(** ** One row: the prefix, then the column loop *)
Section RowBody.
Variable row:Z.
Local Notation atoms:=(sy_atoms row 0).
Local Notation means:=(sy_means cfg owner snapshot entry atoms 0 row width groups).
Local Notation good:=(sy_good cfg owner snapshot entry atoms).
Local Notation placed:=(sy_placed cfg owner snapshot entry atoms 0 row width groups).
Local Notation agrees:=(sy_agrees cfg snapshot entry atoms 0 row width groups source_context).
Variables (geo:sy_geometry) (source:sy_source) (table:sy_table) (root:sy_environment) (env:runtime_environment) (base:sy_value) (start columns:Z)
  (view_type:runtime_type) (prefix body:list structured_instruction).
Hypothesis root_placed:placed geo table.
Hypothesis root_good:good table.
Hypothesis root_agrees:agrees table root env.
Hypothesis root_dom:sy_dom root env.
Hypothesis root_low:sy_get root (src_low source)=Some (SyConst Index 0).
Hypothesis root_step:sy_get root (src_step source)=Some (SyConst Index 1).
Hypothesis root_columns:sy_get root (src_columns source)=Some (SyConst Index columns).
Hypothesis root_view:sy_get root (src_view source)=Some (SyView output view_type).
Hypothesis columns_range:0<columns<2147483648.
Hypothesis row_range:0<=row<9223372036854775808.
Hypothesis base_means:means table base (ScalarBinding (Bits Index start)).
Hypothesis output_is:output=geo_output geo.
Hypothesis loads:geo_loads geo=true.

Lemma sy_row_source : forall after penv first fenv rest next cells fuel memory values final,
  sy_known geo prefix table (sy_set root (src_row source) (SyIndex (geo_row geo) 0))=(after,penv,[]) ->
  sy_store_freeb body=true -> sy_known geo body after penv=(first,fenv,rest) ->
  sy_columns geo source rest fenv base (Z.to_nat columns) 0 first (PositiveMap.empty _)=Some (next,cells) ->
  bind_execution (bind_runtime_values env [src_row source] [ScalarBinding (make_bits Index64 Index row)])
    (fun local=>eval_region_in_context fuel Index64 cfg source_context YieldExit []
      (sy_prepend prefix (RegionDo (ForInstruction (src_low source) (src_columns source) (src_step source) (src_column source) [] [] [] []
        (sy_prepend body (RegionDo (StoreInstruction (src_view source) (src_value source) [src_index source]) (RegionEnd YieldExit []))))
        (RegionEnd YieldExit []))) local memory)=Returned (values,final) ->
  sy_memory_ok snapshot forbidden memory ->
  values=[] /\ exists writes,sy_stores memory writes final /\ sy_memory_ok snapshot forbidden final /\ good next /\ sy_extends table next /\
    Forall2 (fun column write=>fst write=Bits Index ((start+column) mod modulus) /\
      exists index value,PositiveMap.find (Z.to_pos (column+1)) cells=Some (index,value) /\ means next index (ScalarBinding (fst write)) /\ means next value (snd write)) (sy_range 0 (Z.to_nat columns)) writes.
Proof.
  intros after penv first fenv rest next cells fuel memory values final Known StoreFree First Columns Run Memory.
  cbn [bind_runtime_values] in Run;unfold bind_fresh in Run;destruct (env (src_row source)) as [old|] eqn:Free;cbn [bind_execution] in Run;[discriminate|].
  set (local:=fun other=>if Nat.eqb other (src_row source) then Some (ScalarBinding (make_bits Index64 Index row)) else env other) in Run.
  pose proof Memory as [Agree Global].
  assert (RowMeans:means table (SyIndex (geo_row geo) 0) (ScalarBinding (Bits Index row))).
  { change (SyIndex (geo_row geo) 0) with (sy_shift (geo_row geo) 0).
    assert (Shift:means table (sy_shift (geo_row geo) 0) (ScalarBinding (Bits Index ((row+0) mod modulus))))
      by (eapply sy_shift_means;[exact (placed_row _ _ _ _ _ _ _ _ _ _ _ root_placed)|cbn [sy_denote sy_atoms];rewrite sy_index_small by lia;reflexivity]).
    rewrite Z.add_0_r,Z.mod_small in Shift by lia;exact Shift. }
  set (symbolic:=sy_set root (src_row source) (SyIndex (geo_row geo) 0)) in Known.
  assert (Agrees:agrees table symbolic local).
  { intros id v b Found Here;unfold symbolic in Found;rewrite sy_get_set in Found;unfold local in Here.
    destruct (Nat.eqb_spec id (src_row source)) as [->|Other].
    - injection Found as <-;injection Here as <-;rewrite sy_make_index by lia;exact RowMeans.
    - exact (root_agrees _ _ _ Found Here). }
  assert (Dom:sy_dom symbolic local).
  { intros other Bound;unfold symbolic in Bound;rewrite sy_get_set in Bound;unfold local;cbv beta.
    destruct (Nat.eqb other (src_row source));[discriminate|exact (root_dom _ Bound)]. }
  destruct (sy_known_source cfg snapshot entry atoms 0 row width groups source_context memory forbidden output checked Agree Global apart
    _ _ _ _ _ _ _ _ _ _ _ _ Known Run root_placed root_good Agrees Dom output_is loads) as [fuel1 [penv' [Rest [Good1 [Ext1 [Agrees1 [Dom1 _]]]]]]].
  assert (Kept:forall id value,id<>src_row source -> sy_get root id=Some value -> sy_get penv id=Some value).
  { intros id value Other Found;apply (sy_known_keeps _ _ _ _ _ _ _ Known);unfold symbolic;rewrite sy_get_set.
    rewrite (proj2 (Nat.eqb_neq _ _) Other);exact Found. }
  assert (NotRow:forall id value,sy_get root id=Some value -> id<>src_row source).
  { intros id value Found Same;subst id;exact (root_dom _ ltac:(rewrite Found;discriminate) Free). }
  pose proof (Kept _ _ (NotRow _ _ root_low) root_low) as Low.
  pose proof (Kept _ _ (NotRow _ _ root_step) root_step) as Step.
  pose proof (Kept _ _ (NotRow _ _ root_columns) root_columns) as Upper.
  pose proof (Kept _ _ (NotRow _ _ root_view) root_view) as View.
  destruct fuel1 as [|fuel1];cbn [eval_region_in_context] in Rest;rewrite checked in Rest;cbn [bind_execution] in Rest;[discriminate|].
  unfold eval_instruction_in_context in Rest;rewrite checked in Rest;cbn [bind_execution] in Rest.
  destruct (lookup_scalar penv' (src_low source)) as [lo|r| |r|r] eqn:CLow;cbn [bind_execution] in Rest;try discriminate.
  destruct (lookup_scalar penv' (src_columns source)) as [hi|r| |r|r] eqn:CHigh;cbn [bind_execution] in Rest;try discriminate.
  destruct (lookup_scalar penv' (src_step source)) as [delta|r| |r|r] eqn:CStep;cbn [bind_execution] in Rest;try discriminate.
  rewrite (sy_const_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Agrees1 Low CLow) in Rest.
  rewrite (sy_const_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Agrees1 Upper CHigh) in Rest.
  rewrite (sy_const_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Agrees1 Step CStep) in Rest.
  cbn [lookup_bindings bind_execution List.length Nat.eqb andb] in Rest.
  unfold bind_instruction_results,eval_runtime_for,eval_typed_for in Rest.
  destruct (_&&_);[|discriminate].
  rewrite (sy_signed_small columns),(sy_signed_small 0),(sy_signed_small 1) in Rest by lia;cbn [Z.ltb Z.compare] in Rest.
  match type of Rest with context [run_typed_for ?f ?iw ?check ?loop 0 columns 1 [] memory]=>
    destruct (run_typed_for f iw check loop 0 columns 1 [] memory) as [[out middle]|r| |r|r] eqn:Loop end;cbn [bind_execution] in Rest;try discriminate.
  destruct out as [|value out];cbn [bind_runtime_values bind_execution] in Rest;[|discriminate].
  destruct fuel1 as [|fuel1];cbn [eval_region_in_context] in Rest;rewrite checked in Rest;cbn [bind_execution] in Rest;[discriminate|].
  cbn [exit_eqb lookup_bindings bind_execution] in Rest;unfold check_runtime_region_result,check_typed_region_result in Rest;cbn in Rest.
  injection Rest as <- <-;split;[reflexivity|].
  pose proof (sy_known_extends_any _ _ _ _ _ _ _ First) as ExtF.
  assert (Positive:(0<Z.to_nat columns)%nat) by lia.
  destruct (sy_row_columns row geo source body rest after first penv fenv penv' base start _ columns view_type StoreFree First
    (sy_placed_extends _ _ _ _ _ _ _ _ _ _ _ _ Ext1 root_placed) Good1 Agrees1 Dom1
    (sy_means_extends _ _ _ _ _ _ _ _ _ _ _ _ _ (sy_extends_trans _ _ _ Ext1 ExtF) base_means) View output_is loads ltac:(lia)
    _ _ _ _ _ _ _ _ _ _ Columns Loop ltac:(lia) ltac:(lia) (sy_placed_extends _ _ _ _ _ _ _ _ _ _ _ _ (sy_extends_trans _ _ _ Ext1 ExtF) root_placed)
    (or_intror (conj eq_refl Positive)) (sy_extends_refl _) Memory)
    as [writes [Stores [MemoryN [GoodN [ExtN [_ Cells]]]]]].
  exists writes;split;[exact Stores|split;[exact MemoryN|split;[exact GoodN|split;[exact (sy_extends_trans _ _ _ (sy_extends_trans _ _ _ Ext1 ExtF) ExtN)|exact Cells]]]].
Qed.
End RowBody.

(** ** Every row: the outer loop of row kernels *)
Lemma sy_rows_source : forall geo source table root env base (start:Z->Z) columns rows view_type after penv first fenv rest next cells
  fuel loop_fuel memory out final,
  (forall row,0<=row<rows -> placed_at (sy_atoms row 0) row geo table /\ good_at (sy_atoms row 0) table /\
    agrees_at (sy_atoms row 0) row table root env /\ means_at (sy_atoms row 0) row table base (ScalarBinding (Bits Index (start row)))) ->
  sy_dom root env ->
  sy_get root (src_low source)=Some (SyConst Index 0) -> sy_get root (src_step source)=Some (SyConst Index 1) ->
  sy_get root (src_columns source)=Some (SyConst Index columns) -> sy_get root (src_view source)=Some (SyView output view_type) ->
  0<columns<2147483648 -> rows<=9223372036854775808 -> output=geo_output geo -> geo_loads geo=true ->
  sy_known geo (src_prefix source) table (sy_set root (src_row source) (SyIndex (geo_row geo) 0))=(after,penv,[]) ->
  sy_store_freeb (src_body source)=true -> sy_known geo (src_body source) after penv=(first,fenv,rest) ->
  sy_columns geo source rest fenv base (Z.to_nat columns) 0 first (PositiveMap.empty _)=Some (next,cells) ->
  run_typed_for loop_fuel Index64 (runtime_arguments_check Index64 [])
    (fun iv carried memory=>bind_execution (bind_runtime_values env [src_row source] (ScalarBinding (make_bits Index64 Index iv)::carried))
      (fun local=>eval_region_in_context fuel Index64 cfg source_context YieldExit [] (sy_outer source) local memory)) 0 rows 1 [] memory=Returned (out,final) ->
  sy_memory_ok snapshot forbidden memory ->
  out=[] /\ exists blocks,sy_stores memory (concat blocks) final /\ sy_memory_ok snapshot forbidden final /\
    Forall2 (fun row writes=>good_at (sy_atoms row 0) next /\ sy_extends table next /\
      Forall2 (fun column write=>fst write=Bits Index ((start row+column) mod modulus) /\
        exists index value,PositiveMap.find (Z.to_pos (column+1)) cells=Some (index,value) /\ means_at (sy_atoms row 0) row next index (ScalarBinding (fst write)) /\
          means_at (sy_atoms row 0) row next value (snd write))
        (sy_range 0 (Z.to_nat columns)) writes) (sy_range 0 (Z.to_nat rows)) blocks.
Proof.
  intros geo source table root env base start columns rows view_type after penv first fenv rest next cells fuel loop_fuel memory out final
    Each Dom Low Step Upper View Columns Rows Output Loads Known StoreFree First Cells Run Memory.
  match type of Run with run_typed_for _ _ _ ?b _ _ _ _ _=_=>set (body:=b) in Run end.
  set (P:=fun row writes=>good_at (sy_atoms row 0) next /\ sy_extends table next /\
      Forall2 (fun column write=>fst write=Bits Index ((start row+column) mod modulus) /\
        exists index value,PositiveMap.find (Z.to_pos (column+1)) cells=Some (index,value) /\ means_at (sy_atoms row 0) row next index (ScalarBinding (fst write)) /\
          means_at (sy_atoms row 0) row next value (snd write))
        (sy_range 0 (Z.to_nat columns)) writes).
  assert (EachRow:forall iv memory values final,0<=iv<rows -> sy_memory_ok snapshot forbidden memory -> body iv [] memory=Returned (values,final) ->
    values=[] /\ exists writes,sy_stores memory writes final /\ sy_memory_ok snapshot forbidden final /\ P iv writes).
  { intros row memory' values final' Range Memory' Body.
    destruct (Each row Range) as [Placed [Good [Agrees Base]]].
    destruct (sy_row_source row geo source table root env base (start row) columns view_type (src_prefix source) (src_body source)
      Placed Good Agrees Dom Low Step Upper View Columns ltac:(lia) Base Output Loads after penv first fenv rest next cells fuel memory' values final' Known StoreFree First Cells Body Memory')
      as [Values [writes [StoresR [MemoryR [GoodN [ExtN CellsR]]]]]].
    split;[exact Values|exists writes;split;[exact StoresR|split;[exact MemoryR|split;[exact GoodN|split;[exact ExtN|exact CellsR]]]]]. }
  destruct (sy_loop_stores body P rows EachRow (Z.to_nat rows) 0 loop_fuel memory out final Run ltac:(rewrite Z.sub_0_r;reflexivity) ltac:(lia) Memory)
    as [Out [blocks [Blocks [Stores MemoryN]]]].
  split;[exact Out|exists blocks;split;[exact Stores|split;[exact MemoryN|exact Blocks]]].
Qed.

(** ** The columns of one fold row: one symbolic body, a valuation per column *)
Section Fold.
Variable row:Z.
Variables (geo:sy_geometry) (source:sy_source) (code:list structured_instruction) (table2 table3 table4:sy_table) (prefix:sy_environment)
  (local:runtime_environment) (base place value:sy_value) (start:Z) (fuel:nat) (upper:Z) (view_type:runtime_type).
Hypothesis place_step:sy_binary geo table2 Add base (SyIndex (geo_column geo) 0)=Some (table3,place).
Hypothesis stored_step:sy_stored geo source code table3 (sy_set prefix (src_column source) (SyIndex (geo_column geo) 0))=
  Some (table4,(place,value)).
Hypothesis each:forall column,0<=column<upper ->
  placed_at (sy_atoms row column) (row*upper+column) geo table2 /\ good_at (sy_atoms row column) table2 /\
  agrees_at (sy_atoms row column) (row*upper+column) table2 prefix local.
Hypothesis prefix_dom:sy_dom prefix local.
Hypothesis base_means:forall column,0<=column<upper -> means_at (sy_atoms row column) (row*upper+column) table2 base (ScalarBinding (Bits Index start)).
Hypothesis base_index:exists node offset,base=SyIndex node offset.
Hypothesis view_known:sy_get prefix (src_view source)=Some (SyView output view_type).
Hypothesis output_is:output=geo_output geo.
Hypothesis loads:geo_loads geo=true.
Hypothesis upper_range:upper<modulus.
Let body iv carried memory:=bind_execution (bind_runtime_values local [src_column source] (ScalarBinding (make_bits Index64 Index iv)::carried))
  (fun inner=>eval_region_in_context fuel Index64 cfg source_context YieldExit []
    (sy_prepend code (RegionDo (StoreInstruction (src_view source) (src_value source) [src_index source]) (RegionEnd YieldExit []))) inner memory).

Lemma sy_fold_columns : forall count column loop_fuel memory out final,
  run_typed_for loop_fuel Index64 (runtime_arguments_check Index64 []) body column upper 1 [] memory=Returned (out,final) ->
  count=Z.to_nat (upper-column) -> 0<=column -> sy_memory_ok snapshot forbidden memory ->
  exists writes,sy_stores memory writes final /\ sy_memory_ok snapshot forbidden final /\
    Forall2 (fun column write=>fst write=Bits Index ((start+column) mod modulus) /\ good_at (sy_atoms row column) table4 /\
      means_at (sy_atoms row column) (row*upper+column) table4 place (ScalarBinding (fst write)) /\
      means_at (sy_atoms row column) (row*upper+column) table4 value (snd write)) (sy_range column count) writes.
Proof.
  pose proof stored_step as Stored;unfold sy_stored in Stored.
  destruct (sy_body geo code table3 (sy_set prefix (src_column source) (SyIndex (geo_column geo) 0))) as [[table4' later]|] eqn:Rest;[|discriminate].
  destruct (sy_get later (src_index source)) as [index|] eqn:IndexFound;[|discriminate];destruct (sy_get later (src_value source)) as [stored|] eqn:ValueFound;[|discriminate].
  injection Stored as <- <- <-;pose proof (sy_body_known _ _ _ _ _ _ Rest) as Known.
  induction count as [|count IH];intros column loop_fuel memory out final Run Count Low Memory;cbn [sy_range].
  - rewrite run_typed_for_zero_iterations in Run by lia;injection Run as _ <-.
    exists [];split;[constructor|split;[exact Memory|constructor]].
  - assert (Ranged:column<upper) by lia.
    destruct loop_fuel as [|loop_fuel];cbn [run_typed_for] in Run;rewrite (proj2 (Z.ltb_lt _ _) Ranged) in Run;[discriminate|].
    destruct (signed_index_rangeb Index64 (column+1));[|discriminate].
    destruct (body column [] memory) as [[values middle]|r| |r|r] eqn:Body;cbn [check_typed_region_result bind_execution] in Run;try discriminate.
    destruct (runtime_arguments_check Index64 [] values) eqn:Check;[|discriminate];cbn [bind_execution] in Run.
    apply sy_arguments_nil in Check;subst values.
    unfold body in Body;cbn [bind_runtime_values] in Body;unfold bind_fresh in Body.
    destruct (local (src_column source)) as [old|] eqn:Free;cbn [bind_execution] in Body;[discriminate|].
    set (inner:=fun other=>if Nat.eqb other (src_column source) then Some (ScalarBinding (make_bits Index64 Index column)) else local other) in Body.
    assert (Grows:sy_grows local inner) by (intros id b Here;unfold inner;destruct (Nat.eqb_spec id (src_column source)) as [->|_];[congruence|exact Here]).
    assert (ColumnValue:make_bits Index64 Index column=Bits Index column)
      by (unfold make_bits;rewrite normalize_bits_small;[reflexivity|change (scalar_modulus Index64 Index) with modulus;lia]).
    pose proof Memory as [Agree Global].
    destruct (each column ltac:(lia)) as [Placed2 [Good2 Agrees2]].
    assert (ColumnMeans:means_at (sy_atoms row column) (row*upper+column) table2 (SyIndex (geo_column geo) 0) (ScalarBinding (Bits Index column))).
    { change (SyIndex (geo_column geo) 0) with (sy_shift (geo_column geo) 0).
      assert (Shift:means_at (sy_atoms row column) (row*upper+column) table2 (sy_shift (geo_column geo) 0) (ScalarBinding (Bits Index ((column+0) mod modulus))))
        by (eapply sy_shift_means;[exact (placed_column _ _ _ _ _ _ _ _ _ _ _ Placed2)|cbn [sy_denote sy_atoms];rewrite sy_index_small by lia;reflexivity]).
      rewrite Z.add_0_r,Z.mod_small in Shift by lia;exact Shift. }
    destruct (sy_add_index_means _ _ _ _ _ _ _ _ _ _ Good2 (base_means column ltac:(lia)) ColumnMeans base_index (ex_intro _ _ (ex_intro _ _ eq_refl)) place_step)
      as [Good3 [Ext3 PlaceMeans]].
    set (symbolic:=sy_set prefix (src_column source) (SyIndex (geo_column geo) 0)) in Rest,Known.
    assert (AgreesS:agrees_at (sy_atoms row column) (row*upper+column) table3 symbolic inner).
    { intros id v b Found Here;unfold symbolic in Found;rewrite sy_get_set in Found;unfold inner in Here.
      destruct (Nat.eqb_spec id (src_column source)) as [->|Other].
      - injection Found as <-;injection Here as <-;rewrite ColumnValue;exact (sy_means_extends _ _ _ _ _ _ _ _ _ _ _ _ _ Ext3 ColumnMeans).
      - exact (sy_means_extends _ _ _ _ _ _ _ _ _ _ _ _ _ Ext3 (Agrees2 _ _ _ Found Here)). }
    assert (DomS:sy_dom symbolic inner).
    { intros other Bound;unfold symbolic in Bound;rewrite sy_get_set in Bound;unfold inner;cbv beta.
      destruct (Nat.eqb other (src_column source));[discriminate|exact (prefix_dom _ Bound)]. }
    destruct (sy_known_source cfg snapshot entry (sy_atoms row column) 0 (row*upper+column) width groups source_context memory forbidden output checked Agree Global apart
      _ _ _ _ _ _ _ _ _ _ _ _ Known Body (sy_placed_extends _ _ _ _ _ _ _ _ _ _ _ _ Ext3 Placed2) Good3 AgreesS DomS output_is loads)
      as [fuel' [env' [Store [Good4 [Ext4 [Agrees4 _]]]]]].
    destruct (sy_store_run _ _ _ _ _ _ _ _ _ Store) as [binding [stored' [place' [middle' [View' [Value' [Index' [StoreM Result]]]]]]]].
    injection Result as <-.
    assert (ViewLater:sy_get later (src_view source)=Some (SyView output view_type)).
    { apply (sy_body_keeps _ _ _ _ _ _ Rest);unfold symbolic;rewrite sy_get_set.
      destruct (Nat.eqb_spec (src_view source) (src_column source)) as [Same|_];[|exact view_known].
      exfalso;apply (prefix_dom (src_view source));[rewrite view_known;discriminate|rewrite Same;exact Free]. }
    destruct (Agrees4 _ _ _ ViewLater View') as [Raw _];cbn [sy_raw] in Raw;rewrite output_entry in Raw;injection Raw as <-.
    pose proof (Agrees4 _ _ _ IndexFound Index') as IndexMeans.
    injection (sy_means_unique _ _ _ _ _ _ _ _ _ _ _ _ _ IndexMeans (sy_means_extends _ _ _ _ _ _ _ _ _ _ _ _ _ Ext4 PlaceMeans)) as ->.
    pose proof (Agrees4 _ _ _ ValueFound Value') as ValueMeans.
    pose proof (sy_store_memory _ _ _ _ _ _ _ _ _ _ StoreM output_layout Memory) as Memory'.
    destruct (IH _ _ _ _ _ Run ltac:(lia) ltac:(lia) Memory') as [writes [Stores [MemoryN Cells]]].
    exists ((Bits Index ((start+column) mod modulus),stored')::writes);split;[econstructor;[exact StoreM|exact Stores]|].
    split;[exact MemoryN|constructor;[split;[reflexivity|split;[exact Good4|split;[exact (sy_means_extends _ _ _ _ _ _ _ _ _ _ _ _ _ Ext4 PlaceMeans)|exact ValueMeans]]]|exact Cells]].
Qed.
End Fold.

(** ** One fold row: the prefix for every column's valuation, then the column loop *)
Section FoldBody.
Variable row:Z.
Variables (geo:sy_geometry) (source:sy_source) (table:sy_table) (root:sy_environment) (env:runtime_environment) (base:sy_value) (start columns:Z)
  (view_type:runtime_type) (prefix body:list structured_instruction).
Hypothesis root_each:forall column,0<=column<columns ->
  placed_at (sy_atoms row column) (row*columns+column) geo table /\ good_at (sy_atoms row column) table /\
  agrees_at (sy_atoms row column) (row*columns+column) table root env.
Hypothesis root_dom:sy_dom root env.
Hypothesis root_low:sy_get root (src_low source)=Some (SyConst Index 0).
Hypothesis root_step:sy_get root (src_step source)=Some (SyConst Index 1).
Hypothesis root_columns:sy_get root (src_columns source)=Some (SyConst Index columns).
Hypothesis root_view:sy_get root (src_view source)=Some (SyView output view_type).
Hypothesis columns_range:0<columns<2147483648.
Hypothesis row_range:0<=row<9223372036854775808.
Hypothesis base_means:forall column,0<=column<columns -> means_at (sy_atoms row column) (row*columns+column) table base (ScalarBinding (Bits Index start)).
Hypothesis base_index:exists node offset,base=SyIndex node offset.
Hypothesis output_is:output=geo_output geo.
Hypothesis loads:geo_loads geo=true.

Lemma sy_fold_row_source : forall after penv table3 place table4 value fuel memory values final,
  sy_known geo prefix table (sy_set root (src_row source) (SyIndex (geo_row geo) 0))=(after,penv,[]) ->
  sy_binary geo after Add base (SyIndex (geo_column geo) 0)=Some (table3,place) ->
  sy_stored geo source body table3 (sy_set penv (src_column source) (SyIndex (geo_column geo) 0))=Some (table4,(place,value)) ->
  bind_execution (bind_runtime_values env [src_row source] [ScalarBinding (make_bits Index64 Index row)])
    (fun local=>eval_region_in_context fuel Index64 cfg source_context YieldExit []
      (sy_prepend prefix (RegionDo (ForInstruction (src_low source) (src_columns source) (src_step source) (src_column source) [] [] [] []
        (sy_prepend body (RegionDo (StoreInstruction (src_view source) (src_value source) [src_index source]) (RegionEnd YieldExit []))))
        (RegionEnd YieldExit []))) local memory)=Returned (values,final) ->
  sy_memory_ok snapshot forbidden memory ->
  values=[] /\ exists writes,sy_stores memory writes final /\ sy_memory_ok snapshot forbidden final /\
    Forall2 (fun column write=>fst write=Bits Index ((start+column) mod modulus) /\ good_at (sy_atoms row column) table4 /\
      means_at (sy_atoms row column) (row*columns+column) table4 place (ScalarBinding (fst write)) /\
      means_at (sy_atoms row column) (row*columns+column) table4 value (snd write)) (sy_range 0 (Z.to_nat columns)) writes.
Proof.
  intros after penv table3 place table4 value fuel memory values final Known Place Stored Run Memory.
  cbn [bind_runtime_values] in Run;unfold bind_fresh in Run;destruct (env (src_row source)) as [old|] eqn:Free;cbn [bind_execution] in Run;[discriminate|].
  set (local:=fun other=>if Nat.eqb other (src_row source) then Some (ScalarBinding (make_bits Index64 Index row)) else env other) in Run.
  set (symbolic:=sy_set root (src_row source) (SyIndex (geo_row geo) 0)) in Known.
  set (valid:=fun atoms o=>exists column,0<=column<columns /\ atoms=sy_atoms row column /\ o=row*columns+column).
  assert (Each:forall atoms o,valid atoms o -> placed_at atoms o geo table /\ good_at atoms table /\ agrees_at atoms o table symbolic local).
  { intros atoms o [column [Range [-> ->]]];destruct (root_each column Range) as [Placed [Good Agrees]].
    split;[exact Placed|split;[exact Good|]].
    assert (RowMeans:means_at (sy_atoms row column) (row*columns+column) table (SyIndex (geo_row geo) 0) (ScalarBinding (Bits Index row))).
    { change (SyIndex (geo_row geo) 0) with (sy_shift (geo_row geo) 0).
      assert (Shift:means_at (sy_atoms row column) (row*columns+column) table (sy_shift (geo_row geo) 0) (ScalarBinding (Bits Index ((row+0) mod modulus))))
        by (eapply sy_shift_means;[exact (placed_row _ _ _ _ _ _ _ _ _ _ _ Placed)|cbn [sy_denote sy_atoms];rewrite sy_index_small by lia;reflexivity]).
      rewrite Z.add_0_r,Z.mod_small in Shift by lia;exact Shift. }
    intros id v b Found Here;unfold symbolic in Found;rewrite sy_get_set in Found;unfold local in Here.
    destruct (Nat.eqb_spec id (src_row source)) as [->|Other].
    - injection Found as <-;injection Here as <-;rewrite sy_make_index by lia;exact RowMeans.
    - exact (Agrees _ _ _ Found Here). }
  assert (Dom:sy_dom symbolic local).
  { intros other Bound;unfold symbolic in Bound;rewrite sy_get_set in Bound;unfold local;cbv beta.
    destruct (Nat.eqb other (src_row source));[discriminate|exact (root_dom _ Bound)]. }
  assert (Valid0:valid (sy_atoms row 0) (row*columns+0)) by (exists 0;split;[lia|split;reflexivity]).
  destruct (sy_known_source_all valid memory _ _ _ _ _ _ _ _ _ _ _ _ Memory (ex_intro _ _ (ex_intro _ _ Valid0))
    Known Run Each Dom output_is loads) as [fuel1 [penv' [Rest [Ext1 [Dom1 [_ After]]]]]].
  assert (Kept:forall id value,id<>src_row source -> sy_get root id=Some value -> sy_get penv id=Some value).
  { intros id v Other Found;apply (sy_known_keeps _ _ _ _ _ _ _ Known);unfold symbolic;rewrite sy_get_set.
    rewrite (proj2 (Nat.eqb_neq _ _) Other);exact Found. }
  assert (NotRow:forall id value,sy_get root id=Some value -> id<>src_row source).
  { intros id v Found Same;subst id;exact (root_dom _ ltac:(rewrite Found;discriminate) Free). }
  pose proof (Kept _ _ (NotRow _ _ root_low) root_low) as Low.
  pose proof (Kept _ _ (NotRow _ _ root_step) root_step) as Step.
  pose proof (Kept _ _ (NotRow _ _ root_columns) root_columns) as Upper.
  pose proof (Kept _ _ (NotRow _ _ root_view) root_view) as View.
  destruct (After _ _ Valid0) as [_ Agrees0].
  destruct fuel1 as [|fuel1];cbn [eval_region_in_context] in Rest;rewrite checked in Rest;cbn [bind_execution] in Rest;[discriminate|].
  unfold eval_instruction_in_context in Rest;rewrite checked in Rest;cbn [bind_execution] in Rest.
  destruct (lookup_scalar penv' (src_low source)) as [lo|r| |r|r] eqn:CLow;cbn [bind_execution] in Rest;try discriminate.
  destruct (lookup_scalar penv' (src_columns source)) as [hi|r| |r|r] eqn:CHigh;cbn [bind_execution] in Rest;try discriminate.
  destruct (lookup_scalar penv' (src_step source)) as [delta|r| |r|r] eqn:CStep;cbn [bind_execution] in Rest;try discriminate.
  rewrite (sy_const_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Agrees0 Low CLow) in Rest.
  rewrite (sy_const_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Agrees0 Upper CHigh) in Rest.
  rewrite (sy_const_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Agrees0 Step CStep) in Rest.
  cbn [lookup_bindings bind_execution List.length Nat.eqb andb] in Rest.
  unfold bind_instruction_results,eval_runtime_for,eval_typed_for in Rest.
  destruct (_&&_);[|discriminate].
  rewrite (sy_signed_small columns),(sy_signed_small 0),(sy_signed_small 1) in Rest by lia;cbn [Z.ltb Z.compare] in Rest.
  match type of Rest with context [run_typed_for ?f ?iw ?check ?loop 0 columns 1 [] memory]=>
    destruct (run_typed_for f iw check loop 0 columns 1 [] memory) as [[out middle]|r| |r|r] eqn:Loop end;cbn [bind_execution] in Rest;try discriminate.
  destruct out as [|v out];cbn [bind_runtime_values bind_execution] in Rest;[|discriminate].
  destruct fuel1 as [|fuel1];cbn [eval_region_in_context] in Rest;rewrite checked in Rest;cbn [bind_execution] in Rest;[discriminate|].
  cbn [exit_eqb lookup_bindings bind_execution] in Rest;unfold check_runtime_region_result,check_typed_region_result in Rest;cbn in Rest.
  injection Rest as <- <-;split;[reflexivity|].
  assert (EachCol:forall column,0<=column<columns ->
    placed_at (sy_atoms row column) (row*columns+column) geo after /\ good_at (sy_atoms row column) after /\
    agrees_at (sy_atoms row column) (row*columns+column) after penv penv').
  { intros column Range;assert (ValidC:valid (sy_atoms row column) (row*columns+column)) by (exists column;split;[exact Range|split;reflexivity]).
    destruct (After _ _ ValidC) as [Good Agrees].
    split;[exact (sy_placed_extends _ _ _ _ _ _ _ _ _ _ _ _ Ext1 (proj1 (root_each column Range)))|split;[exact Good|exact Agrees]]. }
  destruct (sy_fold_columns row geo source body after table3 table4 penv penv' base place value start _ columns view_type Place Stored EachCol Dom1
    (fun column Range=>sy_means_extends _ _ _ _ _ _ _ _ _ _ _ _ _ Ext1 (base_means column Range)) base_index View output_is loads ltac:(lia)
    (Z.to_nat columns) 0 _ _ _ _ Loop (f_equal Z.to_nat (eq_sym (Z.sub_0_r columns))) ltac:(lia) Memory) as [writes [Stores [MemoryN Cells]]].
  exists writes;split;[exact Stores|split;[exact MemoryN|exact Cells]].
Qed.
End FoldBody.

(** ** The whole row kernel: the root, then the loop over rows *)
Lemma sy_rows_whole : forall w source row column t3 entry0 t4 root rows columns view_type t6 base t7 penv first fenv rest next cells env fuel memory values final,
  width=Z.of_nat w ->
  sy_known (sy_geo false w groups output row column SyBlock 0 false true) (src_root source) t3 entry0=(t4,root,[]) ->
  sy_get root (src_zero source)=Some (SyConst Index 0) -> sy_get root (src_one source)=Some (SyConst Index 1) ->
  sy_get root (src_low source)=Some (SyConst Index 0) -> sy_get root (src_step source)=Some (SyConst Index 1) ->
  sy_get root (src_rows source)=Some rows -> sy_get root (src_columns source)=Some (SyConst Index columns) ->
  sy_get root (src_view source)=Some (SyView output view_type) -> 0<columns<2147483648 ->
  sy_scale t4 row 0 columns=Some (t6,base) ->
  sy_known (sy_geo false w groups output row column rows columns true true) (src_prefix source) t6 (sy_set root (src_row source) (SyIndex row 0))=(t7,penv,[]) ->
  sy_store_freeb (src_body source)=true ->
  sy_known (sy_geo false w groups output row column rows columns true true) (src_body source) t7 penv=(first,fenv,rest) ->
  sy_columns (sy_geo false w groups output row column rows columns true true) source rest fenv base (Z.to_nat columns) 0 first (PositiveMap.empty _)=
    Some (next,cells) ->
  (forall r,0<=r<9223372036854775808 -> placed_at (sy_atoms r 0) r (sy_geo false w groups output row column SyBlock 0 false true) t3 /\
    good_at (sy_atoms r 0) t3 /\ agrees_at (sy_atoms r 0) r t3 entry0 env) ->
  sy_dom entry0 env ->
  eval_region_in_context fuel Index64 cfg source_context ReturnExit [] (sy_whole source) env memory=Returned (values,final) ->
  sy_memory_ok snapshot forbidden memory ->
  values=[] /\ exists bound blocks,0<=bound<modulus /\
    (forall r,0<=r<9223372036854775808 -> means_at (sy_atoms r 0) r t4 rows (ScalarBinding (Bits Index bound))) /\
    (forall r,0<=r<9223372036854775808 -> good_at (sy_atoms r 0) t4 /\ means_at (sy_atoms r 0) r t4 rows (ScalarBinding (Bits Index bound))) /\
    sy_stores memory (concat blocks) final /\ sy_memory_ok snapshot forbidden final /\
    Forall2 (fun r writes=>good_at (sy_atoms r 0) next /\ sy_extends t6 next /\
      Forall2 (fun column write=>fst write=Bits Index ((((r+0) mod modulus*columns) mod modulus+column) mod modulus) /\
        exists index value,PositiveMap.find (Z.to_pos (column+1)) cells=Some (index,value) /\ means_at (sy_atoms r 0) r next index (ScalarBinding (fst write)) /\
          means_at (sy_atoms r 0) r next value (snd write))
        (sy_range 0 (Z.to_nat columns)) writes) (sy_range 0 (Z.to_nat (signed_bits Index64 Index bound))) blocks.
Proof.
  intros w source row column t3 entry0 t4 root rows columns view_type t6 base t7 penv first fenv rest next cells env fuel memory values final
    Width Root Zero One Low Step Rows Upper View Columns Scale Prefix StoreFree First Cells Each Dom Run Memory.
  set (start:=sy_geo false w groups output row column SyBlock 0 false true) in *.
  set (geo:=sy_geo false w groups output row column rows columns true true) in *.
  set (valid:=fun atoms o=>exists r,0<=r<9223372036854775808 /\ atoms=sy_atoms r 0 /\ o=r).
  assert (Valid0:valid (sy_atoms 0 0) 0) by (exists 0;split;[lia|split;reflexivity]).
  unfold sy_whole in Run.
  destruct (sy_known_source_all valid memory start (src_root source) _ t3 entry0 env _ _ _ _ t4 root Memory (ex_intro _ _ (ex_intro _ _ Valid0)) Root Run
    ltac:(intros atoms o [r [Range [-> ->]]];exact (Each r Range)) Dom eq_refl eq_refl) as [fuel1 [env1 [Rest [Ext1 [Dom1 [_ After]]]]]].
  destruct (After _ _ Valid0) as [_ Agrees0].
  destruct fuel1 as [|fuel1];cbn [eval_region_in_context] in Rest;rewrite checked in Rest;cbn [bind_execution] in Rest;[discriminate|].
  unfold eval_instruction_in_context in Rest;rewrite checked in Rest;cbn [bind_execution] in Rest.
  destruct (lookup_scalar env1 (src_zero source)) as [lo|r| |r|r] eqn:CLow;cbn [bind_execution] in Rest;try discriminate.
  destruct (lookup_scalar env1 (src_rows source)) as [hi|r| |r|r] eqn:CHigh;cbn [bind_execution] in Rest;try discriminate.
  destruct (lookup_scalar env1 (src_one source)) as [delta|r| |r|r] eqn:CStep;cbn [bind_execution] in Rest;try discriminate.
  rewrite (sy_const_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Agrees0 Zero CLow) in Rest.
  rewrite (sy_const_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Agrees0 One CStep) in Rest.
  cbn [lookup_bindings bind_execution List.length Nat.eqb andb] in Rest.
  unfold bind_instruction_results,eval_runtime_for,eval_typed_for in Rest.
  destruct (scalar_arguments_check _ _ _ && _) eqn:Args;[|discriminate].
  destruct hi as [ty bound|ty];[|discriminate].
  apply Bool.andb_true_iff in Args as [Args _];cbn [scalar_arguments_check value_type value_wfb] in Args.
  repeat rewrite Bool.andb_true_iff in Args;destruct Args as [_ [[TyIndex [L H]] _]].
  apply scalar_type_eqb_spec in TyIndex;subst ty;apply Z.leb_le in L;apply Z.ltb_lt in H.
  change (scalar_modulus Index64 Index) with modulus in H.
  rewrite (sy_signed_small 0),(sy_signed_small 1) in Rest by lia;cbn [Z.ltb Z.compare] in Rest.
  assert (BoundMeans:forall r,0<=r<9223372036854775808 -> means_at (sy_atoms r 0) r t4 rows (ScalarBinding (Bits Index bound))).
  { intros r Range;assert (V:valid (sy_atoms r 0) r) by (exists r;split;[exact Range|split;reflexivity]).
    destruct (After _ _ V) as [_ AgreesR];unfold lookup_scalar in CHigh;destruct (env1 (src_rows source)) as [[]|] eqn:Here;try discriminate.
    injection CHigh as ->;exact (AgreesR _ _ _ Rows Here). }
  match type of Rest with context [run_typed_for ?f ?iw ?check ?loop 0 ?upper 1 [] memory]=>
    destruct (run_typed_for f iw check loop 0 upper 1 [] memory) as [[out middle]|r| |r|r] eqn:Loop end;cbn [bind_execution] in Rest;try discriminate.
  set (count:=signed_bits Index64 Index bound) in Loop.
  assert (Count:count<=0 \/ (count=bound /\ bound<9223372036854775808)) by (destruct (sy_signed_cases bound ltac:(lia)) as [[B E]|N];[right;split;[exact E|exact B]|left;lia]).
  assert (Shape:forall r,0<=r<count -> r<bound /\ r<9223372036854775808) by (intros r R;destruct Count as [C|[C B]];lia).
  (* the rows *)
  assert (EachRow:forall r,0<=r<count -> placed_at (sy_atoms r 0) r geo t6 /\ good_at (sy_atoms r 0) t6 /\
      agrees_at (sy_atoms r 0) r t6 root env1 /\ means_at (sy_atoms r 0) r t6 base (ScalarBinding (Bits Index (((r+0) mod modulus*columns) mod modulus)))).
  { intros r Range;destruct (Shape r Range) as [Below Small].
    assert (V:valid (sy_atoms r 0) r) by (exists r;split;[lia|split;reflexivity]).
    destruct (After _ _ V) as [Good4 Agrees4];destruct (Each r ltac:(lia)) as [Placed3 _].
    pose proof (sy_placed_extends _ _ _ _ _ _ _ _ _ _ _ _ Ext1 Placed3) as Placed4.
    assert (Tree:PositiveMap.find row (sy_trees t4)=Some (TreeAtom 0)) by exact (placed_row _ _ _ _ _ _ _ _ _ _ _ Placed4).
    assert (Denote:sy_denote cfg owner snapshot entry (sy_atoms r 0) (TreeAtom 0)=Some (ScalarBinding (Bits Index r)))
      by (cbn [sy_denote sy_atoms];rewrite sy_index_small by lia;reflexivity).
    destruct (sy_scale_sound cfg owner snapshot entry (sy_atoms r 0) 0 r width groups _ _ _ _ _ _ _ _ Good4 Tree Denote Scale) as [Good6 [Ext6 BaseMeans]].
    split;[|split;[exact Good6|split;[exact (sy_agrees_extends _ _ _ _ _ _ _ _ _ _ _ _ _ Ext6 Agrees4)|exact BaseMeans]]].
    constructor;cbn [sy_native geo_fold geo_loads geo_width geo_groups geo_row geo_column geo_limit geo_active geo_columns geo sy_geo andb negb];
      try reflexivity.
    - symmetry;exact Width.
    - intros _;lia.
    - exact (Ext6 _ _ (placed_row _ _ _ _ _ _ _ _ _ _ _ Placed4)).
    - exact (Ext6 _ _ (placed_column _ _ _ _ _ _ _ _ _ _ _ Placed4)).
    - intros _;exists bound;split;[exact (sy_means_extends _ _ _ _ _ _ _ _ _ _ _ _ _ Ext6 (BoundMeans r ltac:(lia)))|symmetry;apply Z.ltb_lt;lia]. }
  destruct (sy_rows_source geo source t6 root env1 base (fun r=>((r+0) mod modulus*columns) mod modulus) columns count view_type t7 penv first fenv rest next cells
    fuel1 _ memory out middle EachRow Dom1 Low Step Upper View Columns ltac:(destruct Count as [C|[C B]];lia) eq_refl eq_refl Prefix StoreFree First Cells Loop Memory)
    as [Out [blocks [Stores [MemoryN Blocks]]]].
  subst out;cbn [bind_runtime_values bind_execution] in Rest.
  destruct fuel1 as [|fuel1];cbn [eval_region_in_context] in Rest;rewrite checked in Rest;cbn [bind_execution] in Rest;[discriminate|].
  cbn [exit_eqb lookup_bindings bind_execution] in Rest;unfold check_runtime_region_result,check_typed_region_result in Rest;cbn in Rest.
  injection Rest as <- <-;split;[reflexivity|].
  assert (GoodAll:forall r,0<=r<9223372036854775808 -> good_at (sy_atoms r 0) t4 /\ means_at (sy_atoms r 0) r t4 rows (ScalarBinding (Bits Index bound))).
  { intros r Range;split;[|exact (BoundMeans r Range)].
    assert (V:valid (sy_atoms r 0) r) by (exists r;split;[exact Range|split;reflexivity]);exact (proj1 (After _ _ V)). }
  exists bound,blocks;split;[lia|split;[exact BoundMeans|split;[exact GoodAll|split;[exact Stores|split;[exact MemoryN|exact Blocks]]]]].
Qed.

(** ** Every row of a fold kernel *)
Lemma sy_folds_source : forall geo source table root env base (start:Z->Z) columns rows view_type after penv table3 place table4 value
  fuel loop_fuel memory out final,
  (forall row column,0<=row<rows -> 0<=column<columns ->
    placed_at (sy_atoms row column) (row*columns+column) geo table /\ good_at (sy_atoms row column) table /\
    agrees_at (sy_atoms row column) (row*columns+column) table root env /\
    means_at (sy_atoms row column) (row*columns+column) table base (ScalarBinding (Bits Index (start row)))) ->
  (exists node offset,base=SyIndex node offset) -> sy_dom root env ->
  sy_get root (src_low source)=Some (SyConst Index 0) -> sy_get root (src_step source)=Some (SyConst Index 1) ->
  sy_get root (src_columns source)=Some (SyConst Index columns) -> sy_get root (src_view source)=Some (SyView output view_type) ->
  0<columns<2147483648 -> rows<=9223372036854775808 -> output=geo_output geo -> geo_loads geo=true ->
  sy_known geo (src_prefix source) table (sy_set root (src_row source) (SyIndex (geo_row geo) 0))=(after,penv,[]) ->
  sy_binary geo after Add base (SyIndex (geo_column geo) 0)=Some (table3,place) ->
  sy_stored geo source (src_body source) table3 (sy_set penv (src_column source) (SyIndex (geo_column geo) 0))=Some (table4,(place,value)) ->
  run_typed_for loop_fuel Index64 (runtime_arguments_check Index64 [])
    (fun iv carried memory=>bind_execution (bind_runtime_values env [src_row source] (ScalarBinding (make_bits Index64 Index iv)::carried))
      (fun local=>eval_region_in_context fuel Index64 cfg source_context YieldExit [] (sy_outer source) local memory)) 0 rows 1 [] memory=Returned (out,final) ->
  sy_memory_ok snapshot forbidden memory ->
  out=[] /\ exists blocks,sy_stores memory (concat blocks) final /\ sy_memory_ok snapshot forbidden final /\
    Forall2 (fun row writes=>Forall2 (fun column write=>fst write=Bits Index ((start row+column) mod modulus) /\ good_at (sy_atoms row column) table4 /\
      means_at (sy_atoms row column) (row*columns+column) table4 place (ScalarBinding (fst write)) /\
      means_at (sy_atoms row column) (row*columns+column) table4 value (snd write)) (sy_range 0 (Z.to_nat columns)) writes) (sy_range 0 (Z.to_nat rows)) blocks.
Proof.
  intros geo source table root env base start columns rows view_type after penv table3 place table4 value fuel loop_fuel memory out final
    Each BaseIndex Dom Low Step Upper View Columns Rows Output Loads Known Place Stored Run Memory.
  match type of Run with run_typed_for _ _ _ ?b _ _ _ _ _=_=>set (body:=b) in Run end.
  set (P:=fun row writes=>Forall2 (fun column write=>fst write=Bits Index ((start row+column) mod modulus) /\ good_at (sy_atoms row column) table4 /\
      means_at (sy_atoms row column) (row*columns+column) table4 place (ScalarBinding (fst write)) /\
      means_at (sy_atoms row column) (row*columns+column) table4 value (snd write)) (sy_range 0 (Z.to_nat columns)) writes).
  assert (EachRow:forall iv memory values final,0<=iv<rows -> sy_memory_ok snapshot forbidden memory -> body iv [] memory=Returned (values,final) ->
    values=[] /\ exists writes,sy_stores memory writes final /\ sy_memory_ok snapshot forbidden final /\ P iv writes).
  { intros row memory' values final' Range Memory' Body.
    destruct (sy_fold_row_source row geo source table root env base (start row) columns view_type (src_prefix source) (src_body source)
      (fun column C=>let '(conj A (conj B (conj D _))):=Each row column Range C in conj A (conj B D)) Dom Low Step Upper View Columns ltac:(lia)
      (fun column C=>proj2 (proj2 (proj2 (Each row column Range C)))) BaseIndex Output Loads
      after penv table3 place table4 value fuel memory' values final' Known Place Stored Body Memory')
      as [Values [writes [StoresR [MemoryR CellsR]]]].
    split;[exact Values|exists writes;split;[exact StoresR|split;[exact MemoryR|exact CellsR]]]. }
  destruct (sy_loop_stores body P rows EachRow (Z.to_nat rows) 0 loop_fuel memory out final Run ltac:(rewrite Z.sub_0_r;reflexivity) ltac:(lia) Memory)
    as [Out [blocks [Blocks [Stores MemoryN]]]].
  split;[exact Out|exists blocks;split;[exact Stores|split;[exact MemoryN|exact Blocks]]].
Qed.
(** ** The whole fold kernel: the root, then the loop over rows *)
Lemma sy_folds_whole : forall w source row column t3 entry0 t4 root rows columns view_type t5 limit t6 base t7 penv table3 place table4 value env fuel memory values final,
  width=Z.of_nat w ->
  sy_known (sy_geo true w groups output row column SyBlock 0 false true) (src_root source) t3 entry0=(t4,root,[]) ->
  sy_get root (src_zero source)=Some (SyConst Index 0) -> sy_get root (src_one source)=Some (SyConst Index 1) ->
  sy_get root (src_low source)=Some (SyConst Index 0) -> sy_get root (src_step source)=Some (SyConst Index 1) ->
  sy_get root (src_rows source)=Some rows -> sy_get root (src_columns source)=Some (SyConst Index columns) ->
  sy_get root (src_view source)=Some (SyView output view_type) -> 0<columns<2147483648 ->
  sy_limit_of true (sy_geo true w groups output row column SyBlock 0 false true) t4 rows columns=Some (t5,limit) ->
  sy_scale t5 row 0 columns=Some (t6,base) ->
  sy_known (sy_geo true w groups output row column limit columns true true) (src_prefix source) t6 (sy_set root (src_row source) (SyIndex row 0))=(t7,penv,[]) ->
  sy_binary (sy_geo true w groups output row column limit columns true true) t7 Add base (SyIndex column 0)=Some (table3,place) ->
  sy_stored (sy_geo true w groups output row column limit columns true true) source (src_body source) table3
    (sy_set penv (src_column source) (SyIndex column 0))=Some (table4,(place,value)) ->
  (forall r c,0<=r<9223372036854775808 -> 0<=c<columns ->
    placed_at (sy_atoms r c) (r*columns+c) (sy_geo true w groups output row column SyBlock 0 false true) t3 /\
    good_at (sy_atoms r c) t3 /\ agrees_at (sy_atoms r c) (r*columns+c) t3 entry0 env) ->
  sy_dom entry0 env ->
  eval_region_in_context fuel Index64 cfg source_context ReturnExit [] (sy_whole source) env memory=Returned (values,final) ->
  sy_memory_ok snapshot forbidden memory ->
  values=[] /\ exists bound blocks,0<=bound<modulus /\
    (forall r c,0<=r<9223372036854775808 -> 0<=c<columns -> means_at (sy_atoms r c) (r*columns+c) t4 rows (ScalarBinding (Bits Index bound))) /\
    (forall r c,0<=r<9223372036854775808 -> 0<=c<columns -> good_at (sy_atoms r c) t5 /\ sy_extends t4 t5 /\
      (bound*columns<modulus -> means_at (sy_atoms r c) (r*columns+c) t5 limit (ScalarBinding (Bits Index (bound*columns))))) /\
    sy_stores memory (concat blocks) final /\ sy_memory_ok snapshot forbidden final /\
    Forall2 (fun r writes=>Forall2 (fun c write=>fst write=Bits Index ((((r+0) mod modulus*columns) mod modulus+c) mod modulus) /\
      good_at (sy_atoms r c) table4 /\ means_at (sy_atoms r c) (r*columns+c) table4 place (ScalarBinding (fst write)) /\
      means_at (sy_atoms r c) (r*columns+c) table4 value (snd write)) (sy_range 0 (Z.to_nat columns)) writes)
      (sy_range 0 (Z.to_nat (signed_bits Index64 Index bound))) blocks.
Proof.
  intros w source row column t3 entry0 t4 root rows columns view_type t5 limit t6 base t7 penv table3 place table4 value env fuel memory values final
    Width Root Zero One Low Step Rows Upper View Columns Limit Scale Prefix Place Stored Each Dom Run Memory.
  assert (WfC:value_wfb Index64 (Bits Index columns)=true)
    by (cbn [value_wfb];apply Bool.andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];change (scalar_modulus Index64 Index) with modulus;lia).
  set (start:=sy_geo true w groups output row column SyBlock 0 false true) in *.
  set (geo:=sy_geo true w groups output row column limit columns true true) in *.
  set (valid:=fun atoms o=>exists r c,0<=r<9223372036854775808 /\ 0<=c<columns /\ atoms=sy_atoms r c /\ o=r*columns+c).
  assert (Valid0:valid (sy_atoms 0 0) (0*columns+0)) by (exists 0,0;split;[lia|split;[lia|split;reflexivity]]).
  unfold sy_whole in Run.
  destruct (sy_known_source_all valid memory start (src_root source) _ t3 entry0 env _ _ _ _ t4 root Memory (ex_intro _ _ (ex_intro _ _ Valid0)) Root Run
    ltac:(intros atoms o [r [c [R [C [-> ->]]]]];exact (Each r c R C)) Dom eq_refl eq_refl) as [fuel1 [env1 [Rest [Ext1 [Dom1 [_ After]]]]]].
  destruct (After _ _ Valid0) as [_ Agrees0].
  destruct fuel1 as [|fuel1];cbn [eval_region_in_context] in Rest;rewrite checked in Rest;cbn [bind_execution] in Rest;[discriminate|].
  unfold eval_instruction_in_context in Rest;rewrite checked in Rest;cbn [bind_execution] in Rest.
  destruct (lookup_scalar env1 (src_zero source)) as [lo|r| |r|r] eqn:CLow;cbn [bind_execution] in Rest;try discriminate.
  destruct (lookup_scalar env1 (src_rows source)) as [hi|r| |r|r] eqn:CHigh;cbn [bind_execution] in Rest;try discriminate.
  destruct (lookup_scalar env1 (src_one source)) as [delta|r| |r|r] eqn:CStep;cbn [bind_execution] in Rest;try discriminate.
  rewrite (sy_const_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Agrees0 Zero CLow) in Rest.
  rewrite (sy_const_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Agrees0 One CStep) in Rest.
  cbn [lookup_bindings bind_execution List.length Nat.eqb andb] in Rest.
  unfold bind_instruction_results,eval_runtime_for,eval_typed_for in Rest.
  destruct (scalar_arguments_check _ _ _ && _) eqn:Args;[|discriminate].
  destruct hi as [ty bound|ty];[|discriminate].
  apply Bool.andb_true_iff in Args as [Args _];cbn [scalar_arguments_check value_type value_wfb] in Args.
  repeat rewrite Bool.andb_true_iff in Args;destruct Args as [_ [[TyIndex [L H]] _]].
  apply scalar_type_eqb_spec in TyIndex;subst ty;apply Z.leb_le in L;apply Z.ltb_lt in H.
  change (scalar_modulus Index64 Index) with modulus in H.
  rewrite (sy_signed_small 0),(sy_signed_small 1) in Rest by lia;cbn [Z.ltb Z.compare] in Rest.
  assert (BoundMeans:forall r c,0<=r<9223372036854775808 -> 0<=c<columns -> means_at (sy_atoms r c) (r*columns+c) t4 rows (ScalarBinding (Bits Index bound))).
  { intros r c R C;assert (V:valid (sy_atoms r c) (r*columns+c)) by (exists r,c;split;[exact R|split;[exact C|split;reflexivity]]).
    destruct (After _ _ V) as [_ AgreesR];unfold lookup_scalar in CHigh;destruct (env1 (src_rows source)) as [[]|] eqn:Here;try discriminate.
    injection CHigh as ->;exact (AgreesR _ _ _ Rows Here). }
  assert (Step5All:forall r c,0<=r<9223372036854775808 -> 0<=c<columns -> good_at (sy_atoms r c) t5 /\ sy_extends t4 t5 /\
    (bound*columns<modulus -> means_at (sy_atoms r c) (r*columns+c) t5 limit (ScalarBinding (Bits Index (bound*columns))))).
  { intros r c R C;assert (V:valid (sy_atoms r c) (r*columns+c)) by (exists r,c;split;[exact R|split;[exact C|split;reflexivity]]).
    destruct (After _ _ V) as [Good4 _];destruct (Each r c R C) as [Placed3 _].
    pose proof (sy_placed_extends _ _ _ _ _ _ _ _ _ _ _ _ Ext1 Placed3) as Placed4;pose proof (BoundMeans r c R C) as BM.
    unfold sy_limit_of in Limit;destruct (sy_constants [rows]) eqn:Constant.
    - destruct rows;try discriminate;injection Limit as <- <-;split;[exact Good4|split;[exact (sy_extends_refl _)|intros Small]].
      destruct (sy_means_const _ _ _ _ _ _ _ _ _ _ _ _ _ BM) as [Same _];injection Same as <- <-.
      apply sy_const_means;cbn [value_wfb];apply Bool.andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];change (scalar_modulus Index64 Index) with modulus;nia.
    - destruct (sy_binary_sound cfg owner snapshot entry (sy_atoms r c) 0 (r*columns+c) width groups start t4
        {|scalar_instruction:=Binary Mul;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|} Mul rows (SyConst Index columns)
        bound columns t5 limit Placed4 Good4 eq_refl eq_refl eq_refl BM
        (sy_const_means _ _ _ _ _ _ _ _ _ _ _ _ WfC) ltac:(lia) ltac:(lia) Limit) as [result [Eval [Good5 [Ext5 LM]]]].
      split;[exact Good5|split;[exact Ext5|intros Small]].
      rewrite (sy_index_eval _ Mul) in Eval;[|reflexivity|reflexivity|reflexivity|lia|lia];cbn in Eval;injection Eval as <-.
      unfold make_bits in LM;rewrite normalize_bits_small in LM by (change (scalar_modulus Index64 Index) with modulus;nia);exact LM. }
  match type of Rest with context [run_typed_for ?f ?iw ?check ?loop 0 ?upper 1 [] memory]=>
    destruct (run_typed_for f iw check loop 0 upper 1 [] memory) as [[out middle]|r| |r|r] eqn:Loop end;cbn [bind_execution] in Rest;try discriminate.
  set (count:=signed_bits Index64 Index bound) in Loop.
  assert (Count:count<=0 \/ (count=bound /\ bound<9223372036854775808)) by (destruct (sy_signed_cases bound ltac:(lia)) as [[B E]|N];[right;split;[exact E|exact B]|left;lia]).
  assert (Shape:forall r,0<=r<count -> r<9223372036854775808) by (intros r R;destruct Count as [C|[C B]];lia).
  assert (EachCell:forall r c,0<=r<count -> 0<=c<columns -> placed_at (sy_atoms r c) (r*columns+c) geo t6 /\ good_at (sy_atoms r c) t6 /\
      agrees_at (sy_atoms r c) (r*columns+c) t6 root env1 /\
      means_at (sy_atoms r c) (r*columns+c) t6 base (ScalarBinding (Bits Index (((r+0) mod modulus*columns) mod modulus)))).
  { intros r c Range C;pose proof (Shape r Range) as Small.
    assert (V:valid (sy_atoms r c) (r*columns+c)) by (exists r,c;split;[lia|split;[exact C|split;reflexivity]]).
    destruct (After _ _ V) as [Good4 Agrees4];destruct (Each r c ltac:(lia) C) as [Placed3 _].
    pose proof (sy_placed_extends _ _ _ _ _ _ _ _ _ _ _ _ Ext1 Placed3) as Placed4.
    destruct (Step5All r c ltac:(lia) C) as [Good5 [Ext5 _]].
    assert (Tree:PositiveMap.find row (sy_trees t5)=Some (TreeAtom 0)) by exact (Ext5 _ _ (placed_row _ _ _ _ _ _ _ _ _ _ _ Placed4)).
    assert (Denote:sy_denote cfg owner snapshot entry (sy_atoms r c) (TreeAtom 0)=Some (ScalarBinding (Bits Index r)))
      by (cbn [sy_denote sy_atoms];rewrite sy_index_small by lia;reflexivity).
    destruct (sy_scale_sound cfg owner snapshot entry (sy_atoms r c) 0 (r*columns+c) width groups _ _ _ _ _ _ _ _ Good5 Tree Denote Scale) as [Good6 [Ext6 BaseMeans]].
    split;[|split;[exact Good6|split;[exact (sy_agrees_extends _ _ _ _ _ _ _ _ _ _ _ _ _ Ext6 (sy_agrees_extends _ _ _ _ _ _ _ _ _ _ _ _ _ Ext5 Agrees4))|exact BaseMeans]]].
    constructor;cbn [sy_native geo_fold geo_loads geo_width geo_groups geo_row geo_column geo_limit geo_active geo_columns geo sy_geo andb negb];
      try reflexivity;try discriminate.
    - symmetry;exact Width.
    - exact (Ext6 _ _ Tree).
    - exact (Ext6 _ _ (Ext5 _ _ (placed_column _ _ _ _ _ _ _ _ _ _ _ Placed4))).
    - intros _;cbn [sy_atoms];rewrite Z.mul_0_l,Z.add_0_l;destruct (sy_fold_atoms r c columns C) as [D M];split;[symmetry;exact D|symmetry;exact M]. }
  destruct (sy_folds_source geo source t6 root env1 base (fun r=>((r+0) mod modulus*columns) mod modulus) columns count view_type t7 penv table3 place table4 value
    fuel1 _ memory out middle EachCell (sy_scale_index _ _ _ _ _ _ Scale) Dom1 Low Step Upper View Columns ltac:(destruct Count as [C|[C B]];lia) eq_refl eq_refl
    Prefix Place Stored Loop Memory) as [Out [blocks [Stores [MemoryN Blocks]]]].
  subst out;cbn [bind_runtime_values bind_execution] in Rest.
  destruct fuel1 as [|fuel1];cbn [eval_region_in_context] in Rest;rewrite checked in Rest;cbn [bind_execution] in Rest;[discriminate|].
  cbn [exit_eqb lookup_bindings bind_execution] in Rest;unfold check_runtime_region_result,check_typed_region_result in Rest;cbn in Rest.
  injection Rest as <- <-;split;[reflexivity|].
  exists bound,blocks;split;[lia|split;[exact BoundMeans|split;[exact Step5All|split;[exact Stores|split;[exact MemoryN|exact Blocks]]]]].
Qed.
(** ** The two atoms *)
Lemma sy_atom_tables : forall t1 row t2 column,sy_node true sy_empty (DefAtom 0)=Some (t1,row) -> sy_node true t1 (DefAtom 1)=Some (t2,column) ->
  forall atoms,good_at atoms t2 /\ PositiveMap.find row (sy_trees t2)=Some (TreeAtom 0) /\ PositiveMap.find column (sy_trees t2)=Some (TreeAtom 1).
Proof.
  intros t1 row t2 column Atom0 Atom1 atoms.
  destruct (sy_node_sound _ _ _ _ atoms _ _ _ _ _ (sy_good_empty cfg owner snapshot entry atoms) Atom0 ltac:(intros _ tree Tree;cbn in Tree;injection Tree as <-;eexists;reflexivity))
    as [Good1 [Ext1 [tree [b [Tree [Found _]]]]]];cbn in Tree;injection Tree as <-.
  destruct (sy_node_sound _ _ _ _ atoms _ _ _ _ _ Good1 Atom1 ltac:(intros _ tree Tree;cbn in Tree;injection Tree as <-;eexists;reflexivity))
    as [Good2 [Ext2 [tree [b' [Tree [Found2 _]]]]]];cbn in Tree;injection Tree as <-.
  split;[exact Good2|split;[exact (Ext2 _ _ Found)|exact Found2]].
Qed.

(** ** A passed row check: the source run stores, at every row and column, a value its cell means *)
Theorem sy_rows_trace_source : forall w parameters original exchanges native columns (T:sy_trace false w groups output parameters original exchanges native columns)
  fuel memory values final,
  width=Z.of_nat w ->
  (forall id ty,In (id,ty) parameters -> exists binding,entry id=Some binding /\ sy_param_ok ty binding) ->
  eval_region_in_context fuel Index64 cfg source_context ReturnExit [] original entry memory=Returned (values,final) ->
  sy_memory_ok snapshot forbidden memory ->
  values=[] /\ exists bound blocks,0<=bound<modulus /\
    (forall r,0<=r<9223372036854775808 -> means_at (sy_atoms r 0) r (tr_t4 _ _ _ _ _ _ _ _ _ T) (tr_rows _ _ _ _ _ _ _ _ _ T) (ScalarBinding (Bits Index bound))) /\
    (forall r,0<=r<9223372036854775808 -> good_at (sy_atoms r 0) (tr_t5 _ _ _ _ _ _ _ _ _ T) /\
      means_at (sy_atoms r 0) r (tr_t5 _ _ _ _ _ _ _ _ _ T) (tr_limit _ _ _ _ _ _ _ _ _ T) (ScalarBinding (Bits Index bound))) /\
    sy_stores memory (concat blocks) final /\ sy_memory_ok snapshot forbidden final /\
    Forall2 (fun r writes=>good_at (sy_atoms r 0) (tr_t8 _ _ _ _ _ _ _ _ _ T) /\ sy_extends (tr_t6 _ _ _ _ _ _ _ _ _ T) (tr_t8 _ _ _ _ _ _ _ _ _ T) /\
      Forall2 (fun column write=>fst write=Bits Index ((((r+0) mod modulus*columns) mod modulus+column) mod modulus) /\
        exists index value,PositiveMap.find (Z.to_pos (column+1)) (tr_cells _ _ _ _ _ _ _ _ _ T)=Some (index,value) /\
          means_at (sy_atoms r 0) r (tr_t8 _ _ _ _ _ _ _ _ _ T) index (ScalarBinding (fst write)) /\
          means_at (sy_atoms r 0) r (tr_t8 _ _ _ _ _ _ _ _ _ T) value (snd write))
        (sy_range 0 (Z.to_nat columns)) writes) (sy_range 0 (Z.to_nat (signed_bits Index64 Index bound))) blocks.
Proof.
  intros w parameters original exchanges native columns T fuel memory values final Width Params Run Memory.
  destruct T as [source Parse t1 row Atom0 t2 column Atom1 t3 entry0 Parameters t4 root Root Zero One Low Step rows Rows Upper view_type View
    t5 limit Limit idle_table idle idle_log Idle Quiet IdleResults Columns t6 base Scale t7 penv Prefix t8 first cells Cells busy_table busy busy_log Busy BusyResults unused Match Used Plain LimitPlain];
    cbn [tr_t4 tr_t5 tr_limit tr_rows tr_t6 tr_t8 tr_cells].
  unfold sy_limit_of in Limit;injection Limit as <- <-.
  unfold sy_cells_of in Cells;destruct (sy_store_freeb (src_body source)) eqn:StoreFree;[|discriminate].
  destruct (sy_known _ (src_body source) t7 penv) as [[first_table fenv] rest] eqn:First.
  destruct (sy_columns _ _ _ _ _ _ _ _ _) as [[next cells']|] eqn:Columns';cbn [option_map] in Cells;[|discriminate].
  injection Cells as <- <- <-.
  rewrite (sy_parse_shape _ _ Parse) in Run.
  destruct (sy_parameters_sound _ _ _ _ _ Parameters Params) as [Ext3 [DomP GoodP]].
  assert (Each:forall r,0<=r<9223372036854775808 -> placed_at (sy_atoms r 0) r (sy_geo false w groups output row column SyBlock 0 false true) t3 /\
    good_at (sy_atoms r 0) t3 /\ agrees_at (sy_atoms r 0) r t3 entry0 entry).
  { intros r Range;destruct (sy_atom_tables _ _ _ _ Atom0 Atom1 (sy_atoms r 0)) as [Good2 [RowFound ColumnFound]].
    destruct (GoodP (sy_atoms r 0) r Good2 ltac:(intros id v b Found;rewrite sy_get_empty in Found;discriminate)) as [Good3 Agrees3].
    split;[|split;[exact Good3|exact Agrees3]].
    constructor;cbn [sy_native geo_fold geo_loads geo_width geo_groups geo_row geo_column geo_limit geo_active geo_columns sy_geo andb negb];try reflexivity.
    - symmetry;exact Width.
    - intros _;lia.
    - exact (Ext3 _ _ RowFound).
    - exact (Ext3 _ _ ColumnFound).
    - intros _;exists 0;split;[split;[reflexivity|cbn;split;[reflexivity|change (scalar_modulus Index64 Index) with modulus;lia]]|symmetry;apply Z.ltb_ge;lia]. }
  exact (sy_rows_whole w source row column t3 entry0 t4 root rows columns view_type t6 base t7 penv first_table fenv rest next cells' entry fuel memory values final
    Width Root Zero One Low Step Rows Upper View Columns Scale Prefix StoreFree First Columns' Each (DomP ltac:(intros id Bound;rewrite sy_get_empty in Bound;congruence)) Run Memory).
Qed.
(** ** A passed fold check: the source run stores, at every row and column, a value the one fold cell means *)
Theorem sy_folds_trace_source : forall w parameters original exchanges native columns (T:sy_trace true w groups output parameters original exchanges native columns)
  fuel memory values final,
  width=Z.of_nat w ->
  (forall id ty,In (id,ty) parameters -> exists binding,entry id=Some binding /\ sy_param_ok ty binding) ->
  eval_region_in_context fuel Index64 cfg source_context ReturnExit [] original entry memory=Returned (values,final) ->
  sy_memory_ok snapshot forbidden memory ->
  values=[] /\ exists bound blocks value,0<=bound<modulus /\
    PositiveMap.find 1%positive (tr_cells _ _ _ _ _ _ _ _ _ T)=Some (tr_first _ _ _ _ _ _ _ _ _ T,value) /\
    (forall r c,0<=r<9223372036854775808 -> 0<=c<columns ->
      means_at (sy_atoms r c) (r*columns+c) (tr_t4 _ _ _ _ _ _ _ _ _ T) (tr_rows _ _ _ _ _ _ _ _ _ T) (ScalarBinding (Bits Index bound))) /\
    (forall r c,0<=r<9223372036854775808 -> 0<=c<columns -> good_at (sy_atoms r c) (tr_t5 _ _ _ _ _ _ _ _ _ T) /\
      sy_extends (tr_t4 _ _ _ _ _ _ _ _ _ T) (tr_t5 _ _ _ _ _ _ _ _ _ T) /\ (bound*columns<modulus ->
      means_at (sy_atoms r c) (r*columns+c) (tr_t5 _ _ _ _ _ _ _ _ _ T) (tr_limit _ _ _ _ _ _ _ _ _ T) (ScalarBinding (Bits Index (bound*columns))))) /\
    sy_stores memory (concat blocks) final /\ sy_memory_ok snapshot forbidden final /\
    Forall2 (fun r writes=>Forall2 (fun c write=>fst write=Bits Index ((((r+0) mod modulus*columns) mod modulus+c) mod modulus) /\
      good_at (sy_atoms r c) (tr_t8 _ _ _ _ _ _ _ _ _ T) /\
      means_at (sy_atoms r c) (r*columns+c) (tr_t8 _ _ _ _ _ _ _ _ _ T) (tr_first _ _ _ _ _ _ _ _ _ T) (ScalarBinding (fst write)) /\
      means_at (sy_atoms r c) (r*columns+c) (tr_t8 _ _ _ _ _ _ _ _ _ T) value (snd write))
      (sy_range 0 (Z.to_nat columns)) writes) (sy_range 0 (Z.to_nat (signed_bits Index64 Index bound))) blocks.
Proof.
  intros w parameters original exchanges native columns T fuel memory values final Width Params Run Memory.
  destruct T as [source Parse t1 row Atom0 t2 column Atom1 t3 entry0 Parameters t4 root Root Zero One Low Step rows Rows Upper view_type View
    t5 limit Limit idle_table idle idle_log Idle Quiet IdleResults Columns t6 base Scale t7 penv Prefix t8 first cells Cells busy_table busy busy_log Busy BusyResults unused Match Used Plain LimitPlain];
    cbn [tr_t4 tr_t5 tr_limit tr_rows tr_t8 tr_cells tr_first].
  unfold sy_cells_of in Cells;cbn [geo_column sy_geo] in Cells.
  destruct (sy_binary _ t7 Add base (SyIndex column 0)) as [[table3 place]|] eqn:Place;[|discriminate].
  destruct (sy_stored _ source (src_body source) table3 _) as [[table4 [index value]]|] eqn:Stored;[|discriminate].
  destruct (sy_value_eqb index place) eqn:Same;[|discriminate];apply sy_value_eqb_spec in Same;subst index.
  injection Cells as <- <- <-.
  rewrite (sy_parse_shape _ _ Parse) in Run.
  destruct (sy_parameters_sound _ _ _ _ _ Parameters Params) as [Ext3 [DomP GoodP]].
  assert (Each:forall r c,0<=r<9223372036854775808 -> 0<=c<columns ->
    placed_at (sy_atoms r c) (r*columns+c) (sy_geo true w groups output row column SyBlock 0 false true) t3 /\
    good_at (sy_atoms r c) t3 /\ agrees_at (sy_atoms r c) (r*columns+c) t3 entry0 entry).
  { intros r c Range C;destruct (sy_atom_tables _ _ _ _ Atom0 Atom1 (sy_atoms r c)) as [Good2 [RowFound ColumnFound]].
    destruct (GoodP (sy_atoms r c) (r*columns+c) Good2 ltac:(intros id v b Found;rewrite sy_get_empty in Found;discriminate)) as [Good3 Agrees3].
    split;[|split;[exact Good3|exact Agrees3]].
    constructor;cbn [sy_native geo_fold geo_loads geo_width geo_groups geo_row geo_column geo_limit geo_active geo_columns sy_geo andb negb];
      try reflexivity;try discriminate.
    - symmetry;exact Width.
    - exact (Ext3 _ _ RowFound).
    - exact (Ext3 _ _ ColumnFound).
    }
  destruct (sy_folds_whole w source row column t3 entry0 t4 root rows columns view_type t5 limit t6 base t7 penv table3 place table4 value entry fuel memory values final
    Width Root Zero One Low Step Rows Upper View Columns Limit Scale Prefix Place Stored Each (DomP ltac:(intros id Bound;rewrite sy_get_empty in Bound;congruence)) Run Memory)
    as [Values [bound [blocks [Bound [Means [Five [Stores [MemoryN Blocks]]]]]]]].
  split;[exact Values|exists bound,blocks,value;split;[exact Bound|split;[reflexivity|split;[exact Means|split;[exact Five|split;[exact Stores|split;[exact MemoryN|exact Blocks]]]]]]].
Qed.
End Cells.
