(** * A passed row check refines the source on every launch
    [sy_rows_runs]: the trace of a passed row check ([sy_trace false]) and the
    source run give every hypothesis of [sf_runs]. Group [o] is row [o]: busy
    below the row count, idle above. The source stores of row [o] are its cells
    in column order. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat FSets.FMapPositive Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeTypes RuntimeBinding RuntimeMemory StaticTypes
  Structured StructuredIR RuntimeStructured FloatingTransportTotality WarpProgram.
From Kcert.Spec.target Require Import Launch Barrier PtxShflSync.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence AddressBinding FixedViews LaunchContext ThreadStep Interleaving Barrier
  AccessEvents Trace Ordering Progress LaunchCoverage PhaseAdmission WarpExchange OperationalReplay.
From Kcert.Analyses Require Import phases.PhaseRun phases.PhasePlan phases.PhaseCertificate phases.PhaseViews phases.SegmentRun
  warpexchange.WarpFill warpexchange.WarpPending warpexchange.WarpRuns
  warpsymbolic.SymbolicTable warpsymbolic.SymbolicRun warpsymbolic.SymbolicMeaning warpsymbolic.SymbolicScalar warpsymbolic.SymbolicStep
  warpsymbolic.SymbolicSource warpsymbolic.SymbolicNest warpsymbolic.SymbolicCells warpsymbolic.SymbolicThread warpsymbolic.SymbolicLockstep
  warpsymbolic.SymbolicGeometry warpsymbolic.SymbolicStores warpsymbolic.SymbolicPool warpsymbolic.SymbolicWrites warpsymbolic.SymbolicFamily.
From Kcert.Spec.ir Require Import ScalarOps.
Import ListNotations.
Open Scope Z_scope.

(** ** Pure facts about the check *)
Lemma sy_known_extends : forall geo code table env next later,sy_known geo code table env=(next,later,[]) -> sy_extends table next.
Proof.
  intros geo code;induction code as [|instruction code IH];intros table env next later Known;cbn [sy_known] in Known.
  - injection Known as <- _;apply sy_extends_refl.
  - destruct (sy_instruction geo instruction (table,[]) env) as [[[middle [|w ws]] local]|] eqn:Step.
    + exact (sy_extends_trans _ _ _ (proj2 (sy_tables_grow geo) _ _ _ _ _ Step) (IH _ _ _ _ Known)).
    + destruct (sy_known geo code table env) as [[t e] rest];discriminate.
    + destruct (sy_known geo code table env) as [[t e] rest];discriminate.
Qed.
Lemma sy_body_extends : forall geo code table env next local,sy_body geo code table env=Some (next,local) -> sy_extends table next.
Proof. intros geo code table env next local Body;exact (sy_known_extends _ _ _ _ _ _ (sy_body_known _ _ _ _ _ _ Body)). Qed.
Lemma sy_stored_extends : forall geo source code table env next cell,sy_stored geo source code table env=Some (next,cell) -> sy_extends table next.
Proof.
  intros geo source code table env next cell Stored;unfold sy_stored in Stored;destruct (sy_body geo code table env) as [[t l]|] eqn:Body;[|discriminate].
  destruct (sy_get l (src_index source));[|discriminate];destruct (sy_get l (src_value source));[|discriminate].
  injection Stored as <- _;exact (sy_body_extends _ _ _ _ _ _ Body).
Qed.
Lemma sy_columns_extends : forall geo source code env base count first table cells next found,
  sy_columns geo source code env base count first table cells=Some (next,found) -> sy_extends table next.
Proof.
  intros geo source code env base;induction count as [|count IH];intros first table cells next found Columns;cbn [sy_columns] in Columns.
  - injection Columns as <- _;apply sy_extends_refl.
  - destruct (sy_binary geo table Add base (SyConst Index first)) as [[t1 place]|] eqn:Binary;[|discriminate].
    destruct (sy_stored geo source code t1 (sy_set env (src_column source) (SyConst Index first))) as [[t2 [index value]]|] eqn:Stored;[|discriminate].
    destruct (sy_value_eqb index place);[|discriminate].
    exact (sy_extends_trans _ _ _ (sy_binary_extends _ _ _ _ _ _ _ Binary) (sy_extends_trans _ _ _ (sy_stored_extends _ _ _ _ _ _ _ Stored) (IH _ _ _ _ _ Columns))).
Qed.
(** The keys of the cells of [count] columns from [first]. *)
Lemma sy_columns_keys : forall geo source code env base count first table cells next found,0<=first ->
  sy_columns geo source code env base count first table cells=Some (next,found) ->
  forall key cell,PositiveMap.find key found=Some cell -> PositiveMap.find key cells=Some cell \/ first<Z.pos key<=first+Z.of_nat count.
Proof.
  intros geo source code env base;induction count as [|count IH];intros first table cells next found Low Columns key cell Found;cbn [sy_columns] in Columns.
  - injection Columns as _ <-;left;exact Found.
  - destruct (sy_binary geo table Add base (SyConst Index first)) as [[t1 place]|];[|discriminate].
    destruct (sy_stored geo source code t1 (sy_set env (src_column source) (SyConst Index first))) as [[t2 [index value]]|];[|discriminate].
    destruct (sy_value_eqb index place);[|discriminate].
    destruct (IH (first+1) _ _ _ _ ltac:(lia) Columns _ _ Found) as [Old|Range];[|right;rewrite Nat2Z.inj_succ;lia].
    destruct (Pos.eq_dec key (Z.to_pos (first+1))) as [->|Other].
    + right;rewrite Z2Pos.id by lia;lia.
    + left;rewrite PositiveMap.gso in Old by exact Other;exact Old.
Qed.

(** Values whose meaning does not depend on the block or group. *)
Definition sy_movable value := sy_plainb value=true \/ exists p e,value=SyView p e.
Lemma sy_means_move : forall cfg owner snapshot entry atoms block group width groups block' group' width' groups' table value binding,sy_movable value ->
  sy_means cfg owner snapshot entry atoms block group width groups table value binding ->
  sy_means cfg owner snapshot entry atoms block' group' width' groups' table value binding.
Proof.
  intros cfg owner snapshot entry atoms block group width groups block' group' width' groups' table value binding [Plain|[p [e ->]]] Means;
    [exact (sy_means_plain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain Means)|exact Means].
Qed.
Lemma sy_parameters_env : forall parameters table env next env',sy_parameters parameters table env=Some (next,env') ->
  (forall id value,sy_get env id=Some value -> sy_movable value) ->
  sy_extends table next /\ (forall id value,sy_get env' id=Some value -> sy_movable value) /\
  (forall id,sy_get env id<>None -> sy_get env' id<>None) /\ (forall id ty,In (id,ty) parameters -> sy_get env' id<>None).
Proof.
  induction parameters as [|[id ty] parameters IH];intros table env next env' Run Movable;cbn [sy_parameters] in Run.
  - injection Run as <- <-;split;[apply sy_extends_refl|split;[exact Movable|split;[auto|intros ? ? []]]].
  - assert (Step:forall value table',sy_movable value -> sy_extends table table' -> sy_parameters parameters table' (sy_set env id value)=Some (next,env') ->
      sy_extends table next /\ (forall id value,sy_get env' id=Some value -> sy_movable value) /\
      (forall id,sy_get env id<>None -> sy_get env' id<>None) /\ (forall id' ty',In (id',ty') ((id,ty)::parameters) -> sy_get env' id'<>None)).
    { intros value table' Mv Ext Rest;destruct (IH _ _ _ _ Rest) as [E [M [K B]]].
      - intros other v Found;rewrite sy_get_set in Found;destruct (Nat.eqb other id);[injection Found as <-;exact Mv|exact (Movable _ _ Found)].
      - split;[exact (sy_extends_trans _ _ _ Ext E)|split;[exact M|split]].
        + intros other Bound;apply K;rewrite sy_get_set;destruct (Nat.eqb other id);[discriminate|exact Bound].
        + intros other t [Same|Member];[injection Same as -> ->;apply K;rewrite sy_get_set,Nat.eqb_refl;discriminate|exact (B _ _ Member)]. }
    destruct ty as [[w|]|constraints|format|format constraints];try discriminate.
    + destruct (sy_node true table (DefParameter id)) as [[t1 node]|] eqn:Node;[|discriminate].
      refine (Step _ t1 _ (sy_node_extends _ _ _ _ _ Node) Run);left;reflexivity.
    + refine (Step _ table _ (sy_extends_refl _) Run);right;eexists;eexists;reflexivity.
    + refine (Step _ table _ (sy_extends_refl _) Run);right;eexists;eexists;reflexivity.
Qed.
(** The tables of a trace grow in order. *)
Lemma sy_trace_extends : forall fold w groups output parameters original exchanges native columns (T:sy_trace fold w groups output parameters original exchanges native columns),
  sy_extends (tr_t2 _ _ _ _ _ _ _ _ _ T) (tr_t3 _ _ _ _ _ _ _ _ _ T) /\ sy_extends (tr_t3 _ _ _ _ _ _ _ _ _ T) (tr_t4 _ _ _ _ _ _ _ _ _ T) /\
  sy_extends (tr_t4 _ _ _ _ _ _ _ _ _ T) (tr_t5 _ _ _ _ _ _ _ _ _ T) /\ sy_extends (tr_t5 _ _ _ _ _ _ _ _ _ T) (tr_t8 _ _ _ _ _ _ _ _ _ T) /\
  (forall id value,sy_get (tr_entry _ _ _ _ _ _ _ _ _ T) id=Some value -> sy_movable value) /\
  (forall id ty,In (id,ty) parameters -> sy_get (tr_entry _ _ _ _ _ _ _ _ _ T) id<>None).
Proof.
  intros fold w groups output parameters original exchanges native columns T.
  destruct T as [source Parse t1 row Atom0 t2 column Atom1 t3 entry0 Parameters t4 root Root Zero One Low Step rows Rows Upper view_type View
    t5 limit Limit idle_table idle idle_log Idle Quiet IdleResults Columns t6 base Scale t7 penv Prefix t8 first cells Cells busy_table busy busy_log Busy BusyResults
    unused Match Used Plain LimitPlain];cbn [tr_t2 tr_t3 tr_t4 tr_t5 tr_t8 tr_entry].
  destruct (sy_parameters_env _ _ _ _ _ Parameters ltac:(intros id v F;rewrite sy_get_empty in F;discriminate)) as [E3 [Mv [_ Bound]]].
  assert (E4:sy_extends t3 t4) by exact (sy_known_extends _ _ _ _ _ _ Root).
  assert (E5:sy_extends t4 t5).
  { unfold sy_limit_of in Limit;destruct fold;[destruct (sy_constants [rows]);[destruct rows;try discriminate;injection Limit as <- _;apply sy_extends_refl|
      exact (sy_binary_extends _ _ _ _ _ _ _ Limit)]|injection Limit as <- _;apply sy_extends_refl]. }
  assert (E6:sy_extends t5 t6) by exact (sy_scale_extends _ _ _ _ _ _ Scale).
  assert (E7:sy_extends t6 t7) by exact (sy_known_extends _ _ _ _ _ _ Prefix).
  assert (E8:sy_extends t7 t8).
  { unfold sy_cells_of in Cells;destruct fold.
    - destruct (sy_binary _ t7 Add base _) as [[t3' place]|] eqn:Place;[|discriminate].
      destruct (sy_stored _ source (src_body source) t3' _) as [[t4' [index value]]|] eqn:Stored;[|discriminate].
      destruct (sy_value_eqb index place);[|discriminate];injection Cells as <- _ _.
      exact (sy_extends_trans _ _ _ (sy_binary_extends _ _ _ _ _ _ _ Place) (sy_stored_extends _ _ _ _ _ _ _ Stored)).
    - destruct (sy_store_freeb (src_body source));[|discriminate].
      destruct (sy_known _ (src_body source) t7 penv) as [[tf ef] rest] eqn:First.
      destruct (sy_columns _ _ _ _ _ _ _ _ _) as [[next cells']|] eqn:Cs;cbn [option_map] in Cells;[|discriminate].
      injection Cells as <- _ _;exact (sy_extends_trans _ _ _ (sy_known_extends_any _ _ _ _ _ _ _ First) (sy_columns_extends _ _ _ _ _ _ _ _ _ _ _ Cs)). }
  split;[exact E3|split;[exact E4|split;[exact E5|split;[|split;[exact Mv|exact Bound]]]]].
  eapply sy_extends_trans;[exact E6|eapply sy_extends_trans;[exact E7|exact E8]].
Qed.
Lemma sy_range_nth : forall n first i,(i<n)%nat -> nth_error (sy_range first n) i=Some (first+Z.of_nat i).
Proof.
  induction n as [|n IH];intros first [|i] Below;cbn [sy_range nth_error];try lia;[f_equal;lia|].
  rewrite (IH _ i ltac:(lia));f_equal;lia.
Qed.
Lemma sy_forall2_nth : forall A B (R:A->B->Prop) xs ys i x,Forall2 R xs ys -> nth_error xs i=Some x -> exists y,nth_error ys i=Some y /\ R x y.
Proof.
  intros A B R xs ys i x All;revert i;induction All as [|a b xs ys Here Rest IH];intros [|i] Nth;cbn [nth_error] in *;try discriminate.
  - injection Nth as <-;exists b;auto.
  - exact (IH _ Nth).
Qed.
Lemma sy_forall2_nth_right : forall A B (R:A->B->Prop) xs ys i y,Forall2 R xs ys -> nth_error ys i=Some y -> exists x,nth_error xs i=Some x /\ R x y.
Proof.
  intros A B R xs ys i y All;revert i;induction All as [|a b xs ys Here Rest IH];intros [|i] Nth;cbn [nth_error] in *;try discriminate.
  - injection Nth as <-;exists a;auto.
  - exact (IH _ Nth).
Qed.
Lemma sy_range_length : forall n first,List.length (sy_range first n)=n.
Proof. induction n as [|n IH];intros first;cbn [sy_range List.length];[reflexivity|rewrite IH;reflexivity]. Qed.

Section Rows.
Variable initial:barrier_state.
Local Notation threads:=(collective_threads initial).
Local Notation settings:=(collective_settings initial).
Local Notation limits:=(settings_limits settings).
Local Notation cfg:=(settings_memory settings).
Local Notation snapshot:=(collective_memory initial).
Hypothesis width:launch_index_width limits=Index64.
Hypothesis complete:launch_pool_complete initial.
Variables grid size:Z.
Hypothesis size_range:0<size.
Hypothesis size_warps:size mod 32=0.
Hypothesis size_max:size<=1024.
Hypothesis grid_max:grid<=2147483648.
Hypothesis shape:settings_shape settings={|launch_grid:={|dim_x:=grid;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=size;dim_y:=1;dim_z:=1|}|}.
Variable w:nat.
Hypothesis w_in:In w [32;16;8;4;2;1]%nat.
Local Notation W:=(Z.of_nat w).
Variable groups:Z.
Hypothesis groups_size:groups*W=size.

Variable entry:runtime_environment.
Variable source_context:thread_execution_context.
Local Notation owner:=(execution_access_context source_context).
Hypothesis source_checked:check_execution_context Index64 source_context=Returned tt.
Variables (forbidden output:nat) (target:runtime_binding).
Hypothesis apart:forall parameter binding layout,parameter<>output -> entry parameter=Some binding -> runtime_view_layout binding=Some layout ->
  view_allocation layout<>forbidden.
Hypothesis output_entry:entry output=Some target.
Hypothesis output_layout:forall layout,runtime_view_layout target=Some layout -> view_allocation layout=forbidden.
Variable view:memref_descriptor.
Hypothesis target_view:runtime_view_layout target=Some view.
Hypothesis unit_stride:view_strides view=[1].
Hypothesis global:forall id allocation,snapshot id=Some allocation -> allocation_domain allocation=GlobalDomain.
Hypothesis disjoint:allocations_disjoint snapshot.

Variable exchanges:list wp_exchange.
Hypothesis distinct:NoDup (map wpx_result exchanges).
Hypothesis deltas:forall exchange,In exchange exchanges -> In (wpx_delta exchange) shfl_deltas.
Variable native:structured_region.
Hypothesis started:forall thread,In thread threads -> collective_wait thread=None /\ collective_generation thread=0%N /\
  thread_state (collective_thread thread)=ThreadRunning ReturnExit [] native entry FinishThread.
Hypothesis views:phase_fixed_views_region native=true.
Hypothesis injective:environment_views descriptor_injective entry.

(** The passed check and the source. *)
Variables (parameters:list (nat*runtime_type)) (original:structured_region) (columns:Z).
Variable T:sy_trace false w groups output parameters original exchanges native columns.
Local Notation T3:=(tr_t3 _ _ _ _ _ _ _ _ _ T).
Local Notation T4:=(tr_t4 _ _ _ _ _ _ _ _ _ T).
Local Notation T5:=(tr_t5 _ _ _ _ _ _ _ _ _ T).
Local Notation T8:=(tr_t8 _ _ _ _ _ _ _ _ _ T).
Local Notation E0:=(tr_entry _ _ _ _ _ _ _ _ _ T).
Local Notation means_at atoms o:=(sy_means cfg owner snapshot entry atoms 0 o W groups).
Local Notation good_at atoms:=(sy_good cfg owner snapshot entry atoms).
Local Notation agrees_at atoms o:=(sy_agrees cfg snapshot entry atoms 0 o W groups source_context).
Hypothesis params:forall id ty,In (id,ty) parameters -> exists binding,entry id=Some binding /\ sy_param_ok ty binding.
Hypothesis closed:forall id,entry id<>None -> In id (map fst parameters).
Hypothesis rows_param:In (src_rows (tr_source _ _ _ _ _ _ _ _ _ T),ScalarType Index) parameters.
Hypothesis rows_bound:forall bits,entry (src_rows (tr_source _ _ _ _ _ _ _ _ _ T))=Some (ScalarBinding (Bits Index bits)) ->
  bits<=groups*grid /\ bits*columns<2147483648.
Variables (fuel:nat) (final:byte_memory).
Hypothesis source_run:eval_region_in_context fuel Index64 cfg source_context ReturnExit [] original entry snapshot=Returned ([],final).

Lemma sr_entry : forall atoms o,good_at atoms T3 /\ agrees_at atoms o T3 E0 entry.
Proof.
  intros atoms o;destruct (sy_atom_tables cfg snapshot entry source_context _ _ _ _ (tr_atom0 _ _ _ _ _ _ _ _ _ T) (tr_atom1 _ _ _ _ _ _ _ _ _ T) atoms)
    as [Good2 _].
  destruct (sy_parameters_sound cfg snapshot entry W groups source_context _ _ _ _ _ (tr_parameters _ _ _ _ _ _ _ _ _ T) params) as [_ [_ GoodP]].
  apply GoodP;[exact Good2|intros id v b Found;rewrite sy_get_empty in Found;discriminate].
Qed.
Lemma sr_rows : forall bound bits,(forall r,0<=r<9223372036854775808 -> means_at (sy_atoms r 0) r T4 (tr_rows _ _ _ _ _ _ _ _ _ T) (ScalarBinding (Bits Index bound))) ->
  entry (src_rows (tr_source _ _ _ _ _ _ _ _ _ T))=Some (ScalarBinding (Bits Index bits)) -> bound=bits.
Proof.
  intros bound bits Means Entry.
  destruct (sy_trace_extends _ _ _ _ _ _ _ _ _ T) as [_ [E34 [_ [_ [_ Bound]]]]].
  destruct (sy_get E0 (src_rows (tr_source _ _ _ _ _ _ _ _ _ T))) as [v|] eqn:Got;[|exfalso;exact (Bound _ _ rows_param Got)].
  pose proof (sy_known_keeps _ _ _ _ _ _ _ (tr_known_root _ _ _ _ _ _ _ _ _ T) _ _ Got) as Root.
  rewrite (tr_rows_found _ _ _ _ _ _ _ _ _ T) in Root;injection Root as <-.
  pose proof (proj2 (sr_entry (sy_atoms 0 0) 0) _ _ _ Got Entry) as M3.
  pose proof (sy_means_unique _ _ _ _ _ _ _ _ _ _ _ _ _ (Means 0 ltac:(lia)) (sy_means_extends _ _ _ _ _ _ _ _ _ _ _ _ _ E34 M3)) as Same.
  injection Same as Same;exact Same.
Qed.

Section Instance.
Variables (bound:Z) (blocks:list (list (scalar_value*runtime_binding))).
Hypothesis bound_range:0<=bound<modulus.
Hypothesis rows_means:forall r,0<=r<9223372036854775808 -> means_at (sy_atoms r 0) r T4 (tr_rows _ _ _ _ _ _ _ _ _ T) (ScalarBinding (Bits Index bound)).
Hypothesis five:forall r,0<=r<9223372036854775808 -> good_at (sy_atoms r 0) T5 /\
  means_at (sy_atoms r 0) r T5 (tr_limit _ _ _ _ _ _ _ _ _ T) (ScalarBinding (Bits Index bound)).
Hypothesis blocks_of:Forall2 (fun r writes=>good_at (sy_atoms r 0) T8 /\ sy_extends (tr_t6 _ _ _ _ _ _ _ _ _ T) T8 /\
  Forall2 (fun column write=>fst write=Bits Index ((((r+0) mod modulus*columns) mod modulus+column) mod modulus) /\
    exists index value,PositiveMap.find (Z.to_pos (column+1)) (tr_cells _ _ _ _ _ _ _ _ _ T)=Some (index,value) /\
      means_at (sy_atoms r 0) r T8 index (ScalarBinding (fst write)) /\ means_at (sy_atoms r 0) r T8 value (snd write))
    (sy_range 0 (Z.to_nat columns)) writes) (sy_range 0 (Z.to_nat (signed_bits Index64 Index bound))) blocks.

Lemma sr_bound : 0<=bound<=groups*grid /\ bound*columns<2147483648.
Proof.
  destruct (params _ _ rows_param) as [b [Entry [bits [-> Range]]]].
  rewrite <-(sr_rows bound bits rows_means Entry) in Entry;destruct (rows_bound _ Entry);lia.
Qed.
Lemma sr_columns : 0<columns<2147483648.
Proof. exact (tr_columns_range _ _ _ _ _ _ _ _ _ T). Qed.
Lemma sr_groups : 0<groups<=1024.
Proof. assert (Pos:(0<w)%nat) by (destruct w_in as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia);nia. Qed.
Lemma sr_count : signed_bits Index64 Index bound=bound.
Proof. pose proof sr_bound;pose proof sr_groups;apply sy_signed_small;nia. Qed.

Local Notation busy_geo:=(sy_geo false w groups output (tr_row _ _ _ _ _ _ _ _ _ T) (tr_column _ _ _ _ _ _ _ _ _ T) (tr_limit _ _ _ _ _ _ _ _ _ T) columns true false).
Local Notation idle_geo:=(sy_geo false w groups output (tr_row _ _ _ _ _ _ _ _ _ T) (tr_column _ _ _ _ _ _ _ _ _ T) (tr_limit _ _ _ _ _ _ _ _ _ T) columns false false).
Definition sr_atoms (o:Z) := sy_atoms o 0.
Definition sr_geo o := if o<?bound then busy_geo else idle_geo.
Definition sr_table o := if o<?bound then T8 else T5.
Definition sr_last o := if o<?bound then tr_busy_table _ _ _ _ _ _ _ _ _ T else tr_idle_table _ _ _ _ _ _ _ _ _ T.
Definition sr_outs o := if o<?bound then tr_busy _ _ _ _ _ _ _ _ _ T else tr_idle _ _ _ _ _ _ _ _ _ T.
Definition sr_log o := if o<?bound then tr_busy_log _ _ _ _ _ _ _ _ _ T else tr_idle_log _ _ _ _ _ _ _ _ _ T.

Lemma sr_run : forall o,sy_lockstep (sr_geo o) exchanges native (sr_table o) (repeat (E0,[]) w)=Some (sr_last o,sr_outs o,sr_log o).
Proof.
  intros o;unfold sr_geo,sr_table,sr_last,sr_outs,sr_log;destruct (o<?bound);
    [exact (tr_busy_run _ _ _ _ _ _ _ _ _ T)|exact (tr_idle_run _ _ _ _ _ _ _ _ _ T)].
Qed.
Lemma sr_extends : forall o,sy_extends T5 (sr_table o).
Proof.
  intros o;destruct (sy_trace_extends _ _ _ _ _ _ _ _ _ T) as [_ [_ [_ [E58 _]]]].
  unfold sr_table;destruct (o<?bound);[exact E58|apply sy_extends_refl].
Qed.
Lemma sr_atom_rows : PositiveMap.find (tr_row _ _ _ _ _ _ _ _ _ T) (sy_trees T5)=Some (TreeAtom 0) /\
  PositiveMap.find (tr_column _ _ _ _ _ _ _ _ _ T) (sy_trees T5)=Some (TreeAtom 1).
Proof.
  destruct (sy_trace_extends _ _ _ _ _ _ _ _ _ T) as [E23 [E34 [E45 _]]].
  destruct (sy_atom_tables cfg snapshot entry source_context _ _ _ _ (tr_atom0 _ _ _ _ _ _ _ _ _ T) (tr_atom1 _ _ _ _ _ _ _ _ _ T) (sy_atoms 0 0))
    as [_ [Row Column]].
  split;[exact (E45 _ _ (E34 _ _ (E23 _ _ Row)))|exact (E45 _ _ (E34 _ _ (E23 _ _ Column)))].
Qed.
Lemma sr_placed : forall b g,0<=b<grid -> 0<=g<groups ->
  sy_placed cfg owner snapshot entry (sr_atoms (b*groups+g)) b g W groups (sr_geo (b*groups+g)) (sr_table (b*groups+g)).
Proof.
  intros b g B G;pose proof sr_groups;pose proof sr_bound;destruct sr_atom_rows as [Row Column].
  assert (O:0<=b*groups+g<9223372036854775808) by nia.
  destruct (five _ O) as [_ Limit].
  apply (sy_means_move _ _ _ _ _ _ _ _ _ b g W groups _ _ _ (or_introl (tr_limit_plain _ _ _ _ _ _ _ _ _ T))) in Limit.
  pose proof (sy_means_extends _ _ _ _ _ _ _ _ _ _ _ _ _ (sr_extends (b*groups+g)) Limit) as LimitO.
  pose proof (sr_extends (b*groups+g)) as Ext.
  unfold sr_geo,sr_table,sr_atoms in *;destruct (b*groups+g<?bound) eqn:Busy;constructor;
    cbn [sy_native geo_fold geo_loads geo_width geo_groups geo_row geo_column geo_limit geo_active geo_columns sy_geo andb negb];
    try reflexivity;try (intros _;nia);try exact (Ext _ _ Row);try exact (Ext _ _ Column);try exact Row;try exact Column;
    intros _;exists bound;split;try exact LimitO;try exact Limit;symmetry;exact Busy.
Qed.
Lemma sr_good : forall o,0<=o<groups*grid -> sy_good cfg owner snapshot entry (sr_atoms o) (sr_table o).
Proof.
  intros o O;pose proof sr_groups;pose proof sr_bound;unfold sr_table,sr_atoms;destruct (o<?bound) eqn:Busy.
  - apply Z.ltb_lt in Busy;rewrite sr_count in blocks_of.
    destruct (sy_forall2_nth _ _ _ _ _ (Z.to_nat o) _ blocks_of (sy_range_nth (Z.to_nat bound) 0 (Z.to_nat o) ltac:(lia))) as [ws [_ [Good _]]].
    rewrite Z.add_0_l,Z2Nat.id in Good by lia;exact Good.
  - exact (proj1 (five o ltac:(nia))).
Qed.
Lemma sr_exact : forall b g,0<=b<grid -> 0<=g<groups ->
  sy_exact cfg snapshot entry (sr_atoms (b*groups+g)) b g W groups source_context (sr_table (b*groups+g)) E0 entry.
Proof.
  intros b g B G;destruct (sy_trace_extends _ _ _ _ _ _ _ _ _ T) as [_ [E34 [E45 [_ [Movable Bound]]]]].
  destruct (sy_parameters_sound cfg snapshot entry W groups source_context _ _ _ _ _ (tr_parameters _ _ _ _ _ _ _ _ _ T) params) as [_ [Dom _]].
  split.
  - intros id value Found;destruct (entry id) as [binding|] eqn:Here.
    + exists binding;split;[reflexivity|].
      pose proof (proj2 (sr_entry (sr_atoms (b*groups+g)) (b*groups+g)) _ _ _ Found Here) as M.
      apply (sy_means_move _ _ _ _ _ _ _ _ _ b g W groups _ _ _ (Movable _ _ Found)) in M.
      exact (sy_means_extends _ _ _ _ _ _ _ _ _ _ _ _ _ (sy_extends_trans _ _ _ E34 (sy_extends_trans _ _ _ E45 (sr_extends _))) M).
    + exfalso;apply (Dom ltac:(intros i Bad;rewrite sy_get_empty in Bad;congruence) id);[rewrite Found;discriminate|exact Here].
  - intros id Here;pose proof (closed _ Here) as Member;apply in_map_iff in Member as [[i ty] [Same Member]];cbn [fst] in Same;subst i;exact (Bound _ _ Member).
Qed.
(** ** The cells and the source stores *)
Local Notation cells:=(tr_cells _ _ _ _ _ _ _ _ _ T).
Lemma sr_keys : forall key cell,PositiveMap.find key cells=Some cell -> 0<Z.pos key<=columns.
Proof.
  intros key cell Found;pose proof sr_columns as C.
  pose proof (tr_cells_of _ _ _ _ _ _ _ _ _ T) as Cells;unfold sy_cells_of in Cells.
  destruct (sy_store_freeb _);[|discriminate];destruct (sy_known _ _ _ _) as [[tf ef] rest].
  destruct (sy_columns _ _ _ _ _ _ _ _ _) as [[next found]|] eqn:Columns;cbn [option_map] in Cells;[|discriminate].
  injection Cells as _ _ Same;rewrite <-Same in Found.
  destruct (sy_columns_keys _ _ _ _ _ _ _ _ _ _ _ (Z.le_refl 0) Columns _ _ Found) as [Empty|Range].
  - rewrite PositiveMap.gempty in Empty;discriminate.
  - rewrite Z2Nat.id in Range by lia;lia.
Qed.
Definition sr_place o (key:positive) := (((o+0) mod modulus*columns) mod modulus+(Z.pos key-1)) mod modulus.
Definition sr_value o (key:positive) := match nth_error blocks (Z.to_nat o) with
  | Some ws=>match nth_error ws (Z.to_nat (Z.pos key-1)) with Some write=>snd write | None=>target end | None=>target end.
Lemma sr_cell : forall o key index stored,0<=o<bound -> PositiveMap.find key cells=Some (index,stored) ->
  exists ws write,nth_error blocks (Z.to_nat o)=Some ws /\ nth_error ws (Z.to_nat (Z.pos key-1))=Some write /\
    write=(Bits Index (sr_place o key),sr_value o key) /\
    means_at (sy_atoms o 0) o T8 index (ScalarBinding (Bits Index (sr_place o key))) /\ means_at (sy_atoms o 0) o T8 stored (sr_value o key).
Proof.
  intros o key index stored O Found;pose proof (sr_keys _ _ Found) as Key;pose proof sr_columns as C.
  pose proof blocks_of as Blocks;rewrite sr_count in Blocks.
  destruct (sy_forall2_nth _ _ _ _ _ (Z.to_nat o) _ Blocks (sy_range_nth (Z.to_nat bound) 0 (Z.to_nat o) ltac:(lia))) as [ws [Row [_ [_ Cols]]]].
  rewrite Z.add_0_l,Z2Nat.id in Cols by lia.
  destruct (sy_forall2_nth _ _ _ _ _ (Z.to_nat (Z.pos key-1)) _ Cols (sy_range_nth (Z.to_nat columns) 0 (Z.to_nat (Z.pos key-1)) ltac:(lia)))
    as [write [Col [Fst [index' [value' [Found' [MI MV]]]]]]].
  rewrite Z.add_0_l,Z2Nat.id in Fst,Found' by lia.
  replace (Z.to_pos (Z.pos key-1+1)) with key in Found' by (rewrite Z.sub_add;reflexivity).
  rewrite Found in Found';injection Found' as <- <-.
  assert (Value:sr_value o key=snd write) by (unfold sr_value;rewrite Row,Col;reflexivity).
  exists ws,write;split;[exact Row|split;[exact Col|]].
  rewrite Value;unfold sr_place;rewrite <-Fst;split;[destruct write;reflexivity|split;[exact MI|exact MV]].
Qed.
Lemma sr_place_small : forall o key cell,0<=o<bound -> PositiveMap.find key cells=Some cell -> sr_place o key=o*columns+(Z.pos key-1).
Proof.
  intros o key cell O Found;pose proof (sr_keys _ _ Found);pose proof sr_bound;pose proof sr_columns.
  unfold sr_place;rewrite Z.add_0_r,(Z.mod_small o) by lia;rewrite (Z.mod_small (o*columns)) by nia;apply Z.mod_small;nia.
Qed.

Variables (stores:list byte_access_event).
Hypothesis stores_of:Forall2 (sy_src_event cfg owner snapshot target) (concat blocks) stores.
Hypothesis final_of:final=apply_writes snapshot stores.

Lemma sr_cells_mean : forall o key index stored,0<=o<bound -> PositiveMap.find key cells=Some (index,stored) ->
  sy_means cfg owner snapshot entry (sr_atoms o) 0 o W groups (sr_last o) index (ScalarBinding (Bits Index (sr_place o key))) /\
  sy_means cfg owner snapshot entry (sr_atoms o) 0 o W groups (sr_last o) stored (sr_value o key).
Proof.
  intros o key index stored O Found;destruct (sr_cell _ _ _ _ O Found) as [ws [write [_ [_ [_ [MI MV]]]]]].
  assert (Busy:o<?bound=true) by (apply Z.ltb_lt;lia).
  pose proof (sy_lockstep_grows _ _ _ _ _ _ _ _ (tr_busy_run _ _ _ _ _ _ _ _ _ T)) as Grow.
  unfold sr_last,sr_atoms;rewrite Busy;split;eapply sy_means_extends;eassumption.
Qed.
Lemma sr_writes_cells : forall write,In write (concat blocks) -> exists o key cell,0<=o<bound /\ PositiveMap.find key cells=Some cell /\
  write=(Bits Index (sr_place o key),sr_value o key).
Proof.
  intros write Member;apply in_concat in Member as [ws [InWs InW]];apply In_nth_error in InWs as [r Row];apply In_nth_error in InW as [c Col].
  pose proof blocks_of as Blocks;rewrite sr_count in Blocks;pose proof sr_bound.
  destruct (sy_forall2_nth_right _ _ _ _ _ _ _ Blocks Row) as [x [X [_ [_ Cols]]]].
  assert (RowBelow:(r<Z.to_nat bound)%nat) by (rewrite <-(sy_range_length (Z.to_nat bound) 0);apply nth_error_Some;congruence).
  rewrite (sy_range_nth _ _ _ RowBelow) in X;injection X as <-.
  destruct (sy_forall2_nth_right _ _ _ _ _ _ _ Cols Col) as [y [Y [Fst [index [value [Found _]]]]]].
  assert (ColBelow:(c<Z.to_nat columns)%nat) by (rewrite <-(sy_range_length (Z.to_nat columns) 0);apply nth_error_Some;congruence).
  rewrite (sy_range_nth _ _ _ ColBelow) in Y;injection Y as <-.
  exists (Z.of_nat r),(Z.to_pos (0+Z.of_nat c+1)),(index,value);split;[lia|split;[exact Found|]].
  assert (Key:Z.pos (Z.to_pos (0+Z.of_nat c+1))-1=Z.of_nat c) by (rewrite Z2Pos.id by lia;lia).
  assert (Value:sr_value (Z.of_nat r) (Z.to_pos (0+Z.of_nat c+1))=snd write) by (unfold sr_value;rewrite Key,!Nat2Z.id,Row,Col;reflexivity).
  rewrite Value;unfold sr_place;rewrite Key;transitivity (fst write,snd write);[destruct write;reflexivity|f_equal;rewrite Fst;f_equal;f_equal;f_equal;lia].
Qed.
Lemma sr_cells_writes : forall o key cell,0<=o<bound -> PositiveMap.find key cells=Some cell -> In (Bits Index (sr_place o key),sr_value o key) (concat blocks).
Proof.
  intros o key [index stored] O Found;destruct (sr_cell _ _ _ _ O Found) as [ws [write [Row [Col [Same _]]]]].
  rewrite <-Same;apply in_concat;exists ws;split;[exact (nth_error_In _ _ Row)|exact (nth_error_In _ _ Col)].
Qed.
Lemma sr_place_unique : forall o key o' key' cell cell',0<=o<bound -> 0<=o'<bound -> PositiveMap.find key cells=Some cell ->
  PositiveMap.find key' cells=Some cell' -> sr_place o key=sr_place o' key' -> o=o' /\ key=key'.
Proof.
  intros o key o' key' cell cell' O O' Found Found' Same;rewrite (sr_place_small _ _ _ O Found),(sr_place_small _ _ _ O' Found') in Same.
  pose proof (sr_keys _ _ Found);pose proof (sr_keys _ _ Found').
  destruct (sf_split_unique columns o (Z.pos key-1) o' (Z.pos key'-1) ltac:(lia) ltac:(lia) Same) as [-> K].
  split;[reflexivity|apply Pos2Z.inj;lia].
Qed.

Theorem sr_runs : forall device,ptx_shfl_sync_bfly device ->
  (exists schedule state events,wx_run device exchanges schedule initial=Returned (state,events) /\ collective_finished state) /\
  forall schedule state events,wx_run device exchanges schedule initial=Returned (state,events) ->
    phase_ordered_trace events /\ (forall step reason,wx_action device exchanges step state<>Undefined reason) /\
    ((forall step next,wx_action device exchanges step state<>Returned next) -> collective_finished state /\ byte_memory_equiv (collective_memory state) final).
Proof.
  pose proof sr_bound as Bound;pose proof sr_groups as Groups.
  refine (sf_runs initial width complete grid size size_range size_warps shape w w_in groups groups_size entry source_context forbidden output target
    apart output_entry output_layout view target_view unit_stride global disjoint exchanges distinct deltas native started views injective
    E0 sr_atoms sr_geo sr_table sr_last sr_outs sr_log sr_run sr_placed sr_good sr_exact _ _ _ bound ltac:(lia) _
    (tr_first _ _ _ _ _ _ _ _ _ T) cells (tr_plain _ _ _ _ _ _ _ _ _ T) _ (concat blocks) stores stores_of final final_of
    sr_place sr_value sr_cells_mean sr_writes_cells sr_cells_writes sr_place_unique).
  - intros o;unfold sr_geo;destruct (o<?bound);reflexivity.
  - intros o;unfold sr_geo;destruct (o<?bound);reflexivity.
  - intros o;unfold sr_log;destruct (o<?bound);[exact (tr_busy_results _ _ _ _ _ _ _ _ _ T)|exact (tr_idle_results _ _ _ _ _ _ _ _ _ T)].
  - intros o lane Idle Member;unfold sr_outs in Member;destruct (Z.ltb_spec o bound) as [Bad|_];[lia|].
    pose proof (tr_idle_quiet _ _ _ _ _ _ _ _ _ T) as Quiet;rewrite forallb_forall in Quiet;specialize (Quiet _ Member).
    destruct lane as [e ws];cbn in Quiet|-*;destruct ws;[reflexivity|discriminate Quiet].
  - intros o O;unfold sr_outs;rewrite (proj2 (Z.ltb_lt _ _) (proj2 O)).
    exists (tr_unused _ _ _ _ _ _ _ _ _ T);split;[exact (tr_match _ _ _ _ _ _ _ _ _ T)|exact (tr_all_used _ _ _ _ _ _ _ _ _ T)].
Qed.
End Instance.
(** ** The theorem *)
Theorem sy_rows_runs : forall device,ptx_shfl_sync_bfly device ->
  (exists schedule state events,wx_run device exchanges schedule initial=Returned (state,events) /\ collective_finished state) /\
  forall schedule state events,wx_run device exchanges schedule initial=Returned (state,events) ->
    phase_ordered_trace events /\ (forall step reason,wx_action device exchanges step state<>Undefined reason) /\
    ((forall step next,wx_action device exchanges step state<>Returned next) -> collective_finished state /\ byte_memory_equiv (collective_memory state) final).
Proof.
  intros device Premise.
  destruct (sy_rows_trace_source cfg snapshot entry W groups source_context forbidden output target source_checked apart output_entry output_layout
    w parameters original exchanges native columns T fuel snapshot [] final eq_refl params source_run (conj (fun id _=>eq_refl) global))
    as [_ [bound [blocks [Bound [RowsMeans [Five [Stores [_ Blocks]]]]]]]].
  destruct (sy_stores_events cfg source_context target snapshot (concat blocks) final snapshot Stores (fun id=>eq_refl)) as [stores [Events [Final _]]].
  exact (sr_runs bound blocks Bound RowsMeans Five Blocks stores Events Final device Premise).
Qed.
End Rows.
