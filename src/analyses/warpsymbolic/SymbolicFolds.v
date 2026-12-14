(** * A passed fold check refines the source on every launch
    [sy_folds_runs]: the trace of a passed fold check ([sy_trace true]) and the
    source run give every hypothesis of [sf_runs]. Group [o] is the output
    [o = r*columns+c] of row [r] and column [c]: busy below rows*columns, idle
    above. Each busy group stores the one fold cell. *)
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
  warpsymbolic.SymbolicGeometry warpsymbolic.SymbolicStores warpsymbolic.SymbolicPool warpsymbolic.SymbolicWrites warpsymbolic.SymbolicFamily warpsymbolic.SymbolicRows.
From Kcert.Spec.ir Require Import ScalarOps.
Import ListNotations.
Open Scope Z_scope.

Section Folds.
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
Variable T:sy_trace true w groups output parameters original exchanges native columns.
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
  bits*columns<=groups*grid /\ bits*columns<2147483648.
Variables (fuel:nat) (final:byte_memory).
Hypothesis source_run:eval_region_in_context fuel Index64 cfg source_context ReturnExit [] original entry snapshot=Returned ([],final).

Lemma sd_entry : forall atoms o,good_at atoms T3 /\ agrees_at atoms o T3 E0 entry.
Proof.
  intros atoms o;destruct (sy_atom_tables cfg snapshot entry source_context _ _ _ _ (tr_atom0 _ _ _ _ _ _ _ _ _ T) (tr_atom1 _ _ _ _ _ _ _ _ _ T) atoms)
    as [Good2 _].
  destruct (sy_parameters_sound cfg snapshot entry W groups source_context _ _ _ _ _ (tr_parameters _ _ _ _ _ _ _ _ _ T) params) as [_ [_ GoodP]].
  apply GoodP;[exact Good2|intros id v b Found;rewrite sy_get_empty in Found;discriminate].
Qed.
Lemma sd_rows : forall bound bits,(forall r c,0<=r<9223372036854775808 -> 0<=c<columns ->
  means_at (sy_atoms r c) (r*columns+c) T4 (tr_rows _ _ _ _ _ _ _ _ _ T) (ScalarBinding (Bits Index bound))) ->
  entry (src_rows (tr_source _ _ _ _ _ _ _ _ _ T))=Some (ScalarBinding (Bits Index bits)) -> bound=bits.
Proof.
  intros bound bits Means Entry;pose proof (tr_columns_range _ _ _ _ _ _ _ _ _ T) as C.
  destruct (sy_trace_extends _ _ _ _ _ _ _ _ _ T) as [_ [E34 [_ [_ [_ Bound]]]]].
  destruct (sy_get E0 (src_rows (tr_source _ _ _ _ _ _ _ _ _ T))) as [v|] eqn:Got;[|exfalso;exact (Bound _ _ rows_param Got)].
  pose proof (sy_known_keeps _ _ _ _ _ _ _ (tr_known_root _ _ _ _ _ _ _ _ _ T) _ _ Got) as Root.
  rewrite (tr_rows_found _ _ _ _ _ _ _ _ _ T) in Root;injection Root as <-.
  pose proof (proj2 (sd_entry (sy_atoms 0 0) (0*columns+0)) _ _ _ Got Entry) as M3.
  pose proof (sy_means_unique _ _ _ _ _ _ _ _ _ _ _ _ _ (Means 0 0 ltac:(lia) ltac:(lia)) (sy_means_extends _ _ _ _ _ _ _ _ _ _ _ _ _ E34 M3)) as Same.
  injection Same as Same;exact Same.
Qed.

Section Instance.
Variables (bound:Z) (blocks:list (list (scalar_value*runtime_binding))) (stored:sy_value).
Hypothesis bound_range:0<=bound<modulus.
Hypothesis cell_one:PositiveMap.find 1%positive (tr_cells _ _ _ _ _ _ _ _ _ T)=Some (tr_first _ _ _ _ _ _ _ _ _ T,stored).
Hypothesis rows_means:forall r c,0<=r<9223372036854775808 -> 0<=c<columns ->
  means_at (sy_atoms r c) (r*columns+c) T4 (tr_rows _ _ _ _ _ _ _ _ _ T) (ScalarBinding (Bits Index bound)).
Hypothesis five:forall r c,0<=r<9223372036854775808 -> 0<=c<columns -> good_at (sy_atoms r c) T5 /\ sy_extends T4 T5 /\
  (bound*columns<modulus -> means_at (sy_atoms r c) (r*columns+c) T5 (tr_limit _ _ _ _ _ _ _ _ _ T) (ScalarBinding (Bits Index (bound*columns)))).
Hypothesis blocks_of:Forall2 (fun r writes=>Forall2 (fun c write=>fst write=Bits Index ((((r+0) mod modulus*columns) mod modulus+c) mod modulus) /\
  good_at (sy_atoms r c) T8 /\ means_at (sy_atoms r c) (r*columns+c) T8 (tr_first _ _ _ _ _ _ _ _ _ T) (ScalarBinding (fst write)) /\
  means_at (sy_atoms r c) (r*columns+c) T8 stored (snd write)) (sy_range 0 (Z.to_nat columns)) writes)
  (sy_range 0 (Z.to_nat (signed_bits Index64 Index bound))) blocks.

Lemma sd_columns : 0<columns<2147483648.
Proof. exact (tr_columns_range _ _ _ _ _ _ _ _ _ T). Qed.
Lemma sd_bound : 0<=bound /\ bound*columns<=groups*grid /\ bound*columns<2147483648.
Proof.
  destruct (params _ _ rows_param) as [b [Entry [bits [-> Range]]]].
  rewrite <-(sd_rows bound bits rows_means Entry) in Entry;destruct (rows_bound _ Entry);lia.
Qed.
Lemma sd_groups : 0<groups<=1024.
Proof. assert (Pos:(0<w)%nat) by (destruct w_in as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia);nia. Qed.
Lemma sd_count : signed_bits Index64 Index bound=bound.
Proof. pose proof sd_bound;pose proof sd_columns;apply sy_signed_small;nia. Qed.
Lemma sd_split : forall o,0<=o -> o/columns*columns+o mod columns=o /\ 0<=o/columns<=o /\ 0<=o mod columns<columns.
Proof.
  intros o O;pose proof sd_columns;pose proof (Z.div_mod o columns ltac:(lia));pose proof (Z.mod_pos_bound o columns ltac:(lia)).
  assert (0<=o/columns) by (apply Z.div_pos;lia);assert (o/columns<=o) by (apply Z.div_le_upper_bound;nia);lia.
Qed.

Local Notation limit:=(bound*columns).
Local Notation busy_geo:=(sy_geo true w groups output (tr_row _ _ _ _ _ _ _ _ _ T) (tr_column _ _ _ _ _ _ _ _ _ T) (tr_limit _ _ _ _ _ _ _ _ _ T) columns true false).
Local Notation idle_geo:=(sy_geo true w groups output (tr_row _ _ _ _ _ _ _ _ _ T) (tr_column _ _ _ _ _ _ _ _ _ T) (tr_limit _ _ _ _ _ _ _ _ _ T) columns false false).
Definition sd_atoms (o:Z) := sy_atoms (o/columns) (o mod columns).
Definition sd_geo o := if o<?limit then busy_geo else idle_geo.
Definition sd_table o := if o<?limit then T8 else T5.
Definition sd_last o := if o<?limit then tr_busy_table _ _ _ _ _ _ _ _ _ T else tr_idle_table _ _ _ _ _ _ _ _ _ T.
Definition sd_outs o := if o<?limit then tr_busy _ _ _ _ _ _ _ _ _ T else tr_idle _ _ _ _ _ _ _ _ _ T.
Definition sd_log o := if o<?limit then tr_busy_log _ _ _ _ _ _ _ _ _ T else tr_idle_log _ _ _ _ _ _ _ _ _ T.

Lemma sd_run : forall o,sy_lockstep (sd_geo o) exchanges native (sd_table o) (repeat (E0,[]) w)=Some (sd_last o,sd_outs o,sd_log o).
Proof.
  intros o;unfold sd_geo,sd_table,sd_last,sd_outs,sd_log;destruct (o<?limit);
    [exact (tr_busy_run _ _ _ _ _ _ _ _ _ T)|exact (tr_idle_run _ _ _ _ _ _ _ _ _ T)].
Qed.
Lemma sd_extends : forall o,sy_extends T5 (sd_table o).
Proof.
  intros o;destruct (sy_trace_extends _ _ _ _ _ _ _ _ _ T) as [_ [_ [_ [E58 _]]]].
  unfold sd_table;destruct (o<?limit);[exact E58|apply sy_extends_refl].
Qed.
Lemma sd_atom_rows : PositiveMap.find (tr_row _ _ _ _ _ _ _ _ _ T) (sy_trees T5)=Some (TreeAtom 0) /\
  PositiveMap.find (tr_column _ _ _ _ _ _ _ _ _ T) (sy_trees T5)=Some (TreeAtom 1).
Proof.
  destruct (sy_trace_extends _ _ _ _ _ _ _ _ _ T) as [E23 [E34 [E45 _]]].
  destruct (sy_atom_tables cfg snapshot entry source_context _ _ _ _ (tr_atom0 _ _ _ _ _ _ _ _ _ T) (tr_atom1 _ _ _ _ _ _ _ _ _ T) (sy_atoms 0 0))
    as [_ [Row Column]].
  split;[exact (E45 _ _ (E34 _ _ (E23 _ _ Row)))|exact (E45 _ _ (E34 _ _ (E23 _ _ Column)))].
Qed.
(** The meaning at group [o] of the atoms of [o]. *)
Lemma sd_at : forall o table value binding,0<=o<9223372036854775808 ->
  means_at (sy_atoms (o/columns) (o mod columns)) (o/columns*columns+o mod columns) table value binding ->
  means_at (sd_atoms o) o table value binding.
Proof. intros o table value binding O Means;destruct (sd_split o ltac:(lia)) as [Same _];rewrite Same in Means;exact Means. Qed.
Lemma sd_placed : forall b g,0<=b<grid -> 0<=g<groups ->
  sy_placed cfg owner snapshot entry (sd_atoms (b*groups+g)) b g W groups (sd_geo (b*groups+g)) (sd_table (b*groups+g)).
Proof.
  intros b g B G;pose proof sd_groups;pose proof sd_bound;pose proof sd_columns;destruct sd_atom_rows as [Row Column].
  assert (O:0<=b*groups+g<9223372036854775808) by nia.
  destruct (sd_split (b*groups+g) ltac:(lia)) as [_ [R C]].
  destruct (five ((b*groups+g)/columns) _ ltac:(lia) C) as [_ [_ Limit]];specialize (Limit ltac:(nia));apply (sd_at _ _ _ _ O) in Limit.
  apply (sy_means_move _ _ _ _ _ _ _ _ _ b g W groups _ _ _ (or_introl (tr_limit_plain _ _ _ _ _ _ _ _ _ T))) in Limit.
  pose proof (sy_means_extends _ _ _ _ _ _ _ _ _ _ _ _ _ (sd_extends (b*groups+g)) Limit) as LimitO.
  pose proof (sd_extends (b*groups+g)) as Ext.
  unfold sd_geo,sd_table,sd_atoms in *;destruct (b*groups+g<?limit) eqn:Busy;(constructor;
    cbn [sy_native geo_fold geo_loads geo_width geo_groups geo_row geo_column geo_limit geo_active geo_columns sy_geo andb negb];
    [reflexivity|reflexivity|intros _;split;[nia|split;[lia|nia]]|exact (Ext _ _ Row)|exact (Ext _ _ Column)|intros _;split;reflexivity|
     intros _;exists limit;split;[exact LimitO|symmetry;exact Busy]]).
Qed.
Lemma sd_good : forall o,0<=o<groups*grid -> sy_good cfg owner snapshot entry (sd_atoms o) (sd_table o).
Proof.
  intros o O;pose proof sd_groups;pose proof sd_bound;pose proof sd_columns;destruct (sd_split o ltac:(lia)) as [Split [R C]].
  unfold sd_table,sd_atoms;destruct (o<?limit) eqn:Busy.
  - apply Z.ltb_lt in Busy;pose proof blocks_of as Blocks;rewrite sd_count in Blocks.
    assert (RB:o/columns<bound) by nia.
    destruct (sy_forall2_nth _ _ _ _ _ (Z.to_nat (o/columns)) _ Blocks (sy_range_nth (Z.to_nat bound) 0 (Z.to_nat (o/columns)) ltac:(lia))) as [ws [_ Cols]].
    destruct (sy_forall2_nth _ _ _ _ _ (Z.to_nat (o mod columns)) _ Cols (sy_range_nth (Z.to_nat columns) 0 (Z.to_nat (o mod columns)) ltac:(lia)))
      as [write [_ [_ [Good _]]]].
    rewrite !Z.add_0_l,!Z2Nat.id in Good by lia;exact Good.
  - exact (proj1 (five (o/columns) _ ltac:(nia) C)).
Qed.
Lemma sd_exact : forall b g,0<=b<grid -> 0<=g<groups ->
  sy_exact cfg snapshot entry (sd_atoms (b*groups+g)) b g W groups source_context (sd_table (b*groups+g)) E0 entry.
Proof.
  intros b g B G;destruct (sy_trace_extends _ _ _ _ _ _ _ _ _ T) as [_ [E34 [E45 [_ [Movable Bound]]]]].
  destruct (sy_parameters_sound cfg snapshot entry W groups source_context _ _ _ _ _ (tr_parameters _ _ _ _ _ _ _ _ _ T) params) as [_ [Dom _]].
  split.
  - intros id value Found;destruct (entry id) as [binding|] eqn:Here.
    + exists binding;split;[reflexivity|].
      pose proof (proj2 (sd_entry (sd_atoms (b*groups+g)) (b*groups+g)) _ _ _ Found Here) as M.
      apply (sy_means_move _ _ _ _ _ _ _ _ _ b g W groups _ _ _ (Movable _ _ Found)) in M.
      exact (sy_means_extends _ _ _ _ _ _ _ _ _ _ _ _ _ (sy_extends_trans _ _ _ E34 (sy_extends_trans _ _ _ E45 (sd_extends _))) M).
    + exfalso;apply (Dom ltac:(intros i Bad;rewrite sy_get_empty in Bad;congruence) id);[rewrite Found;discriminate|exact Here].
  - intros id Here;pose proof (closed _ Here) as Member;apply in_map_iff in Member as [[i ty] [Same Member]];cbn [fst] in Same;subst i;exact (Bound _ _ Member).
Qed.

(** ** The one cell and the source stores *)
Local Notation cells:=(tr_cells _ _ _ _ _ _ _ _ _ T).
Lemma sd_keys : forall key cell,PositiveMap.find key cells=Some cell -> key=1%positive /\ cell=(tr_first _ _ _ _ _ _ _ _ _ T,stored).
Proof.
  intros key cell Found;pose proof Found as Orig;pose proof (tr_cells_of _ _ _ _ _ _ _ _ _ T) as Cells;unfold sy_cells_of in Cells.
  destruct (sy_binary _ _ Add _ _) as [[t3 place]|];[|discriminate].
  destruct (sy_stored _ _ _ t3 _) as [[t4 [index value]]|];[|discriminate].
  destruct (sy_value_eqb index place);[|discriminate];injection Cells as _ _ Same;rewrite <-Same in Found.
  destruct key;cbn in Found;[destruct key;cbn in Found;discriminate|destruct key;cbn in Found;discriminate|split;[reflexivity|rewrite cell_one in Orig;congruence]].
Qed.
Definition sd_place o (key:positive) := ((((o/columns)+0) mod modulus*columns) mod modulus+o mod columns) mod modulus.
Definition sd_value o (key:positive) := match nth_error blocks (Z.to_nat (o/columns)) with
  | Some ws=>match nth_error ws (Z.to_nat (o mod columns)) with Some write=>snd write | None=>target end | None=>target end.
Lemma sd_cell : forall o,0<=o<limit -> exists ws write,nth_error blocks (Z.to_nat (o/columns))=Some ws /\ nth_error ws (Z.to_nat (o mod columns))=Some write /\
    write=(Bits Index (sd_place o 1),sd_value o 1) /\
    means_at (sd_atoms o) o T8 (tr_first _ _ _ _ _ _ _ _ _ T) (ScalarBinding (Bits Index (sd_place o 1))) /\ means_at (sd_atoms o) o T8 stored (sd_value o 1).
Proof.
  intros o O;pose proof sd_bound;pose proof sd_columns;destruct (sd_split o ltac:(lia)) as [Split [R C]].
  assert (RB:o/columns<bound) by nia.
  pose proof blocks_of as Blocks;rewrite sd_count in Blocks.
  destruct (sy_forall2_nth _ _ _ _ _ (Z.to_nat (o/columns)) _ Blocks (sy_range_nth (Z.to_nat bound) 0 (Z.to_nat (o/columns)) ltac:(lia))) as [ws [Row Cols]].
  rewrite Z.add_0_l,Z2Nat.id in Cols by lia.
  destruct (sy_forall2_nth _ _ _ _ _ (Z.to_nat (o mod columns)) _ Cols (sy_range_nth (Z.to_nat columns) 0 (Z.to_nat (o mod columns)) ltac:(lia)))
    as [write [Col [Fst [_ [MI MV]]]]].
  rewrite Z.add_0_l,Z2Nat.id in Fst,MI,MV by lia.
  assert (Value:sd_value o 1=snd write) by (unfold sd_value;rewrite Row,Col;reflexivity).
  assert (OR:0<=o<9223372036854775808) by nia;apply (sd_at _ _ _ _ OR) in MI;apply (sd_at _ _ _ _ OR) in MV.
  exists ws,write;split;[exact Row|split;[exact Col|]].
  rewrite Value;unfold sd_place;rewrite <-Fst;split;[destruct write;reflexivity|split;[exact MI|exact MV]].
Qed.
Lemma sd_place_small : forall o,0<=o<limit -> sd_place o 1=o.
Proof.
  intros o O;pose proof sd_bound;pose proof sd_columns;destruct (sd_split o ltac:(lia)) as [Split [R C]].
  unfold sd_place;rewrite Z.add_0_r,(Z.mod_small (o/columns)) by lia;rewrite (Z.mod_small (o/columns*columns)) by nia;rewrite Z.mod_small by nia;exact Split.
Qed.

Variables (stores:list byte_access_event).
Hypothesis stores_of:Forall2 (sy_src_event cfg owner snapshot target) (concat blocks) stores.
Hypothesis final_of:final=apply_writes snapshot stores.

Lemma sd_cells_mean : forall o key index value,0<=o<limit -> PositiveMap.find key cells=Some (index,value) ->
  sy_means cfg owner snapshot entry (sd_atoms o) 0 o W groups (sd_last o) index (ScalarBinding (Bits Index (sd_place o key))) /\
  sy_means cfg owner snapshot entry (sd_atoms o) 0 o W groups (sd_last o) value (sd_value o key).
Proof.
  intros o key index value O Found;destruct (sd_keys _ _ Found) as [-> Same];injection Same as -> ->.
  destruct (sd_cell _ O) as [ws [write [_ [_ [_ [MI MV]]]]]].
  assert (Busy:o<?limit=true) by (apply Z.ltb_lt;lia).
  pose proof (sy_lockstep_grows _ _ _ _ _ _ _ _ (tr_busy_run _ _ _ _ _ _ _ _ _ T)) as Grow.
  unfold sd_last;rewrite Busy;split;eapply sy_means_extends;eassumption.
Qed.
Lemma sd_writes_cells : forall write,In write (concat blocks) -> exists o key cell,0<=o<limit /\ PositiveMap.find key cells=Some cell /\
  write=(Bits Index (sd_place o key),sd_value o key).
Proof.
  intros write Member;apply in_concat in Member as [ws [InWs InW]];apply In_nth_error in InWs as [r Row];apply In_nth_error in InW as [c Col].
  pose proof blocks_of as Blocks;rewrite sd_count in Blocks;pose proof sd_bound;pose proof sd_columns.
  destruct (sy_forall2_nth_right _ _ _ _ _ _ _ Blocks Row) as [x [X Cols]].
  assert (RowBelow:(r<Z.to_nat bound)%nat) by (rewrite <-(sy_range_length (Z.to_nat bound) 0);apply nth_error_Some;congruence).
  rewrite (sy_range_nth _ _ _ RowBelow) in X;injection X as <-.
  destruct (sy_forall2_nth_right _ _ _ _ _ _ _ Cols Col) as [y [Y [Fst _]]].
  assert (ColBelow:(c<Z.to_nat columns)%nat) by (rewrite <-(sy_range_length (Z.to_nat columns) 0);apply nth_error_Some;congruence).
  rewrite (sy_range_nth _ _ _ ColBelow) in Y;injection Y as <-.
  rewrite ?Z.add_0_l,?Z.add_0_r in Fst.
  destruct (sy_fold_atoms (Z.of_nat r) (Z.of_nat c) columns ltac:(lia)) as [D M].
  exists (Z.of_nat r*columns+Z.of_nat c),1%positive,(tr_first _ _ _ _ _ _ _ _ _ T,stored);split;[nia|split;[exact cell_one|]].
  assert (Value:sd_value (Z.of_nat r*columns+Z.of_nat c) 1=snd write) by (unfold sd_value;rewrite D,M,!Nat2Z.id,Row,Col;reflexivity).
  rewrite Value;unfold sd_place;rewrite D,M,Z.add_0_r;transitivity (fst write,snd write);[destruct write;reflexivity|f_equal;exact Fst].
Qed.
Lemma sd_cells_writes : forall o key cell,0<=o<limit -> PositiveMap.find key cells=Some cell -> In (Bits Index (sd_place o key),sd_value o key) (concat blocks).
Proof.
  intros o key cell O Found;destruct (sd_keys _ _ Found) as [-> _];destruct (sd_cell _ O) as [ws [write [Row [Col [Same _]]]]].
  rewrite <-Same;apply in_concat;exists ws;split;[exact (nth_error_In _ _ Row)|exact (nth_error_In _ _ Col)].
Qed.
Lemma sd_place_unique : forall o key o' key' cell cell',0<=o<limit -> 0<=o'<limit -> PositiveMap.find key cells=Some cell ->
  PositiveMap.find key' cells=Some cell' -> sd_place o key=sd_place o' key' -> o=o' /\ key=key'.
Proof.
  intros o key o' key' cell cell' O O' Found Found' Same;destruct (sd_keys _ _ Found) as [-> _];destruct (sd_keys _ _ Found') as [-> _].
  rewrite (sd_place_small _ O),(sd_place_small _ O') in Same;split;[exact Same|reflexivity].
Qed.

Theorem sd_runs : forall device,ptx_shfl_sync_bfly device ->
  (exists schedule state events,wx_run device exchanges schedule initial=Returned (state,events) /\ collective_finished state) /\
  forall schedule state events,wx_run device exchanges schedule initial=Returned (state,events) ->
    phase_ordered_trace events /\ (forall step reason,wx_action device exchanges step state<>Undefined reason) /\
    ((forall step next,wx_action device exchanges step state<>Returned next) -> collective_finished state /\ byte_memory_equiv (collective_memory state) final).
Proof.
  pose proof sd_bound as Bound;pose proof sd_groups as Groups;pose proof sd_columns.
  refine (sf_runs initial width complete grid size size_range size_warps shape w w_in groups groups_size entry source_context forbidden output target
    apart output_entry output_layout view target_view unit_stride global disjoint exchanges distinct deltas native started views injective
    E0 sd_atoms sd_geo sd_table sd_last sd_outs sd_log sd_run sd_placed sd_good sd_exact _ _ _ limit ltac:(nia) _
    (tr_first _ _ _ _ _ _ _ _ _ T) cells (tr_plain _ _ _ _ _ _ _ _ _ T) _ (concat blocks) stores stores_of final final_of
    sd_place sd_value sd_cells_mean sd_writes_cells sd_cells_writes sd_place_unique).
  - intros o;unfold sd_geo;destruct (o<?limit);reflexivity.
  - intros o;unfold sd_geo;destruct (o<?limit);reflexivity.
  - intros o;unfold sd_log;destruct (o<?limit);[exact (tr_busy_results _ _ _ _ _ _ _ _ _ T)|exact (tr_idle_results _ _ _ _ _ _ _ _ _ T)].
  - intros o lane Idle Member;unfold sd_outs in Member;destruct (Z.ltb_spec o limit) as [Bad|_];[lia|].
    pose proof (tr_idle_quiet _ _ _ _ _ _ _ _ _ T) as Quiet;rewrite forallb_forall in Quiet;specialize (Quiet _ Member).
    destruct lane as [e ws];cbn in Quiet|-*;destruct ws;[reflexivity|discriminate Quiet].
  - intros o O;unfold sd_outs;rewrite (proj2 (Z.ltb_lt _ _) (proj2 O)).
    exists (tr_unused _ _ _ _ _ _ _ _ _ T);split;[exact (tr_match _ _ _ _ _ _ _ _ _ T)|exact (tr_all_used _ _ _ _ _ _ _ _ _ T)].
Qed.
End Instance.

(** ** The theorem *)
Theorem sy_folds_runs : forall device,ptx_shfl_sync_bfly device ->
  (exists schedule state events,wx_run device exchanges schedule initial=Returned (state,events) /\ collective_finished state) /\
  forall schedule state events,wx_run device exchanges schedule initial=Returned (state,events) ->
    phase_ordered_trace events /\ (forall step reason,wx_action device exchanges step state<>Undefined reason) /\
    ((forall step next,wx_action device exchanges step state<>Returned next) -> collective_finished state /\ byte_memory_equiv (collective_memory state) final).
Proof.
  intros device Premise.
  destruct (sy_folds_trace_source cfg snapshot entry W groups source_context forbidden output target source_checked apart output_entry output_layout
    w parameters original exchanges native columns T fuel snapshot [] final eq_refl params source_run (conj (fun id _=>eq_refl) global))
    as [_ [bound [blocks [value [Bound [One [RowsMeans [Five [Stores [_ Blocks]]]]]]]]]].
  destruct (sy_stores_events cfg source_context target snapshot (concat blocks) final snapshot Stores (fun id=>eq_refl)) as [stores [Events [Final _]]].
  exact (sd_runs bound blocks value Bound One RowsMeans Five Blocks stores Events Final device Premise).
Qed.
End Folds.
