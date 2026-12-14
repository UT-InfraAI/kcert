(** * A checked warp program refines its source on every launch
    The groups of [w] lanes of every block run the lockstep runs that the check
    made: a busy group (output below [limit]) writes the stored cells, an idle
    group writes nothing. [sf_runs] instantiates [sp_runs]: every lane reaches
    each exchange with the word its partner reads, writes only the source stores
    of its cells, and every source store is written by one lane. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat FSets.FMapPositive Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeTypes RuntimeBinding RuntimeMemory StaticTypes
  Structured StructuredIR RuntimeStructured FloatingTransportTotality WarpProgram.
From Kcert.Spec.target Require Import Launch Barrier PtxShflSync.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence AddressBinding FixedViews LaunchContext ThreadStep Interleaving Barrier
  AccessEvents Trace Ordering Progress LaunchCoverage PhaseAdmission WarpExchange OperationalReplay.
From Kcert.Analyses Require Import phases.PhaseRun phases.PhasePlan phases.PhaseCertificate phases.PhaseViews phases.SegmentRun
  warpexchange.WarpFill warpexchange.WarpPending warpexchange.WarpRuns
  warpsymbolic.SymbolicTable warpsymbolic.SymbolicRun warpsymbolic.SymbolicMeaning warpsymbolic.SymbolicScalar warpsymbolic.SymbolicStep
  warpsymbolic.SymbolicCells warpsymbolic.SymbolicThread warpsymbolic.SymbolicLockstep warpsymbolic.SymbolicGeometry
  warpsymbolic.SymbolicStores warpsymbolic.SymbolicPool warpsymbolic.SymbolicWrites.
Import ListNotations.
Open Scope Z_scope.

(** ** Lanes of a group inside a warp *)
Lemma sf_lxor_split : forall w a d,In w [32;16;8;4;2;1]%nat -> (a<32)%nat -> (d<w)%nat ->
  Nat.lxor a d=(a/w*w+Nat.lxor (a mod w) d)%nat /\ (Nat.lxor (a mod w) d<w)%nat.
Proof.
  assert (Table:forallb (fun w=>forallb (fun a=>forallb (fun d=>Nat.eqb (Nat.lxor a d) (a/w*w+Nat.lxor (a mod w) d) && Nat.ltb (Nat.lxor (a mod w) d) w)
    (seq 0 w)) (seq 0 32)) [32;16;8;4;2;1]%nat=true) by (vm_compute;reflexivity).
  intros w a d W A D;rewrite forallb_forall in Table;specialize (Table _ W);rewrite forallb_forall in Table.
  specialize (Table a (proj2 (in_seq _ _ _) (conj (Nat.le_0_l _) A)));rewrite forallb_forall in Table.
  specialize (Table d (proj2 (in_seq _ _ _) (conj (Nat.le_0_l _) D))).
  apply Bool.andb_true_iff in Table as [E L];apply Nat.eqb_eq in E;apply Nat.ltb_lt in L;auto.
Qed.
Lemma sf_partner : forall w x x' d,In w [32;16;8;4;2;1]%nat -> 0<=x -> 0<=x' -> x/32=x'/32 ->
  Z.to_nat (x' mod 32)=Nat.lxor (Z.to_nat (x mod 32)) d -> (d<w)%nat ->
  x'/Z.of_nat w=x/Z.of_nat w /\ Z.to_nat (x' mod Z.of_nat w)=Nat.lxor (Z.to_nat (x mod Z.of_nat w)) d.
Proof.
  intros w x x' d W X X' Warp Lane D.
  pose proof (Z.mod_pos_bound x 32 ltac:(lia)) as Rx;pose proof (Z.mod_pos_bound x' 32 ltac:(lia)) as Rx'.
  assert (A:(Z.to_nat (x mod 32)<32)%nat) by lia.
  destruct (sf_lxor_split w _ d W A D) as [Split Small].
  rewrite Split in Lane;set (L:=Nat.lxor (Z.to_nat (x mod 32) mod w) d) in *.
  apply (f_equal Z.of_nat) in Lane;rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Nat2Z.inj_div,!Z2Nat.id in Lane by lia.
  assert (Lz:Z.of_nat L<Z.of_nat w) by lia.
  assert (Wpos:0<Z.of_nat w) by (destruct W as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia).
  pose proof (Z.mod_pos_bound x (Z.of_nat w) Wpos);pose proof (Z.mod_pos_bound x' (Z.of_nat w) Wpos).
  assert (Mod:Z.to_nat (x mod Z.of_nat w)=(Z.to_nat (x mod 32) mod w)%nat).
  { apply Nat2Z.inj;rewrite Nat2Z.inj_mod,!Z2Nat.id by lia.
    destruct W as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];simpl Z.of_nat;Z.div_mod_to_equations;lia. }
  rewrite Mod;fold L;split;[|apply Nat2Z.inj;rewrite Z2Nat.id by lia].
  all:destruct W as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];simpl Z.of_nat in *;Z.div_mod_to_equations;lia.
Qed.

(** ** Facts about a lockstep run and its log *)
Lemma sf_word_of : forall exchange lane word,sy_word_of exchange lane=Some word -> sy_type word=ScalarType (Integer W32) /\ sy_plainb word=true.
Proof.
  intros exchange lane word Word;unfold sy_word_of in Word;destruct (sy_get (fst lane) (wpx_word exchange)) as [value|];[|discriminate].
  destruct (runtime_type_eqb (sy_type value) (ScalarType (Integer W32)) && sy_plainb value) eqn:Check;[|discriminate];injection Word as <-.
  apply Bool.andb_true_iff in Check as [Ty Plain];apply runtime_type_eqb_spec in Ty;auto.
Qed.
Lemma sf_lockstep_log : forall region geo exchanges table lanes last outs log,sy_lockstep geo exchanges region table lanes=Some (last,outs,log) ->
  forall exchange words,In (exchange,words) log -> In exchange exchanges /\ List.length words=List.length lanes /\
    (forall l,(l<List.length lanes)%nat -> exists word,nth_error words (Nat.lxor l (wpx_delta exchange))=Some word) /\
    (forall word,In word words -> sy_type word=ScalarType (Integer W32) /\ sy_plainb word=true).
Proof.
  induction region as [kind ids|instruction next IH];intros geo exchanges table lanes last outs log Run;cbn [sy_lockstep] in Run.
  - destruct kind;try discriminate;destruct ids;try discriminate;injection Run as <- <- <-;intros ? ? [].
  - destruct (match instruction with ScalarInstruction result _ _=>find (fun exchange=>Nat.eqb (wpx_result exchange) result) exchanges | _=>None end)
      as [exchange|] eqn:Found.
    + destruct (sy_words exchange lanes) as [words|] eqn:Words;[|discriminate].
      destruct (sy_answers geo exchange words 0 lanes) as [answered|] eqn:Answers;[|discriminate].
      destruct (sy_lockstep geo exchanges next table answered) as [[[final rest] later]|] eqn:Rest;cbn [option_map] in Run;[|discriminate].
      injection Run as <- <- <-.
      destruct (sy_words_shape _ _ _ Words) as [LengthW EachW];destruct (sy_answers_shape _ _ _ _ _ _ Answers) as [LengthA EachA].
      intros ex ws [Here|Later].
      * injection Here as <- <-.
        assert (Member:In exchange exchanges) by (destruct instruction;try discriminate;exact (proj1 (find_some _ _ Found))).
        split;[exact Member|split;[exact LengthW|split]].
        -- intros l Below;destruct (nth_error lanes l) as [[env writes]|] eqn:Lane;[|apply nth_error_None in Lane;lia].
           destruct (EachA _ _ _ Lane) as [word [env' [Partner _]]];exists word;exact Partner.
        -- intros word Member';apply In_nth_error in Member' as [i Nth].
           assert (Below:(i<List.length lanes)%nat) by (rewrite <-LengthW;apply nth_error_Some;congruence).
           destruct (nth_error lanes i) as [lane|] eqn:Lane;[|apply nth_error_None in Lane;lia].
           destruct (EachW _ _ Lane) as [word' [Nth' Word]];rewrite Nth in Nth';injection Nth' as <-;exact (sf_word_of _ _ _ Word).
      * rewrite <-LengthA;exact (IH _ _ _ _ _ _ _ Rest _ _ Later).
    + destruct (sy_each geo instruction table 0 lanes) as [[after answered]|] eqn:Each;[|discriminate].
      destruct (sy_each_shape _ _ _ _ _ _ _ Each) as [Length _].
      intros ex ws Member;rewrite <-Length;exact (IH _ _ _ _ _ _ _ Run _ _ Member).
Qed.
Lemma sf_same_results : forall (log:list (wp_exchange*list sy_value)) exchanges,sy_same_results log exchanges=true ->
  map (fun entry=>wpx_result (fst entry)) log=map wpx_result exchanges.
Proof.
  induction log as [|[met words] log IH];intros [|exchange exchanges] Same;cbn in Same|-*;try discriminate;[reflexivity|].
  apply Bool.andb_true_iff in Same as [Head Rest];apply Nat.eqb_eq in Head;rewrite Head,(IH _ Rest);reflexivity.
Qed.
Lemma sf_pending_members : forall exchanges region exchange,In exchange (wf_region_pending exchanges region) -> In exchange exchanges.
Proof.
  intros exchanges region;induction region as [kind ids|instruction next IH];intros exchange Member;[cbn in Member;destruct Member|].
  destruct instruction;cbn [wf_region_pending] in Member;try exact (IH _ Member).
  unfold wf_find in Member;destruct (find _ exchanges) as [found|] eqn:Found;[|exact (IH _ Member)].
  destruct Member as [<-|Member];[exact (proj1 (find_some _ _ Found))|exact (IH _ Member)].
Qed.
Lemma sf_same_members : forall (exchanges l:list wp_exchange),NoDup (map wpx_result exchanges) -> (forall x,In x l -> In x exchanges) ->
  map wpx_result l=map wpx_result exchanges -> l=exchanges.
Proof.
  induction exchanges as [|e es IH];intros [|x l] Distinct Members Same;cbn [map] in Same;try discriminate;[reflexivity|].
  injection Same as Head Rest;inversion Distinct as [|? ? Out Tail];subst.
  assert (X:x=e).
  { destruct (Members x (or_introl eq_refl)) as [<-|Inside];[reflexivity|exfalso;apply Out;rewrite <-Head;apply in_map;exact Inside]. }
  subst x;f_equal;apply IH;[exact Tail| |exact Rest].
  intros y Member;destruct (Members y (or_intror Member)) as [<-|Inside];[|exact Inside].
  exfalso;apply Out;rewrite <-Rest;apply in_map;exact Member.
Qed.
Lemma sf_find_entry : forall A (log:list (wp_exchange*A)) exchange value,NoDup (map (fun entry=>wpx_result (fst entry)) log) -> In (exchange,value) log ->
  find (fun entry=>Nat.eqb (wpx_result (fst entry)) (wpx_result exchange)) log=Some (exchange,value).
Proof.
  intros A log;induction log as [|[met v] log IH];intros exchange value Distinct Member;[destruct Member|].
  inversion Distinct as [|? ? Out Rest];subst;cbn [find fst].
  destruct Member as [Same|Member];[injection Same as -> ->;rewrite Nat.eqb_refl;reflexivity|].
  destruct (Nat.eqb_spec (wpx_result met) (wpx_result exchange)) as [Equal|_];[|exact (IH _ _ Rest Member)].
  exfalso;apply Out;rewrite Equal;apply in_map_iff;exists (exchange,value);auto.
Qed.
Lemma sf_find_exchange : forall exchanges exchange,NoDup (map wpx_result exchanges) -> In exchange exchanges -> wf_find exchanges (wpx_result exchange)=Some exchange.
Proof.
  unfold wf_find;induction exchanges as [|e es IH];intros exchange Distinct Member;[destruct Member|].
  inversion Distinct as [|? ? Out Rest];subst;cbn [find].
  destruct Member as [<-|Member];[rewrite Nat.eqb_refl;reflexivity|].
  destruct (Nat.eqb_spec (wpx_result e) (wpx_result exchange)) as [Equal|_];[|exact (IH _ Rest Member)].
  exfalso;apply Out;rewrite Equal;apply in_map;exact Member.
Qed.
Lemma sf_w32 : forall cfg owner snapshot entry atoms block group width groups table word binding,sy_type word=ScalarType (Integer W32) -> sy_plainb word=true ->
  sy_means cfg owner snapshot entry atoms block group width groups table word binding ->
  exists z,binding=ScalarBinding (Bits (Integer W32) z) /\ 0<=z<4294967296 /\
    sy_raw cfg owner snapshot entry atoms block group width groups table word=Some binding.
Proof.
  intros cfg owner snapshot entry atoms block group width groups table word binding Ty Plain [Raw Defined].
  assert (Defined':defined_runtime_value Index64 (sy_type word) binding) by (destruct word;try discriminate;exact Defined).
  rewrite Ty in Defined';destruct binding as [[actual z|p]|d|f|fmt d];cbn in Defined';try contradiction.
  destruct Defined' as [-> Wf];change (scalar_modulus Index64 (Integer W32)) with 4294967296 in Wf;exists z;auto.
Qed.
Lemma sf_choose : forall (T:Type) (P:nat->T->Prop) (default:T) n,(forall l,(l<n)%nat -> exists y,P l y) ->
  exists f,(forall l,(l<n)%nat -> P l (f l)) /\ (forall l,(n<=l)%nat -> f l=default).
Proof.
  intros T P default;induction n as [|n IH];intros All;[exists (fun _=>default);split;[intros l Bad;lia|reflexivity]|].
  destruct (IH (fun l Below=>All l ltac:(lia))) as [f [Below Above]];destruct (All n ltac:(lia)) as [y Y].
  exists (fun l=>if Nat.eqb l n then y else f l);split.
  - intros l Small;destruct (Nat.eqb_spec l n) as [->|Other];[exact Y|apply Below;lia].
  - intros l Large;destruct (Nat.eqb_spec l n) as [->|Other];[lia|apply Above;lia].
Qed.
Lemma sf_forall2_left : forall A B (R:A->B->Prop) xs ys x,Forall2 R xs ys -> In x xs -> exists y,In y ys /\ R x y.
Proof.
  intros A B R xs ys x All;induction All as [|a b xs ys Here Rest IH];intros Member;[destruct Member|].
  destruct Member as [<-|Member];[exists b;split;[left;reflexivity|exact Here]|destruct (IH Member) as [y [Y R']];exists y;split;[right;exact Y|exact R']].
Qed.
Lemma sf_forall2_right : forall A B (R:A->B->Prop) xs ys y,Forall2 R xs ys -> In y ys -> exists x,In x xs /\ R x y.
Proof.
  intros A B R xs ys y All;induction All as [|a b xs ys Here Rest IH];intros Member;[destruct Member|].
  destruct Member as [<-|Member];[exists a;split;[left;reflexivity|exact Here]|destruct (IH Member) as [x [X R']];exists x;split;[right;exact X|exact R']].
Qed.
Lemma sf_src_unique : forall cfg owner snapshot target write first second,sy_src_event cfg owner snapshot target write first ->
  sy_src_event cfg owner snapshot target write second -> first=second.
Proof. intros cfg owner snapshot target write first second [a A] [b B];rewrite A in B;injection B as _ Same;exact Same. Qed.
Lemma sf_resolve_one : forall view p offset,view_strides view=[1] -> resolve_memref_access Index64 view [Bits Index p]=Returned offset ->
  offset=Z.of_nat (storage_bytes (view_element view))*(view_offset view+p).
Proof.
  intros view p offset Stride Resolve;unfold resolve_memref_access in Resolve;cbn [decode_indices] in Resolve.
  destruct (value_wfb Index64 (Bits Index p));[|discriminate].
  destruct (indices_check _ _);[|discriminate];destruct (nonnegative_indexb _ _);[|discriminate];injection Resolve as <-.
  unfold memref_byte_offset;rewrite Stride;cbn [dot_indices];f_equal;lia.
Qed.
Lemma sf_split_unique : forall n b1 g1 b2 g2,0<=g1<n -> 0<=g2<n -> b1*n+g1=b2*n+g2 -> b1=b2 /\ g1=g2.
Proof.
  intros n b1 g1 b2 g2 G1 G2 Same.
  assert (B1:b1=(b1*n+g1)/n) by (apply Z.div_unique with g1;[left;lia|lia]).
  assert (B2:b2=(b2*n+g2)/n) by (apply Z.div_unique with g2;[left;lia|lia]).
  assert (B:b1=b2) by (rewrite B1,B2,Same;reflexivity);subst b2;split;[reflexivity|lia].
Qed.
Lemma sf_bytes_positive : forall store,0<Z.of_nat (storage_bytes store).
Proof. intros [];cbn;lia. Qed.

Section Family.
Variable initial:barrier_state.
Local Notation threads:=(collective_threads initial).
Local Notation settings:=(collective_settings initial).
Local Notation limits:=(settings_limits settings).
Local Notation cfg:=(settings_memory settings).
Local Notation snapshot:=(collective_memory initial).
Local Notation context thread:=(PhysicalContext limits (thread_context (collective_thread thread))).
Hypothesis width:launch_index_width limits=Index64.
Hypothesis complete:launch_pool_complete initial.
Variables grid size:Z.
Hypothesis size_range:0<size.
Hypothesis size_warps:size mod 32=0.
Hypothesis shape:settings_shape settings={|launch_grid:={|dim_x:=grid;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=size;dim_y:=1;dim_z:=1|}|}.
Variable w:nat.
Hypothesis w_in:In w [32;16;8;4;2;1]%nat.
Local Notation W:=(Z.of_nat w).
Variable groups:Z.
Hypothesis groups_size:groups*W=size.

Variable entry:runtime_environment.
Variable source_context:thread_execution_context.
Local Notation owner:=(execution_access_context source_context).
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

(** The lockstep run of the group of output [o]. *)
Variable entry0:sy_environment.
Variable atoms_of:Z->nat->Z.
Variable geo_of:Z->sy_geometry.
Variables table_of last_of:Z->sy_table.
Variable outs_of:Z->list sy_lane.
Variable log_of:Z->list (wp_exchange*list sy_value).
Local Notation means o block group:=(sy_means cfg owner snapshot entry (atoms_of o) block group W groups).
Hypothesis run_of:forall o,sy_lockstep (geo_of o) exchanges native (table_of o) (repeat (entry0,[]) w)=Some (last_of o,outs_of o,log_of o).
Hypothesis placed_of:forall b g,0<=b<grid -> 0<=g<groups ->
  sy_placed cfg owner snapshot entry (atoms_of (b*groups+g)) b g W groups (geo_of (b*groups+g)) (table_of (b*groups+g)).
Hypothesis good_of:forall o,0<=o<groups*grid -> sy_good cfg owner snapshot entry (atoms_of o) (table_of o).
Hypothesis exact_of:forall b g,0<=b<grid -> 0<=g<groups ->
  sy_exact cfg snapshot entry (atoms_of (b*groups+g)) b g W groups source_context (table_of (b*groups+g)) entry0 entry.
Hypothesis output_of:forall o,output=geo_output (geo_of o).
Hypothesis loads_of:forall o,geo_loads (geo_of o)=false.
Hypothesis results_of:forall o,sy_same_results (log_of o) exchanges=true.
Variable limit:Z.
Hypothesis limit_range:0<=limit<=groups*grid.
Hypothesis quiet:forall o lane,limit<=o -> In lane (outs_of o) -> snd lane=[].
Variables (lead:sy_value) (cells:PositiveMap.t (sy_value*sy_value)).
Hypothesis plain:sy_cells_plainb cells=true.
Hypothesis matched:forall o,0<=o<limit -> exists unused,sy_match lead (flat_map snd (outs_of o)) cells=Some unused /\ PositiveMap.is_empty unused=true.

(** The source: its stores, their events on the snapshot, and its final memory. *)
Variable writes:list (scalar_value*runtime_binding).
Variable stores:list byte_access_event.
Hypothesis stores_of:Forall2 (sy_src_event cfg owner snapshot target) writes stores.
Variable final:byte_memory.
Hypothesis final_of:final=apply_writes snapshot stores.
Variables (place:Z->positive->Z) (value:Z->positive->runtime_binding).
Hypothesis cells_mean:forall o key index stored,0<=o<limit -> PositiveMap.find key cells=Some (index,stored) ->
  means o 0 o (last_of o) index (ScalarBinding (Bits Index (place o key))) /\ means o 0 o (last_of o) stored (value o key).
Hypothesis writes_cells:forall write,In write writes -> exists o key cell,0<=o<limit /\ PositiveMap.find key cells=Some cell /\
  write=(Bits Index (place o key),value o key).
Hypothesis cells_writes:forall o key cell,0<=o<limit -> PositiveMap.find key cells=Some cell -> In (Bits Index (place o key),value o key) writes.
Hypothesis place_unique:forall o key o' key' cell cell',0<=o<limit -> 0<=o'<limit -> PositiveMap.find key cells=Some cell ->
  PositiveMap.find key' cells=Some cell' -> place o key=place o' key' -> o=o' /\ key=key'.

(** ** Threads and groups *)
Definition sf_g thread:=wx_thread_x thread/W.
Definition sf_l thread:=Z.to_nat (wx_thread_x thread mod W).
Definition sf_o thread:=sgm_block thread*groups+sf_g thread.

Lemma sf_w_positive : (0<w)%nat.
Proof. destruct w_in as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];lia. Qed.
Lemma sf_groups_positive : 0<groups.
Proof. pose proof sf_w_positive;nia. Qed.
Lemma sf_place : forall thread,In thread threads -> 0<=sgm_block thread<grid /\ 0<=sf_g thread<groups /\ (sf_l thread<w)%nat /\
  wx_thread_x thread=sf_g thread*W+Z.of_nat (sf_l thread) /\ 0<=sf_o thread<groups*grid.
Proof.
  intros thread Member;pose proof (sgm_thread initial complete grid size size_range shape _ Member) as Placed.
  pose proof (placed_x _ _ _ _ Placed) as X;pose proof (placed_block _ _ _ _ Placed) as B;pose proof sf_w_positive as Pos.
  pose proof (Z.div_mod (wx_thread_x thread) W ltac:(lia)) as Split;pose proof (Z.mod_pos_bound (wx_thread_x thread) W ltac:(lia)) as Low.
  assert (G:0<=sf_g thread<groups).
  { unfold sf_g;split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]. }
  unfold sf_l,sf_o;rewrite Z2Nat.id by lia;split;[lia|split;[exact G|split;[lia|split;[unfold sf_g;lia|nia]]]].
Qed.
Lemma sf_unique : forall first second left right,nth_error threads first=Some left -> nth_error threads second=Some right ->
  sf_o left=sf_o right -> sf_l left=sf_l right -> first=second.
Proof.
  intros first second left right Left Right O L.
  destruct (sf_place _ (nth_error_In _ _ Left)) as [BL [GL [LL [XL _]]]],(sf_place _ (nth_error_In _ _ Right)) as [BR [GR [LR [XR _]]]].
  unfold sf_o in O;assert (Block:sgm_block left=sgm_block right /\ sf_g left=sf_g right) by exact (sf_split_unique _ _ _ _ _ GL GR O).
  apply (sgm_unique initial complete grid size size_range shape first second left right Left Right);[tauto|rewrite XL,XR,L;f_equal;f_equal;tauto].
Qed.
Lemma sf_cover : forall o lane,0<=o<groups*grid -> (lane<w)%nat -> exists index thread,nth_error threads index=Some thread /\ sf_o thread=o /\ sf_l thread=lane.
Proof.
  intros o lane O Lane;pose proof sf_groups_positive as Groups;pose proof sf_w_positive.
  pose proof (Z.div_mod o groups ltac:(lia)) as Split;pose proof (Z.mod_pos_bound o groups ltac:(lia)) as Low.
  assert (Block:0<=o/groups<grid) by (split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
  destruct (sgm_cover initial complete grid size size_range shape (o/groups) ((o mod groups)*W+Z.of_nat lane) Block ltac:(nia)) as [thread [Member [B X]]].
  apply In_nth_error in Member as [index Found];exists index,thread;split;[exact Found|].
  assert (G:sf_g thread=o mod groups) by (unfold sf_g;rewrite X;symmetry;apply Z.div_unique with (Z.of_nat lane);lia).
  split;[unfold sf_o;rewrite B,G;lia|unfold sf_l;rewrite X].
  replace ((o mod groups*W+Z.of_nat lane) mod W) with (Z.of_nat lane) by (apply Z.mod_unique with (o mod groups);lia);lia.
Qed.
Lemma sf_checked : forall thread,In thread threads -> check_execution_context Index64 (context thread)=Returned tt.
Proof.
  intros thread Member;pose proof (sgm_thread initial complete grid size size_range shape _ Member) as Placed.
  cbn [check_execution_context];rewrite width;exact (sp_launch_checked _ _ (placed_context _ _ _ _ Placed)).
Qed.

(** The contexts of the lanes of a thread's group. *)
Lemma sf_contexts : forall thread,In thread threads -> exists contexts:nat->thread_execution_context,
  (forall lane,check_execution_context Index64 (contexts lane)=Returned tt) /\
  (forall lane,(lane<w)%nat -> exists other,In other threads /\ sgm_block other=sgm_block thread /\
    wx_thread_x other=sf_g thread*W+Z.of_nat lane /\ contexts lane=context other).
Proof.
  intros thread Member;destruct (sf_place _ Member) as [B [G [L [X O]]]].
  destruct (sf_choose _ (fun lane c=>exists other,In other threads /\ sgm_block other=sgm_block thread /\
    wx_thread_x other=sf_g thread*W+Z.of_nat lane /\ c=context other) (context thread) w) as [contexts [Below Above]].
  - intros lane Lane;destruct (sgm_cover initial complete grid size size_range shape (sgm_block thread) (sf_g thread*W+Z.of_nat lane) B ltac:(nia))
      as [other [Other [OB OX]]];exists (context other),other;auto.
  - exists contexts;split;[|exact Below].
    intros lane;destruct (Nat.lt_ge_cases lane w) as [Small|Large].
    + destruct (Below _ Small) as [other [Other [_ [_ ->]]]];exact (sf_checked _ Other).
    + rewrite (Above _ Large);exact (sf_checked _ Member).
Qed.
Lemma sf_lane_thread : forall thread contexts,In thread threads ->
  (forall lane,(lane<w)%nat -> exists other,In other threads /\ sgm_block other=sgm_block thread /\
    wx_thread_x other=sf_g thread*W+Z.of_nat lane /\ contexts lane=context other) ->
  contexts (sf_l thread)=context thread.
Proof.
  intros thread contexts Member Lanes;destruct (sf_place _ Member) as [B [G [L [X O]]]].
  destruct (Lanes _ L) as [other [Other [OB [OX ->]]]];apply In_nth_error in Member as [i I],Other as [j J].
  assert (Same:j=i) by (apply (sgm_unique initial complete grid size size_range shape j i other thread J I);[exact OB|rewrite OX,X;reflexivity]).
  subst j;rewrite I in J;injection J as ->;reflexivity.
Qed.
Lemma sf_lane_ids : forall thread contexts geo lane,In thread threads -> (lane<w)%nat ->
  (forall lane,(lane<w)%nat -> exists other,In other threads /\ sgm_block other=sgm_block thread /\
    wx_thread_x other=sf_g thread*W+Z.of_nat lane /\ contexts lane=context other) ->
  sy_thread (sgm_block thread) (sf_g thread) W (contexts lane) (sy_at_lane geo lane).
Proof.
  intros thread contexts geo lane Member Lane Lanes;destruct (sf_place _ Member) as [B [G [L [X O]]]].
  destruct (Lanes _ Lane) as [other [Other [OB [OX ->]]]];pose proof (sgm_thread initial complete grid size size_range shape _ Other) as Placed.
  pose proof (gpu_identity_value_range _ _ GpuThreadId AxisX (placed_context _ _ _ _ Placed)) as Range;rewrite width in Range.
  pose proof (gpu_identity_value_range _ _ GpuBlockId AxisX (placed_context _ _ _ _ Placed)) as RangeB;rewrite width in RangeB.
  change (scalar_half Index64 Index) with 9223372036854775808 in Range,RangeB.
  apply (SyThreadAt _ _ _ _ _ limits (thread_context (collective_thread other)) eq_refl width (sp_launch_checked _ _ (placed_context _ _ _ _ Placed)));
    cbn [sy_at_lane geo_lane].
  - rewrite <-OB;reflexivity.
  - exact OX.
  - lia.
  - change (scalar_modulus Index64 Index) with 18446744073709551616;cbn [gpu_identity_value axis_component] in Range,RangeB.
    unfold wx_thread_x in OX;unfold sgm_block in OB|-*;lia.
Qed.
(** ** Words and answers read off the logs *)
Definition sf_value o word := match sy_raw cfg owner snapshot entry (atoms_of o) 0 o W groups (last_of o) word with
  | Some (ScalarBinding (Bits _ z))=>z mod 4294967296 | _=>0 end.
Definition sf_words o exchange := match find (fun entry=>Nat.eqb (wpx_result (fst entry)) (wpx_result exchange)) (log_of o) with
  | Some (_,words)=>words | None=>[] end.
Definition sf_word o lane exchange := match nth_error (sf_words o exchange) lane with Some word=>sf_value o word | None=>0 end.
Definition sf_answer o lane exchange := sf_word o (Nat.lxor lane (wpx_delta exchange)) exchange.
Definition sf_answers index := match nth_error threads index with Some thread=>sf_answer (sf_o thread) (sf_l thread) | None=>fun _=>0 end.
Definition sf_words_of index := match nth_error threads index with Some thread=>sf_word (sf_o thread) (sf_l thread) | None=>fun _=>0 end.

Lemma sf_pending : wf_region_pending exchanges native=exchanges.
Proof.
  apply sf_same_members;[exact distinct|apply sf_pending_members|].
  rewrite <-(sy_lockstep_pending _ _ _ _ _ _ _ _ (run_of 0)),map_map;exact (sf_same_results _ _ (results_of 0)).
Qed.
Lemma sf_log_distinct : forall o,NoDup (map (fun entry=>wpx_result (fst entry)) (log_of o)).
Proof. intros o;rewrite (sf_same_results _ _ (results_of o));exact distinct. Qed.
Lemma sf_in_log : forall o exchange,In exchange exchanges -> exists words,In (exchange,words) (log_of o).
Proof.
  intros o exchange Member;rewrite <-sf_pending,<-(sy_lockstep_pending _ _ _ _ _ _ _ _ (run_of o)) in Member.
  apply in_map_iff in Member as [[e words] [Same Entry]];cbn [fst] in Same;subst e;exists words;exact Entry.
Qed.
Lemma sf_words_spec : forall o exchange words,In (exchange,words) (log_of o) -> sf_words o exchange=words.
Proof. intros o exchange words Entry;unfold sf_words;rewrite (sf_find_entry _ _ _ _ (sf_log_distinct o) Entry);reflexivity. Qed.
Lemma sf_value_means : forall o b g word z,sy_type word=ScalarType (Integer W32) -> sy_plainb word=true ->
  sy_means cfg owner snapshot entry (atoms_of o) b g W groups (last_of o) word (ScalarBinding (Bits (Integer W32) z)) -> sf_value o word=z.
Proof.
  intros o b g word z Ty Plain Means;destruct (sf_w32 _ _ _ _ _ _ _ _ _ _ _ _ Ty Plain Means) as [z' [Same [Range Raw]]].
  injection Same as <-;rewrite (sy_raw_plain cfg owner snapshot entry (atoms_of o) b g W groups 0 o W groups (last_of o) word Plain) in Raw.
  unfold sf_value;rewrite Raw;apply Z.mod_small;lia.
Qed.
Lemma sf_delta : forall exchange,In exchange exchanges -> (wpx_delta exchange<w)%nat.
Proof.
  intros exchange Member;destruct (sf_in_log 0 _ Member) as [words Entry].
  destruct (sf_lockstep_log _ _ _ _ _ _ _ _ (run_of 0) _ _ Entry) as [_ [Length [Partners _]]];rewrite repeat_length in Length,Partners.
  destruct (Partners 0%nat sf_w_positive) as [word Nth];rewrite Nat.lxor_0_l in Nth.
  rewrite <-Length;apply nth_error_Some;congruence.
Qed.
Lemma sf_range : forall index exchange,0<=sf_answers index exchange<4294967296.
Proof.
  intros index exchange;unfold sf_answers,sf_answer,sf_word,sf_value.
  repeat (match goal with |- context[match ?x with _=>_ end]=>destruct x end);try lia;apply Z.mod_pos_bound;lia.
Qed.
Lemma sf_answers_agree : forall index thread peer partner exchange,In exchange exchanges ->
  nth_error threads index=Some thread -> nth_error threads peer=Some partner -> wx_same_warpb thread partner=true ->
  wx_lane partner=Nat.lxor (wx_lane thread) (wpx_delta exchange) -> sf_answers index exchange=sf_words_of peer exchange.
Proof.
  intros index thread peer partner exchange Member Thread Partner Warp Lane.
  unfold sf_answers,sf_words_of;rewrite Thread,Partner.
  pose proof (nth_error_In _ _ Thread) as T;pose proof (nth_error_In _ _ Partner) as P.
  apply (sgm_same_warp initial complete grid size size_range shape _ _ T P) in Warp as [Block X32].
  pose proof (placed_x _ _ _ _ (sgm_thread initial complete grid size size_range shape _ T)) as XT.
  pose proof (placed_x _ _ _ _ (sgm_thread initial complete grid size size_range shape _ P)) as XP.
  destruct (sf_partner w (wx_thread_x thread) (wx_thread_x partner) (wpx_delta exchange) w_in ltac:(lia) ltac:(lia) X32 Lane (sf_delta _ Member)) as [G L].
  unfold sf_answer,sf_o,sf_l,sf_g;rewrite Block,G,L;reflexivity.
Qed.

(** ** Native writes are source cells *)
Lemma sf_concrete : forall o b g table sw p v,0<=o<limit -> In sw (flat_map snd (outs_of o)) -> sy_extends table (last_of o) ->
  sy_means cfg owner snapshot entry (atoms_of o) b g W groups table (fst sw) (ScalarBinding (Bits Index p)) ->
  sy_means cfg owner snapshot entry (atoms_of o) b g W groups table (snd sw) v ->
  exists key,sy_key_of lead sw=Some key /\ PositiveMap.find key cells=Some sw /\ p=place o key /\ v=value o key.
Proof.
  intros o b g table sw p v O Member Extends P V.
  destruct (matched _ O) as [unused [Match _]];destruct (proj1 (sy_match_spec _ _ _ _ Match) _ Member) as [key [Key Found]].
  destruct sw as [index stored];destruct (sy_cells_plain _ _ _ _ plain Found) as [PI PS].
  destruct (cells_mean _ _ _ _ O Found) as [MI MS];cbn [fst snd] in P,V.
  apply (sy_means_extends _ _ _ _ _ _ _ _ _ _ _ _ _ Extends) in P,V.
  apply (sy_means_plain _ _ _ _ _ _ _ _ _ 0 o W groups _ _ _ PI) in P;apply (sy_means_plain _ _ _ _ _ _ _ _ _ 0 o W groups _ _ _ PS) in V.
  pose proof (sy_means_unique _ _ _ _ _ _ _ _ _ _ _ _ _ P MI) as SP;pose proof (sy_means_unique _ _ _ _ _ _ _ _ _ _ _ _ _ V MS) as SV.
  injection SP as SP;exists key;auto.
Qed.
Lemma sf_src_traced : forall o key cell,0<=o<limit -> PositiveMap.find key cells=Some cell ->
  exists e,In e stores /\ sy_src_event cfg owner snapshot target (Bits Index (place o key),value o key) e.
Proof.
  intros o key cell O Found;destruct (sf_forall2_left _ _ _ _ _ _ stores_of (cells_writes _ _ _ O Found)) as [e [Member Src]];exists e;auto.
Qed.
Lemma sf_storable : forall o b g (ctx:thread_execution_context) table pl stored p v memory,0<=o -> sy_extends table (last_of o) ->
  In (pl,stored) (flat_map snd (outs_of o)) ->
  sy_means cfg owner snapshot entry (atoms_of o) b g W groups table pl (ScalarBinding (Bits Index p)) ->
  sy_means cfg owner snapshot entry (atoms_of o) b g W groups table stored v -> sy_native_ok snapshot forbidden memory ->
  exists next,eval_runtime_memref_store Index64 cfg (execution_access_context ctx) memory target [Bits Index p] v=Returned next.
Proof.
  intros o b g ctx table pl stored p v memory O Extends Member P V [Ok Headers].
  destruct (Z.lt_ge_cases o limit) as [Busy|Idle].
  2:{ exfalso;apply in_flat_map in Member as [lane [Lane Inside]];pose proof (quiet _ _ Idle Lane) as Empty;
    destruct lane as [e ws];cbn [snd] in Empty,Inside;subst ws;destruct Inside. }
  destruct (sf_concrete o b g table (pl,stored) p v (conj O Busy) Member Extends P V) as [key [_ [Found [-> ->]]]].
  destruct (sf_src_traced _ _ _ (conj O Busy) Found) as [e [_ [after Traced]]];cbn [fst snd] in Traced.
  destruct (sy_store_event _ _ _ _ _ _ _ _ _ Traced) as [view' [_ [[a [Found' [Domain _]]] _]]].
  pose proof (sy_store_rehome _ _ _ (execution_access_context ctx) _ _ memory _ _ _ _ Traced Headers ltac:(rewrite Domain;exact (global _ _ Found')))
    as Native.
  exists (apply_event_write memory (sy_rehome (execution_access_context ctx) e));unfold eval_runtime_memref_store;rewrite Native;reflexivity.
Qed.
Lemma sf_forall2_in : forall A B (R S:A->B->Prop) xs ys,Forall2 R xs ys -> (forall x y,In x xs -> R x y -> S x y) -> Forall2 S xs ys.
Proof.
  intros A B R S xs ys All;induction All as [|x y xs ys Here Rest IH];intros Impl;constructor.
  - exact (Impl _ _ (or_introl eq_refl) Here).
  - apply IH;intros a b Member;exact (Impl a b (or_intror Member)).
Qed.
Lemma sf_cw : forall o b g l out_env new cw,0<=o -> nth_error (outs_of o) l=Some (out_env,new) ->
  sy_cwrites cfg snapshot entry (atoms_of o) b g W groups source_context (last_of o) (rev new) cw ->
  Forall2 (fun sw c=>0<=o<limit /\ exists key,sy_key_of lead sw=Some key /\ PositiveMap.find key cells=Some sw /\ c=(place o key,value o key)) (rev new) cw.
Proof.
  intros o b g l out_env new cw O Out CW;unfold sy_cwrites in CW;apply (sf_forall2_in _ _ _ _ _ _ CW).
  intros sw [p v] Member [P V];cbn [fst snd] in P,V;apply in_rev in Member.
  assert (Inside:In sw (flat_map snd (outs_of o))) by (apply in_flat_map;exists (out_env,new);split;[exact (nth_error_In _ _ Out)|exact Member]).
  destruct (Z.lt_ge_cases o limit) as [Busy|Idle].
  2:{ exfalso;pose proof (quiet _ _ Idle (nth_error_In _ _ Out)) as Empty;cbn [snd] in Empty;subst new;destruct Member. }
  destruct (sf_concrete o b g (last_of o) sw p v (conj O Busy) Inside (sy_extends_refl _) P V) as [key [Key [Found [-> ->]]]].
  split;[lia|exists key;auto].
Qed.
Lemma sf_found : forall o l out sw key,0<=o<limit -> nth_error (outs_of o) l=Some out -> In sw (snd out) -> sy_key_of lead sw=Some key ->
  PositiveMap.find key cells=Some sw.
Proof.
  intros o l out sw key O Out Member Key;destruct (matched _ O) as [unused [Match _]].
  assert (Inside:In sw (flat_map snd (outs_of o))) by (apply in_flat_map;exists out;split;[exact (nth_error_In _ _ Out)|exact Member]).
  destruct (proj1 (sy_match_spec _ _ _ _ Match) _ Inside) as [key' [Key' Found]];rewrite Key in Key';injection Key' as <-;exact Found.
Qed.

(** ** One thread's run *)
Definition sf_owns index event := exists thread out sw key,nth_error threads index=Some thread /\ 0<=sf_o thread<limit /\
  nth_error (outs_of (sf_o thread)) (sf_l thread)=Some out /\ In sw (snd out) /\ sy_key_of lead sw=Some key /\
  sy_src_event cfg owner snapshot target (Bits Index (place (sf_o thread) key),value (sf_o thread) key) event.

Lemma sf_thread_run : forall index thread,nth_error threads index=Some thread ->
  exists steps,sp_thread_run initial exchanges sf_answers sf_words_of native entry forbidden stores sf_owns index thread steps.
Proof.
  intros index thread Thread;pose proof (nth_error_In _ _ Thread) as Member.
  destruct (sf_place _ Member) as [B [G [L [X O]]]].
  destruct (sf_contexts _ Member) as [contexts [Checked Lanes]].
  pose proof (sf_lane_thread _ _ Member Lanes) as Own.
  pose proof (placed_of _ _ B G) as Placed;change (sgm_block thread*groups+sf_g thread) with (sf_o thread) in Placed.
  assert (Ids:forall l,(l<List.length (repeat (entry0,@nil (sy_value*sy_value)) w))%nat ->
    sy_thread (sgm_block thread) (sf_g thread) W (contexts l) (sy_at_lane (geo_of (sf_o thread)) l)).
  { intros l Below;rewrite repeat_length in Below;exact (sf_lane_ids _ _ _ _ Member Below Lanes). }
  assert (Exact:forall l env ws,nth_error (repeat (entry0,@nil (sy_value*sy_value)) w) l=Some (env,ws) ->
    sy_exact cfg snapshot entry (atoms_of (sf_o thread)) (sgm_block thread) (sf_g thread) W groups source_context (table_of (sf_o thread)) env entry /\
    sy_native_ok snapshot forbidden snapshot).
  { intros l env ws Nth;apply nth_error_In,repeat_spec in Nth;injection Nth as -> ->.
    split;[exact (exact_of _ _ B G)|split;[split;[reflexivity|exact global]|intros id;reflexivity]]. }
  assert (Allowed:forall l out,nth_error (outs_of (sf_o thread)) l=Some out -> Forall (fun sw=>In sw (flat_map snd (outs_of (sf_o thread)))) (snd out)).
  { intros l out Nth;apply Forall_forall;intros sw Inside;apply in_flat_map;exists out;split;[exact (nth_error_In _ _ Nth)|exact Inside]. }
  assert (Answered:forall l exchange words word binding,In (exchange,words) (log_of (sf_o thread)) ->
    nth_error words (Nat.lxor l (wpx_delta exchange))=Some word -> (l<List.length (repeat (entry0,@nil (sy_value*sy_value)) w))%nat ->
    sy_means cfg owner snapshot entry (atoms_of (sf_o thread)) (sgm_block thread) (sf_g thread) W groups (last_of (sf_o thread)) word binding ->
    binding=ScalarBinding (Bits (Integer W32) (sf_answer (sf_o thread) l exchange))).
  { intros l exchange words word binding Entry Nth _ Means.
    destruct (sf_lockstep_log _ _ _ _ _ _ _ _ (run_of _) _ _ Entry) as [_ [_ [_ Words]]].
    destruct (Words _ (nth_error_In _ _ Nth)) as [Ty Plain].
    destruct (sf_w32 _ _ _ _ _ _ _ _ _ _ _ _ Ty Plain Means) as [z [-> _]].
    unfold sf_answer,sf_word;rewrite (sf_words_spec _ _ _ Entry),Nth,(sf_value_means _ _ _ _ _ Ty Plain Means);reflexivity. }
  destruct (sy_lockstep_native cfg snapshot entry (atoms_of (sf_o thread)) (sgm_block thread) (sf_g thread) W groups source_context forbidden output target
    apart output_entry output_layout (fun sw=>In sw (flat_map snd (outs_of (sf_o thread)))) contexts Checked (last_of (sf_o thread))
    (fun lane table pl stored p v memory Extends Inside P V Ok=>sf_storable (sf_o thread) (sgm_block thread) (sf_g thread) (contexts lane) table pl stored p v memory
      (proj1 O) Extends Inside P V Ok)
    exchanges (sf_answer (sf_o thread)) native (geo_of (sf_o thread)) (table_of (sf_o thread)) (repeat (entry0,[]) w)
    (last_of (sf_o thread)) (outs_of (sf_o thread)) (log_of (sf_o thread)) (fun _=>entry) (fun _=>snapshot)
    (run_of _) (sy_extends_refl _) Placed (good_of _ O) (output_of _) (loads_of _) Ids Exact Allowed Answered) as [_ [_ [_ Each]]].
  destruct (Each (sf_l thread) entry0 [] ltac:(apply nth_error_repeat;exact L))
    as [out_env [new [steps [local [memory [cw [events [Out [Seg [CW [NW [Ev [_ Arr]]]]]]]]]]]]].
  rewrite app_nil_r in Out.
  pose proof (sf_cw _ _ _ _ _ _ _ (proj1 O) Out CW) as Cells.
  assert (Source:forall c,In c cw -> exists after e,traced_runtime_memref_store Index64 cfg owner snapshot target [Bits Index (fst c)] (snd c)=Returned (after,e)).
  { intros c Inside;destruct (sf_forall2_right _ _ _ _ _ _ Cells Inside) as [sw [_ [Busy [key [_ [Found ->]]]]]].
    destruct (sf_src_traced _ _ _ Busy Found) as [e [_ [after Traced]]];exists after,e;exact Traced. }
  destruct (sy_nwrites_rehome _ _ _ _ _ _ _ snapshot owner NW (fun id=>eq_refl) global Source) as [Rehome _].
  assert (Answer:sf_answers index=sf_answer (sf_o thread) (sf_l thread)) by (unfold sf_answers;rewrite Thread;reflexivity).
  assert (Word:sf_words_of index=sf_word (sf_o thread) (sf_l thread)) by (unfold sf_words_of;rewrite Thread;reflexivity).
  assert (Tail:run_events (steps++[None])=run_events steps) by (rewrite run_events_app;change (run_events [None]) with (@nil byte_access_event);apply app_nil_r).
  exists (steps++[None]);unfold sp_thread_run;rewrite Answer,Word,Tail;destruct Ev as [Filter All];rewrite Forall_forall in All.
  split;[|split;[|split]].
  - exists memory;apply phase_run_app;exists (ThreadRunning ReturnExit [] (RegionEnd ReturnExit []) local FinishThread),memory;split.
    + rewrite <-Own;exact (Seg FinishThread).
    + econstructor;[unfold step_thread;rewrite (sf_checked _ Member);reflexivity|reflexivity|constructor].
  - intros exchange Inside;destruct (sf_in_log (sf_o thread) _ Inside) as [words Entry].
    destruct (Arr _ _ Entry) as [pre [rest [local' [memory' [next [word [z [Split [Run [Nth [Bound Means]]]]]]]]]]].
    destruct (sf_lockstep_log _ _ _ _ _ _ _ _ (run_of _) _ _ Entry) as [_ [_ [_ Words]]];destruct (Words _ (nth_error_In _ _ Nth)) as [Ty Plain].
    exists pre,(rest++[None]),(ThreadRunning ReturnExit [] (RegionDo (ScalarInstruction (wpx_result exchange)
      (wf_constant (sf_answer (sf_o thread) (sf_l thread) exchange)) []) next) local' FinishThread),memory',local',next.
    split;[rewrite Split,app_assoc;reflexivity|split;[rewrite <-Own;exact (Run FinishThread)|split]].
    + cbn [wf_at];rewrite (sf_find_exchange _ _ distinct Inside);reflexivity.
    + rewrite Bound;unfold sf_word;rewrite (sf_words_spec _ _ _ Entry),Nth,(sf_value_means _ _ _ _ _ Ty Plain Means);reflexivity.
  - intros event Event;destruct (All _ Event) as [Write|Read];[right|left;exact Read].
    assert (InEvents:In event events) by (rewrite <-Filter;apply filter_In;split;[exact Event|exact Write]).
    destruct (sf_forall2_right _ _ _ _ _ _ Rehome InEvents) as [c [InCw [after [e [Traced ->]]]]].
    destruct (sf_forall2_right _ _ _ _ _ _ Cells InCw) as [sw [InNew [Busy [key [Key [Found Same]]]]]];subst c;cbn [fst snd] in Traced.
    destruct (sf_src_traced _ _ _ Busy Found) as [e' [Store Src]].
    pose proof (sf_src_unique cfg owner snapshot target _ _ _ Src (ex_intro _ after Traced)) as Same;subst e'.
    exists (execution_access_context (contexts (sf_l thread))),e;split;[exact Store|split;[|reflexivity]].
    exists thread,(out_env,new),sw,key;split;[exact Thread|split;[exact Busy|split;[exact Out|split;[exact (proj2 (in_rev _ _) InNew)|split;[exact Key|exact Src]]]]].
  - intros e Store [thread' [out [sw [key [Thread' [Busy [Out' [InOut [Key Src]]]]]]]]].
    rewrite Thread in Thread';injection Thread' as <-;rewrite Out in Out';injection Out' as <-;cbn [snd] in InOut.
    destruct (sf_forall2_left _ _ _ _ _ _ Cells (proj1 (in_rev _ _) InOut)) as [c [InCw [_ [key' [Key' [_ ->]]]]]].
    rewrite Key in Key';injection Key' as <-.
    destruct (sf_forall2_left _ _ _ _ _ _ Rehome InCw) as [event [InEvents [after [e' [Traced ->]]]]];cbn [fst snd] in Traced.
    pose proof (sf_src_unique cfg owner snapshot target _ _ _ Src (ex_intro _ after Traced)) as Same;subst e'.
    exists (execution_access_context (contexts (sf_l thread)));rewrite <-Filter in InEvents;apply filter_In in InEvents;exact (proj1 InEvents).
Qed.
(** ** The source stores *)
Lemma sf_src_shape : forall p v e,sy_src_event cfg owner snapshot target (Bits Index p,v) e ->
  event_valid Index64 cfg snapshot e /\ event_mode e=WriteAccess /\ event_allocation e=forbidden /\ event_width e=view_element view /\
  event_offset e=Z.of_nat (storage_bytes (view_element view))*(view_offset view+p).
Proof.
  intros p v e [after Traced];cbn [fst snd] in Traced.
  destruct (sy_store_event _ _ _ _ _ _ _ _ _ Traced) as [view' [Layout [Valid [Mode [Alloc [Width [_ [Resolve _]]]]]]]].
  rewrite target_view in Layout;injection Layout as <-.
  split;[exact Valid|split;[exact Mode|split;[rewrite Alloc;exact (output_layout _ target_view)|split;[exact Width|exact (sf_resolve_one _ _ _ unit_stride Resolve)]]]].
Qed.
Lemma sf_store : forall e,In e stores -> exists o key cell,0<=o<limit /\ PositiveMap.find key cells=Some cell /\
  sy_src_event cfg owner snapshot target (Bits Index (place o key),value o key) e.
Proof.
  intros e Store;destruct (sf_forall2_right _ _ _ _ _ _ stores_of Store) as [write [Write Src]].
  destruct (writes_cells _ Write) as [o [key [cell [O [Found ->]]]]];exists o,key,cell;auto.
Qed.
Lemma sf_offset_place : forall p v e p' v' e',sy_src_event cfg owner snapshot target (Bits Index p,v) e ->
  sy_src_event cfg owner snapshot target (Bits Index p',v') e' -> event_offset e=event_offset e' -> p=p'.
Proof.
  intros p v e p' v' e' A B Same;destruct (sf_src_shape _ _ _ A) as [_ [_ [_ [_ OA]]]];destruct (sf_src_shape _ _ _ B) as [_ [_ [_ [_ OB]]]].
  rewrite OA,OB in Same;pose proof (sf_bytes_positive (view_element view));apply Z.mul_reg_l in Same;lia.
Qed.
Lemma sf_owns_unique : forall first second a b,sf_owns first a -> sf_owns second b -> In a stores -> In b stores -> event_offset a=event_offset b ->
  first=second.
Proof.
  intros first second a b [t1 [out1 [sw1 [k1 [T1 [B1 [O1 [I1 [K1 S1]]]]]]]]] [t2 [out2 [sw2 [k2 [T2 [B2 [O2 [I2 [K2 S2]]]]]]]]] _ _ Same.
  pose proof (sf_offset_place _ _ _ _ _ _ S1 S2 Same) as Place.
  destruct (place_unique _ _ _ _ _ _ B1 B2 (sf_found _ _ _ _ _ B1 O1 I1 K1) (sf_found _ _ _ _ _ B2 O2 I2 K2) Place) as [Group Key].
  subst k2;rewrite <-Group in O2.
  destruct (matched _ B1) as [unused [Match _]];destruct (sy_match_spec _ _ _ _ Match) as [_ [Distinct _]].
  pose proof (sy_lanes_keys _ _ (sy_key_of lead) (outs_of (sf_o t1)) _ _ sw1 sw2 out1 out2 Distinct O1 O2 I1 I2 ltac:(rewrite K1,K2;reflexivity)) as Lane.
  exact (sf_unique _ _ _ _ T1 T2 Group Lane).
Qed.
Lemma sf_owns_cover : forall e,In e stores -> exists index thread,nth_error threads index=Some thread /\ sf_owns index e.
Proof.
  intros e Store;destruct (sf_store _ Store) as [o [key [cell [O [Found Src]]]]].
  destruct (matched _ O) as [unused [Match Empty]];destruct (sy_match_all _ _ _ _ Match Empty _ _ Found) as [sw [Inside Key]].
  apply in_flat_map in Inside as [out [InOut InSw]];apply In_nth_error in InOut as [l Nth].
  destruct (sy_lockstep_writes _ _ _ _ _ _ _ _ (run_of o)) as [Length _];rewrite repeat_length in Length.
  assert (Below:(l<w)%nat) by (rewrite <-Length;apply (nth_error_Some (A:=sy_environment*list (sy_value*sy_value)));rewrite Nth;discriminate).
  destruct (sf_cover o l ltac:(lia) Below) as [index [thread [Thread [Group Lane]]]].
  exists index,thread;split;[exact Thread|exists thread,out,sw,key;rewrite Group,Lane;auto 7].
Qed.

(** ** Every launch of the checked program refines the source *)
Theorem sf_runs : forall device,ptx_shfl_sync_bfly device ->
  (exists schedule state events,wx_run device exchanges schedule initial=Returned (state,events) /\ collective_finished state) /\
  forall schedule state events,wx_run device exchanges schedule initial=Returned (state,events) ->
    phase_ordered_trace events /\ (forall step reason,wx_action device exchanges step state<>Undefined reason) /\
    ((forall step next,wx_action device exchanges step state<>Returned next) -> collective_finished state /\ byte_memory_equiv (collective_memory state) final).
Proof.
  intros device Premise.
  refine (sp_runs initial width complete grid size size_range size_warps shape exchanges distinct deltas sf_answers sf_words_of sf_range sf_answers_agree
    native entry started views injective sf_pending disjoint forbidden (view_element view) stores _ _ _ final _ sf_owns sf_owns_unique sf_owns_cover
    (fun index thread Thread=>sf_thread_run index thread Thread) device Premise).
  - intros e Store;destruct (sf_store _ Store) as [o [key [cell [_ [_ Src]]]]];exact (proj1 (sf_src_shape _ _ _ Src)).
  - intros e Store;destruct (sf_store _ Store) as [o [key [cell [_ [_ Src]]]]].
    destruct (sf_src_shape _ _ _ Src) as [_ [Mode [Alloc [Width Offset]]]];split;[exact Mode|split;[exact Alloc|split;[exact Width|]]].
    rewrite Offset,Z.mul_comm;apply Z.mod_mul;pose proof (sf_bytes_positive (view_element view));lia.
  - intros a b A B Same;destruct (sf_store _ A) as [o [key [cell [O [Found Sa]]]]];destruct (sf_store _ B) as [o' [key' [cell' [O' [Found' Sb]]]]].
    destruct (place_unique _ _ _ _ _ _ O O' Found Found' (sf_offset_place _ _ _ _ _ _ Sa Sb Same)) as [<- <-].
    rewrite (sf_src_unique _ _ _ _ _ _ _ Sa Sb);reflexivity.
  - rewrite final_of;apply byte_memory_equiv_refl.
Qed.
End Family.
