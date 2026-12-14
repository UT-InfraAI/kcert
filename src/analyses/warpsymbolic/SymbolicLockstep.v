(** * The lanes of one group run as their lockstep run says
    [sy_lockstep_native]: if [sy_lockstep] runs the native body for the lanes of
    one group, every lane runs the body with its exchanges filled by its
    partner's word, as thread steps. It reaches each exchange with its own word
    bound, and it writes exactly its symbolic writes, in order. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat FSets.FMapPositive Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeTypes RuntimeBinding RuntimeMemory
  Structured StructuredIR RuntimeStructured StaticStructured StaticTypes FloatingTransportTotality WarpProgram.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses Require Import phases.PhaseRun phases.SegmentRun warpexchange.WarpFill warpexchange.WarpPending
  warpsymbolic.SymbolicTable warpsymbolic.SymbolicRun warpsymbolic.SymbolicMeaning warpsymbolic.SymbolicScalar
  warpsymbolic.SymbolicStep warpsymbolic.SymbolicSource warpsymbolic.SymbolicNest warpsymbolic.SymbolicCells warpsymbolic.SymbolicThread.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(** ** Symbolic facts about the lanes *)
Lemma sy_each_shape : forall geo instruction lanes table lane after outs,sy_each geo instruction table lane lanes=Some (after,outs) ->
  List.length outs=List.length lanes /\ exists tables:nat->sy_table,tables O=table /\ tables (List.length lanes)=after /\
  forall i env writes,nth_error lanes i=Some (env,writes) -> exists next_env next_writes,nth_error outs i=Some (next_env,next_writes) /\
    sy_instruction (sy_at_lane geo (lane+i)%nat) instruction (tables i,writes) env=Some ((tables (S i),next_writes),next_env).
Proof.
  intros geo instruction lanes;induction lanes as [|[env writes] lanes IH];intros table lane after outs Each;cbn [sy_each] in Each.
  - injection Each as <- <-;split;[reflexivity|exists (fun _=>table);split;[reflexivity|split;[reflexivity|intros [|i] ? ? Bad;discriminate]]].
  - destruct (sy_instruction (sy_at_lane geo lane) instruction (table,writes) env) as [[[next next_writes] next_env]|] eqn:Step;[|discriminate].
    destruct (sy_each geo instruction next (S lane) lanes) as [[last rest]|] eqn:Rest;cbn [option_map] in Each;[|discriminate];injection Each as <- <-.
    destruct (IH _ _ _ _ Rest) as [Length [tables [First [Last Steps]]]].
    split;[cbn;rewrite Length;reflexivity|exists (fun i=>match i with O=>table | S i=>tables i end)].
    split;[reflexivity|split;[cbn [List.length];exact Last|]].
    intros [|i] e w Found;cbn [nth_error] in Found|-*.
    + injection Found as <- <-;exists next_env,next_writes;split;[reflexivity|cbv beta iota;rewrite Nat.add_0_r,First;exact Step].
    + destruct (Steps _ _ _ Found) as [ne [nw [Out Here]]];exists ne,nw;split;[exact Out|rewrite <-Nat.add_succ_comm;exact Here].
Qed.

Lemma sy_words_shape : forall exchange lanes words,sy_words exchange lanes=Some words ->
  List.length words=List.length lanes /\ forall i lane,nth_error lanes i=Some lane -> exists word,nth_error words i=Some word /\ sy_word_of exchange lane=Some word.
Proof.
  intros exchange lanes;induction lanes as [|lane lanes IH];intros words Words;cbn [sy_words] in Words.
  - injection Words as <-;split;[reflexivity|intros [|i] ? Bad;discriminate].
  - destruct (sy_word_of exchange lane) as [word|] eqn:Word;[|discriminate];destruct (sy_words exchange lanes) as [rest|] eqn:Rest;[|discriminate].
    injection Words as <-;destruct (IH _ eq_refl) as [Length Each];split;[cbn;rewrite Length;reflexivity|].
    intros [|i] other Found;cbn [nth_error] in Found|-*;[injection Found as <-;exists word;auto|exact (Each _ _ Found)].
Qed.

Lemma sy_answers_shape : forall geo exchange words lanes lane outs,sy_answers geo exchange words lane lanes=Some outs ->
  List.length outs=List.length lanes /\ forall i env writes,nth_error lanes i=Some (env,writes) -> exists word next,
    nth_error words (Nat.lxor (lane+i)%nat (wpx_delta exchange))=Some word /\ sy_bind geo env (wpx_result exchange) word=Some next /\
    nth_error outs i=Some (next,writes).
Proof.
  intros geo exchange words lanes;induction lanes as [|[env writes] lanes IH];intros lane outs Answers;cbn [sy_answers] in Answers.
  - injection Answers as <-;split;[reflexivity|intros [|i] ? ? Bad;discriminate].
  - destruct (nth_error words (Nat.lxor lane (wpx_delta exchange))) as [word|] eqn:Word;[|discriminate].
    destruct (sy_bind geo env (wpx_result exchange) word) as [next|] eqn:Bind;[|discriminate].
    destruct (sy_answers geo exchange words (S lane) lanes) as [rest|] eqn:Rest;[|discriminate];injection Answers as <-.
    destruct (IH _ _ Rest) as [Length Each];split;[cbn;rewrite Length;reflexivity|].
    intros [|i] e w Found;cbn [nth_error] in Found|-*.
    + injection Found as <- <-;exists word,next;rewrite Nat.add_0_r;auto.
    + destruct (Each _ _ _ Found) as [x [y [A [B C]]]];exists x,y;rewrite <-Nat.add_succ_comm;auto.
Qed.

(** Writes of a lane only grow. *)
Lemma sy_lockstep_writes : forall region geo exchanges table lanes last outs log,sy_lockstep geo exchanges region table lanes=Some (last,outs,log) ->
  List.length outs=List.length lanes /\ forall i lane out,nth_error lanes i=Some lane -> nth_error outs i=Some out -> exists new,snd out=new++snd lane.
Proof.
  induction region as [kind ids|instruction next IH];intros geo exchanges table lanes last outs log Run;cbn [sy_lockstep] in Run.
  - destruct kind;try discriminate;destruct ids;try discriminate;injection Run as <- <- <-.
    split;[reflexivity|intros i lane out Lane Out;rewrite Lane in Out;injection Out as <-;exists [];reflexivity].
  - destruct (match instruction with ScalarInstruction result _ _=>find _ exchanges | _=>None end) as [exchange|].
    + destruct (sy_words exchange lanes) as [words|];[|discriminate].
      destruct (sy_answers geo exchange words 0 lanes) as [answered|] eqn:Answers;[|discriminate].
      destruct (sy_lockstep geo exchanges next table answered) as [[[final rest] later]|] eqn:Rest;cbn [option_map] in Run;[|discriminate].
      injection Run as <- <- <-;destruct (sy_answers_shape _ _ _ _ _ _ Answers) as [Length Each].
      destruct (IH _ _ _ _ _ _ _ Rest) as [Length' Grow];split;[congruence|].
      intros i [env writes] out Lane Out;destruct (Each _ _ _ Lane) as [word [env' [_ [_ Mid]]]].
      exact (Grow _ _ _ Mid Out).
    + destruct (sy_each geo instruction table 0 lanes) as [[after answered]|] eqn:Each;[|discriminate].
      destruct (sy_each_shape _ _ _ _ _ _ _ Each) as [Length [tables [_ [_ Steps]]]].
      destruct (IH _ _ _ _ _ _ _ Run) as [Length' Grow];split;[congruence|].
      intros i [env writes] out Lane Out;destruct (Steps _ _ _ Lane) as [ne [nw [Mid Step]]].
      destruct (proj2 (sy_writes_grow _) _ _ _ _ _ Step) as [first First];cbn [snd] in First.
      destruct (Grow _ _ _ Mid Out) as [second Second];cbn [snd] in Second.
      exists (second++first);rewrite Second,First,app_assoc;reflexivity.
Qed.

(** The exchanges a lockstep run meets are the pending exchanges of the body. *)
Lemma sy_lockstep_pending : forall region geo exchanges table lanes last outs log,sy_lockstep geo exchanges region table lanes=Some (last,outs,log) ->
  map fst log=wf_region_pending exchanges region.
Proof.
  induction region as [kind ids|instruction next IH];intros geo exchanges table lanes last outs log Run;cbn [sy_lockstep] in Run.
  - destruct kind;try discriminate;destruct ids;try discriminate;injection Run as <- <- <-;reflexivity.
  - destruct instruction;cbn [wf_region_pending];
      try (destruct (sy_each geo _ table 0 lanes) as [[after answered]|];[exact (IH _ _ _ _ _ _ _ Run)|discriminate]).
    unfold wf_find;destruct (find _ exchanges) as [exchange|].
    + destruct (sy_words exchange lanes) as [words|];[|discriminate];destruct (sy_answers geo exchange words 0 lanes) as [answered|];[|discriminate].
      destruct (sy_lockstep geo exchanges next table answered) as [[[final rest] later]|] eqn:Rest;cbn [option_map] in Run;[|discriminate].
      injection Run as <- <- <-;cbn [map fst];f_equal;exact (IH _ _ _ _ _ _ _ Rest).
    + destruct (sy_each geo _ table 0 lanes) as [[after answered]|];[exact (IH _ _ _ _ _ _ _ Run)|discriminate].
Qed.

Lemma sy_placed_lane : forall cfg owner snapshot entry atoms block group width groups geo lane table,
  sy_placed cfg owner snapshot entry atoms block group width groups geo table ->
  sy_placed cfg owner snapshot entry atoms block group width groups (sy_at_lane geo lane) table.
Proof. intros cfg owner snapshot entry atoms block group width groups geo lane table [W G R Row Col A Act];split;assumption. Qed.

Lemma sy_word_wf : forall z,0<=z<4294967296 -> value_wfb Index64 (Bits (Integer W32) z)=true.
Proof. intros z Range;unfold value_wfb;cbn [scalar_modulus];apply Bool.andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];cbn;lia. Qed.
Lemma sy_eval_word : forall z,0<=z<4294967296 -> eval_scalar Index64 (wf_constant z) []=Returned (Bits (Integer W32) z).
Proof.
  intros z Range;unfold eval_scalar,validate_scalar_operation,literal_check,wf_constant;cbn [scalar_instruction scalar_operands scalar_result scalar_properties].
  rewrite (sy_word_wf z Range);cbn;unfold make_bits,normalize_bits;rewrite Z.mod_small by (cbn;lia);reflexivity.
Qed.
Lemma sy_exchange_step : forall cfg context expected types result z rest env memory local,check_execution_context Index64 context=Returned tt ->
  0<=z<4294967296 -> bind_fresh env result (ScalarBinding (Bits (Integer W32) z))=Returned local ->
  segment_run Index64 cfg context expected types (RegionDo (ScalarInstruction result (wf_constant z) []) rest) env memory [None] rest local memory.
Proof.
  intros cfg context expected types result z rest env memory local Checked Range Bind.
  apply segment_primitive;[reflexivity|exact Checked| |intros continuation;reflexivity].
  unfold eval_instruction_in_context;rewrite Checked;cbn [bind_execution lookup_scalars].
  rewrite (sy_eval_word z Range);cbn [bind_execution];rewrite Bind;reflexivity.
Qed.

Lemma sy_choice : forall A B (P:nat->A->B->Prop) (default:B) values,(forall index value,nth_error values index=Some value -> exists result,P index value result) ->
  exists choice,forall index value,nth_error values index=Some value -> P index value (choice index).
Proof.
  intros A B P default values;revert P;induction values as [|value values IH];intros P All.
  - exists (fun _=>default);intros [|index] value Found;discriminate.
  - destruct (All 0%nat value eq_refl) as [first First];destruct (IH (fun index=>P (S index)) (fun index other Found=>All (S index) other Found)) as [choice Choice].
    exists (fun index=>match index with O=>first | S earlier=>choice earlier end);intros [|index] other Found;[injection Found as <-;exact First|exact (Choice _ _ Found)].
Qed.

Lemma sy_each_grows : forall geo instruction lanes table lane after outs,sy_each geo instruction table lane lanes=Some (after,outs) -> sy_extends table after.
Proof.
  intros geo instruction lanes;induction lanes as [|[env writes] lanes IH];intros table lane after outs Each;cbn [sy_each] in Each.
  - injection Each as <- <-;apply sy_extends_refl.
  - destruct (sy_instruction (sy_at_lane geo lane) instruction (table,writes) env) as [[[next next_writes] next_env]|] eqn:Step;[|discriminate].
    destruct (sy_each geo instruction next (S lane) lanes) as [[last rest]|] eqn:Rest;cbn [option_map] in Each;[|discriminate];injection Each as <- <-.
    exact (sy_extends_trans _ _ _ (proj2 (sy_tables_grow _) _ _ _ _ _ Step) (IH _ _ _ _ Rest)).
Qed.
Lemma sy_lockstep_grows : forall region geo exchanges table lanes last outs log,sy_lockstep geo exchanges region table lanes=Some (last,outs,log) ->
  sy_extends table last.
Proof.
  induction region as [kind ids|instruction next IH];intros geo exchanges table lanes last outs log Run;cbn [sy_lockstep] in Run.
  - destruct kind;try discriminate;destruct ids;try discriminate;injection Run as <- <- <-;apply sy_extends_refl.
  - destruct (match instruction with ScalarInstruction result _ _=>find _ exchanges | _=>None end) as [exchange|].
    + destruct (sy_words exchange lanes) as [words|];[|discriminate];destruct (sy_answers geo exchange words 0 lanes) as [answered|];[|discriminate].
      destruct (sy_lockstep geo exchanges next table answered) as [[[final rest] later]|] eqn:Rest;cbn [option_map] in Run;[|discriminate].
      injection Run as <- <- <-;exact (IH _ _ _ _ _ _ _ Rest).
    + destruct (sy_each geo instruction table 0 lanes) as [[after answered]|] eqn:Each;[|discriminate].
      exact (sy_extends_trans _ _ _ (sy_each_grows _ _ _ _ _ _ _ Each) (IH _ _ _ _ _ _ _ Run)).
Qed.
Lemma sy_unfilled : forall exchanges answer instruction,
  match instruction with ScalarInstruction result _ _=>find (fun exchange=>Nat.eqb (wpx_result exchange) result) exchanges | _=>None end=None ->
  wf_instruction exchanges answer instruction=instruction.
Proof. intros exchanges answer instruction Found;destruct instruction;try reflexivity;cbn [wf_instruction];unfold wf_find;rewrite Found;reflexivity. Qed.

Section Lanes.
Variables (cfg:byte_memory_config) (snapshot:byte_memory) (entry:runtime_environment) (atoms:nat->Z) (block group width groups:Z).
Variable source_context:thread_execution_context.
Local Notation owner:=(execution_access_context source_context).
Local Notation means:=(sy_means cfg owner snapshot entry atoms block group width groups).
Local Notation good:=(sy_good cfg owner snapshot entry atoms).
Local Notation placed:=(sy_placed cfg owner snapshot entry atoms block group width groups).
Local Notation exact:=(sy_exact cfg snapshot entry atoms block group width groups source_context).
Local Notation cwrites:=(sy_cwrites cfg snapshot entry atoms block group width groups source_context).
Variables (forbidden output:nat) (target:runtime_binding).
Hypothesis apart:forall parameter binding layout,parameter<>output -> entry parameter=Some binding -> runtime_view_layout binding=Some layout ->
  view_allocation layout<>forbidden.
Hypothesis output_entry:entry output=Some target.
Hypothesis output_layout:forall layout,runtime_view_layout target=Some layout -> view_allocation layout=forbidden.
Variable allowed:sy_value*sy_value -> Prop.
Variable contexts:nat -> thread_execution_context.
Hypothesis checked:forall lane,check_execution_context Index64 (contexts lane)=Returned tt.
Variable last:sy_table.
Hypothesis storable:forall lane table place stored p v memory,sy_extends table last -> allowed (place,stored) ->
  means table place (ScalarBinding (Bits Index p)) -> means table stored v -> sy_native_ok snapshot forbidden memory ->
  exists next,eval_runtime_memref_store Index64 cfg (execution_access_context (contexts lane)) memory target [Bits Index p] v=Returned next.

Lemma sy_lane_instruction : forall lane geo instruction rest expected types table writes symbolic env memory next new later,
  sy_instruction geo instruction (table,writes) symbolic=Some ((next,new++writes),later) -> sy_extends next last ->
  placed geo table -> good table -> exact table symbolic env -> output=geo_output geo -> geo_loads geo=false -> sy_thread block group width (contexts lane) geo ->
  sy_native_ok snapshot forbidden memory -> Forall allowed new ->
  exists steps local final cw events,segment_run Index64 cfg (contexts lane) expected types (RegionDo instruction rest) env memory steps rest local final /\
    exact next later local /\ good next /\ sy_extends table next /\ cwrites next (rev new) cw /\ sy_nwrites cfg (contexts lane) target memory cw events final /\
    sy_events forbidden steps events /\ sy_native_ok snapshot forbidden final.
Proof.
  intros lane geo instruction rest expected types table writes symbolic env memory next new later Step Last Placed Good Exact Output Loads Thread Memory Allowed.
  pose proof (sy_instruction_native cfg snapshot entry atoms block group width groups source_context (contexts lane) forbidden output target (checked lane)
    apart output_entry output_layout allowed last (storable lane) (sy_isize instruction)
    (sy_region_native cfg snapshot entry atoms block group width groups source_context (contexts lane) forbidden output target (checked lane)
      apart output_entry output_layout allowed last (storable lane) (sy_isize instruction))) as Native.
  exact (Native geo instruction rest expected types table writes symbolic env memory next new later (Nat.le_succ_diag_r _) Step Last Placed Good Exact Output Loads Thread Memory Allowed).
Qed.

(** ** One instruction in every lane *)
Lemma sy_each_native : forall instruction (rest:nat->structured_region) geo lanes table lane after outs (envs:nat->runtime_environment) (memories:nat->byte_memory),
  sy_each geo instruction table lane lanes=Some (after,outs) -> sy_extends after last ->
  placed geo table -> good table -> output=geo_output geo -> geo_loads geo=false ->
  (forall i,(i<List.length lanes)%nat -> sy_thread block group width (contexts (lane+i)%nat) (sy_at_lane geo (lane+i)%nat)) ->
  (forall i env writes,nth_error lanes i=Some (env,writes) -> exact table env (envs (lane+i)%nat) /\ sy_native_ok snapshot forbidden (memories (lane+i)%nat)) ->
  (forall i env writes next_env new,nth_error lanes i=Some (env,writes) -> nth_error outs i=Some (next_env,new++writes) -> Forall allowed new) ->
  good after /\ sy_extends table after /\ List.length outs=List.length lanes /\
  forall i env writes,nth_error lanes i=Some (env,writes) -> exists next_env new steps local final cw events,
    nth_error outs i=Some (next_env,new++writes) /\
    segment_run Index64 cfg (contexts (lane+i)%nat) ReturnExit [] (RegionDo instruction (rest (lane+i)%nat)) (envs (lane+i)%nat) (memories (lane+i)%nat) steps (rest (lane+i)%nat) local final /\
    exact after next_env local /\ cwrites after (rev new) cw /\ sy_nwrites cfg (contexts (lane+i)%nat) target (memories (lane+i)%nat) cw events final /\
    sy_events forbidden steps events /\ sy_native_ok snapshot forbidden final.
Proof.
  intros instruction rest geo lanes;induction lanes as [|[env writes] lanes IH];
    intros table lane after outs envs memories Each Last Placed Good Output Loads Thread Exact Allowed;cbn [sy_each] in Each.
  - injection Each as <- <-;split;[exact Good|split;[apply sy_extends_refl|split;[reflexivity|intros [|i] ? ? Bad;discriminate]]].
  - destruct (sy_instruction (sy_at_lane geo lane) instruction (table,writes) env) as [[[next next_writes] next_env]|] eqn:Step;[|discriminate].
    destruct (sy_each geo instruction next (S lane) lanes) as [[tail_table rest_outs]|] eqn:Rest;cbn [option_map] in Each;[|discriminate];injection Each as <- <-.
    destruct (proj2 (sy_writes_grow _) _ _ _ _ _ Step) as [new New];cbn [snd] in New;subst next_writes.
    destruct (Exact 0%nat env writes eq_refl) as [Exact0 Memory0];rewrite Nat.add_0_r in Exact0,Memory0.
    pose proof (sy_extends_trans _ _ _ (sy_each_grows _ _ _ _ _ _ _ Rest) Last) as NextLast.
    destruct (sy_lane_instruction lane (sy_at_lane geo lane) instruction (rest lane) ReturnExit [] table writes env (envs lane) (memories lane) next new next_env Step NextLast
      (sy_placed_lane _ _ _ _ _ _ _ _ _ _ _ _ Placed) Good Exact0 Output Loads
      ltac:(pose proof (Thread 0%nat ltac:(cbn;lia)) as T;rewrite Nat.add_0_r in T;exact T) Memory0
      (Allowed 0%nat env writes next_env new eq_refl eq_refl))
      as [steps [local [final [cw [events [Run [Exact' [Good' [Extends [CW [NW [Events Memory']]]]]]]]]]]].
    destruct (IH next (S lane) tail_table rest_outs envs memories Rest Last (sy_placed_extends _ _ _ _ _ _ _ _ _ _ _ _ Extends Placed) Good' Output Loads
      (fun i Below=>ltac:(rewrite Nat.add_succ_comm;apply Thread;cbn;lia))
      (fun i e w Found=>ltac:(rewrite Nat.add_succ_comm;destruct (Exact (S i) e w Found) as [E M];
        exact (conj (sy_exact_extends _ _ _ _ _ _ _ _ _ _ _ _ _ Extends E) M)))
      (fun i e w ne nw Found Out=>Allowed (S i) e w ne nw Found Out))
      as [GoodAfter [ExtendsAfter [Length Lanes]]].
    split;[exact GoodAfter|split;[exact (sy_extends_trans _ _ _ Extends ExtendsAfter)|split;[cbn;rewrite Length;reflexivity|]]].
    intros [|i] e w Found;cbn [nth_error] in Found|-*.
    + injection Found as <- <-;exists next_env,new,steps,local,final,cw,events;rewrite Nat.add_0_r.
      split;[reflexivity|split;[exact Run|split;[exact (sy_exact_extends _ _ _ _ _ _ _ _ _ _ _ _ _ ExtendsAfter Exact')|]]].
      split;[exact (sy_cwrites_extends _ _ _ _ _ _ _ _ _ _ _ _ _ ExtendsAfter CW)|split;[exact NW|split;[exact Events|exact Memory']]].
    + rewrite <-Nat.add_succ_comm;exact (Lanes _ _ _ Found).
Qed.

(** ** A word is a bound i32 that its symbolic word means *)
Lemma sy_word_binding : forall table env writes cenv exchange word,exact table env cenv -> sy_word_of exchange (env,writes)=Some word ->
  exists z,cenv (wpx_word exchange)=Some (ScalarBinding (Bits (Integer W32) z)) /\ means table word (ScalarBinding (Bits (Integer W32) z)) /\ 0<=z<4294967296.
Proof.
  intros table env writes cenv exchange word [Related _] Word;unfold sy_word_of in Word;cbn [fst] in Word.
  destruct (sy_get env (wpx_word exchange)) as [value|] eqn:Got;[|discriminate];destruct (_&&_) eqn:Checks;[|discriminate];injection Word as <-.
  apply Bool.andb_true_iff in Checks as [Ty Plain];destruct (Related _ _ Got) as [b [Here Means]].
  pose proof (sy_plain_typed cfg snapshot entry atoms block group width groups source_context _ _ _ _ Means Plain Ty) as Defined.
  destruct b as [[ty z|ty]| | |];cbn [defined_runtime_value] in Defined;try contradiction;destruct Defined as [-> Range].
  cbn [value_well_formed scalar_modulus] in Range;exists z;split;[exact Here|split;[exact Means|cbn in Range;lia]].
Qed.

Variable exchanges:list wp_exchange.
Variable answer:nat -> wp_exchange -> Z.
(** A lane reaches every exchange of the log with its own word bound. *)
Definition sy_arrivals lane region env memory steps (log:list (wp_exchange*list sy_value)) := forall exchange words,In (exchange,words) log ->
  exists pre rest local memory' next word z,steps=pre++rest /\
    segment_run Index64 cfg (contexts lane) ReturnExit [] (wf_region exchanges (answer lane) region) env memory pre
      (RegionDo (ScalarInstruction (wpx_result exchange) (wf_constant (answer lane exchange)) []) next) local memory' /\
    nth_error words lane=Some word /\ local (wpx_word exchange)=Some (ScalarBinding (Bits (Integer W32) z)) /\
    means last word (ScalarBinding (Bits (Integer W32) z)).

Theorem sy_lockstep_native : forall region geo table lanes final outs log (envs:nat->runtime_environment) (memories:nat->byte_memory),
  sy_lockstep geo exchanges region table lanes=Some (final,outs,log) -> sy_extends final last ->
  placed geo table -> good table -> output=geo_output geo -> geo_loads geo=false ->
  (forall l,(l<List.length lanes)%nat -> sy_thread block group width (contexts l) (sy_at_lane geo l)) ->
  (forall l env writes,nth_error lanes l=Some (env,writes) -> exact table env (envs l) /\ sy_native_ok snapshot forbidden (memories l)) ->
  (forall l out,nth_error outs l=Some out -> Forall allowed (snd out)) ->
  (forall l exchange words word binding,In (exchange,words) log -> nth_error words (Nat.lxor l (wpx_delta exchange))=Some word -> (l<List.length lanes)%nat ->
    means last word binding -> binding=ScalarBinding (Bits (Integer W32) (answer l exchange))) ->
  good final /\ sy_extends table final /\ List.length outs=List.length lanes /\
  forall l env writes,nth_error lanes l=Some (env,writes) -> exists out_env new steps local memory cw events,nth_error outs l=Some (out_env,new++writes) /\
    segment_run Index64 cfg (contexts l) ReturnExit [] (wf_region exchanges (answer l) region) (envs l) (memories l) steps (RegionEnd ReturnExit []) local memory /\
    cwrites last (rev new) cw /\ sy_nwrites cfg (contexts l) target (memories l) cw events memory /\ sy_events forbidden steps events /\
    sy_native_ok snapshot forbidden memory /\ sy_arrivals l region (envs l) (memories l) steps log.
Proof.
  induction region as [kind ids|instruction next IH];intros geo table lanes final outs log envs memories Run Last Placed Good Output Loads Thread Exact Allowed Answered;
    cbn [sy_lockstep] in Run.
  - destruct kind;try discriminate;destruct ids;try discriminate;injection Run as <- <- <-.
    split;[exact Good|split;[apply sy_extends_refl|split;[reflexivity|]]].
    intros l env writes Lane;exists env,[],[],(envs l),(memories l),[],[];split;[rewrite Lane;reflexivity|].
    split;[apply segment_refl|split;[constructor|split;[constructor|split;[split;[reflexivity|constructor]|split;[exact (proj2 (Exact _ _ _ Lane))|]]]]].
    intros ? ? [].
  - destruct (match instruction with ScalarInstruction result _ _=>find (fun exchange=>Nat.eqb (wpx_result exchange) result) exchanges | _=>None end)
      as [exchange|] eqn:Found.
    + (* an exchange *)
      destruct instruction as [result operation operands| | | | | | | | | | |];try discriminate Found.
      destruct (find_some _ _ Found) as [Member Same];apply Nat.eqb_eq in Same;subst result.
      destruct (sy_words exchange lanes) as [words|] eqn:Words;[|discriminate].
      destruct (sy_answers geo exchange words 0 lanes) as [answered|] eqn:Answers;[|discriminate].
      destruct (sy_lockstep geo exchanges next table answered) as [[[final' rest] later]|] eqn:Rest;cbn [option_map] in Run;[|discriminate].
      injection Run as <- <- <-.
      pose proof (sy_lockstep_grows _ _ _ _ _ _ _ _ Rest) as Grow.
      destruct (sy_words_shape _ _ _ Words) as [LengthW EachW];destruct (sy_answers_shape _ _ _ _ _ _ Answers) as [LengthA EachA].
      set (envs':=fun l=>match bind_fresh (envs l) (wpx_result exchange) (ScalarBinding (Bits (Integer W32) (answer l exchange))) with
        | Returned e=>e | _=>envs l end).
      assert (Claim:forall l env writes,nth_error lanes l=Some (env,writes) -> exists env',nth_error answered l=Some (env',writes) /\
        0<=answer l exchange<4294967296 /\
        bind_fresh (envs l) (wpx_result exchange) (ScalarBinding (Bits (Integer W32) (answer l exchange)))=Returned (envs' l) /\ exact table env' (envs' l)).
      { intros l env writes Lane;destruct (EachA _ _ _ Lane) as [word [env' [Partner [Bind Nth]]]];cbn [Nat.add] in Partner.
        assert (Below:(Nat.lxor l (wpx_delta exchange)<List.length lanes)%nat) by (rewrite <-LengthW;apply nth_error_Some;congruence).
        destruct (nth_error lanes (Nat.lxor l (wpx_delta exchange))) as [[ep wp]|] eqn:LaneP;[|apply nth_error_None in LaneP;lia].
        destruct (EachW _ _ LaneP) as [word' [Nth' Word']];rewrite Partner in Nth';injection Nth' as <-.
        destruct (sy_word_binding _ _ _ _ _ _ (proj1 (Exact _ _ _ LaneP)) Word') as [z [_ [Means Range]]].
        pose proof (sy_means_extends _ _ _ _ _ _ _ _ _ _ _ _ _ (sy_extends_trans _ _ _ Grow Last) Means) as Late.
        pose proof (Answered l exchange words word _ (or_introl eq_refl) Partner ltac:(apply nth_error_Some;congruence) Late) as Same;
          injection Same as Same;rewrite Same in Means,Range.
        destruct (sy_bind_exact cfg snapshot entry atoms block group width groups source_context _ _ _ _ _ _ _ _ Bind Means (proj1 (Exact _ _ _ Lane)))
          as [local [Fresh Exact']].
        exists env';split;[exact Nth|split;[exact Range|]].
        assert (Is:envs' l=local) by (unfold envs';rewrite Fresh;reflexivity);rewrite Is;split;[exact Fresh|exact Exact']. }
      destruct (IH geo table answered final' rest later envs' memories Rest Last Placed Good Output Loads
        (fun l Below=>Thread l ltac:(rewrite <-LengthA;exact Below))
        (fun l e w Found'=>ltac:(
          assert (Below:(l<List.length lanes)%nat) by (rewrite <-LengthA;apply nth_error_Some;congruence);
          destruct (nth_error lanes l) as [[e0 w0]|] eqn:Lane;[|apply nth_error_None in Lane;lia];
          destruct (Claim _ _ _ Lane) as [e' [Nth [_ [_ Ex]]]];rewrite Nth in Found';injection Found' as <- <-;
          exact (conj Ex (proj2 (Exact _ _ _ Lane)))))
        Allowed
        (fun l ex ws w b In' Nth Below M=>Answered l ex ws w b (or_intror In') Nth ltac:(rewrite <-LengthA;exact Below) M))
        as [GoodF [ExtF [LenF LanesF]]].
      split;[exact GoodF|split;[exact ExtF|split;[congruence|]]].
      intros l env writes Lane;destruct (Claim _ _ _ Lane) as [env' [Nth [Range [Fresh _]]]].
      destruct (LanesF _ _ _ Nth) as [out_env [new [steps [local [memory [cw [events [Out [Run' [CW [NW [Events [Memory Arrivals]]]]]]]]]]]]].
      assert (Head:segment_run Index64 cfg (contexts l) ReturnExit [] (wf_region exchanges (answer l) (RegionDo (ScalarInstruction (wpx_result exchange) operation operands) next))
        (envs l) (memories l) [None] (wf_region exchanges (answer l) next) (envs' l) (memories l)).
      { cbn [wf_region wf_instruction];unfold wf_find;rewrite Found;exact (sy_exchange_step _ _ _ _ _ _ _ _ _ _ (checked l) Range Fresh). }
      exists out_env,new,(None::steps),local,memory,cw,events;split;[exact Out|].
      split;[exact (segment_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Head Run')|split;[exact CW|split;[exact NW|split;[apply sy_events_none;exact Events|split;[exact Memory|]]]]].
      intros ex ws [Here|Later].
      * injection Here as <- <-;destruct (EachW _ _ Lane) as [word [NthW Word]].
        destruct (sy_word_binding _ _ _ _ _ _ (proj1 (Exact _ _ _ Lane)) Word) as [z [Bound [Means _]]].
        exists [],(None::steps),(envs l),(memories l),(wf_region exchanges (answer l) next),word,z.
        split;[reflexivity|split;[cbn [wf_region wf_instruction];unfold wf_find;rewrite Found;apply segment_refl|split;[exact NthW|split;[exact Bound|]]]].
        exact (sy_means_extends _ _ _ _ _ _ _ _ _ _ _ _ _ (sy_extends_trans _ _ _ Grow Last) Means).
      * destruct (Arrivals _ _ Later) as [pre [rest' [loc [mem [nx [w [z [Steps [Pre [NthW [Bound Means]]]]]]]]]]].
        exists (None::pre),rest',loc,mem,nx,w,z;split;[rewrite Steps;reflexivity|split;[|auto]].
        exact (segment_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Head Pre).
    + (* every lane runs the instruction *)
      destruct (sy_each geo instruction table 0 lanes) as [[after answered]|] eqn:Each;[|discriminate].
      pose proof (sy_lockstep_grows _ _ _ _ _ _ _ _ Run) as GrowR.
      destruct (sy_lockstep_writes _ _ _ _ _ _ _ _ Run) as [LenO GrowW].
      destruct (sy_each_native instruction (fun l=>wf_region exchanges (answer l) next) geo lanes table 0 after answered envs memories Each
        (sy_extends_trans _ _ _ (sy_lockstep_grows _ _ _ _ _ _ _ _ Run) Last) Placed Good Output Loads
        Thread Exact
        (fun i e w ne new Lane Nth=>ltac:(
          assert (Below:(i<List.length outs)%nat) by (rewrite LenO;apply nth_error_Some;congruence);
          destruct (nth_error outs i) as [out|] eqn:Out;[|apply nth_error_None in Out;lia];
          destruct (GrowW _ _ _ Nth Out) as [more More];pose proof (Allowed _ _ Out) as All;rewrite More in All;cbn [snd] in All;
          apply Forall_app in All as [_ All];apply Forall_app in All as [All _];exact All)))
        as [GoodA [ExtA [LenA LanesA]]].
      destruct (sy_choice _ _ (fun i (lane:sy_lane) (y:runtime_environment*byte_memory)=>exists next_env new steps cw events,
        nth_error answered i=Some (next_env,new++snd lane) /\
        segment_run Index64 cfg (contexts i) ReturnExit [] (RegionDo instruction (wf_region exchanges (answer i) next)) (envs i) (memories i) steps
          (wf_region exchanges (answer i) next) (fst y) (snd y) /\
        exact after next_env (fst y) /\ cwrites after (rev new) cw /\ sy_nwrites cfg (contexts i) target (memories i) cw events (snd y) /\
        sy_events forbidden steps events /\ sy_native_ok snapshot forbidden (snd y)) (envs 0%nat,memories 0%nat) lanes
        (fun i lane Lane=>ltac:(destruct lane as [e w];destruct (LanesA _ _ _ Lane) as [ne [new [steps [local [final' [cw [events [A [B [C [D [E [F G]]]]]]]]]]]]];
          exists (local,final'),ne,new,steps,cw,events;cbn [fst snd];auto 7)))
        as [choice Choice].
      destruct (IH geo after answered final outs log (fun l=>fst (choice l)) (fun l=>snd (choice l)) Run Last
        (sy_placed_extends _ _ _ _ _ _ _ _ _ _ _ _ ExtA Placed) GoodA Output Loads
        (fun l Below=>Thread l ltac:(rewrite <-LenA;exact Below))
        (fun l e w Found'=>ltac:(
          assert (Below:(l<List.length lanes)%nat) by (rewrite <-LenA;apply nth_error_Some;congruence);
          destruct (nth_error lanes l) as [lane|] eqn:Lane;[|apply nth_error_None in Lane;lia];
          destruct (Choice _ _ Lane) as [ne [new [steps [cw [events [Nth [_ [Ex [_ [_ [_ Mem]]]]]]]]]]];
          rewrite Nth in Found';injection Found' as <- _;exact (conj Ex Mem)))
        Allowed
        (fun l ex ws w b In' Nth Below M=>Answered l ex ws w b In' Nth ltac:(rewrite <-LenA;exact Below) M))
        as [GoodF [ExtF [LenF LanesF]]].
      split;[exact GoodF|split;[exact (sy_extends_trans _ _ _ ExtA ExtF)|split;[congruence|]]].
      intros l env writes Lane;destruct (Choice _ _ Lane) as [ne [new [steps [cw [events [Nth [Run1 [_ [CW1 [NW1 [Ev1 _]]]]]]]]]]];cbn [snd] in Nth.
      destruct (LanesF _ _ _ Nth) as [out_env [new' [steps' [local [memory [cw' [events' [Out [Run2 [CW2 [NW2 [Ev2 [Memory Arrivals]]]]]]]]]]]]].
      assert (Whole:wf_region exchanges (answer l) (RegionDo instruction next)=RegionDo instruction (wf_region exchanges (answer l) next))
        by (cbn [wf_region];rewrite (sy_unfilled exchanges (answer l) instruction Found);reflexivity).
      exists out_env,(new'++new),(steps++steps'),local,memory,(cw++cw'),(events++events').
      split;[rewrite <-app_assoc;exact Out|].
      split;[rewrite Whole;exact (segment_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run1 Run2)|].
      split;[rewrite rev_app_distr;apply sy_cwrites_app;[exact (sy_cwrites_extends _ _ _ _ _ _ _ _ _ _ _ _ _ (sy_extends_trans _ _ _ GrowR Last) CW1)|exact CW2]|].
      split;[exact (sy_nwrites_app _ _ _ _ _ _ _ _ _ _ NW1 NW2)|split;[exact (sy_events_app _ _ _ _ _ Ev1 Ev2)|split;[exact Memory|]]].
      intros ex ws Member;destruct (Arrivals _ _ Member) as [pre [rest' [loc [mem [nx [w [z [Steps [Pre [NthW [Bound Means]]]]]]]]]]].
      exists (steps++pre),rest',loc,mem,nx,w,z;split;[rewrite Steps,app_assoc;reflexivity|split;[|auto]].
      rewrite Whole;exact (segment_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run1 Pre).
Qed.
End Lanes.
