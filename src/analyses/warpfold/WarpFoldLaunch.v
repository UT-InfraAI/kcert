(** Complete launch composition for ordered warp folds. Warps share immutable
    inputs and publish disjoint four-byte outputs; arbitrary interleavings of
    complete warps give the same bytes at every address. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.machine Require Import I32Subgroup OrderedSubgroup OrderedWarpFold ByteMemory MemoryEquivalence.
From Kcert.Analyses.warpfold Require Import WarpFoldExecution.
Import ListNotations.
Open Scope nat_scope.

Inductive warp_fold_launch_reachable families operation updates active initial:warp_fold_launch_state->Prop:=
 | WarpFoldLaunchInitial:warp_fold_launch_reachable families operation updates active initial initial
 | WarpFoldLaunchAdvance:forall state output action next,
   warp_fold_launch_reachable families operation updates active initial state->
   warp_fold_launch_step families operation updates active output action state=Some next->
   warp_fold_launch_reachable families operation updates active initial next.
Fixpoint warp_fold_launch_run families operation updates active actions state:=match actions with
 | []=>Some state
 | (output,action)::following=>match warp_fold_launch_step families operation updates active output action state with
   | Some next=>warp_fold_launch_run families operation updates active following next|None=>None end end.
Definition warp_fold_launch_finishedb active state:=forallb(fun output=>warp_fold_finishedb(warp_fold_warps state output))(seq 0 active).
Fixpoint warp_fold_reference_cells (payload:nat->list Z) outputs cells:=match outputs with
 | []=>cells
 | output::older=>write_bytes(warp_fold_reference_cells payload older cells)(4*Z.of_nat output)(payload output) end.
(** The exact value list each output's lane zero publishes. *)
Definition warp_fold_roots families operation update indices seeds:=
 map(fun family=>warp_fold_value operation update indices seeds family 5 0)(seq 0 families).

Lemma warp_fold_write_cells_equiv:forall first second offset bytes,
 (forall address,first address=second address)->forall address,
 write_bytes first offset bytes address=write_bytes second offset bytes address.
Proof. intros first second offset bytes Same address;unfold write_bytes;destruct(_&&_);[reflexivity|apply Same]. Qed.
Lemma warp_fold_reference_writes_commute:forall payload first second cells,
 (forall output,List.length(payload output)=4)->forall address,
 write_bytes(write_bytes cells(4*Z.of_nat first)(payload first))(4*Z.of_nat second)(payload second)address=
 write_bytes(write_bytes cells(4*Z.of_nat second)(payload second))(4*Z.of_nat first)(payload first)address.
Proof.
 intros payload first second cells Length address;destruct(Nat.eq_dec first second)as[->|Different];[reflexivity|].
 apply write_bytes_commute;rewrite !Length;cbn[Z.of_nat].
 destruct(Nat.lt_trichotomy first second)as[Less|[Equal|Less]];[left|contradiction|right];lia.
Qed.
Theorem warp_fold_reference_cells_permutation:forall payload first second,
 (forall output,List.length(payload output)=4)->Permutation first second->forall cells address,
 warp_fold_reference_cells payload first cells address=warp_fold_reference_cells payload second cells address.
Proof.
 intros payload first second Length Perm;induction Perm;intros cells address;cbn[warp_fold_reference_cells];[reflexivity| | |].
 - apply warp_fold_write_cells_equiv;intros;apply IHPerm.
 - apply warp_fold_reference_writes_commute;exact Length.
 - rewrite IHPerm1;apply IHPerm2.
Qed.
Lemma warp_fold_reference_cells_frame:forall outputs payload cells address,
 (forall output,In output outputs->(address<4*Z.of_nat output \/4*Z.of_nat output+Z.of_nat(List.length(payload output))<=address)%Z)->
 warp_fold_reference_cells payload outputs cells address=cells address.
Proof.
 induction outputs;intros payload cells address Apart;[reflexivity|].
 cbn[warp_fold_reference_cells];rewrite write_bytes_frame by(apply Apart;left;reflexivity).
 apply IHoutputs;intros output Member;apply Apart;right;exact Member.
Qed.

Section Launch.
Variable families:nat.
Variable operation:Z->Z->Z.
Variable updates:nat->nat->nat->list Z->list Z.
Variable indices:nat->nat->list nat.
Variable seeds:list Z.
Variable active:nat.
Hypothesis families_positive:0<families.
Hypothesis seeds_length:List.length seeds=families.
Hypothesis updates_length:forall output lane index values,List.length values=families->
 List.length(updates output lane index values)=families.
Let initial:=warp_fold_launch_initial indices seeds.

Lemma warp_fold_warp_set_selected:forall warps selected value,warp_fold_set_warp warps selected value selected=value.
Proof. intros;unfold warp_fold_set_warp;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma warp_fold_warp_set_other:forall warps selected value other,other<>selected->warp_fold_set_warp warps selected value other=warps other.
Proof. intros;unfold warp_fold_set_warp;rewrite(proj2(Nat.eqb_neq _ _)H);reflexivity. Qed.
Lemma warp_fold_full_configuration:subgroup_configurationb subgroup_full32&&Nat.ltb 0 families=true.
Proof. apply Bool.andb_true_iff;split;[apply subgroup_configurationb_exact;reflexivity|apply Nat.ltb_lt;exact families_positive]. Qed.
Lemma warp_fold_nonpublish_frame:forall update action state next,
 action<>WarpFoldPublish->warp_fold_step families operation update subgroup_full32 action state=Some next->
 warp_fold_published next=warp_fold_published state.
Proof.
 intros update action state next NotPublish Step;unfold warp_fold_step in Step.
 rewrite warp_fold_full_configuration in Step;destruct action.
 - exact(proj1(proj2(proj2(warp_fold_local_work_decreases families operation update state lane next Step)))).
 - destruct(_&&_);[injection Step as <-;reflexivity|discriminate].
 - contradiction.
Qed.
Lemma warp_fold_publish_values:forall update state next,
 warp_fold_step families operation update subgroup_full32 WarpFoldPublish state=Some next->
 warp_fold_published state=None /\warp_fold_published next=Some(warp_fold_values(warp_fold_lanes state 0)).
Proof.
 intros update state next Step;unfold warp_fold_step in Step.
 rewrite warp_fold_full_configuration in Step;destruct(warp_fold_published state)eqn:Before;[discriminate|].
 destruct(warp_fold_control_at(warp_fold_lanes state 0));try discriminate;injection Step as <-;split;reflexivity.
Qed.
Definition warp_fold_launch_valid state:=
 (forall output,output<active->warp_fold_reachable families operation(updates output)subgroup_full32
   (warp_fold_initial(indices output)seeds)(warp_fold_warps state output)) /\
 NoDup(map fst(warp_fold_write_log state)) /\
 (forall output result,warp_fold_published(warp_fold_warps state output)=Some result<->In(output,result)(warp_fold_write_log state)) /\
 Forall(fun output=>output<active)(map fst(warp_fold_write_log state)).
Lemma warp_fold_launch_initial_valid:warp_fold_launch_valid initial.
Proof.
 split;[intros;constructor|split;[constructor|split]].
 - intros;cbn;split;[discriminate|contradiction].
 - constructor.
Qed.
Lemma warp_fold_launch_nonpublish_valid:forall state output action local,
 warp_fold_launch_valid state->output<active->
 warp_fold_step families operation(updates output)subgroup_full32 action(warp_fold_warps state output)=Some local->
 warp_fold_published local=warp_fold_published(warp_fold_warps state output)->
 warp_fold_launch_valid
 {|warp_fold_warps:=warp_fold_set_warp(warp_fold_warps state)output local;warp_fold_write_log:=warp_fold_write_log state|}.
Proof.
 intros state output action local[Reach[Distinct[Values Bounds]]]Output Step Published.
 split.
 - intros other Other;cbn[warp_fold_warps];destruct(Nat.eq_dec other output)as[->|Different].
   + rewrite warp_fold_warp_set_selected;eapply WarpFoldAdvance;[apply Reach;exact Output|exact Step].
   + rewrite warp_fold_warp_set_other by exact Different;apply Reach;exact Other.
 - split;[exact Distinct|split;[|exact Bounds]].
   intros other result;cbn[warp_fold_warps warp_fold_write_log];destruct(Nat.eq_dec other output)as[->|Different].
   + rewrite warp_fold_warp_set_selected,Published;apply Values.
   + rewrite warp_fold_warp_set_other by exact Different;apply Values.
Qed.
Lemma warp_fold_launch_publish_valid:forall state output local,
 warp_fold_launch_valid state->output<active->
 warp_fold_step families operation(updates output)subgroup_full32 WarpFoldPublish(warp_fold_warps state output)=Some local->
 warp_fold_launch_valid
 {|warp_fold_warps:=warp_fold_set_warp(warp_fold_warps state)output local;
   warp_fold_write_log:=(output,warp_fold_values(warp_fold_lanes(warp_fold_warps state output)0))::warp_fold_write_log state|}.
Proof.
 intros state output local[Reach[Distinct[Values Bounds]]]Output Step.
 destruct(warp_fold_publish_values _ _ _ Step)as[Before Published].
 assert(Absent:~In output(map fst(warp_fold_write_log state))).
 { intros Member;apply in_map_iff in Member as[[other value][Same Member]];cbn in Same;subst other.
   apply(proj2(Values output value))in Member;rewrite Before in Member;discriminate. }
 split.
 - intros other Other;cbn[warp_fold_warps];destruct(Nat.eq_dec other output)as[->|Different].
   + rewrite warp_fold_warp_set_selected;eapply WarpFoldAdvance;[apply Reach;exact Output|exact Step].
   + rewrite warp_fold_warp_set_other by exact Different;apply Reach;exact Other.
 - split;[constructor;assumption|split].
   + intros other result;cbn[warp_fold_warps warp_fold_write_log];destruct(Nat.eq_dec other output)as[->|Different].
     * rewrite warp_fold_warp_set_selected,Published;split.
       -- intros Equal;injection Equal as <-;left;reflexivity.
       -- intros[Equal|Member];[injection Equal as <-;reflexivity|].
          apply(proj2(Values output result))in Member;rewrite Before in Member;discriminate.
     * rewrite warp_fold_warp_set_other by exact Different;split.
       -- intros Value;right;apply(proj1(Values other result));exact Value.
       -- intros[Equal|Member];[injection Equal as Equal _;congruence|apply(proj2(Values other result));exact Member].
   + constructor;assumption.
Qed.
Theorem warp_fold_launch_step_preserves_valid:forall state output action next,
 warp_fold_launch_valid state->warp_fold_launch_step families operation updates active output action state=Some next->
 warp_fold_launch_valid next.
Proof.
 intros state output action next Valid Step;unfold warp_fold_launch_step in Step.
 destruct(Nat.ltb output active)eqn:Output;[|discriminate];apply Nat.ltb_lt in Output.
 destruct(warp_fold_step families operation(updates output)subgroup_full32 action(warp_fold_warps state output))as[local|]eqn:Local;[|discriminate].
 injection Step as <-;destruct action.
 - eapply warp_fold_launch_nonpublish_valid;[exact Valid|exact Output|exact Local|].
   exact(warp_fold_nonpublish_frame _(WarpFoldLocal lane)_ _ ltac:(discriminate)Local).
 - eapply warp_fold_launch_nonpublish_valid;[exact Valid|exact Output|exact Local|].
   exact(warp_fold_nonpublish_frame _ WarpFoldRendezvous _ _ ltac:(discriminate)Local).
 - eapply warp_fold_launch_publish_valid;eassumption.
Qed.
Theorem warp_fold_launch_reachable_valid:forall state,
 warp_fold_launch_reachable families operation updates active initial state->warp_fold_launch_valid state.
Proof.
 intros state Reach;induction Reach;[apply warp_fold_launch_initial_valid|eapply warp_fold_launch_step_preserves_valid;eassumption].
Qed.
Theorem warp_fold_launch_publication_order:forall state,
 warp_fold_launch_reachable families operation updates active initial state->
 warp_fold_launch_finished active state->Permutation(map fst(warp_fold_write_log state))(seq 0 active).
Proof.
 intros state Reach Finished.
 destruct(warp_fold_launch_reachable_valid _ Reach)as[Local[Distinct[Values Bounds]]].
 apply NoDup_Permutation;[exact Distinct|apply seq_NoDup|].
 intros output;rewrite in_seq;split.
 - intros Member;rewrite Forall_forall in Bounds;specialize(Bounds output Member);lia.
 - intros[Low High];destruct(Finished output High)as[_[value Published]].
   apply in_map_iff;exists(output,value);split;[reflexivity|apply(proj1(Values _ _));exact Published].
Qed.
Theorem warp_fold_launch_each_publication_exact:forall state output result,
 warp_fold_launch_reachable families operation updates active initial state->
 In(output,result)(warp_fold_write_log state)->
 result=warp_fold_roots families operation(updates output)(indices output)seeds.
Proof.
 intros state output result Reach Member.
 destruct(warp_fold_launch_reachable_valid _ Reach)as[Local[Distinct[Values Bounds]]].
 assert(Output:output<active).
 { rewrite Forall_forall in Bounds;apply Bounds;apply in_map_iff;exists(output,result);auto. }
 eapply warp_fold_publication_exact;[exact seeds_length|exact families_positive| |apply Local;exact Output|].
 - intros;apply updates_length;assumption.
 - apply(proj2(Values _ _));exact Member.
Qed.

Definition warp_fold_source_payload(payload:nat->list Z->list Z)output:=
 payload output(warp_fold_roots families operation(updates output)(indices output)seeds).
Lemma warp_fold_log_exact_payloads:forall payload log,
 Forall(fun entry=>snd entry=warp_fold_roots families operation(updates(fst entry))(indices(fst entry))seeds)log->
 forall cells address,warp_fold_log_cells payload log cells address=
 warp_fold_reference_cells(warp_fold_source_payload payload)(map fst log)cells address.
Proof.
 intros payload log Values;induction Values as[|[output result]rest Value Tail IH];intros cells address;[reflexivity|].
 cbn[warp_fold_log_cells warp_fold_reference_cells map fst snd];cbn[fst snd]in Value.
 unfold warp_fold_source_payload at 1;rewrite Value;apply warp_fold_write_cells_equiv;intros;apply IH.
Qed.
(** Every complete launch writes exactly the source payload of each active
    output, independently of the interleaving. *)
Theorem warp_fold_complete_launch_bytes:forall payload state,
 warp_fold_launch_reachable families operation updates active initial state->
 warp_fold_launch_finished active state->
 (forall output,List.length(warp_fold_source_payload payload output)=4)->
 forall cells address,
 warp_fold_log_cells payload(warp_fold_write_log state)cells address=
 warp_fold_reference_cells(warp_fold_source_payload payload)(seq 0 active)cells address.
Proof.
 intros payload state Reach Finished Length cells address.
 rewrite(warp_fold_log_exact_payloads payload(warp_fold_write_log state)).
 - apply warp_fold_reference_cells_permutation;[exact Length|eapply warp_fold_launch_publication_order;eassumption].
 - apply Forall_forall;intros[output result]Member;cbn[fst snd];eapply warp_fold_launch_each_publication_exact;eassumption.
Qed.
Definition warp_fold_launch_work state:=
 fold_right Nat.add 0(map(fun output=>warp_fold_work families(warp_fold_warps state output))(seq 0 active)).
Theorem warp_fold_launch_step_work_decreases:forall state output action next,
 warp_fold_launch_step families operation updates active output action state=Some next->
 warp_fold_launch_work next<warp_fold_launch_work state.
Proof.
 intros state output action next Step;unfold warp_fold_launch_step in Step.
 destruct(Nat.ltb output active)eqn:Output;[|discriminate];apply Nat.ltb_lt in Output.
 destruct(warp_fold_step families operation(updates output)subgroup_full32 action(warp_fold_warps state output))as[local|]eqn:Local;[|discriminate].
 injection Step as <-;unfold warp_fold_launch_work.
 eapply warp_fold_work_one_changed with(selected:=output).
 - apply in_seq;lia.
 - apply seq_NoDup.
 - intros other Different;cbn[warp_fold_warps];rewrite warp_fold_warp_set_other by exact Different;reflexivity.
 - cbn[warp_fold_warps];rewrite warp_fold_warp_set_selected;eapply warp_fold_step_work_decreases;exact Local.
Qed.
Lemma warp_fold_launch_finishedb_exact:forall state,
 warp_fold_launch_finishedb active state=true<->warp_fold_launch_finished active state.
Proof.
 intros state;unfold warp_fold_launch_finishedb,warp_fold_launch_finished;rewrite forallb_forall.
 split;intros All output Bound.
 - apply warp_fold_finishedb_exact,All;apply in_seq;lia.
 - apply warp_fold_finishedb_exact,All;apply in_seq in Bound;lia.
Qed.
Theorem warp_fold_launch_valid_progress:forall state,
 warp_fold_launch_valid state->~warp_fold_launch_finished active state->
 exists output action next,warp_fold_launch_step families operation updates active output action state=Some next.
Proof.
 intros state Valid Unfinished.
 destruct(existsb(fun output=>negb(warp_fold_finishedb(warp_fold_warps state output)))(seq 0 active))eqn:Enabled.
 - apply existsb_exists in Enabled as[output[Member NotDone]];apply Bool.negb_true_iff in NotDone;apply in_seq in Member.
   destruct Valid as[Reach _].
   pose proof(warp_fold_reachable_valid families operation(updates output)(indices output)seeds seeds_length families_positive
    (fun lane index values Length=>updates_length output lane index values Length)_ _(Reach output ltac:(lia)))as LocalValid.
   destruct(warp_fold_valid_progress families operation(updates output)(indices output)seeds seeds_length families_positive
    _ LocalValid
    ltac:(intro Done;apply warp_fold_finishedb_exact in Done;congruence))as[action[local Step]].
   exists output,action,{|warp_fold_warps:=warp_fold_set_warp(warp_fold_warps state)output local;
    warp_fold_write_log:=match action with
    | WarpFoldPublish=>(output,warp_fold_values(warp_fold_lanes(warp_fold_warps state output)0))::warp_fold_write_log state
    | _=>warp_fold_write_log state end|}.
   unfold warp_fold_launch_step;rewrite(proj2(Nat.ltb_lt output active)ltac:(lia)),Step;reflexivity.
 - exfalso;apply Unfinished;intros output Output;apply warp_fold_finishedb_exact.
   destruct(warp_fold_finishedb(warp_fold_warps state output))eqn:Done;[reflexivity|].
   assert(Found:existsb(fun selected=>negb(warp_fold_finishedb(warp_fold_warps state selected)))(seq 0 active)=true).
   { apply existsb_exists;exists output;split;[apply in_seq;lia|rewrite Done;reflexivity]. } congruence.
Qed.
Theorem warp_fold_launch_valid_completes:forall state,
 warp_fold_launch_valid state->exists actions final,
 warp_fold_launch_run families operation updates active actions state=Some final /\warp_fold_launch_finished active final.
Proof.
 intros state Valid.
 assert(Complete:forall work state,warp_fold_launch_work state<=work->warp_fold_launch_valid state->
  exists actions final,warp_fold_launch_run families operation updates active actions state=Some final /\warp_fold_launch_finished active final).
 { induction work using lt_wf_ind;intros current Budget Invariant.
   destruct(warp_fold_launch_finishedb active current)eqn:Done.
   - exists [],current;split;[reflexivity|apply warp_fold_launch_finishedb_exact;exact Done].
   - destruct(warp_fold_launch_valid_progress _ Invariant
      ltac:(intro Finished;apply warp_fold_launch_finishedb_exact in Finished;congruence))as[output[action[next Step]]].
     pose proof(warp_fold_launch_step_work_decreases _ _ _ _ Step)as Less.
     destruct(H(warp_fold_launch_work next)ltac:(lia)next(Nat.le_refl _)
       (warp_fold_launch_step_preserves_valid _ _ _ _ Invariant Step))as[actions[final[Run Finished]]].
     exists((output,action)::actions),final;split;[|exact Finished].
     cbn[warp_fold_launch_run];rewrite Step;exact Run. }
 exact(Complete(warp_fold_launch_work state)state(Nat.le_refl _)Valid).
Qed.
Theorem warp_fold_launch_every_maximal_execution_finishes:forall state,
 warp_fold_launch_reachable families operation updates active initial state->
 (forall output action next,warp_fold_launch_step families operation updates active output action state<>Some next)->
 warp_fold_launch_finished active state.
Proof.
 intros state Reach Maximal;destruct(warp_fold_launch_finishedb active state)eqn:Finished.
 - apply warp_fold_launch_finishedb_exact;exact Finished.
 - exfalso;destruct(warp_fold_launch_valid_progress _(warp_fold_launch_reachable_valid _ Reach)
    ltac:(intro Done;apply warp_fold_launch_finishedb_exact in Done;congruence))as[output[action[next Step]]].
   exact(Maximal _ _ _ Step).
Qed.

(** Physical geometry: [warps] complete warps per block, one writer each. *)
Variable warps grid:nat.
Hypothesis warps_positive:0<warps.
Hypothesis geometry:active<=warps*grid.
Lemma warp_fold_warp_coordinates:forall warp lane,
 lane<32->(32*warp+lane)/32=warp /\(32*warp+lane)mod 32=lane.
Proof.
 intros warp lane Lane;split.
 - symmetry;apply Nat.div_unique with(r:=lane);nia.
 - replace(32*warp+lane)with(lane+warp*32)by nia;rewrite Nat.Div0.mod_add;apply Nat.mod_small;exact Lane.
Qed.
Theorem warp_fold_physical_action_complete:forall output action state next,
 warp_fold_launch_step families operation updates active output action state=Some next->
 exists physical,warp_fold_physical_decode warps grid physical=Some(output,action) /\
 warp_fold_physical_step families operation updates active warps grid physical state=Some next.
Proof.
 intros output action state next Step.
 assert(Output:output<active).
 { unfold warp_fold_launch_step in Step;destruct(output<?active)eqn:Bound;[apply Nat.ltb_lt;exact Bound|discriminate]. }
 assert(Division:output=warps*(output/warps)+output mod warps)by(apply Nat.div_mod;lia).
 assert(Remainder:output mod warps<warps)by(apply Nat.mod_upper_bound;lia).
 assert(Block:(output/warps<?grid)=true).
 { apply Nat.ltb_lt;apply Nat.Div0.div_lt_upper_bound;lia. }
 assert(Warp:(output mod warps<?warps)=true)by(apply Nat.ltb_lt;exact Remainder).
 assert(Coordinates:warps*(output/warps)+output mod warps=output)by lia.
 assert(Decode:exists physical,warp_fold_physical_decode warps grid physical=Some(output,action)).
 { destruct action.
   - assert(Lane:lane<32).
     { unfold warp_fold_launch_step in Step;destruct(output<?active);[|discriminate].
       unfold warp_fold_step in Step;rewrite warp_fold_full_configuration in Step.
       unfold warp_fold_local_step in Step.
       destruct(lane<?32)eqn:Bound;[apply Nat.ltb_lt;exact Bound|discriminate]. }
     exists(WarpFoldPhysicalLocal(output/warps)(32*(output mod warps)+lane)).
     unfold warp_fold_physical_decode,warp_fold_output,warp_fold_lane_id.
     destruct(warp_fold_warp_coordinates(output mod warps)lane Lane)as[Owner Id].
     rewrite Block,(proj2(Nat.ltb_lt _ _)(ltac:(nia):32*(output mod warps)+lane<32*warps)),Owner,Id,Coordinates;reflexivity.
   - exists(WarpFoldPhysicalExchange(output/warps)(output mod warps));unfold warp_fold_physical_decode;rewrite Block,Warp,Coordinates;reflexivity.
   - exists(WarpFoldPhysicalPublish(output/warps)(output mod warps));unfold warp_fold_physical_decode;rewrite Block,Warp,Coordinates;reflexivity. }
 destruct Decode as[physical Decode];exists physical;split;[exact Decode|unfold warp_fold_physical_step;rewrite Decode;exact Step].
Qed.
Theorem warp_fold_physical_run_reachable:forall actions state final,
 warp_fold_launch_reachable families operation updates active initial state->
 warp_fold_physical_run families operation updates active warps grid actions state=Some final->
 warp_fold_launch_reachable families operation updates active initial final.
Proof.
 induction actions as[|action following IH];intros state final Reach Run.
 - injection Run as <-;exact Reach.
 - cbn[warp_fold_physical_run]in Run.
   destruct(warp_fold_physical_step families operation updates active warps grid action state)as[next|]eqn:Step;[|discriminate].
   unfold warp_fold_physical_step in Step;destruct(warp_fold_physical_decode warps grid action)as[[output local]|];[|discriminate].
   eapply IH;[eapply WarpFoldLaunchAdvance;[exact Reach|exact Step]|exact Run].
Qed.
Theorem warp_fold_physical_implements_launch_run:forall actions state final,
 warp_fold_launch_run families operation updates active actions state=Some final->
 exists physical,warp_fold_physical_run families operation updates active warps grid physical state=Some final.
Proof.
 induction actions as[|[output action]following IH];intros state final Run.
 - injection Run as <-;exists[];reflexivity.
 - cbn[warp_fold_launch_run]in Run;destruct(warp_fold_launch_step families operation updates active output action state)as[next|]eqn:Step;[|discriminate].
   destruct(warp_fold_physical_action_complete _ _ _ _ Step)as[physical[Decode Physical]].
   destruct(IH _ _ Run)as[rest Rest];exists(physical::rest);cbn[warp_fold_physical_run];rewrite Physical;exact Rest.
Qed.
Theorem warp_fold_physical_complete:
 exists actions final,warp_fold_physical_run families operation updates active warps grid actions initial=Some final /\
 warp_fold_launch_finished active final.
Proof.
 destruct(warp_fold_launch_valid_completes _ warp_fold_launch_initial_valid)as[actions[final[Run Finished]]].
 destruct(warp_fold_physical_implements_launch_run _ _ _ Run)as[physical RunPhysical];exists physical,final;auto.
Qed.
Theorem warp_fold_physical_every_maximal_execution_finishes:forall state,
 warp_fold_launch_reachable families operation updates active initial state->
 (forall action next,warp_fold_physical_step families operation updates active warps grid action state<>Some next)->
 warp_fold_launch_finished active state.
Proof.
 intros state Reach Maximal.
 eapply warp_fold_launch_every_maximal_execution_finishes;[exact Reach|].
 intros output action next Step;destruct(warp_fold_physical_action_complete _ _ _ _ Step)as[physical[Decode Physical]].
 exact(Maximal _ _ Physical).
Qed.
(** The complete physical statement: some schedule finishes, and every
    finite maximal schedule finishes with the source payload of every output. *)
Theorem warp_fold_physical_bytes:forall payload,
 (forall output,List.length(warp_fold_source_payload payload output)=4)->
 (exists actions state,warp_fold_physical_run families operation updates active warps grid actions initial=Some state /\
  warp_fold_launch_finished active state /\forall cells address,
  warp_fold_log_cells payload(warp_fold_write_log state)cells address=
  warp_fold_reference_cells(warp_fold_source_payload payload)(seq 0 active)cells address) /\
 (forall actions state,warp_fold_physical_run families operation updates active warps grid actions initial=Some state->
  (forall action next,warp_fold_physical_step families operation updates active warps grid action state<>Some next)->
  warp_fold_launch_finished active state /\forall cells address,
  warp_fold_log_cells payload(warp_fold_write_log state)cells address=
  warp_fold_reference_cells(warp_fold_source_payload payload)(seq 0 active)cells address).
Proof.
 intros payload Length;split.
 - destruct warp_fold_physical_complete as[actions[state[Run Finished]]].
   exists actions,state;split;[exact Run|split;[exact Finished|]].
   apply warp_fold_complete_launch_bytes;[eapply warp_fold_physical_run_reachable;[constructor|exact Run]|exact Finished|exact Length].
 - intros actions state Run Maximal.
   assert(Reach:warp_fold_launch_reachable families operation updates active initial state)
    by(eapply warp_fold_physical_run_reachable;[constructor|exact Run]).
   pose proof(warp_fold_physical_every_maximal_execution_finishes _ Reach Maximal)as Finished.
   split;[exact Finished|apply warp_fold_complete_launch_bytes;assumption].
Qed.
End Launch.
