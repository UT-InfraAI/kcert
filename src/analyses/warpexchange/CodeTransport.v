(** * One straight-line code in two environments
    [ct_run]: code that returns in a first environment also runs, as thread
    steps, in a second one that holds the same values. The second may hold
    more values, another context, and other contents in the [shifted]
    registers: i32 accumulators that differ by a constant [shift]. The two
    memories may differ in the [forbidden] allocation, which the code must not read. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeTypes RuntimeBinding RuntimeMemory FloatingOps
  Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses Require Import phases.PhaseRun phases.SegmentRun phases.SegmentFold prefix.PrefixExecution.
Import ListNotations.
Open Scope nat_scope.

Definition ct_memb id ids := existsb (Nat.eqb id) ids.
Definition ct_apart ids shifted := forallb (fun id=>negb (ct_memb id shifted)) ids.
Lemma ct_memb_spec : forall id ids, ct_memb id ids=true <-> In id ids.
Proof.
  intros;unfold ct_memb;rewrite existsb_exists;split;[intros [other [Member Same]];apply Nat.eqb_eq in Same;subst;exact Member|].
  intros Member;exists id;split;[exact Member|apply Nat.eqb_refl].
Qed.
Lemma ct_apart_spec : forall ids shifted, ct_apart ids shifted=true -> forall id,In id ids -> ~In id shifted.
Proof.
  intros ids shifted Apart id Member Shifted;unfold ct_apart in Apart;rewrite forallb_forall in Apart.
  specialize (Apart id Member);rewrite (proj2 (ct_memb_spec _ _) Shifted) in Apart;discriminate.
Qed.

Definition ct_addb operation := match scalar_instruction operation,scalar_operands operation,scalar_result operation,scalar_properties operation with
  | Binary Add,[Integer W32;Integer W32],Integer W32,[]=>true | _,_,_,_=>false end.
Definition ct_flow_instruction views shifted instruction := match instruction with
  | ScalarInstruction result operation operands=>if ct_apart operands shifted then Some shifted else
    match operands with
    | [first;second]=>if ct_addb operation && ct_memb first shifted && negb (ct_memb second shifted) then Some (result::shifted) else None
    | _=>None end
  | LoadInstruction _ view indices=>if ct_memb view views && ct_apart (view::indices) shifted then Some shifted else None
  | FloatingInstruction _ _ operands=>if ct_apart operands shifted then Some shifted else None
  | _=>None end.
Fixpoint ct_flow views shifted code := match code with
  | []=>Some shifted
  | instruction::rest=>match ct_flow_instruction views shifted instruction with Some next=>ct_flow views next rest | None=>None end end.
Definition ct_defines instruction := match instruction with
  | ScalarInstruction id _ _ | LoadInstruction id _ _ | FloatingInstruction id _ _=>[id] | _=>[] end.

Section Transport.
Variable cfg:byte_memory_config.
Variables first_context context:thread_execution_context.
Variables before memory:byte_memory.
Variable forbidden:nat.
Hypothesis agree:forall id,id<>forbidden -> before id=memory id.
Hypothesis checked:check_execution_context Index64 context=Returned tt.
Hypothesis global:forall id allocation,memory id=Some allocation -> allocation_domain allocation=GlobalDomain.
Variable shift:Z.
Local Notation modulus:=4294967296%Z.
Local Notation i32 value:=(ScalarBinding (Bits (Integer W32) value)).

Lemma ct_load_context : forall view args layout,runtime_view_layout view=Some layout -> view_allocation layout<>forbidden ->
  eval_runtime_memref_load Index64 cfg (execution_access_context first_context) before view args=
  eval_runtime_memref_load Index64 cfg (execution_access_context context) memory view args.
Proof.
  intros view args layout Layout Apart.
  assert (Byte:forall offset width, eval_byte_load Index64 cfg (execution_access_context first_context) before (view_allocation layout) offset width=
    eval_byte_load Index64 cfg (execution_access_context context) memory (view_allocation layout) offset width).
  { intros offset width;unfold eval_byte_load;rewrite (agree _ Apart);destruct (memory (view_allocation layout)) as [allocation|] eqn:Found;[|reflexivity].
    unfold byte_access_check;rewrite (global _ _ Found);reflexivity. }
  rewrite !runtime_load_erasure_equation;destruct (runtime_view_check view);[|reflexivity];rewrite Layout.
  replace (eval_memref_load Index64 cfg (execution_access_context first_context) before layout args) with
    (eval_memref_load Index64 cfg (execution_access_context context) memory layout args);[reflexivity|].
  assert (Admit:admit_descriptor Index64 cfg before layout=admit_descriptor Index64 cfg memory layout).
  { unfold admit_descriptor;rewrite (agree _ Apart);reflexivity. }
  unfold eval_memref_load;rewrite Admit;destruct (admit_descriptor Index64 cfg memory layout);try reflexivity.
  destruct (resolve_memref_access Index64 layout args) as [offset|r| |r|r];try reflexivity;symmetry;exact (Byte offset (view_element layout)).
Qed.

(** Accumulator values. Poison stays poison. *)
Definition ct_shift first second := match first with
  | Bits ty value=>ty=Integer W32 /\ (0<=value<modulus)%Z /\ second=Bits (Integer W32) ((value+shift) mod modulus)%Z
  | Poison ty=>ty=Integer W32 /\ second=Poison (Integer W32) end.

Record ct_related shifted (first second:runtime_environment) : Prop := {
  ct_same:forall id value,first id=Some value -> ~In id shifted -> second id=Some value;
  ct_shifted:forall id,In id shifted -> exists a b,first id=Some (ScalarBinding a) /\ second id=Some (ScalarBinding b) /\ ct_shift a b;
}.

Lemma ct_lookup_scalars : forall shifted first second ids values, ct_related shifted first second ->
  ct_apart ids shifted=true -> lookup_scalars first ids=Returned values -> lookup_scalars second ids=Returned values.
Proof.
  intros shifted first second ids;induction ids as [|id ids IH];intros values Related Apart Lookup;[exact Lookup|].
  cbn [lookup_scalars] in Lookup |- *;cbn [ct_apart forallb] in Apart;apply Bool.andb_true_iff in Apart as [Here Apart].
  destruct (first id) as [binding|] eqn:Found;[|discriminate].
  rewrite (ct_same _ _ _ Related _ _ Found) by (intros Wrong;rewrite (proj2 (ct_memb_spec _ _) Wrong) in Here;discriminate).
  destruct binding;try discriminate;destruct (lookup_scalars first ids) as [rest|r| |r|r];try discriminate.
  rewrite (IH rest Related Apart eq_refl);exact Lookup.
Qed.
Lemma ct_lookup_bindings : forall shifted first second ids values, ct_related shifted first second ->
  ct_apart ids shifted=true -> lookup_bindings first ids=Returned values -> lookup_bindings second ids=Returned values.
Proof.
  intros shifted first second ids;induction ids as [|id ids IH];intros values Related Apart Lookup;[exact Lookup|].
  cbn [lookup_bindings] in Lookup |- *;cbn [ct_apart forallb] in Apart;apply Bool.andb_true_iff in Apart as [Here Apart].
  destruct (first id) as [binding|] eqn:Found;[|discriminate].
  rewrite (ct_same _ _ _ Related _ _ Found) by (intros Wrong;rewrite (proj2 (ct_memb_spec _ _) Wrong) in Here;discriminate).
  destruct (lookup_bindings first ids) as [rest|r| |r|r];try discriminate;rewrite (IH rest Related Apart eq_refl);exact Lookup.
Qed.

Lemma ct_bind : forall shifted first second id value local, ct_related shifted first second -> second id=None ->
  bind_fresh first id value=Returned local -> exists after,bind_fresh second id value=Returned after /\ ct_related shifted local after.
Proof.
  intros shifted first second id value local Related Open Bind;unfold bind_fresh in *.
  destruct (first id) eqn:Free;[discriminate|];injection Bind as <-;rewrite Open.
  eexists;split;[reflexivity|];constructor.
  - intros other found Other Apart;cbn beta in *;destruct (Nat.eqb other id);[exact Other|exact (ct_same _ _ _ Related _ _ Other Apart)].
  - intros other Shifted;destruct (ct_shifted _ _ _ Related _ Shifted) as [a [b [First [Second Shift]]]];exists a,b.
    destruct (Nat.eqb_spec other id) as [->|_];[congruence|auto].
Qed.
(** A new accumulator. *)
Lemma ct_bind_shifted : forall shifted first second id a b local, ct_related shifted first second -> second id=None ->
  ct_shift a b -> bind_fresh first id (ScalarBinding a)=Returned local ->
  exists after,bind_fresh second id (ScalarBinding b)=Returned after /\ ct_related (id::shifted) local after.
Proof.
  intros shifted first second id a b local Related Open Shift Bind;unfold bind_fresh in *.
  destruct (first id) eqn:Free;[discriminate|];injection Bind as <-;rewrite Open.
  eexists;split;[reflexivity|];constructor.
  - intros other found Other Apart;cbn beta in *;destruct (Nat.eqb_spec other id) as [->|Different];[destruct Apart;left;reflexivity|].
    apply (ct_same _ _ _ Related _ _ Other);intros Wrong;apply Apart;right;exact Wrong.
  - intros other Shifted;destruct (Nat.eqb_spec other id) as [->|Different];[exists a,b;auto|].
    destruct Shifted as [->|Shifted];[contradiction|exact (ct_shifted _ _ _ Related _ Shifted)].
Qed.

Lemma ct_addb_spec : forall operation,ct_addb operation=true ->
  operation={|scalar_instruction:=Binary Add;scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W32;scalar_properties:=[]|}.
Proof.
  intros [opcode operands result properties] Add;unfold ct_addb in Add;cbn [scalar_instruction scalar_operands scalar_result scalar_properties] in Add.
  destruct opcode as [|code| | | |];try discriminate;destruct code;try discriminate.
  destruct operands as [|[[]|] [|[[]|] [|]]];try discriminate;destruct result as [[]|];try discriminate;destruct properties;[reflexivity|discriminate].
Qed.
Lemma ct_wf : forall value,value_wfb Index64 (Bits (Integer W32) value)=true <-> (0<=value<modulus)%Z.
Proof. intros;unfold value_wfb;rewrite Bool.andb_true_iff,Z.leb_le,Z.ltb_lt;reflexivity. Qed.
Lemma ct_add : forall operation a b right value,ct_addb operation=true -> ct_shift a b ->
  eval_scalar Index64 operation [a;right]=Returned value -> exists other,
  eval_scalar Index64 operation [b;right]=Returned other /\ ct_shift value other.
Proof.
  intros operation a b right value Add Shift Eval;rewrite (ct_addb_spec _ Add) in *;clear operation Add.
  unfold eval_scalar in *;cbn [validate_scalar_operation scalar_instruction scalar_operands scalar_result scalar_properties] in *.
  change (validate_scalar_operation Index64 _) with true in *;cbn iota in *;cbn [scalar_arguments_check] in *.
  destruct (scalar_type_eqb (value_type right) (Integer W32) && value_wfb Index64 right && true) eqn:Right;
    [|rewrite Bool.andb_false_r in Eval;discriminate].
  destruct (_&&true) in Eval;[|discriminate].
  destruct a as [ty x|ty];cbn [ct_shift] in Shift.
  - destruct Shift as [-> [Range ->]];assert (Low:(0<=(x+shift) mod modulus<modulus)%Z) by (apply Z.mod_pos_bound;lia).
    rewrite (proj2 (ct_wf _) Low);cbn [value_type];change (scalar_type_eqb (Integer W32) (Integer W32)) with true;cbn [andb].
    cbn [eval_scalar_payload scalar_instruction payload_of eval_binary_payload] in *.
    destruct right as [other y|other];cbn [payload_of eval_binary_payload bind_execution pack_scalar] in *;injection Eval as <-;
      (eexists;split;[reflexivity|]);cbn [ct_shift scalar_result pack_scalar];[|split;reflexivity].
    unfold make_bits,normalize_bits;cbn [ct_shift];split;[reflexivity|];split;[apply Z.mod_pos_bound;reflexivity|].
    f_equal;change (scalar_modulus Index64 (Integer W32)) with modulus.
    rewrite Zplus_mod_idemp_l,Zplus_mod_idemp_l;f_equal;lia.
  - destruct Shift as [-> ->];cbn [eval_scalar_payload scalar_instruction payload_of eval_binary_payload value_type value_wfb] in *.
    change (scalar_type_eqb (Integer W32) (Integer W32)) with true;cbn [andb].
    destruct right as [other y|other];cbn [payload_of eval_binary_payload bind_execution pack_scalar] in *;injection Eval as <-;
      (eexists;split;[reflexivity|]);cbn [ct_shift scalar_result pack_scalar];split;reflexivity.
Qed.

Variable views:list nat.
Definition ct_views (env:runtime_environment) := forall view,In view views -> exists binding,env view=Some binding /\
  forall layout,runtime_view_layout binding=Some layout -> view_allocation layout<>forbidden.
Definition ct_reads steps := forall event,In event (run_events steps) -> event_mode event=ReadAccess /\ event_allocation event<>forbidden.
Lemma ct_views_bind : forall env id value local,ct_views env -> bind_fresh env id value=Returned local -> ct_views local.
Proof.
  intros env id value local Views Bind view Member;destruct (Views view Member) as [binding [Found Apart]];exists binding;split;[|exact Apart].
  unfold bind_fresh in Bind;destruct (env id) eqn:Free;[discriminate|];injection Bind as <-.
  destruct (Nat.eqb_spec view id) as [->|_];[congruence|exact Found].
Qed.
Lemma ct_load_event : forall owner view args value event layout,
  traced_runtime_memref_load Index64 cfg owner memory view args=Returned (value,event) -> runtime_view_layout view=Some layout ->
  event_mode event=ReadAccess /\ event_allocation event=view_allocation layout.
Proof.
  intros owner view args value event layout Load Layout;unfold traced_runtime_memref_load in Load;destruct (runtime_view_check view);[|discriminate].
  rewrite Layout in Load;destruct (traced_memref_load _ _ _ _ _ _) as [[raw actual]|r| |r|r] eqn:Traced;try discriminate.
  cbn [bind_execution] in Load;destruct (runtime_load_value view raw);try discriminate;injection Load as _ <-.
  destruct (traced_memref_load_faithful _ _ _ _ _ _ _ _ Traced) as [_ [[Mode _] [_ [Allocation _]]]];auto.
Qed.

Lemma ct_bind_frame : forall env id value local,bind_fresh env id value=Returned local -> forall other,~In other [id] -> local other=env other.
Proof.
  intros env id value local Bind other Apart;unfold bind_fresh in Bind;destruct (env id);[discriminate|];injection Bind as <-.
  destruct (Nat.eqb_spec other id) as [->|_];[destruct Apart;left;reflexivity|reflexivity].
Qed.

Lemma NoDup_app_disjoint : forall (first second:list nat),NoDup (first++second) -> forall id,In id first -> ~In id second.
Proof.
  induction first as [|head first IH];intros second Distinct id [];cbn [app] in Distinct;apply NoDup_cons_iff in Distinct as [Apart Distinct].
  - subst head;intros Wrong;apply Apart;apply in_or_app;right;exact Wrong.
  - exact (IH second Distinct id H).
Qed.

Theorem ct_run : forall code fuel expected types shifted later first second remaining local final,
  ct_flow views shifted code=Some later -> NoDup (flat_map ct_defines code) ->
  (forall id,In id (flat_map ct_defines code) -> second id=None) -> ct_related shifted first second -> ct_views second ->
  eval_instruction_prefix fuel Index64 cfg first_context code first before=Returned (remaining,(local,final)) ->
  final=before /\ exists steps after,code_run Index64 cfg context expected types code second memory steps after memory /\
    ct_related later local after /\ ct_views after /\ ct_reads steps /\
    forall id,~In id (flat_map ct_defines code) -> after id=second id.
Proof.
  induction code as [|instruction code IH];intros fuel expected types shifted later first second remaining local final Flow Distinct Open Related Views Run.
  - cbn [ct_flow] in Flow;injection Flow as <-;cbn [eval_instruction_prefix] in Run;injection Run as _ <- <-;split;[reflexivity|].
    exists [],second;split;[apply code_run_nil|];split;[exact Related|];split;[exact Views|split;[intros event []|reflexivity]].
  - cbn [ct_flow] in Flow;destruct (ct_flow_instruction views shifted instruction) as [middle|] eqn:Here;[|discriminate].
    cbn [eval_instruction_prefix] in Run;destruct (check_execution_context Index64 first_context) as [[]|r| |r|r] eqn:First_checked;try discriminate.
    cbn [bind_execution] in Run;destruct fuel as [|fuel];[discriminate|].
    destruct (eval_instruction_in_context Index64 cfg first_context fuel (eval_region_in_context fuel Index64 cfg first_context) instruction first before)
      as [[next state]|r| |r|r] eqn:Step;try discriminate;cbn [bind_execution] in Run.
    cbn [flat_map] in Distinct,Open.
    assert (Own:forall id,In id (ct_defines instruction) -> second id=None) by (intros;apply Open;apply in_or_app;left;assumption).
    assert (One:state=before /\ exists observation after,
      (forall rest,segment_run Index64 cfg context expected types (RegionDo instruction rest) second memory [observation] rest after memory) /\
      ct_related middle next after /\ ct_views after /\ ct_reads [observation] /\
      forall other,~In other (ct_defines instruction) -> after other=second other).
    { unfold eval_instruction_in_context in Step;rewrite First_checked in Step;cbn [bind_execution] in Step.
      assert (Silent:ct_reads [None]) by (intros event []).
      destruct instruction as [id operation operands|id view indices|view value indices|id view dimension|id source ty|id source offsets sizes strides ty|
        id operation operands|operation operands|condition results branch_types yes no|lower upper stride induction arguments initial results carried body|
        id operation operands|name];try discriminate;cbn [ct_flow_instruction ct_defines] in Here,Own.
      - destruct (lookup_scalars first operands) as [args|r| |r|r] eqn:Args;try discriminate;cbn [bind_execution] in Step.
        destruct (eval_scalar Index64 operation args) as [value|r| |r|r] eqn:Value;try discriminate;cbn [bind_execution] in Step.
        destruct (bind_fresh first id (ScalarBinding value)) as [bound|r| |r|r] eqn:Bind;try discriminate;injection Step as <- <-;split;[reflexivity|].
        assert (Run_scalar:forall args' value' after,lookup_scalars second operands=Returned args' -> eval_scalar Index64 operation args'=Returned value' ->
          bind_fresh second id (ScalarBinding value')=Returned after -> forall rest,
          segment_run Index64 cfg context expected types (RegionDo (ScalarInstruction id operation operands) rest) second memory [None] rest after memory).
        { intros args' value' after Args' Value' Bind' rest;apply segment_primitive;[reflexivity|exact checked| |intros;reflexivity].
          unfold eval_instruction_in_context;rewrite checked;cbn [bind_execution];rewrite Args';cbn [bind_execution];rewrite Value';
            cbn [bind_execution];rewrite Bind';reflexivity. }
        destruct (ct_apart operands shifted) eqn:Apart.
        + injection Here as <-;destruct (ct_bind _ _ _ _ _ _ Related (Own _ (or_introl eq_refl)) Bind) as [after [Bind' Related']].
          exists None,after;split;[exact (Run_scalar _ _ _ (ct_lookup_scalars _ _ _ _ _ Related Apart Args) Value Bind')|].
          split;[exact Related'|split;[exact (ct_views_bind _ _ _ _ Views Bind')|split;[exact Silent|exact (ct_bind_frame _ _ _ _ Bind')]]].
        + destruct operands as [|left [|right [|]]];try discriminate.
          destruct (ct_addb operation && ct_memb left shifted && negb (ct_memb right shifted)) eqn:Add;[|discriminate];injection Here as <-.
          apply Bool.andb_true_iff in Add as [Add Plain];apply Bool.andb_true_iff in Add as [Add Member];apply ct_memb_spec in Member.
          destruct (ct_shifted _ _ _ Related _ Member) as [a [b [First [Second Shift]]]].
          cbn [lookup_scalars] in Args;rewrite First in Args.
          destruct (first right) as [[term| | |]|] eqn:Term;try discriminate;cbn [bind_execution] in Args;injection Args as <-.
          assert (Term':second right=Some (ScalarBinding term)).
          { apply (ct_same _ _ _ Related _ _ Term);intros Wrong;rewrite (proj2 (ct_memb_spec _ _) Wrong) in Plain;discriminate. }
          destruct (ct_add _ _ _ _ _ Add Shift Value) as [other [Value' Shift']].
          destruct (ct_bind_shifted _ _ _ _ _ _ _ Related (Own _ (or_introl eq_refl)) Shift' Bind) as [after [Bind' Related']].
          exists None,after;split;[eapply Run_scalar;[cbn [lookup_scalars];rewrite Second,Term';reflexivity|exact Value'|exact Bind']|].
          split;[exact Related'|split;[exact (ct_views_bind _ _ _ _ Views Bind')|split;[exact Silent|exact (ct_bind_frame _ _ _ _ Bind')]]].
      - destruct (ct_memb view views) eqn:Known;[|discriminate];apply ct_memb_spec in Known;cbn [andb] in Here.
        destruct (ct_apart (view::indices) shifted) eqn:Apart;[|discriminate];injection Here as <-.
        cbn [ct_apart forallb] in Apart;apply Bool.andb_true_iff in Apart as [View Apart].
        destruct (lookup_runtime_view first view) as [binding|r| |r|r] eqn:Lookup;try discriminate;cbn [bind_execution] in Step.
        destruct (lookup_scalars first indices) as [args|r| |r|r] eqn:Args;try discriminate;cbn [bind_execution] in Step.
        assert (Same:lookup_runtime_view second view=Returned binding /\ second view=Some binding).
        { unfold lookup_runtime_view in *;destruct (first view) as [found|] eqn:Found;[|discriminate].
          rewrite (ct_same _ _ _ Related _ _ Found) by (intros Wrong;rewrite (proj2 (ct_memb_spec _ _) Wrong) in View;discriminate).
          destruct found;try discriminate;injection Lookup as <-;auto. }
        destruct Same as [Lookup' Found'];pose proof (ct_lookup_scalars _ _ _ _ _ Related Apart Args) as Args'.
        destruct (Views view Known) as [binding' [Found'' Outside]];rewrite Found' in Found'';injection Found'' as <-.
        destruct (runtime_view_layout binding) as [layout|] eqn:Layout;
          [|rewrite runtime_load_erasure_equation,Layout in Step;destruct (runtime_view_check binding);discriminate].
        specialize (Outside _ eq_refl);rewrite (ct_load_context _ _ _ Layout Outside) in Step.
        destruct (eval_runtime_memref_load _ _ _ _ _ _) as [value|r| |r|r] eqn:Load;try discriminate.
        cbn [bind_execution] in Step;destruct (bind_fresh first id value) as [bound|r| |r|r] eqn:Bind;try discriminate;injection Step as <- <-.
        split;[reflexivity|];destruct (ct_bind _ _ _ _ _ _ Related (Own _ (or_introl eq_refl)) Bind) as [after [Bind' Related']].
        destruct (traced_runtime_load_exists _ _ _ _ _ _ _ Load) as [event Event].
        exists (Some event),after;split;[intros rest;apply segment_primitive;[reflexivity|exact checked| |]|].
        + unfold eval_instruction_in_context;rewrite checked;cbn [bind_execution];rewrite Lookup';cbn [bind_execution];rewrite Args';
            cbn [bind_execution];rewrite Load;cbn [bind_execution];rewrite Bind';reflexivity.
        + intros continuation;cbn [thread_access];rewrite Lookup';cbn [bind_execution];rewrite Args';cbn [bind_execution];rewrite Event;reflexivity.
        + split;[exact Related'|split;[exact (ct_views_bind _ _ _ _ Views Bind')|split;[|exact (ct_bind_frame _ _ _ _ Bind')]]].
          intros other Member;cbn [run_events flat_map observation_list app] in Member;destruct Member as [<-|[]].
          destruct (ct_load_event _ _ _ _ _ _ Event Layout) as [Mode ->];split;[exact Mode|exact Outside].
      - destruct (ct_apart operands shifted) eqn:Apart;[|discriminate];injection Here as <-.
        destruct (lookup_bindings first operands) as [args|r| |r|r] eqn:Args;try discriminate;cbn [bind_execution] in Step.
        destruct (eval_floating_in _ _ _ _) as [value|r| |r|r] eqn:Value;try discriminate;cbn [bind_execution] in Step.
        destruct (bind_fresh first id value) as [bound|r| |r|r] eqn:Bind;try discriminate;injection Step as <- <-;split;[reflexivity|].
        destruct (ct_bind _ _ _ _ _ _ Related (Own _ (or_introl eq_refl)) Bind) as [after [Bind' Related']].
        exists None,after;split;[intros rest;apply segment_primitive;[reflexivity|exact checked| |intros;reflexivity]|].
        + unfold eval_instruction_in_context;rewrite checked;cbn [bind_execution];rewrite (ct_lookup_bindings _ _ _ _ _ Related Apart Args);
            cbn [bind_execution];rewrite Value;cbn [bind_execution];rewrite Bind';reflexivity.
        + split;[exact Related'|split;[exact (ct_views_bind _ _ _ _ Views Bind')|split;[exact Silent|exact (ct_bind_frame _ _ _ _ Bind')]]]. }
    destruct One as [-> [observation [after [Segment [Related' [Views' [Reads Frame]]]]]]].
    assert (Open':forall id,In id (flat_map ct_defines code) -> after id=None).
    { intros id Member;rewrite Frame;[apply Open;apply in_or_app;right;exact Member|].
      intros Here';exact (NoDup_app_disjoint _ _ Distinct id Here' Member). }
    destruct (IH _ expected types _ _ _ _ _ _ _ Flow (NoDup_app_remove_l _ _ Distinct) Open' Related' Views' Run)
      as [Same [steps [last [Code [Related'' [Views'' [Reads' Frame']]]]]]].
    split;[exact Same|];exists ([observation]++steps),last;split;[exact (code_run_cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Segment Code)|].
    split;[exact Related''|];split;[exact Views''|];split.
    + intros event Member;rewrite run_events_app in Member;apply in_app_or in Member as [Member|Member];[exact (Reads _ Member)|exact (Reads' _ Member)].
    + intros id Apart;rewrite Frame',Frame;[reflexivity| |];intros Wrong;apply Apart;apply in_or_app;auto.
Qed.
End Transport.
