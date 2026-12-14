(** * Caller allocation provenance for nested structured accesses.
    The query collects direct caller-view accesses at every source depth. It
    imposes no owner-index equality on reads. Admission supplies address bounds;
    output ownership supplies the separate write/write disjointness proof. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StaticTypes StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref FiniteMemory KernelArguments LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace Ordering.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.InputFacts base.ContractArguments memory.RankOneAccess execution.IterationFootprints execution.IterationControl execution.IterationIndependence execution.StructuredControlFrame.
Import ListNotations.

Fixpoint structured_instructions region : list structured_instruction := match region with
  | RegionEnd _ _=>[]
  | RegionDo instruction following=>instruction::
      ((match instruction with
        | ForInstruction _ _ _ _ _ _ _ _ body=>structured_instructions body
        | IfInstruction _ _ _ yes no=>structured_instructions yes++structured_instructions no
        | _=>[] end)++structured_instructions following) end.
Lemma structured_instructions_next : forall instruction following,
  incl (structured_instructions following) (structured_instructions (RegionDo instruction following)).
Proof. intros instruction following item Hin;cbn;right;apply in_or_app;auto. Qed.
Theorem structured_region_part_instructions : forall child root,
  structured_region_part child root -> incl (structured_instructions child) (structured_instructions root).
Proof.
  intros child root H;induction H;intros item Hin.
  - exact Hin.
  - apply structured_instructions_next;auto.
  - cbn;right;apply in_or_app;left;auto.
  - cbn;right;apply in_or_app;left;apply in_or_app;left;auto.
  - cbn;right;apply in_or_app;left;apply in_or_app;right;auto.
Qed.

(** Reuse the argument, storage width, extent, and mode record. The caller
    footprint omits an offset premise because nested reads use different indices. *)
Definition direct_caller_footprint parameters view (indices:list nat) mode : option iteration_footprint :=
  match indices,find_iteration_view parameters view with
  | [_],Some (position,width,extent)=>Some
      {|iteration_argument:=position;iteration_width:=width;iteration_extent:=extent;iteration_mode:=mode;iteration_indexed:=true|}
  | _,_=>None end.
Lemma direct_caller_footprint_sound : forall parameters view indices mode footprint,
  direct_caller_footprint parameters view indices mode=Some footprint ->
  iteration_mode footprint=mode /\ find_iteration_view parameters view=Some
    (iteration_argument footprint,iteration_width footprint,iteration_extent footprint).
Proof.
  intros parameters view [|index [|other tail]] mode footprint E;cbn in E;try discriminate.
  destruct (find_iteration_view parameters view) as [[[position width] extent]|] eqn:Eview;[|discriminate].
  inversion E;subst;auto.
Qed.
Definition caller_instruction_footprints parameters instruction : option (list iteration_footprint) :=
  match instruction with
  | LoadInstruction _ view indices=>match direct_caller_footprint parameters view indices ReadAccess with
      | Some footprint=>Some [footprint] | None=>None end
  | StoreInstruction view _ indices=>match direct_caller_footprint parameters view indices WriteAccess with
      | Some footprint=>Some [footprint] | None=>None end
  | BarrierInstruction _ _ | UnsupportedInstruction _=>None
  | _=>Some [] end.
Fixpoint caller_instructions_footprints parameters instructions : option (list iteration_footprint) :=
  match instructions with
  | []=>Some []
  | instruction::following=>match caller_instruction_footprints parameters instruction,
      caller_instructions_footprints parameters following with
      | Some head,Some tail=>Some (head++tail) | _,_=>None end end.
Definition caller_region_footprints parameters region :=
  caller_instructions_footprints parameters (structured_instructions region).
Lemma caller_instructions_footprints_member : forall parameters instructions footprints instruction,
  caller_instructions_footprints parameters instructions=Some footprints -> In instruction instructions ->
  exists local,caller_instruction_footprints parameters instruction=Some local /\ incl local footprints.
Proof.
  intros parameters instructions;induction instructions as [|head following IH];intros footprints instruction E Hin;[contradiction|].
  cbn in E;destruct (caller_instruction_footprints parameters head) as [local|] eqn:Ehead;[|discriminate].
  destruct (caller_instructions_footprints parameters following) as [tail|] eqn:Etail;[|discriminate].
  inversion E;subst;destruct Hin as [->|Hin].
  - exists local;split;[exact Ehead|];intros item Hitem;apply in_or_app;auto.
  - destruct (IH _ _ eq_refl Hin) as [found [Efound Hfound]];exists found;split;[exact Efound|].
    intros item Hitem;apply in_or_app;right;auto.
Qed.
Theorem caller_region_footprints_member : forall parameters root footprints instruction following,
  caller_region_footprints parameters root=Some footprints ->
  structured_region_part (RegionDo instruction following) root ->
  exists local,caller_instruction_footprints parameters instruction=Some local /\ incl local footprints.
Proof.
  intros parameters root footprints instruction following E Hpart.
  eapply caller_instructions_footprints_member;[exact E|].
  eapply structured_region_part_instructions;[exact Hpart|];left;reflexivity.
Qed.

Theorem caller_argument_layout : forall iw cfg parameters schema values entries id position width extent env,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  find_iteration_view parameters id=Some (position,width,extent) -> parameter_environment parameters values env ->
  exists binding view,env id=Some binding /\ runtime_view_layout binding=Some view /\
    argument_view values position=Some view /\ view_element view=width.
Proof.
  intros iw cfg parameters schema values entries id position width extent env Hi Hfind Henv.
  destruct (find_iteration_view_sound _ _ _ _ _ Hfind) as [ty [Hty Hshape]].
  destruct (Henv _ _ _ Hty) as [value [Hvalue Hbinding]].
  assert (Hsignature:nth_error (map snd parameters) position=Some ty).
  { rewrite nth_error_map,Hty;reflexivity. }
  destruct (iteration_view_shape_sound _ _ _ Hshape) as [->|[format ->]].
  - destruct (input_contract_rank_one_view _ _ _ _ _ _ _ _ _ _ Hi Hsignature Hvalue)
      as [view [allocation [-> [Hv [Ha [Hl [Hd [Hadmit [Hw [Hs [Ho [He Hstr]]]]]]]]]]]].
    exists (MemrefBinding view),view;repeat split;assumption || reflexivity.
  - destruct (input_contract_rank_one_floating_view _ _ _ _ _ _ _ _ _ _ _ Hi Hsignature Hvalue)
      as [view [allocation [-> [Hv [Ha [Hl [Hd [Hadmit [Hw [Hs [Ho [He [Hstr Htyped]]]]]]]]]]]]].
    exists (FloatingMemrefBinding format view),view;repeat split;assumption || reflexivity.
Qed.
Definition caller_event_matches values footprint event : Prop :=
  exists view,argument_view values (iteration_argument footprint)=Some view /\
    event_allocation event=view_allocation view /\ event_mode event=iteration_mode footprint /\
    event_width event=iteration_width footprint.
Theorem iteration_event_caller_match : forall values index footprint event,
  iteration_event_matches values index footprint event -> caller_event_matches values footprint event.
Proof. intros values index footprint event [view [Hv [Ha [Hm [Hw Ho]]]]];exists view;auto. Qed.

Theorem caller_instruction_event : forall iw cfg parameters schema values entries instruction footprints
    context expected types following env continuation memory event,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  caller_instruction_footprints parameters instruction=Some footprints -> parameter_environment parameters values env ->
  thread_access iw cfg context (ThreadRunning expected types (RegionDo instruction following) env continuation) memory=Returned (Some event) ->
  exists footprint,In footprint footprints /\ caller_event_matches values footprint event.
Proof.
  intros iw cfg parameters schema values entries instruction footprints context expected types following env continuation memory event
    Hi Hcheck Henv Haccess.
  destruct instruction as [result operation operands|result view_id indices|view_id value_id indices|
    result view_id dimension|result source ty|result source offsets sizes steps ty|result operation operands|
    scope phase|condition results result_types yes no|lower upper step local_induction args initial results result_types body|
    result operation operands|name];cbn [thread_access] in Haccess;try discriminate.
  - cbn [caller_instruction_footprints] in Hcheck.
    destruct (direct_caller_footprint _ _ _ _) as [footprint|] eqn:Efoot;[|discriminate].
    inversion Hcheck;subst;destruct (direct_caller_footprint_sound _ _ _ _ _ Efoot) as [Hmode Hfind].
    destruct (caller_argument_layout _ _ _ _ _ _ _ _ _ _ _ Hi Hfind Henv)
      as [binding [view [Hbinding [Hlayout [Hview Hwidth]]]]].
    assert (Hlookup:lookup_runtime_view env view_id=Returned binding).
    { unfold lookup_runtime_view;rewrite Hbinding;destruct binding;cbn in Hlayout;try discriminate;reflexivity. }
    rewrite Hlookup in Haccess;cbn [bind_execution] in Haccess.
    destruct (lookup_scalars env indices) as [arguments|reason| |reason|reason];cbn [bind_execution] in Haccess;try discriminate.
    destruct (traced_runtime_memref_load _ _ _ _ _ _) as [[value actual]|reason| |reason|reason] eqn:Eevent;
      cbn [bind_execution] in Haccess;try discriminate.
    inversion Haccess;subst actual.
    destruct (traced_runtime_load_origin _ _ _ _ _ _ _ _ Eevent) as [layout [container [Elayout [Etrace _]]]].
    rewrite Hlayout in Elayout;inversion Elayout;subst layout.
    destruct (traced_memref_load_faithful _ _ _ _ _ _ _ _ Etrace) as [_ [[Emode _] [_ [Eallocation [Ewidth _]]]]].
    exists footprint;split;[left;reflexivity|];exists view;repeat split;congruence.
  - cbn [caller_instruction_footprints] in Hcheck.
    destruct (direct_caller_footprint _ _ _ _) as [footprint|] eqn:Efoot;[|discriminate].
    inversion Hcheck;subst;destruct (direct_caller_footprint_sound _ _ _ _ _ Efoot) as [Hmode Hfind].
    destruct (caller_argument_layout _ _ _ _ _ _ _ _ _ _ _ Hi Hfind Henv)
      as [binding [view [Hbinding [Hlayout [Hview Hwidth]]]]].
    assert (Hlookup:lookup_runtime_view env view_id=Returned binding).
    { unfold lookup_runtime_view;rewrite Hbinding;destruct binding;cbn in Hlayout;try discriminate;reflexivity. }
    rewrite Hlookup in Haccess;cbn [bind_execution] in Haccess.
    destruct (lookup_binding env value_id) as [stored|reason| |reason|reason];cbn [bind_execution] in Haccess;try discriminate.
    destruct (lookup_scalars env indices) as [arguments|reason| |reason|reason];cbn [bind_execution] in Haccess;try discriminate.
    destruct (traced_runtime_memref_store _ _ _ _ _ _ _) as [[next actual]|reason| |reason|reason] eqn:Eevent;
      cbn [bind_execution] in Haccess;try discriminate.
    inversion Haccess;subst actual.
    destruct (traced_runtime_store_origin _ _ _ _ _ _ _ _ _ Eevent) as [layout [container [Elayout [_ Etrace]]]].
    rewrite Hlayout in Elayout;inversion Elayout;subst layout.
    destruct (traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Etrace) as [_ [[Emode _] [_ [Eallocation [Ewidth _]]]]].
    exists footprint;split;[left;reflexivity|];exists view;repeat split;congruence.
Qed.
Theorem structured_control_caller_event : forall iw cfg parameters schema values entries root footprints context control memory event,
  input_contract_valid iw cfg (map snd parameters) schema values entries -> caller_region_footprints parameters root=Some footprints ->
  structured_control_frame root (parameter_environment parameters values) control ->
  thread_access iw cfg context control memory=Returned (Some event) ->
  exists footprint,In footprint footprints /\ caller_event_matches values footprint event.
Proof.
  intros iw cfg parameters schema values entries root footprints context control memory event Hi Hquery Hframe Haccess.
  destruct control as [expected types region env continuation|];[|discriminate].
  destruct region as [kind ids|instruction following];[discriminate|].
  destruct Hframe as [Hpart [Henv Hrest]].
  destruct (caller_region_footprints_member _ _ _ _ _ Hquery Hpart) as [local [Elocal Hin]].
  destruct (caller_instruction_event _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Elocal Henv Haccess) as [footprint [Hmember Hmatch]].
  exists footprint;auto.
Qed.

(** Separation permits arbitrary read offsets. Same-output writes also need an
    owner-index proof; this query requires separation for every pair with a write. *)
Definition caller_pair_check schema first second := match iteration_mode first,iteration_mode second with
  | ReadAccess,ReadAccess=>true
  | _,_=>iteration_separation_check schema (iteration_argument first) (iteration_argument second) end.
Theorem caller_pair_check_sound : forall iw cfg signature schema values entries first second a b,
  input_contract_valid iw cfg signature schema values entries -> caller_pair_check schema first second=true ->
  caller_event_matches values first a -> caller_event_matches values second b ->
  event_within_memory (listed_memory entries) a -> event_within_memory (listed_memory entries) b -> ~byte_conflict a b.
Proof.
  intros iw cfg signature schema values entries first second a b Hi Hcheck Ha Hb Hma Hmb.
  unfold caller_pair_check in Hcheck;destruct (iteration_mode first) eqn:Efirst;destruct (iteration_mode second) eqn:Esecond.
  1:{ eapply reads_do_not_conflict;[destruct Ha as [view [_ [_ [Hmode _]]]]|destruct Hb as [view [_ [_ [Hmode _]]]]];congruence. }
  all:apply iteration_separation_check_sound in Hcheck;destruct Hcheck as [Hsep|Hsep].
  all:destruct Ha as [va [Hva [Hida Hresta]]];destruct Hb as [vb [Hvb [Hidb Hrestb]]].
  all:try (eapply input_contract_events_do_not_conflict with (pair:=(iteration_argument first,iteration_argument second));
    [exact Hi|exact Hsep|exists va;auto|exists vb;auto|exact Hma|exact Hmb]).
  all:intros Hbad;apply (input_contract_events_do_not_conflict _ _ _ _ _ _
    (iteration_argument second,iteration_argument first) b a Hi Hsep
    (ex_intro _ vb (conj Hvb Hidb)) (ex_intro _ va (conj Hva Hida)) Hmb Hma);
    apply byte_conflict_symmetric;exact Hbad.
Qed.
Definition caller_footprints_separatedb schema first second :=
  forallb (fun a=>forallb (caller_pair_check schema a) second) first.
Theorem caller_footprints_separated_sound : forall iw cfg signature schema values entries first second a b x y,
  input_contract_valid iw cfg signature schema values entries -> caller_footprints_separatedb schema first second=true ->
  In a first -> In b second -> caller_event_matches values a x -> caller_event_matches values b y ->
  event_within_memory (listed_memory entries) x -> event_within_memory (listed_memory entries) y -> ~byte_conflict x y.
Proof.
  intros iw cfg signature schema values entries first second a b x y Hi Hcheck Ha Hb Hx Hy Hmx Hmy.
  unfold caller_footprints_separatedb in Hcheck;apply forallb_forall with (x:=a) in Hcheck;[|exact Ha].
  apply forallb_forall with (x:=b) in Hcheck;[|exact Hb].
  eapply caller_pair_check_sound;eassumption.
Qed.

Theorem structured_caller_execution_event : forall iw cfg parameters schema values entries root footprints arguments
    context control memory event,
  input_contract_valid iw cfg (map snd parameters) schema values entries -> NoDup (map fst parameters) ->
  attach_arguments parameters values=Returned arguments -> caller_region_footprints parameters root=Some footprints ->
  check_execution_context iw context=Returned tt ->
  thread_execution iw cfg context (initial_thread_control root (argument_environment arguments)) (listed_memory entries) control memory ->
  thread_access iw cfg context control memory=Returned (Some event) ->
  exists footprint,In footprint footprints /\ caller_event_matches values footprint event.
Proof.
  intros iw cfg parameters schema values entries root footprints arguments context control memory event
    Hi Hids Harguments Hquery Hcontext Hrun Haccess.
  eapply structured_control_caller_event;[exact Hi|exact Hquery| |exact Haccess].
  eapply structured_execution_frame;[exact Hcontext|exact Hrun|apply parameter_environment_frame_property|].
  apply structured_initial_control_frame;eapply attached_parameter_environment;eassumption.
Qed.
