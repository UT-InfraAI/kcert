(** Checked facts at a source position follow actual successful prefixes.
    Branch entry is conservative. Loop entry admits every fresh carried state
    and every memory, so the rules also cover later iterations. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import execution.IterationFootprints execution.StructuredBindingFrame.
Import ListNotations.
Section Reach.
Context(iw:index_width)(cfg:byte_memory_config)(context:thread_execution_context).
Inductive source_region_point:list nat->structured_region->runtime_environment->byte_memory->structured_region->runtime_environment->byte_memory->Prop:=
 |SourcePointHere:forall instruction following env memory,
  source_region_point[0%nat](RegionDo instruction following)env memory(RegionDo instruction following)env memory
 |SourcePointFollowing:forall position path instruction following env memory next state selected local final fuel,
  eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory=Returned(next,state)->
  source_region_point(position::path)following next state selected local final->
  source_region_point(S position::path)(RegionDo instruction following)env memory selected local final
 |SourcePointNested:forall path instruction following env memory selected local final,
  source_instruction_point path instruction env memory selected local final->
  source_region_point(0%nat::path)(RegionDo instruction following)env memory selected local final
with source_instruction_point:list nat->structured_instruction->runtime_environment->byte_memory->structured_region->runtime_environment->byte_memory->Prop:=
 |SourcePointYes:forall path condition results types yes no env memory selected local final,
  source_region_point path yes env memory selected local final->
  source_instruction_point(0%nat::path)(IfInstruction condition results types yes no)env memory selected local final
 |SourcePointNo:forall path condition results types yes no env memory selected local final,
  source_region_point path no env memory selected local final->
  source_instruction_point(1%nat::path)(IfInstruction condition results types yes no)env memory selected local final
 |SourcePointIteration:forall path lower upper step induction arguments initial results types body env memory
  index carried iteration state selected local final,
  bind_runtime_values env(induction::arguments)(ScalarBinding(make_bits iw Index index)::carried)=Returned iteration->
  source_region_point path body iteration state selected local final->
  source_instruction_point path(ForInstruction lower upper step induction arguments initial results types body)env memory selected local final.
Lemma source_region_point_empty:forall body env memory selected local final,
 ~source_region_point [] body env memory selected local final.
Proof. intros body env memory selected local final Reach;inversion Reach. Qed.
Lemma source_instruction_point_empty:forall instruction env memory selected local final,
 ~source_instruction_point [] instruction env memory selected local final.
Proof.
 intros instruction env memory selected local final Reach;inversion Reach;subst.
 eapply source_region_point_empty;eassumption.
Qed.
End Reach.
Record source_point_domain(iw:index_width)(scope:thread_execution_context->Prop):={
 point_fact:Type;
 point_models:byte_memory_config->thread_execution_context->point_fact->runtime_environment->byte_memory->Prop;
 point_drop_memory:point_fact->point_fact;
 point_drop_memory_sound:forall cfg context facts env memory next state,
  point_models cfg context facts env memory->existing_bindings_preserved env next->
  point_models cfg context(point_drop_memory facts)next state;
 point_advance:point_fact->structured_instruction->point_fact;
 point_advance_sound:forall cfg context facts instruction env memory next state fuel,
  scope context->point_models cfg context facts env memory->
  eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory=Returned(next,state)->
  point_models cfg context(point_advance facts instruction)next state
}.
Section Point.
Context(iw:index_width)(scope:thread_execution_context->Prop)(domain:source_point_domain iw scope).
Record checked_source_point(facts:point_fact _ _ domain)(path:list nat)(body:structured_region):={
 point_subject:structured_region;
 point_output:point_fact _ _ domain;
 point_at_source:forall cfg context env memory selected local final,
  scope context->point_models _ _ domain cfg context facts env memory->
  source_region_point iw cfg context path body env memory selected local final->
  selected=point_subject/\point_models _ _ domain cfg context point_output local final
}.
Definition checked_source_point_here facts instruction following:
 checked_source_point facts[0%nat](RegionDo instruction following).
Proof.
 refine{|point_subject:=RegionDo instruction following;point_output:=facts|}.
 intros cfg context env memory selected local final Scope Models Reach.
 inversion Reach;subst;[auto|].
 exfalso;eapply source_instruction_point_empty;eassumption.
Defined.
Definition checked_source_point_following facts position path instruction following
 (tail:checked_source_point(point_advance _ _ domain facts instruction)(position::path)following):
 checked_source_point facts(S position::path)(RegionDo instruction following).
Proof.
 refine{|point_subject:=point_subject _ _ _ tail;point_output:=point_output _ _ _ tail|}.
 intros cfg context env memory selected local final Scope Models Reach.
 inversion Reach;subst.
 eapply(point_at_source _ _ _ tail);[exact Scope| |eassumption].
 eapply point_advance_sound;[exact Scope|exact Models|eassumption].
Defined.
Definition checked_source_point_yes facts path condition results types yes no following
 (child:checked_source_point(point_drop_memory _ _ domain facts)path yes):
 checked_source_point facts(0%nat::0%nat::path)(RegionDo(IfInstruction condition results types yes no)following).
Proof.
 refine{|point_subject:=point_subject _ _ _ child;point_output:=point_output _ _ _ child|}.
 intros cfg context env memory selected local final Scope Models Reach.
 inversion Reach;subst.
 match goal with H:source_instruction_point _ _ _ _ _ _ _ _ _ _|-_=>inversion H;subst end.
 eapply(point_at_source _ _ _ child);[exact Scope| |eassumption].
 eapply point_drop_memory_sound;[exact Models|intros id held Known;exact Known].
Defined.
Definition checked_source_point_no facts path condition results types yes no following
 (child:checked_source_point(point_drop_memory _ _ domain facts)path no):
 checked_source_point facts(0%nat::1%nat::path)(RegionDo(IfInstruction condition results types yes no)following).
Proof.
 refine{|point_subject:=point_subject _ _ _ child;point_output:=point_output _ _ _ child|}.
 intros cfg context env memory selected local final Scope Models Reach.
 inversion Reach;subst.
 match goal with H:source_instruction_point _ _ _ _ _ _ _ _ _ _|-_=>inversion H;subst end.
 eapply(point_at_source _ _ _ child);[exact Scope| |eassumption].
 eapply point_drop_memory_sound;[exact Models|intros id held Known;exact Known].
Defined.
Definition checked_source_point_iteration facts position path lower upper step induction arguments initial results types body following
 (child:checked_source_point(point_drop_memory _ _ domain facts)(position::path)body):
 checked_source_point facts(0%nat::position::path)(RegionDo(ForInstruction lower upper step induction arguments initial results types body)following).
Proof.
 refine{|point_subject:=point_subject _ _ _ child;point_output:=point_output _ _ _ child|}.
 intros cfg context env memory selected local final Scope Models Reach.
 inversion Reach;subst.
 match goal with H:source_instruction_point _ _ _ _ _ _ _ _ _ _|-_=>inversion H;subst end.
 eapply(point_at_source _ _ _ child);[exact Scope| |eassumption].
 eapply point_drop_memory_sound;[exact Models|eapply bind_runtime_values_preserves_existing;eassumption].
Defined.
Fixpoint certify_source_point facts path body{struct body}:option(checked_source_point facts path body).
Proof.
 destruct path as[|position path];[exact None|].
 destruct body as[kind values|instruction following];[exact None|].
 destruct position as[|position].
 - destruct path as[|next rest];[exact(Some(checked_source_point_here facts instruction following))|].
   destruct instruction as[result operation operands|result view indices|view value indices|result view dimension|result source ty|
    result source offsets sizes steps ty|result operation operands|operation operands|condition results types yes no|
    lower upper step induction arguments initial results types body|result operation operands|name].
   all:lazymatch goal with |-option(checked_source_point _ _(RegionDo(IfInstruction _ _ _ _ _) _))=>idtac
    | |-option(checked_source_point _ _(RegionDo(ForInstruction _ _ _ _ _ _ _ _ _) _))=>idtac|_=>exact None end.
   + destruct next as[|[|other]];[| |exact None].
     * destruct(certify_source_point(point_drop_memory _ _ domain facts)rest yes)as[child|];[|exact None].
       exact(Some(checked_source_point_yes facts rest condition results types yes no following child)).
     * destruct(certify_source_point(point_drop_memory _ _ domain facts)rest no)as[child|];[|exact None].
       exact(Some(checked_source_point_no facts rest condition results types yes no following child)).
   + destruct(certify_source_point(point_drop_memory _ _ domain facts)(next::rest)body)as[child|];[|exact None].
     exact(Some(checked_source_point_iteration facts next rest lower upper step induction arguments initial results types body following child)).
 - destruct(certify_source_point(point_advance _ _ domain facts instruction)(position::path)following)as[tail|];[|exact None].
   exact(Some(checked_source_point_following facts position path instruction following tail)).
Defined.

(** One walk certifies every requested path. Each entry is a checked point at
    its own path, so a shared prefix is advanced once rather than per path. *)
Definition source_point_entry facts body:=sigT(fun path=>checked_source_point facts path body).
Definition source_yes_paths(paths:list(list nat)):=flat_map(fun path=>match path with 0%nat::0%nat::rest=>[rest]|_=>[] end)paths.
Definition source_no_paths(paths:list(list nat)):=flat_map(fun path=>match path with 0%nat::1%nat::rest=>[rest]|_=>[] end)paths.
Definition source_body_paths(paths:list(list nat)):=flat_map(fun path=>match path with 0%nat::next::rest=>[next::rest]|_=>[] end)paths.
Definition source_tail_paths(paths:list(list nat)):=flat_map(fun path=>match path with S position::rest=>[position::rest]|_=>[] end)paths.
Definition source_here_requested(paths:list(list nat)):=existsb(fun path=>match path with [0%nat]=>true|_=>false end)paths.
Definition lift_source_yes facts condition results types yes no following
 (entry:source_point_entry(point_drop_memory _ _ domain facts)yes):
 source_point_entry facts(RegionDo(IfInstruction condition results types yes no)following):=
 existT _(0%nat::0%nat::projT1 entry)(checked_source_point_yes facts _ condition results types yes no following(projT2 entry)).
Definition lift_source_no facts condition results types yes no following
 (entry:source_point_entry(point_drop_memory _ _ domain facts)no):
 source_point_entry facts(RegionDo(IfInstruction condition results types yes no)following):=
 existT _(0%nat::1%nat::projT1 entry)(checked_source_point_no facts _ condition results types yes no following(projT2 entry)).
Definition lift_source_iteration facts lower upper step induction arguments initial results types body following
 (entry:source_point_entry(point_drop_memory _ _ domain facts)body):
 list(source_point_entry facts(RegionDo(ForInstruction lower upper step induction arguments initial results types body)following)):=
 match entry with existT _ path child=>
  match path return checked_source_point _ path body->list _ with
  |[]=>fun _=>[]
  |position::rest=>fun child=>[existT _(0%nat::position::rest)
    (checked_source_point_iteration facts position rest lower upper step induction arguments initial results types body following child)]
  end child end.
Definition lift_source_following facts instruction following
 (entry:source_point_entry(point_advance _ _ domain facts instruction)following):
 list(source_point_entry facts(RegionDo instruction following)):=
 match entry with existT _ path tail=>
  match path return checked_source_point _ path following->list _ with
  |[]=>fun _=>[]
  |position::rest=>fun tail=>[existT _(S position::rest)(checked_source_point_following facts position rest instruction following tail)]
  end tail end.
Fixpoint source_point_table facts(paths:list(list nat))body{struct body}:list(source_point_entry facts body):=
 match body return list(source_point_entry facts body) with
 |RegionEnd _ _=>[]
 |RegionDo instruction following=>
  (if source_here_requested paths then[existT _[0%nat](checked_source_point_here facts instruction following)]else[])++
  match instruction return list(source_point_entry facts(RegionDo instruction following)) with
  |IfInstruction condition results types yes no=>
   match source_yes_paths paths with[]=>[]|requested=>
    map(lift_source_yes facts condition results types yes no following)
     (source_point_table(point_drop_memory _ _ domain facts)requested yes)end++
   match source_no_paths paths with[]=>[]|requested=>
    map(lift_source_no facts condition results types yes no following)
     (source_point_table(point_drop_memory _ _ domain facts)requested no)end
  |ForInstruction lower upper step induction arguments initial results types inner=>
   match source_body_paths paths with[]=>[]|requested=>
    flat_map(lift_source_iteration facts lower upper step induction arguments initial results types inner following)
     (source_point_table(point_drop_memory _ _ domain facts)requested inner)end
  |_=>[] end++
  match source_tail_paths paths with[]=>[]|requested=>
   flat_map(lift_source_following facts instruction following)
    (source_point_table(point_advance _ _ domain facts instruction)requested following)end
 end.
End Point.
