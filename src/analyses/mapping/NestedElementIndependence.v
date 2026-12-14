(** * Nonconflict of actual element accesses from different participants.
    The checked source plan supplies footprints. Actual saved-frame ownership
    supplies different linear slots. Caller separation covers distinct writable
    argument views. Readonly arguments can alias. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep Trace Ordering MemoryTotality AddressBinding.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.IterationControl execution.IterationFootprints execution.IterationIndependence mapping.NestedOwnership mapping.NestedIndexOwnership affine.AffineAccessFootprints mapping.RectangularAccessPlan mapping.RectangularOwnership mapping.NestedAccessEvents.
Import ListNotations.
Open Scope Z_scope.
Theorem rectangular_actual_elements_nonconflicting : forall iw cfg parameters schema values entries ids prefix initial setup body plan
    first_context second_context ro co other_ro other_co rs cs first_instruction first_following first_env first_inner first_outer first_memory
    second_instruction second_following second_env second_inner second_outer second_memory a b,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  check_rectangular_access_plan iw parameters ids prefix setup body=Some plan ->
  iteration_footprints_check schema (map affine_access_slot (rectangular_plan_element_accesses plan))=true ->
  0<=ro<rs -> 0<=other_ro<rs -> 0<=co<cs -> 0<=other_co<cs -> 0<rs -> 0<cs ->
  (ro<>other_ro \/ co<>other_co) ->
  nested_control_owned iw first_context parameters values ids prefix initial setup body ro rs co cs
    (ThreadRunning YieldExit [] (RegionDo first_instruction first_following) first_env
      (ResumeLoop first_inner (ResumeLoop first_outer FinishThread))) ->
  nested_index_owned iw first_context ids prefix initial setup body
    (ThreadRunning YieldExit [] (RegionDo first_instruction first_following) first_env
      (ResumeLoop first_inner (ResumeLoop first_outer FinishThread))) ->
  nested_control_owned iw second_context parameters values ids prefix initial setup body other_ro rs other_co cs
    (ThreadRunning YieldExit [] (RegionDo second_instruction second_following) second_env
      (ResumeLoop second_inner (ResumeLoop second_outer FinishThread))) ->
  nested_index_owned iw second_context ids prefix initial setup body
    (ThreadRunning YieldExit [] (RegionDo second_instruction second_following) second_env
      (ResumeLoop second_inner (ResumeLoop second_outer FinishThread))) ->
  loop_upper first_outer*rectangular_plan_pitch plan<=scalar_modulus iw Index ->
  loop_upper second_outer*rectangular_plan_pitch plan<=scalar_modulus iw Index ->
  memory_headers_equal (listed_memory entries) first_memory -> memory_headers_equal (listed_memory entries) second_memory ->
  thread_access iw cfg first_context (ThreadRunning YieldExit [] (RegionDo first_instruction first_following) first_env
    (ResumeLoop first_inner (ResumeLoop first_outer FinishThread))) first_memory=Returned (Some a) ->
  thread_access iw cfg second_context (ThreadRunning YieldExit [] (RegionDo second_instruction second_following) second_env
    (ResumeLoop second_inner (ResumeLoop second_outer FinishThread))) second_memory=Returned (Some b) -> ~byte_conflict a b.
Proof.
  intros iw cfg parameters schema values entries ids prefix initial setup body plan first_context second_context ro co other_ro other_co rs cs
    first_instruction first_following first_env first_inner first_outer first_memory second_instruction second_following second_env second_inner
    second_outer second_memory a b Hi Hplan Hpairs Hro Hotherro Hco Hotherco Hrs Hcs Howners Hfirst Hfirstindices Hsecond Hsecondindices
    Hfirstcapacity Hsecondcapacity Hfirstheaders Hsecondheaders Efirst Esecond.
  destruct (rectangular_active_element_event iw cfg first_context parameters schema values entries ids prefix initial setup body ro rs co cs
    first_instruction first_following first_env first_inner first_outer first_memory a plan Hi Hplan (proj1 Hro) Hrs (proj1 Hco) Hcs
    Hfirst Hfirstindices Hfirstcapacity Efirst) as [rr [cr [first [Hrr [Hcr [Hrow [Hcolumn [Hfirstfoot Hfirstmatch]]]]]]]].
  destruct (rectangular_active_element_event iw cfg second_context parameters schema values entries ids prefix initial setup body other_ro rs other_co cs
    second_instruction second_following second_env second_inner second_outer second_memory b plan Hi Hplan (proj1 Hotherro) Hrs (proj1 Hotherco) Hcs
    Hsecond Hsecondindices Hsecondcapacity Esecond) as [other_rr [other_cr [second [Hother_rr [Hother_cr [Hother_row [Hother_column
      [Hsecondfoot Hsecondmatch]]]]]]]].
  pose proof (iteration_footprints_check_sound parameters schema _ Hpairs) as Hsound.
  eapply Hsound;[exact Hi|apply in_map;exact Hfirstfoot|apply in_map;exact Hsecondfoot| |exact Hfirstmatch|exact Hsecondmatch| |].
  - destruct (checked_rectangular_access_plan _ _ _ _ _ _ _ Hplan) as [Hpitch Hrest].
    eapply rectangular_slots_of_distinct_owners;try eassumption;lia.
  - eapply iteration_access_within_caller;[exact Hfirstheaders|exact Efirst].
  - eapply iteration_access_within_caller;[exact Hsecondheaders|exact Esecond].
Qed.
