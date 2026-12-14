(** Checked native FMA plans retain the original multiply/add source expansion. *)
From Stdlib Require Import Strings.String Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR
 FloatingValue FloatingOps FloatingCompute FloatingConversions NormalizedTypes NormalizedPrimitive NormalizedMacro NormalizedVector NormalizedPacket
 NormalizedInt4RawPair NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import execution.StructuredEquality affine.AffineGpuQueries correspondence.SourcePointFacts
 correspondence.SourceScalarState correspondence.SourceCaptureTransfer base.FloatingDefinitionFacts
 halfdot.HalfDotForm halfdot.HalfDotExecution halfdot.HalfDotFmaExecution int4.PackedInt4Decode int4.PackedInt4Raw
 int4.StaticRawInt4Layout int4.NormalizedRawInt4Validation rewrite.NormalizedSourceRewrite.
From Kcert.Analyses.correspondence Require Import SourceFloatingPointFacts.
Import ListNotations.

Record int4_fma_description := {
 int4_fma_tail: half_dot_tail;
 int4_fma_half_source: nat;
 int4_fma_packet: normalized_int4_raw_pair;
 int4_fma_high: bool
}.
Definition int4_fma_code_source description :=
 if int4_fma_high description then raw_int4_high_source (int4_fma_packet description)
 else raw_int4_low_source (int4_fma_packet description).
Definition int4_fma_scale_definition description :=
 FloatingInstruction (half_dot_left_extended (int4_fma_tail description)) FloatExtend [int4_fma_half_source description].
Definition int4_fma_code_definition description :=
 FloatingInstruction (half_dot_right_extended (int4_fma_tail description))
  (FloatFromInteger true W32 Binary32 NearestEven) [int4_fma_code_source description].
Definition int4_fma_product_definition description :=
 FloatingInstruction (half_dot_product (int4_fma_tail description))
  (FloatBinary Binary32 NearestEven ComputeMultiply) (half_dot_multiply_operands (int4_fma_tail description)).
Definition int4_fma_add_definition description :=
 FloatingInstruction (half_dot_next (int4_fma_tail description))
  (FloatBinary Binary32 NearestEven ComputeAdd) (half_dot_add_operands (int4_fma_tail description)).
Definition int4_fma_definitions description :=
 [int4_fma_scale_definition description;int4_fma_code_definition description;int4_fma_product_definition description].
Fixpoint find_float_definition id facts := match facts with
 | FloatingInstruction result operation operands :: rest =>
   if Nat.eqb id result then Some (operation,operands) else find_float_definition id rest
 | _::rest => find_float_definition id rest | []=>None end.
Fixpoint find_int4_code_packet result source packets := match packets with
 | packet::rest =>
   if Nat.eqb result (raw_int4_low_result packet) && Nat.eqb source (raw_int4_low_source packet) then Some(packet,false)
   else if Nat.eqb result (raw_int4_high_result packet) && Nat.eqb source (raw_int4_high_source packet) then Some(packet,true)
   else find_int4_code_packet result source rest
 | []=>None end.
Definition describe_int4_fma fresh packets facts instruction := match instruction with
 | FloatingInstruction next (FloatBinary Binary32 NearestEven ComputeAdd) [product;carry] =>
   match find_float_definition product facts with
   | Some (FloatBinary Binary32 NearestEven ComputeMultiply,[lhs;rhs]) =>
     match find_float_definition lhs facts,find_float_definition rhs facts with
     | Some (FloatExtend,[half_source]),Some (FloatFromInteger true W32 Binary32 NearestEven,[source]) =>
       match find_int4_code_packet rhs source packets with
       |Some(packet,high)=>Some {|int4_fma_tail:={|half_dot_carry:=carry;half_dot_left:=fresh;half_dot_right:=S fresh;
         half_dot_left_extended:=lhs;half_dot_right_extended:=rhs;half_dot_product:=product;half_dot_next:=next;
         half_dot_multiply_operands:=[lhs;rhs];half_dot_add_operands:=[product;carry]|};
         int4_fma_half_source:=half_source;int4_fma_packet:=packet;int4_fma_high:=high|}
       |None=>None end
     |_,_=>None end
   |_=>None end
 |_=>None end.
Definition int4_fma_subjectb description subject := match subject with
 |RegionDo instruction _=>if structured_instruction_eq_dec instruction (int4_fma_add_definition description) then true else false
 |_=>false end.
Definition int4_fma_fact_guard description facts :=
 half_dot_tail_check (int4_fma_tail description) &&
 forallb (fun instruction=>floating_definition_knownb instruction facts) (int4_fma_definitions description).
Definition int4_fma_site_caseb iw shape path body description thread :=
 match certify_source_floating_point iw shape thread path body with
 |Some point=>
   int4_fma_subjectb description (point_subject _ _ _ _ _ _ point) &&
   int4_fma_fact_guard description (snd (point_output _ _ _ _ _ _ point)) &&
   match certify_raw_int4_layout (source_case_box shape) (fst (point_output _ _ _ _ _ _ point))
       (int4_fma_packet description) with Some _=>true|None=>false end
 |None=>false end.
Definition int4_fma_site_checkedb iw shape path body description :=
 check_source_thread_cases shape (int4_fma_site_caseb iw shape path body description).
Fixpoint floating_add_region_paths (prefix:list nat) (position:nat) (body:structured_region) : list(list nat) := match body with
 |RegionEnd _ _=>[]
 |RegionDo instruction following=>
   (match instruction with
    |FloatingInstruction _ (FloatBinary Binary32 NearestEven ComputeAdd) _=>[prefix++[position]]
    |ForInstruction _ _ _ _ _ _ _ _ nested=>floating_add_region_paths (prefix++[position]) 0 nested
    |IfInstruction _ _ _ yes no=>floating_add_region_paths (prefix++[position;0%nat]) 0 yes++floating_add_region_paths (prefix++[position;1%nat]) 0 no
    |_=>[] end)++floating_add_region_paths prefix (S position) following
 end.
Definition plan_int4_fma_site iw shape fresh packets body path :=
 match certify_source_floating_point iw shape 0 path body with
 |Some point=>match point_subject _ _ _ _ _ _ point with
   |RegionDo instruction _=>match describe_int4_fma fresh packets (snd(point_output _ _ _ _ _ _ point)) instruction with
     |Some description=>if int4_fma_site_checkedb iw shape path body description then Some description else None
     |None=>None end
   |_=>None end
 |None=>None end.
Definition int4_fma_function_plan function : list(list nat*int4_fma_description) :=
 let packets:=map snd (normalized_raw_int4_region_sites [] (function_body function)) in
 match packets with []=>[]|_=>match decode_normalized_function Index64 function with
 |Some decoded=>match decoded_raw_int4_shape decoded with
   |Some shape=>let body:=decoded_body(decoded_function_region decoded)in
     flat_map (fun path=>match plan_int4_fma_site Index64 shape (normalized_rewrite_fresh_base function)
       packets body path with Some description=>[(path,description)]|None=>[]end) (floating_add_region_paths [] 0 body)
   |None=>[]end|None=>[]end end.

Lemma plan_int4_fma_site_checked : forall iw shape fresh packets body path description,
 plan_int4_fma_site iw shape fresh packets body path=Some description ->
 int4_fma_site_checkedb iw shape path body description=true.
Proof.
 intros;unfold plan_int4_fma_site in H.
 destruct(certify_source_floating_point _ _ _ _ _)as[point|];[|discriminate].
 destruct(point_subject _ _ _ _ _ _ point);[discriminate|].
 destruct(describe_int4_fma _ _ _ _)as[found|];[|discriminate].
 destruct(int4_fma_site_checkedb _ _ _ _ _)eqn:Checked;[injection H as <-;exact Checked|discriminate].
Qed.

Definition nibble_operation_check (operation:Z->execution_outcome runtime_binding) :=
 forallb (fun n=>match operation (Z.of_nat n) with
 |Returned(FloatingBinding(FloatBits Binary32 bits))=>
   Z.eqb bits (floating_compute_from_integer Binary32 NearestEven (Z.of_nat n))
 |_=>false end) (seq 0 16).
Lemma nibble_operation_checked_exact : forall operation,
 nibble_operation_check operation=true -> forall n,(0<=n<16)%Z ->
 operation n=Returned(FloatingBinding(FloatBits Binary32 (floating_compute_from_integer Binary32 NearestEven n))).
Proof.
 intros operation Checked n Range;unfold nibble_operation_check in Checked.
 apply forallb_forall with(x:=Z.to_nat n)in Checked;[|apply in_seq;lia].
 rewrite Z2Nat.id in Checked by lia.
 destruct(operation n)as[value|reason| |reason|reason];try discriminate.
 destruct value as[scalar|view|floating|format view];try discriminate.
 destruct floating as[format bits|format];try discriminate;destruct format;try discriminate.
 apply Z.eqb_eq in Checked;subst bits;reflexivity.
Qed.
Lemma nibble_from_integer_operation_checked : nibble_operation_check
 (fun n=>eval_floating Index64 (FloatFromInteger true W32 Binary32 NearestEven)
   [ScalarBinding(Bits(Integer W32)n)])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma nibble_extend_operation_checked : nibble_operation_check
 (fun n=>eval_floating Index64 FloatExtend
   [FloatingBinding(FloatBits Binary16 (floating_compute_from_integer Binary16 NearestEven n))])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem nibble_from_integer_operation_exact : forall iw n,(0<=n<16)%Z ->
 eval_floating iw (FloatFromInteger true W32 Binary32 NearestEven)
   [ScalarBinding(Bits(Integer W32)n)]=
 Returned(FloatingBinding(FloatBits Binary32 (floating_compute_from_integer Binary32 NearestEven n))).
Proof.
 intros;change(eval_floating Index64 (FloatFromInteger true W32 Binary32 NearestEven)
 [ScalarBinding(Bits(Integer W32)n)]=Returned(FloatingBinding(FloatBits Binary32 (floating_compute_from_integer Binary32 NearestEven n)))).
 exact(nibble_operation_checked_exact _ nibble_from_integer_operation_checked n H).
Qed.
Theorem nibble_extend_operation_exact : forall iw n,(0<=n<16)%Z ->
 eval_floating iw FloatExtend
   [FloatingBinding(FloatBits Binary16 (floating_compute_from_integer Binary16 NearestEven n))]=
 Returned(FloatingBinding(FloatBits Binary32 (floating_compute_from_integer Binary32 NearestEven n))).
Proof.
 intros;change(eval_floating Index64 FloatExtend
 [FloatingBinding(FloatBits Binary16 (floating_compute_from_integer Binary16 NearestEven n))]=Returned(FloatingBinding(FloatBits Binary32 (floating_compute_from_integer Binary32 NearestEven n)))).
 exact(nibble_operation_checked_exact _ nibble_extend_operation_checked n H).
Qed.

Theorem int4_fma_from_executed_facts : forall iw description facts env cfg context fuel run memory,
 int4_fma_fact_guard description facts=true ->
 floating_definitions_models iw facts env ->
 raw_int4_input_models iw (int4_fma_packet description) env ->
 half_dot_fma_operation_law iw ->
 eval_instruction_in_context iw cfg context fuel run (int4_fma_add_definition description) env memory=
 eval_instruction_in_context iw cfg context fuel run (half_dot_fma_last (int4_fma_tail description)) env memory.
Proof.
 intros iw description facts env cfg context fuel run memory Guard Models Raw Law.
 unfold int4_fma_fact_guard in Guard;apply andb_true_iff in Guard as[Tail Known].
 assert(Definitions:forall instruction,In instruction(int4_fma_definitions description)->floating_definition_models iw instruction env).
 { intros instruction Member;eapply floating_definition_known;[|exact Models].
   eapply forallb_forall in Known;[exact Known|exact Member]. }
 pose proof(Definitions (int4_fma_scale_definition description)ltac:(unfold int4_fma_definitions;cbn;auto))as Scale.
 pose proof(Definitions (int4_fma_code_definition description)ltac:(unfold int4_fma_definitions;cbn;auto))as Code.
 pose proof(Definitions (int4_fma_product_definition description)ltac:(unfold int4_fma_definitions;cbn;auto))as Product.
 destruct Scale as[scale_args[scale[ScaleLookup[ScaleEval ScaleBound]]]].
 destruct Code as[code_args[code[CodeLookup[CodeEval CodeBound]]]].
 destruct Product as[product_args[product[ProductLookup[ProductEval ProductBound]]]].
 destruct(lookup_one_binding _ _ _ ScaleLookup)as[half[Half ArgsScale]];subst scale_args.
 destruct(lookup_one_binding _ _ _ CodeLookup)as[value[Value ArgsCode]];subst code_args.
 destruct Raw as[word[shift[Word[Shift[Valid[Range[Low High]]]]]]].
 assert(CodeRange:exists n,(0<=n<16)%Z /\ env(int4_fma_code_source description)=Some(ScalarBinding(Bits(Integer W32)n))).
 { unfold int4_fma_code_source;destruct(int4_fma_high description).
   - exists(int4_nibble word(shift+16));split;[unfold int4_nibble;apply Z.mod_pos_bound;lia|exact High].
   - exists(int4_nibble word shift);split;[unfold int4_nibble;apply Z.mod_pos_bound;lia|exact Low]. }
 destruct CodeRange as[n[NRange NBound]].
 rewrite NBound in Value;injection Value as <-.
 rewrite(nibble_from_integer_operation_exact iw n NRange)in CodeEval;injection CodeEval as <-.
 assert(Pair:half_dot_binding_pair(half_dot_multiply_operands(int4_fma_tail description))
   (half_dot_left_extended(int4_fma_tail description))(half_dot_right_extended(int4_fma_tail description))
   scale(FloatingBinding(FloatBits Binary32(floating_compute_from_integer Binary32 NearestEven n)))product_args).
 { eapply checked_pair_bindings;[|exact ScaleBound|exact CodeBound|exact ProductLookup].
   unfold half_dot_tail_check in Tail;repeat rewrite andb_true_iff in Tail;tauto. }
 unfold int4_fma_add_definition.
 eapply half_dot_fma_last_equal;[exact Tail|exact Law|exact ScaleEval|
   exact(nibble_extend_operation_exact iw n NRange)|exact Pair|exact ProductEval|exact ScaleBound|exact CodeBound|exact ProductBound].
Qed.

Theorem checked_int4_fma_site_exact : forall iw shape path body description cfg limits physical
 env memory selected local final,
 int4_fma_site_checkedb iw shape path body description=true ->
 check_bound_launch_context limits shape physical=Returned tt ->
 source_region_point iw cfg (PhysicalContext limits physical) path body env memory selected local final ->
 half_dot_fma_operation_law iw ->
 (exists following,selected=RegionDo (int4_fma_add_definition description) following) /\
 (forall fuel run,eval_instruction_in_context iw cfg (PhysicalContext limits physical) fuel run
    (int4_fma_add_definition description) local final=
   eval_instruction_in_context iw cfg (PhysicalContext limits physical) fuel run
    (half_dot_fma_last (int4_fma_tail description)) local final).
Proof.
 intros iw shape path body description cfg limits physical env memory selected local final Checked Context Reach Law.
 destruct(check_source_thread_cases_sound _ _ _ _ Checked Context)as[Case Scope].
 unfold int4_fma_site_caseb in Case.
 destruct(certify_source_floating_point iw shape (dim_x(context_thread_coordinates physical)) path body)as[point|];[|discriminate].
 repeat rewrite andb_true_iff in Case;destruct Case as[[Subject Guard] Layout].
 destruct(certify_raw_int4_layout _ _ _)as[layout|];[|discriminate].
 destruct(point_at_source _ _ _ _ _ _ point cfg _ env memory selected local final Scope
   (empty_source_floating_models iw shape _ cfg _ env memory) Reach)as[Equal Models].
 destruct Models as[Scalars Floating].
 assert(Raw:raw_int4_input_models iw(int4_fma_packet description)local).
 { eapply checked_raw_int4_layout_inputs;[exact layout|eapply source_case_scope_bounds;exact Scope|exact Scalars]. }
 split.
 - unfold int4_fma_subjectb in Subject;destruct(point_subject _ _ _ _ _ _ point)as[kind values|instruction following];[discriminate|].
   destruct(structured_instruction_eq_dec instruction (int4_fma_add_definition description))as[Same|];[|discriminate].
   exists following;rewrite Equal,Same;reflexivity.
 - intros;eapply int4_fma_from_executed_facts;eassumption.
Qed.
Theorem int4_fma_function_plan_member : forall function decoded shape path description,
 decode_normalized_function Index64 function=Some decoded ->
 decoded_raw_int4_shape decoded=Some shape ->
 In(path,description)(int4_fma_function_plan function) ->
 int4_fma_site_checkedb Index64 shape path (decoded_body(decoded_function_region decoded)) description=true.
Proof.
 intros function decoded shape path description Decode Shape Member;unfold int4_fma_function_plan in Member.
 destruct(map snd(normalized_raw_int4_region_sites [] (function_body function)))as[|first rest];[contradiction|].
 rewrite Decode,Shape in Member;apply in_flat_map in Member as[found[Located Member]].
 destruct(plan_int4_fma_site _ _ _ _ _ found)as[planned|]eqn:Planned;[|contradiction].
 destruct Member as[Equal|Empty];[injection Equal as <- <-|contradiction].
 eapply plan_int4_fma_site_checked;exact Planned.
Qed.

Fixpoint lookup_int4_fma_plan (path:list nat) (plan:list(list nat*int4_fma_description)) := match plan with
 |(found,description)::rest=>if list_eq_dec Nat.eq_dec path found then Some description else lookup_int4_fma_plan path rest
 |[]=>None end.
Definition native_int4_fma_primitive description original :=
 {|primitive_name:="math.fma";
   primitive_operands:=map(fun id=>(id,NormalizedFloating Binary32))
      (half_dot_multiply_operands(int4_fma_tail description)++[half_dot_carry(int4_fma_tail description)]);
   primitive_results:=primitive_results original;primitive_attributes:=[];
   primitive_region_count:=0;primitive_static_site:=primitive_static_site original|}.
Fixpoint native_int4_fma_region (plan:list(list nat*int4_fma_description)) (prefix:list nat) (region:normalized_region) {struct region} : normalized_region :=
 match region with NormalizedRegion header body=>NormalizedRegion header (native_int4_fma_body plan prefix 0 body)end
with native_int4_fma_body (plan:list(list nat*int4_fma_description)) (prefix:list nat) (position:nat) (body:normalized_body) {struct body} : normalized_body :=match body with
 |NormalizedEnd operation=>NormalizedEnd operation
 |NormalizedDo instruction following=>NormalizedDo (native_int4_fma_instruction plan(prefix++[position])instruction)
   (native_int4_fma_body plan prefix (S position) following)
 |NormalizedMacroDo macro following=>NormalizedMacroDo macro
   (native_int4_fma_body plan prefix (position+List.length(normalized_macro_expansion macro)) following)
 |NormalizedVectorDo transport following=>NormalizedVectorDo transport
   (native_int4_fma_body plan prefix (position+List.length(normalized_vector_expansion transport)) following)
 |NormalizedPacketDo packet following=>NormalizedPacketDo packet
   (native_int4_fma_body plan prefix (position+List.length(fp16_packet_expansion packet)) following)
 end
with native_int4_fma_instruction (plan:list(list nat*int4_fma_description)) (prefix:list nat) (instruction:normalized_instruction) {struct instruction} : normalized_instruction :=match instruction with
 |NormalizedPrimitiveInstruction operation=>match lookup_int4_fma_plan prefix plan with
   |Some description=>NormalizedPrimitiveInstruction(native_int4_fma_primitive description operation)
   |None=>instruction end
 |NormalizedForInstruction operation body=>NormalizedForInstruction operation(native_int4_fma_region plan prefix body)
 |NormalizedIfInstruction operation yes no=>NormalizedIfInstruction operation
   (native_int4_fma_region plan(prefix++[0%nat])yes)(native_int4_fma_region plan(prefix++[1%nat])no)
 |UnsupportedStructuredInstruction _=>instruction end.

Lemma lookup_int4_fma_plan_member : forall path plan description,
 lookup_int4_fma_plan path plan=Some description -> In(path,description)plan.
Proof.
 intros path plan;induction plan as[|[found item]rest IH];intros description Lookup;[discriminate|].
 cbn[lookup_int4_fma_plan]in Lookup;destruct(list_eq_dec Nat.eq_dec path found)as[Equal|Different].
 - subst found;injection Lookup as <-;left;reflexivity.
 - right;apply IH;exact Lookup.
Qed.
Theorem int4_fma_function_lookup_checked : forall function decoded shape path description,
 decode_normalized_function Index64 function=Some decoded -> decoded_raw_int4_shape decoded=Some shape ->
 lookup_int4_fma_plan path(int4_fma_function_plan function)=Some description ->
 int4_fma_site_checkedb Index64 shape path(decoded_body(decoded_function_region decoded))description=true.
Proof.
 intros;eapply int4_fma_function_plan_member;try eassumption.
 apply lookup_int4_fma_plan_member;exact H1.
Qed.
