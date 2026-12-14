(** Finite source-fact checks supply the local ordered-tiling premises. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission FloatingTransportTotality.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.StructuredBodyCorrespondence execution.BoundedStraightRegion.
Import ListNotations.
Open Scope Z_scope.
Definition tile_index_fact facts id:option(Z*Z):=match admission_lookup facts id with
 |Some(AdmissionIndex lower upper)=>Some(lower,upper)|_=>None end.
Theorem tile_index_fact_models:forall facts id lower upper iw cfg context base env,
 tile_index_fact facts id=Some(lower,upper)->admission_environment_models iw cfg context base facts env->
 exists bits,env id=Some(ScalarBinding(Bits Index bits)) /\value_well_formed iw(Bits Index bits) /\lower<=bits<upper.
Proof.
 intros facts id lower upper iw cfg context base env Fact Models;unfold tile_index_fact in Fact.
 destruct(admission_lookup facts id)as[[ty|lo hi|width extent read write|format|format extent read write|width literal|width lo hi]|]eqn:Lookup;try discriminate.
 inversion Fact;subst lo hi;specialize(Models id);rewrite Lookup in Models.
 destruct Models as[binding[Binding[bits[Value[Valid Range]]]]];subst binding;exists bits;auto.
Qed.
Definition ordered_tile_source_cap iw facts bound width stride instruction:option Z:=match instruction with
 |ForInstruction lower upper step induction arguments initial results types body=>
 match tile_index_fact facts lower,tile_index_fact facts upper,tile_index_fact facts step with
 |Some(lane_lower,lane_end),Some(rows_lower,rows_end),Some(step_lower,step_end)=>
 if Nat.leb 2 width&&Nat.leb width 64&&(0<?stride)&&(0<=?lane_lower)&&(lane_end<=?stride)&&
 (0<=?rows_lower)&&(rows_lower<?rows_end)&&(step_lower=?stride)&&(step_end=?stride+1)&&
 (rows_end+stride<?scalar_half iw Index)&&(Z.of_nat width*stride<?scalar_half iw Index)&&
 bounded_identitiesb bound(induction::arguments)&&negb(existsb(Nat.eqb induction)arguments)&&
 bounded_structured_regionb bound body&&admission_runtime_operands_check facts initial types
 then Some rows_end else None
 |_,_,_=>None end
 |_=>None end.
Theorem ordered_tile_source_cap_static:forall iw facts bound width stride lower upper step induction arguments initial results types body cap,
 ordered_tile_source_cap iw facts bound width stride(ForInstruction lower upper step induction arguments initial results types body)=Some cap->
 (0<width)%nat /\0<stride /\cap+stride<scalar_half iw Index /\Z.of_nat width*stride<scalar_half iw Index /\
 identities_below bound(induction::arguments) /\~In induction arguments /\bounded_structured_regionb bound body=true.
Proof.
 intros iw facts bound width stride lower upper step induction arguments initial results types body cap Check.
 unfold ordered_tile_source_cap in Check.
 destruct(tile_index_fact facts lower)as[[lane_lower lane_end]|]eqn:Lane;[|discriminate].
 destruct(tile_index_fact facts upper)as[[rows_lower rows_end]|]eqn:Rows;[|discriminate].
 destruct(tile_index_fact facts step)as[[step_lower step_end]|]eqn:Step;[|discriminate].
 destruct(_&&_)eqn:Conditions;[|discriminate];inversion Check;subst rows_end.
 repeat rewrite Bool.andb_true_iff in Conditions.
 destruct Conditions as[[[[[[[[[[[[[[Width Limit]Stride]LaneLower]LaneEnd]RowsLower]RowsEnd]StepLower]StepEnd]CapBound]SpanBound]Ids]Fresh]Body]Initial].
 apply Nat.leb_le in Width;apply Z.ltb_lt in Stride,CapBound,SpanBound.
 apply bounded_identitiesb_sound in Ids;apply Bool.negb_true_iff in Fresh.
 repeat split;try assumption;try lia.
 intro Member;assert(Exists:existsb(Nat.eqb induction)arguments=true).
 { apply existsb_exists;exists induction;split;[exact Member|apply Nat.eqb_refl]. }
 congruence.
Qed.
Theorem ordered_tile_source_cap_models:forall iw facts bound width stride lower upper step induction arguments initial results types body cap
 cfg context base env,
 ordered_tile_source_cap iw facts bound width stride(ForInstruction lower upper step induction arguments initial results types body)=Some cap->
 admission_environment_models iw cfg context base facts env->
 exists lane rows values,env lower=Some(ScalarBinding(Bits Index lane)) /\env upper=Some(ScalarBinding(Bits Index rows)) /\
 env step=Some(ScalarBinding(Bits Index stride)) /\0<=lane<stride /\0<=rows<cap /\
 lookup_bindings env initial=Returned values /\runtime_arguments_check iw types values=true.
Proof.
 intros iw facts bound width stride lower upper step induction arguments initial results types body cap cfg context base env Check Models.
 unfold ordered_tile_source_cap in Check.
 destruct(tile_index_fact facts lower)as[[lane_lower lane_end]|]eqn:Lane;[|discriminate].
 destruct(tile_index_fact facts upper)as[[rows_lower rows_end]|]eqn:Rows;[|discriminate].
 destruct(tile_index_fact facts step)as[[step_lower step_end]|]eqn:Step;[|discriminate].
 destruct(_&&_)eqn:Conditions;[|discriminate];inversion Check;subst rows_end.
 repeat rewrite Bool.andb_true_iff in Conditions.
 destruct Conditions as[[[[[[[[[[[[[[Width Limit]Stride]LaneLower]LaneEnd]RowsLower]RowsEnd]StepLower]StepEnd]CapBound]SpanBound]Ids]Fresh]Body]Initial].
 apply Z.leb_le in LaneLower,LaneEnd,RowsLower;apply Z.eqb_eq in StepLower,StepEnd;subst step_lower step_end.
 destruct(tile_index_fact_models _ _ _ _ _ _ _ _ _ Lane Models)as[lane[LaneBinding[LaneValid LaneRange]]].
 destruct(tile_index_fact_models _ _ _ _ _ _ _ _ _ Rows Models)as[rows[RowsBinding[RowsValid RowsRange]]].
 destruct(tile_index_fact_models _ _ _ _ _ _ _ _ _ Step Models)as[delta[StepBinding[StepValid StepRange]]].
 assert(delta=stride)by lia;subst delta.
 destruct(admission_runtime_operands_sound _ _ _ _ _ _ _ _ Initial Models)as[values[Lookup Typed]].
 exists lane,rows,values;repeat split;try assumption;try lia.
 apply defined_runtime_arguments_checked;exact Typed.
Qed.
