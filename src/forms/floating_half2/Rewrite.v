(** Group two independent strict FP16 or BF16 operations by their scalar expansion. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From Kcert.Spec.ir Require Import FloatingValue FloatingCompute NormalizedTypes NormalizedPrimitive NormalizedFloating NormalizedPackedHalf NormalizedMacro NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite rewrite.NormalizedBodyEdit.
Import ListNotations.
Open Scope string_scope.
Definition decode_half2_operation source:=
 let name:=primitive_name source in
 match primitive_operands source,primitive_results source,unwrap_floating_attributes(primitive_attributes source)with
 |[(first,NormalizedFloating lhs_format);(second,NormalizedFloating rhs_format)],[(result,NormalizedFloating output)],Some attrs=>
   let kind:=match output with
    | Binary16=>if String.eqb name "arith.addf" then Some NormalizedHalfPairAdd
                else if String.eqb name "arith.mulf" then Some NormalizedHalfPairMultiply else None
    | BFloat16=>if String.eqb name "arith.addf" then Some NormalizedBFloatPairAdd
                else if String.eqb name "arith.mulf" then Some NormalizedBFloatPairMultiply else None
    | Binary32 | Float8E5M2 | Float8E4M3FN=>None end in
   match kind with Some kind=>
     match decode_floating_attributes(FloatingBinaryCode(normalized_half_pair_operation kind))attrs with
     | Some []=>if Nat.eqb(primitive_region_count source)0 && floating_format_eqb lhs_format output &&
           floating_format_eqb rhs_format output then Some(kind,first,second,result)else None
     | _=>None end
   | None=>None end
 | _,_,_=>None end.
Definition half2_kind_eqb first second:=match first,second with
 |NormalizedHalfPairAdd,NormalizedHalfPairAdd|NormalizedHalfPairMultiply,NormalizedHalfPairMultiply
 |NormalizedBFloatPairAdd,NormalizedBFloatPairAdd|NormalizedBFloatPairMultiply,NormalizedBFloatPairMultiply=>true|_,_=>false end.
Definition group_half2_operations fresh first second:=match decode_half2_operation first,decode_half2_operation second with
 |Some(kind,low_first,low_second,low_result),Some(other,high_first,high_second,high_result)=>
 let packet:={|half_pair_kind:=kind;half_pair_first_low:=low_first;half_pair_first_high:=high_first;
 half_pair_second_low:=low_second;half_pair_second_high:=high_second;
 half_pair_result_low:=low_result;half_pair_result_high:=high_result;half_pair_fresh_base:=fresh|}in
 if half2_kind_eqb kind other&&half_pair_shapeb packet then Some packet else None
 |_,_=>None end.
Definition half2_body_edit fresh body:=match body with
 |NormalizedDo(NormalizedPrimitiveInstruction first)(NormalizedDo(NormalizedPrimitiveInstruction second)following)=>
 match group_half2_operations fresh first second with
 |Some packet=>Some(NormalizedMacroDo(NormalizedHalfPairMacro packet)following)|None=>None end
 |_=>None end.
Definition half2_source parameters source:=match parameter_integers parameters,parameter_strings parameters with
 |[],[]=>normalized_edit_source(fun function=>half2_body_edit(normalized_rewrite_fresh_base function))(parameter_sites parameters)source
 |_,_=>None end.
Theorem half2_group_independent:forall fresh first second packet,
 group_half2_operations fresh first second=Some packet->half_pair_shapeb packet=true.
Proof.
 intros fresh first second packet Group;unfold group_half2_operations in Group.
 destruct(decode_half2_operation first)as[[[[kind low_first]low_second]low_result]|];[|discriminate].
 destruct(decode_half2_operation second)as[[[[other high_first]high_second]high_result]|];[|discriminate].
 destruct(_&&_)eqn:Guard;[|discriminate];inversion Group;subst;apply Bool.andb_true_iff in Guard;exact(proj2 Guard).
Qed.
