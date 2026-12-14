(** Executable certification of an immutable original nested half-dot site.
    Parsing selects finite data; every admitted property is rechecked. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeTypes FloatingOps FloatingCompute NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import NormalizedInvocation.
From Kcert.Analyses Require Import readonly.ReadonlyRegion halfdot.HalfDotForm mapping.SerialRectangularForm mapping.SerialOutputFoldForm execution.StructuredEquality.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus.
Import ListNotations.
Open Scope Z_scope.

Record parsed_half_dot_output := {
 parsed_dot_prefix:list structured_instruction;
 parsed_dot_lower:nat;parsed_dot_upper:nat;parsed_dot_step:nat;parsed_dot_induction:nat;
 parsed_dot_carry:nat;parsed_dot_seed:nat;parsed_dot_result:nat;
 parsed_dot_body:structured_region;parsed_dot_truncated:nat;
 parsed_dot_postfix:list structured_instruction;parsed_dot_view:nat;parsed_dot_indices:list nat
}.
Definition parsed_half_dot_region description :=
 fold_right RegionDo
 (RegionDo(ForInstruction(parsed_dot_lower description)(parsed_dot_upper description)(parsed_dot_step description)(parsed_dot_induction description)
 [parsed_dot_carry description][parsed_dot_seed description][parsed_dot_result description][FloatingType Binary32](parsed_dot_body description))
 (RegionDo(FloatingInstruction(parsed_dot_truncated description)(FloatTruncate NearestEven)[parsed_dot_result description])
 (fold_right RegionDo(RegionDo(StoreInstruction(parsed_dot_view description)(parsed_dot_truncated description)(parsed_dot_indices description))
 (RegionEnd YieldExit[]))(parsed_dot_postfix description))))(parsed_dot_prefix description).

Fixpoint parse_half_dot_store region:option(list structured_instruction*nat*list nat):=
 match region with
 |RegionDo instruction following=>if readonly_primitiveb instruction then
   match parse_half_dot_store following with Some(postfix,view,indices)=>Some(instruction::postfix,view,indices)|None=>None end
   else match instruction,following with
   |StoreInstruction view _ indices,RegionEnd YieldExit[]=>Some([],view,indices)
   |_,_=>None end
 | _=>None end.
Definition prepend_parsed_dot instruction description :=
 {|parsed_dot_prefix:=instruction::parsed_dot_prefix description;
 parsed_dot_lower:=parsed_dot_lower description;parsed_dot_upper:=parsed_dot_upper description;
 parsed_dot_step:=parsed_dot_step description;parsed_dot_induction:=parsed_dot_induction description;
 parsed_dot_carry:=parsed_dot_carry description;parsed_dot_seed:=parsed_dot_seed description;
 parsed_dot_result:=parsed_dot_result description;parsed_dot_body:=parsed_dot_body description;
 parsed_dot_truncated:=parsed_dot_truncated description;parsed_dot_postfix:=parsed_dot_postfix description;
 parsed_dot_view:=parsed_dot_view description;parsed_dot_indices:=parsed_dot_indices description|}.
Fixpoint parse_half_dot_output region:option parsed_half_dot_output:=
 match region with
 |RegionDo instruction following=>if readonly_primitiveb instruction then
   match parse_half_dot_output following with Some description=>Some(prepend_parsed_dot instruction description)|None=>None end
   else match instruction,following with
   |ForInstruction lower upper step induction[carry][seed][result][FloatingType Binary32]body,
    RegionDo(FloatingInstruction truncated(FloatTruncate NearestEven)[_])remaining=>
     match parse_half_dot_store remaining with
     |Some(postfix,view,indices)=>Some{|parsed_dot_prefix:=[];parsed_dot_lower:=lower;parsed_dot_upper:=upper;
       parsed_dot_step:=step;parsed_dot_induction:=induction;parsed_dot_carry:=carry;parsed_dot_seed:=seed;
       parsed_dot_result:=result;parsed_dot_body:=body;parsed_dot_truncated:=truncated;parsed_dot_postfix:=postfix;
       parsed_dot_view:=view;parsed_dot_indices:=indices|}
     |None=>None end
   |_,_=>None end
 | _=>None end.
Definition root_half_dot_zerob prefix seed :=
 existsb(fun instruction=>if structured_instruction_eq_dec instruction(FloatingInstruction seed(FloatConstant Binary32 0)[])then true else false)prefix.
Theorem root_half_dot_zero_sound:forall prefix seed,
 root_half_dot_zerob prefix seed=true->In(FloatingInstruction seed(FloatConstant Binary32 0)[])prefix.
Proof.
 intros prefix seed Checked;unfold root_half_dot_zerob in Checked.
 apply existsb_exists in Checked as[instruction[Member Equal]].
 destruct(structured_instruction_eq_dec instruction(FloatingInstruction seed(FloatConstant Binary32 0)[]));[subst;exact Member|discriminate].
Qed.
Definition certify_nested_original_half_dot_site original iw selector bound:
 option(checked_nested_original_half_dot_site original iw selector bound).
Proof.
 destruct(decode_normalized_module iw original)as[module|]eqn:Decoded;[|exact None].
 destruct(select_decoded_kernel module selector)as[kernel|]eqn:Selected;[|exact None].
 destruct(certify_serial_output_fold_form bound(decoded_body(decoded_function_region kernel)))as[rectangular|]eqn:Rectangular;[|exact None].
 destruct(parse_half_dot_output(rectangular_body(rectangular_row(serial_output_fold_data _ _ rectangular))))as[description|]eqn:Parsed;[|exact None].
 destruct(describe_half_dot_body(parsed_dot_carry description)(parsed_dot_body description))as[form|]eqn:Described;[|exact None].
 destruct(Nat.eqb(half_dot_left(half_dot_suffix form))(parsed_dot_carry description))eqn:Left;[exact None|].
 destruct(Nat.eqb(half_dot_right(half_dot_suffix form))(parsed_dot_carry description))eqn:Right;[exact None|].
 destruct(forallb readonly_primitiveb(parsed_dot_prefix description))eqn:Prefix;[|exact None].
 destruct(forallb readonly_primitiveb(parsed_dot_postfix description))eqn:Postfix;[|exact None].
 destruct(root_half_dot_zerob(rectangular_prefix(serial_output_fold_data _ _ rectangular))(parsed_dot_seed description))eqn:Zero;[|exact None].
 destruct(structured_region_equalb(rectangular_body(rectangular_row(serial_output_fold_data _ _ rectangular)))(parsed_half_dot_region description))eqn:Shape;[|exact None].
 apply Nat.eqb_neq in Left,Right;apply structured_region_equalb_spec in Shape.
 exact(Some{|nested_source_module:=module;nested_source_kernel:=kernel;nested_source_decoded:=Decoded;nested_source_selected:=Selected;
 nested_source_rectangular:=rectangular;nested_dot_prefix:=parsed_dot_prefix description;
 nested_dot_lower:=parsed_dot_lower description;nested_dot_upper:=parsed_dot_upper description;
 nested_dot_step:=parsed_dot_step description;nested_dot_induction:=parsed_dot_induction description;
 nested_dot_carry:=parsed_dot_carry description;nested_dot_seed:=parsed_dot_seed description;nested_dot_result:=parsed_dot_result description;
 nested_dot_body:=parsed_dot_body description;nested_dot_form:=form;nested_dot_described:=Described;
 nested_dot_left_independent:=Left;nested_dot_right_independent:=Right;nested_dot_truncated:=parsed_dot_truncated description;
 nested_dot_postfix:=parsed_dot_postfix description;nested_dot_output_view:=parsed_dot_view description;nested_dot_output_indices:=parsed_dot_indices description;
 nested_dot_prefix_readonly:=Prefix;nested_dot_postfix_readonly:=Postfix;
 nested_dot_root_zero:=root_half_dot_zero_sound _ _ Zero;nested_dot_output_shape:=Shape|}).
Defined.
Theorem certified_nested_source_identity:forall original iw selector bound site,
 certify_nested_original_half_dot_site original iw selector bound=Some site->
 decode_normalized_module iw original=Some(nested_source_module _ _ _ _ site)/\
 select_decoded_kernel(nested_source_module _ _ _ _ site)selector=Some(nested_source_kernel _ _ _ _ site).
Proof. intros;split;[apply nested_source_decoded|apply nested_source_selected]. Qed.
Theorem certified_nested_output_shape:forall original iw selector bound site,
 certify_nested_original_half_dot_site original iw selector bound=Some site->
 rectangular_body(rectangular_row(serial_output_fold_data _ _(nested_source_rectangular _ _ _ _ site)))=
 fold_right RegionDo(RegionDo(nested_original_half_dot_instruction site)
 (RegionDo(FloatingInstruction(nested_dot_truncated _ _ _ _ site)(FloatTruncate NearestEven)[nested_dot_result _ _ _ _ site])
 (fold_right RegionDo(RegionDo(StoreInstruction(nested_dot_output_view _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site))
 (RegionEnd YieldExit[]))(nested_dot_postfix _ _ _ _ site))))(nested_dot_prefix _ _ _ _ site).
Proof. intros;apply nested_dot_output_shape. Qed.
