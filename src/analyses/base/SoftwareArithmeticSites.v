(** * Immutable decoded-source provenance of declared software arithmetic.
    Descriptors come from actual operations; no supplied tolerance is accepted. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar FloatingOps FloatingSoftware StructuredIR StaticStructured.
From Kcert.Spec.problem Require Import SoftwareArithmeticContract.
Import ListNotations.
Inductive software_source_address := SoftwareSiteHere
 | SoftwareSiteNext (address:software_source_address)
 | SoftwareSiteFor (address:software_source_address)
 | SoftwareSiteThen (address:software_source_address)
 | SoftwareSiteElse (address:software_source_address).
Record software_arithmetic_site := {
 software_site_address:software_source_address;
 software_site_result:nat;
 software_site_operands:list nat;
 software_site_algorithm:floating_software_algorithm
}.
Definition software_site_readdress wrap site := {|
 software_site_address:=wrap (software_site_address site);software_site_result:=software_site_result site;
 software_site_operands:=software_site_operands site;software_site_algorithm:=software_site_algorithm site|}.
Fixpoint software_sites_region (body:structured_region) {struct body} := match body with
 | RegionEnd _ _=>[]
 | RegionDo instruction following=>software_sites_instruction instruction++
    map (software_site_readdress SoftwareSiteNext) (software_sites_region following) end
with software_sites_instruction (instruction:structured_instruction) {struct instruction} := match instruction with
 | FloatingInstruction result (FloatSoftwareUnary algorithm) operands=>
   [{|software_site_address:=SoftwareSiteHere;software_site_result:=result;
      software_site_operands:=operands;software_site_algorithm:=algorithm|}]
 (* A lazy guarded site declares the same algorithm on its second operand. *)
 | FloatingInstruction result (FloatGuardedSoftwareUnary algorithm) [_;input]=>
   [{|software_site_address:=SoftwareSiteHere;software_site_result:=result;
      software_site_operands:=[input];software_site_algorithm:=algorithm|}]
 | ForInstruction _ _ _ _ _ _ _ _ body=>map (software_site_readdress SoftwareSiteFor) (software_sites_region body)
 | IfInstruction _ _ _ yes no=>map (software_site_readdress SoftwareSiteThen) (software_sites_region yes)++
   map (software_site_readdress SoftwareSiteElse) (software_sites_region no)
 | _=>[]end.
Fixpoint software_source_instruction address body := match address,body with
 | SoftwareSiteHere,RegionDo instruction _=>Some instruction
 | SoftwareSiteNext address,RegionDo _ following=>software_source_instruction address following
 | SoftwareSiteFor address,RegionDo (ForInstruction _ _ _ _ _ _ _ _ nested) _=>software_source_instruction address nested
 | SoftwareSiteThen address,RegionDo (IfInstruction _ _ _ yes _) _=>software_source_instruction address yes
 | SoftwareSiteElse address,RegionDo (IfInstruction _ _ _ _ no) _=>software_source_instruction address no
 | _,_=>None end.
Definition software_source_instruction_root address instruction :=
 software_source_instruction address (RegionDo instruction (RegionEnd YieldExit [])).
Fixpoint software_address_path address : list nat := match address with
 | SoftwareSiteHere=>[0]
 | SoftwareSiteNext address=>match software_address_path address with []=>[]|index::rest=>S index::rest end
 | SoftwareSiteFor address | SoftwareSiteThen address=>0::0::software_address_path address
 | SoftwareSiteElse address=>0::1::software_address_path address end.
Definition software_site_path site := software_address_path (software_site_address site).
Lemma software_source_end_none : forall address kind ids,
 software_source_instruction address (RegionEnd kind ids)=None.
Proof. destruct address;reflexivity. Qed.
Lemma software_source_root_tail : forall address instruction following result,
 software_source_instruction_root address instruction=Some result ->
 software_source_instruction address (RegionDo instruction following)=Some result.
Proof.
 intros address instruction following result Found;unfold software_source_instruction_root in Found.
 destruct address;cbn [software_source_instruction] in Found|-*;try assumption.
 - rewrite software_source_end_none in Found;discriminate.
Qed.
(** The addressed instruction is the declared unary itself, or its lazy
    guarded form whose operands are the condition followed by the site's. *)
Definition software_site_instruction site instruction :=
 instruction=FloatingInstruction (software_site_result site) (FloatSoftwareUnary (software_site_algorithm site))
   (software_site_operands site) \/
 exists condition,instruction=FloatingInstruction (software_site_result site)
   (FloatGuardedSoftwareUnary (software_site_algorithm site)) (condition::software_site_operands site).
Theorem software_sites_source_sound_mutual :
 (forall body site,In site (software_sites_region body) ->
   exists instruction,software_source_instruction (software_site_address site) body=Some instruction /\
   software_site_instruction site instruction) /\
 (forall instruction site,In site (software_sites_instruction instruction) ->
   exists found,software_source_instruction_root (software_site_address site) instruction=Some found /\
   software_site_instruction site found).
Proof.
 apply structured_static_ind.
 - intros kind ids site Member;contradiction.
 - intros instruction IH following Tail site Member.
   cbn [software_sites_region] in Member;apply in_app_or in Member as [Current|Next].
   + destruct (IH _ Current) as [found [Found Matches]].
     exists found;split;[apply software_source_root_tail;exact Found|exact Matches].
   + apply in_map_iff in Next as [original [<- Member]].
     cbn [software_site_readdress software_site_address software_site_result software_site_algorithm
       software_site_operands software_source_instruction];destruct (Tail _ Member) as [found [Found Matches]];exists found;split;[exact Found|exact Matches].
 - intros;contradiction.
 - intros;contradiction.
 - intros;contradiction.
 - intros;contradiction.
 - intros;contradiction.
 - intros;contradiction.
 - intros;contradiction.
 - intros;contradiction.
 - intros condition results types yes Yes no No site Member.
   cbn [software_sites_instruction] in Member;apply in_app_or in Member as [Then|Else].
   + apply in_map_iff in Then as [original [<- Member]].
     cbn [software_source_instruction_root software_site_readdress software_site_address software_site_result
       software_site_algorithm software_site_operands software_source_instruction];destruct (Yes _ Member) as [found [Found Matches]];exists found;split;[exact Found|exact Matches].
   + apply in_map_iff in Else as [original [<- Member]].
     cbn [software_source_instruction_root software_site_readdress software_site_address software_site_result
       software_site_algorithm software_site_operands software_source_instruction];destruct (No _ Member) as [found [Found Matches]];exists found;split;[exact Found|exact Matches].
 - intros lower upper step induction arguments initials results types body Body site Member.
   cbn [software_sites_instruction] in Member;apply in_map_iff in Member as [original [<- Member]].
   cbn [software_source_instruction_root software_site_readdress software_site_address software_site_result
     software_site_algorithm software_site_operands software_source_instruction];destruct (Body _ Member) as [found [Found Matches]];exists found;split;[exact Found|exact Matches].
 - intros result operation operands site Member;destruct operation;
     cbn [software_sites_instruction] in Member;try contradiction.
   + destruct Member as [<-|Member];[|contradiction].
     eexists;split;[reflexivity|left;reflexivity].
   + destruct operands as [|condition [|input [|extra rest]]];cbn in Member;try contradiction.
     destruct Member as [<-|Member];[|contradiction].
     eexists;split;[reflexivity|right;exists condition;reflexivity].
 - intros;contradiction.
Qed.
Theorem software_sites_source_sound : forall body site,In site (software_sites_region body) ->
 exists instruction,software_source_instruction (software_site_address site) body=Some instruction /\
 software_site_instruction site instruction.
Proof. exact (proj1 software_sites_source_sound_mutual). Qed.
Theorem software_sites_source_complete : forall address body result algorithm operands,
 software_source_instruction address body=Some (FloatingInstruction result (FloatSoftwareUnary algorithm) operands) ->
 In {|software_site_address:=address;software_site_result:=result;software_site_operands:=operands;
      software_site_algorithm:=algorithm|} (software_sites_region body).
Proof.
 induction address;intros source result algorithm operands Found;
  destruct source as [kind ids|instruction following];try discriminate.
 - cbn [software_source_instruction] in Found;injection Found as Equal;subst instruction.
   cbn [software_sites_region software_sites_instruction];left;reflexivity.
 - cbn [software_source_instruction] in Found;apply IHaddress in Found.
   cbn [software_sites_region];apply in_or_app;right;apply in_map_iff.
   exists {|software_site_address:=address;software_site_result:=result;software_site_operands:=operands;
      software_site_algorithm:=algorithm|};split;[reflexivity|assumption].
 - destruct instruction;cbn [software_source_instruction] in Found;try discriminate.
   apply IHaddress in Found;cbn [software_sites_region software_sites_instruction];apply in_or_app;left.
   apply in_map_iff;exists {|software_site_address:=address;software_site_result:=result;software_site_operands:=operands;
      software_site_algorithm:=algorithm|};split;[reflexivity|assumption].
 - destruct instruction;cbn [software_source_instruction] in Found;try discriminate.
   apply IHaddress in Found;cbn [software_sites_region software_sites_instruction];apply in_or_app;left.
   apply in_or_app;left;apply in_map_iff.
   exists {|software_site_address:=address;software_site_result:=result;software_site_operands:=operands;
      software_site_algorithm:=algorithm|};split;[reflexivity|assumption].
 - destruct instruction;cbn [software_source_instruction] in Found;try discriminate.
   apply IHaddress in Found;cbn [software_sites_region software_sites_instruction];apply in_or_app;left.
   apply in_or_app;right;apply in_map_iff.
   exists {|software_site_address:=address;software_site_result:=result;software_site_operands:=operands;
      software_site_algorithm:=algorithm|};split;[reflexivity|assumption].
Qed.
(** Keep the extraction-facing descriptor derived in Rocq as well. The
    singleton algorithm type may be erased by extraction; clients do not
    reconstruct a profile or its bounds from an OCaml constructor. *)
Definition software_site_profile site := floating_software_profile (software_site_algorithm site).
Definition software_site_contract site :=
 SoftwareArithmeticContract.declared_software_scalar_contract (software_site_algorithm site).
