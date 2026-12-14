(** * Immutable decoded-source provenance of declared binary software arithmetic.
    Descriptors come from actual operations; no supplied tolerance is accepted. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar FloatingOps FloatingSoftware StructuredIR StaticStructured.
From Kcert.Spec.problem Require Import SoftwareArithmeticContract.
From Kcert.Analyses.base Require Import SoftwareArithmeticSites.
Import ListNotations.

Record software_binary_site := {
 software_binary_site_address:software_source_address;
 software_binary_site_result:nat;
 software_binary_site_operands:list nat;
 software_binary_site_algorithm:floating_software_binary_algorithm
}.
Definition software_binary_site_readdress wrap site := {|
 software_binary_site_address:=wrap (software_binary_site_address site);
 software_binary_site_result:=software_binary_site_result site;
 software_binary_site_operands:=software_binary_site_operands site;
 software_binary_site_algorithm:=software_binary_site_algorithm site|}.
Fixpoint software_binary_sites_region (body:structured_region) {struct body} := match body with
 | RegionEnd _ _=>[]
 | RegionDo instruction following=>software_binary_sites_instruction instruction++
    map (software_binary_site_readdress SoftwareSiteNext) (software_binary_sites_region following) end
with software_binary_sites_instruction (instruction:structured_instruction) {struct instruction} := match instruction with
 | FloatingInstruction result (FloatSoftwareBinary algorithm) operands=>
   [{|software_binary_site_address:=SoftwareSiteHere;software_binary_site_result:=result;
      software_binary_site_operands:=operands;software_binary_site_algorithm:=algorithm|}]
 | ForInstruction _ _ _ _ _ _ _ _ body=>map (software_binary_site_readdress SoftwareSiteFor) (software_binary_sites_region body)
 | IfInstruction _ _ _ yes no=>map (software_binary_site_readdress SoftwareSiteThen) (software_binary_sites_region yes)++
   map (software_binary_site_readdress SoftwareSiteElse) (software_binary_sites_region no)
 | _=>[]end.
Theorem software_binary_sites_source_sound_mutual :
 (forall body site,In site (software_binary_sites_region body) ->
   software_source_instruction (software_binary_site_address site) body=
    Some (FloatingInstruction (software_binary_site_result site) (FloatSoftwareBinary (software_binary_site_algorithm site))
     (software_binary_site_operands site))) /\
 (forall instruction site,In site (software_binary_sites_instruction instruction) ->
   software_source_instruction_root (software_binary_site_address site) instruction=
    Some (FloatingInstruction (software_binary_site_result site) (FloatSoftwareBinary (software_binary_site_algorithm site))
     (software_binary_site_operands site))).
Proof.
 apply structured_static_ind.
 - intros kind ids site Member;contradiction.
 - intros instruction IH following Tail site Member.
   cbn [software_binary_sites_region] in Member;apply in_app_or in Member as [Current|Next].
   + apply software_source_root_tail;apply IH;assumption.
   + apply in_map_iff in Next as [original [<- Member]].
     cbn [software_binary_site_readdress software_binary_site_address software_binary_site_result
       software_binary_site_algorithm software_binary_site_operands software_source_instruction];apply Tail;assumption.
 - intros;contradiction.
 - intros;contradiction.
 - intros;contradiction.
 - intros;contradiction.
 - intros;contradiction.
 - intros;contradiction.
 - intros;contradiction.
 - intros;contradiction.
 - intros condition results types yes Yes no No site Member.
   cbn [software_binary_sites_instruction] in Member;apply in_app_or in Member as [Then|Else].
   + apply in_map_iff in Then as [original [<- Member]].
     cbn [software_source_instruction_root software_binary_site_readdress software_binary_site_address
       software_binary_site_result software_binary_site_algorithm software_binary_site_operands
       software_source_instruction];apply Yes;assumption.
   + apply in_map_iff in Else as [original [<- Member]].
     cbn [software_source_instruction_root software_binary_site_readdress software_binary_site_address
       software_binary_site_result software_binary_site_algorithm software_binary_site_operands
       software_source_instruction];apply No;assumption.
 - intros lower upper step induction arguments initials results types body Body site Member.
   cbn [software_binary_sites_instruction] in Member;apply in_map_iff in Member as [original [<- Member]].
   cbn [software_source_instruction_root software_binary_site_readdress software_binary_site_address
     software_binary_site_result software_binary_site_algorithm software_binary_site_operands
     software_source_instruction];apply Body;assumption.
 - intros result operation operands site Member;destruct operation;
     cbn [software_binary_sites_instruction] in Member;try contradiction.
   destruct Member as [<-|Member];[reflexivity|contradiction].
 - intros;contradiction.
Qed.
Theorem software_binary_sites_source_sound : forall body site,In site (software_binary_sites_region body) ->
 software_source_instruction (software_binary_site_address site) body=
  Some (FloatingInstruction (software_binary_site_result site) (FloatSoftwareBinary (software_binary_site_algorithm site))
    (software_binary_site_operands site)).
Proof. exact (proj1 software_binary_sites_source_sound_mutual). Qed.
Theorem software_binary_sites_source_complete : forall address body result algorithm operands,
 software_source_instruction address body=Some (FloatingInstruction result (FloatSoftwareBinary algorithm) operands) ->
 In {|software_binary_site_address:=address;software_binary_site_result:=result;
      software_binary_site_operands:=operands;software_binary_site_algorithm:=algorithm|}
  (software_binary_sites_region body).
Proof.
 induction address;intros source result algorithm operands Found;
  destruct source as [kind ids|instruction following];try discriminate.
 - cbn [software_source_instruction] in Found;injection Found as Equal;subst instruction.
   cbn [software_binary_sites_region software_binary_sites_instruction];left;reflexivity.
 - cbn [software_source_instruction] in Found;apply IHaddress in Found.
   cbn [software_binary_sites_region];apply in_or_app;right;apply in_map_iff.
   exists {|software_binary_site_address:=address;software_binary_site_result:=result;
     software_binary_site_operands:=operands;software_binary_site_algorithm:=algorithm|};split;[reflexivity|assumption].
 - destruct instruction;cbn [software_source_instruction] in Found;try discriminate.
   apply IHaddress in Found;cbn [software_binary_sites_region software_binary_sites_instruction];apply in_or_app;left.
   apply in_map_iff;exists {|software_binary_site_address:=address;software_binary_site_result:=result;
     software_binary_site_operands:=operands;software_binary_site_algorithm:=algorithm|};split;[reflexivity|assumption].
 - destruct instruction;cbn [software_source_instruction] in Found;try discriminate.
   apply IHaddress in Found;cbn [software_binary_sites_region software_binary_sites_instruction];apply in_or_app;left.
   apply in_or_app;left;apply in_map_iff.
   exists {|software_binary_site_address:=address;software_binary_site_result:=result;
     software_binary_site_operands:=operands;software_binary_site_algorithm:=algorithm|};split;[reflexivity|assumption].
 - destruct instruction;cbn [software_source_instruction] in Found;try discriminate.
   apply IHaddress in Found;cbn [software_binary_sites_region software_binary_sites_instruction];apply in_or_app;left.
   apply in_or_app;right;apply in_map_iff.
   exists {|software_binary_site_address:=address;software_binary_site_result:=result;
     software_binary_site_operands:=operands;software_binary_site_algorithm:=algorithm|};split;[reflexivity|assumption].
Qed.
(** Extraction-facing descriptors, derived in Rocq. *)
Definition software_binary_site_path site := software_address_path (software_binary_site_address site).
Definition software_binary_site_profile site := floating_software_binary_profile (software_binary_site_algorithm site).
Definition software_binary_site_contract site := declared_software_binary_contract (software_binary_site_algorithm site).
