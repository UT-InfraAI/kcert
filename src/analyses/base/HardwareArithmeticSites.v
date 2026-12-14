(** * Immutable decoded-source provenance of declared hardware arithmetic (#370).
    Descriptors come from actual operations; no supplied tolerance is accepted. *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar FloatingOps FloatingHardware StructuredIR StaticStructured.
From Kcert.Spec.problem Require Import SoftwareArithmeticContract HardwareArithmeticContract.
From Kcert.Analyses.base Require Import SoftwareArithmeticSites.
Import ListNotations.
Local Open Scope list_scope.

Inductive hardware_site_kind := HardwareSiteUnary (algorithm:floating_hardware_algorithm)
 | HardwareSiteBinary (algorithm:floating_hardware_binary_algorithm).
Definition hardware_site_kind_operation kind := match kind with
 | HardwareSiteUnary algorithm=>FloatHardwareUnary algorithm
 | HardwareSiteBinary algorithm=>FloatHardwareBinary algorithm end.
Record hardware_site := {
 hardware_site_address:software_source_address;
 hardware_site_result:nat;
 hardware_site_operands:list nat;
 hardware_site_algorithm:hardware_site_kind
}.
Definition hardware_site_readdress wrap site := {|
 hardware_site_address:=wrap (hardware_site_address site);
 hardware_site_result:=hardware_site_result site;
 hardware_site_operands:=hardware_site_operands site;
 hardware_site_algorithm:=hardware_site_algorithm site|}.
Fixpoint hardware_sites_region (body:structured_region) {struct body} := match body with
 | RegionEnd _ _=>[]
 | RegionDo instruction following=>hardware_sites_instruction instruction++
    map (hardware_site_readdress SoftwareSiteNext) (hardware_sites_region following) end
with hardware_sites_instruction (instruction:structured_instruction) {struct instruction} := match instruction with
 | FloatingInstruction result (FloatHardwareUnary algorithm) operands=>
   [{|hardware_site_address:=SoftwareSiteHere;hardware_site_result:=result;
      hardware_site_operands:=operands;hardware_site_algorithm:=HardwareSiteUnary algorithm|}]
 | FloatingInstruction result (FloatHardwareBinary algorithm) operands=>
   [{|hardware_site_address:=SoftwareSiteHere;hardware_site_result:=result;
      hardware_site_operands:=operands;hardware_site_algorithm:=HardwareSiteBinary algorithm|}]
 | ForInstruction _ _ _ _ _ _ _ _ body=>map (hardware_site_readdress SoftwareSiteFor) (hardware_sites_region body)
 | IfInstruction _ _ _ yes no=>map (hardware_site_readdress SoftwareSiteThen) (hardware_sites_region yes)++
   map (hardware_site_readdress SoftwareSiteElse) (hardware_sites_region no)
 | _=>[]end.
Theorem hardware_sites_source_sound_mutual :
 (forall body site,In site (hardware_sites_region body) ->
   software_source_instruction (hardware_site_address site) body=
    Some (FloatingInstruction (hardware_site_result site) (hardware_site_kind_operation (hardware_site_algorithm site))
     (hardware_site_operands site))) /\
 (forall instruction site,In site (hardware_sites_instruction instruction) ->
   software_source_instruction_root (hardware_site_address site) instruction=
    Some (FloatingInstruction (hardware_site_result site) (hardware_site_kind_operation (hardware_site_algorithm site))
     (hardware_site_operands site))).
Proof.
 apply structured_static_ind.
 - intros kind ids site Member;contradiction.
 - intros instruction IH following Tail site Member.
   cbn [hardware_sites_region] in Member;apply in_app_or in Member as [Current|Next].
   + apply software_source_root_tail;apply IH;assumption.
   + apply in_map_iff in Next as [original [<- Member]].
     cbn [hardware_site_readdress hardware_site_address hardware_site_result
       hardware_site_algorithm hardware_site_operands software_source_instruction];apply Tail;assumption.
 - intros;contradiction.
 - intros;contradiction.
 - intros;contradiction.
 - intros;contradiction.
 - intros;contradiction.
 - intros;contradiction.
 - intros;contradiction.
 - intros;contradiction.
 - intros condition results types yes Yes no No site Member.
   cbn [hardware_sites_instruction] in Member;apply in_app_or in Member as [Then|Else].
   + apply in_map_iff in Then as [original [<- Member]].
     cbn [software_source_instruction_root hardware_site_readdress hardware_site_address
       hardware_site_result hardware_site_algorithm hardware_site_operands
       software_source_instruction];apply Yes;assumption.
   + apply in_map_iff in Else as [original [<- Member]].
     cbn [software_source_instruction_root hardware_site_readdress hardware_site_address
       hardware_site_result hardware_site_algorithm hardware_site_operands
       software_source_instruction];apply No;assumption.
 - intros lower upper step induction arguments initials results types body Body site Member.
   cbn [hardware_sites_instruction] in Member;apply in_map_iff in Member as [original [<- Member]].
   cbn [software_source_instruction_root hardware_site_readdress hardware_site_address
     hardware_site_result hardware_site_algorithm hardware_site_operands
     software_source_instruction];apply Body;assumption.
 - intros result operation operands site Member;destruct operation;
     cbn [hardware_sites_instruction] in Member;try contradiction.
   all:destruct Member as [<-|Member];[reflexivity|contradiction].
 - intros;contradiction.
Qed.
Theorem hardware_sites_source_sound : forall body site,In site (hardware_sites_region body) ->
 software_source_instruction (hardware_site_address site) body=
  Some (FloatingInstruction (hardware_site_result site) (hardware_site_kind_operation (hardware_site_algorithm site))
    (hardware_site_operands site)).
Proof. exact (proj1 hardware_sites_source_sound_mutual). Qed.
Theorem hardware_sites_source_complete : forall address body result algorithm operands,
 software_source_instruction address body=Some (FloatingInstruction result (hardware_site_kind_operation algorithm) operands) ->
 In {|hardware_site_address:=address;hardware_site_result:=result;
      hardware_site_operands:=operands;hardware_site_algorithm:=algorithm|}
  (hardware_sites_region body).
Proof.
 induction address;intros source result algorithm operands Found;
  destruct source as [kind ids|instruction following];try discriminate.
 - cbn [software_source_instruction] in Found;injection Found as Equal;subst instruction.
   destruct algorithm;cbn [hardware_sites_region hardware_sites_instruction hardware_site_kind_operation];left;reflexivity.
 - cbn [software_source_instruction] in Found;apply IHaddress in Found.
   cbn [hardware_sites_region];apply in_or_app;right;apply in_map_iff.
   exists {|hardware_site_address:=address;hardware_site_result:=result;
     hardware_site_operands:=operands;hardware_site_algorithm:=algorithm|};split;[reflexivity|assumption].
 - destruct instruction;cbn [software_source_instruction] in Found;try discriminate.
   apply IHaddress in Found;cbn [hardware_sites_region hardware_sites_instruction];apply in_or_app;left.
   apply in_map_iff;exists {|hardware_site_address:=address;hardware_site_result:=result;
     hardware_site_operands:=operands;hardware_site_algorithm:=algorithm|};split;[reflexivity|assumption].
 - destruct instruction;cbn [software_source_instruction] in Found;try discriminate.
   apply IHaddress in Found;cbn [hardware_sites_region hardware_sites_instruction];apply in_or_app;left.
   apply in_or_app;left;apply in_map_iff.
   exists {|hardware_site_address:=address;hardware_site_result:=result;
     hardware_site_operands:=operands;hardware_site_algorithm:=algorithm|};split;[reflexivity|assumption].
 - destruct instruction;cbn [software_source_instruction] in Found;try discriminate.
   apply IHaddress in Found;cbn [hardware_sites_region hardware_sites_instruction];apply in_or_app;left.
   apply in_or_app;right;apply in_map_iff.
   exists {|hardware_site_address:=address;hardware_site_result:=result;
     hardware_site_operands:=operands;hardware_site_algorithm:=algorithm|};split;[reflexivity|assumption].
Qed.
(** Extraction-facing descriptors, derived in Rocq. *)
Definition hardware_site_path site := software_address_path (hardware_site_address site).
Definition hardware_site_profile site := match hardware_site_algorithm site with
 | HardwareSiteUnary algorithm=>floating_hardware_profile algorithm
 | HardwareSiteBinary algorithm=>floating_hardware_binary_profile algorithm end.
Definition hardware_site_is_binary site := match hardware_site_algorithm site with
 | HardwareSiteUnary _=>false | HardwareSiteBinary _=>true end.
(** A logarithm site (#373) is described by [hardware_site_log_contract]. *)
Definition hardware_site_is_log site := match hardware_site_algorithm site with
 | HardwareSiteUnary HardwareFP32LogV1=>true | _=>false end.
Definition hardware_site_is_erf site := match hardware_site_algorithm site with
 | HardwareSiteUnary HardwareFP32ErfV1=>true | _=>false end.
Definition hardware_site_is_tanh site := match hardware_site_algorithm site with
 | HardwareSiteUnary (HardwareFP32HopperUnary HopperFP32Tanh)=>true | _=>false end.
Definition hardware_site_is_rsqrt site := match hardware_site_algorithm site with
 | HardwareSiteUnary (HardwareFP32HopperUnary HopperFP32Rsqrt)=>true | _=>false end.
Definition hardware_site_log_contract (_:hardware_site) := declared_hardware_log_contract.
Definition hardware_site_scalar_contract site := match hardware_site_algorithm site with
 | HardwareSiteUnary algorithm=>declared_hardware_scalar_contract algorithm
 | HardwareSiteBinary _=>declared_hardware_scalar_contract HardwareFP32ExpV1 end.
Definition hardware_site_binary_contract site := match hardware_site_algorithm site with
 | HardwareSiteUnary _=>declared_hardware_binary_contract HardwareFP32DivV1
 | HardwareSiteBinary algorithm=>declared_hardware_binary_contract algorithm end.
Definition hardware_site_instructions site := match hardware_site_algorithm site with
 | HardwareSiteUnary HardwareFP32ErfV1=>["strict erf small branch, signed saturation and canonical NaN"%string;
    "middle: add.rn.f32, four fma.rn.f32, mul.rn.f32 by 0f3FB8AA3B, ex2.approx.f32, fma.rn.f32"%string]
 | HardwareSiteUnary HardwareFP32ExpV1=>hardware_scalar_instructions (declared_hardware_scalar_contract HardwareFP32ExpV1)
 | HardwareSiteUnary HardwareFP32LogV1=>hardware_log_instructions declared_hardware_log_contract
 | HardwareSiteUnary (HardwareFP32HopperUnary instruction)=>[fp32_hopper_unary_ptx instruction]
 | HardwareSiteBinary algorithm=>declared_hardware_binary_instructions algorithm end.
Definition hardware_site_premise site := match hardware_site_algorithm site with
 | HardwareSiteUnary HardwareFP32ExpV1 | HardwareSiteUnary HardwareFP32ErfV1=>hardware_scalar_premise (declared_hardware_scalar_contract HardwareFP32ExpV1)
 | HardwareSiteUnary HardwareFP32LogV1=>hardware_log_premise declared_hardware_log_contract
 | HardwareSiteUnary (HardwareFP32HopperUnary instruction)=>fp32_hopper_unary_profile instruction
 | HardwareSiteBinary algorithm=>declared_hardware_binary_premise algorithm end.
Definition hardware_site_special_values site := match hardware_site_algorithm site with
 | HardwareSiteUnary HardwareFP32ErfV1=>"signed zeros are preserved; |input| >= 4 including infinities yields signed one; NaN yields canonical NaN"%string
 | HardwareSiteUnary HardwareFP32LogV1=>"log(NaN) is a NaN; log(+infinity)=+infinity; log(signed-zero)=-infinity; log(-infinity) and the log of every negative normal input are NaNs; a negative subnormal input gives -infinity or a NaN; a positive subnormal input gives -infinity or a finite result within the bound"%string
 | HardwareSiteUnary HardwareFP32ExpV1=>"exp(NaN) is a NaN; exp(+infinity)=+infinity; exp(-infinity)=+0; exp(signed-zero)=1; every non-NaN result has a clear sign bit"%string
 | HardwareSiteUnary (HardwareFP32HopperUnary HopperFP32Tanh)=>
   "signed zeros and subnormal inputs are preserved; infinities map to signed one; NaN maps to a NaN"%string
 | HardwareSiteUnary (HardwareFP32HopperUnary HopperFP32Rsqrt)=>
   "the numerical contract covers positive normal inputs"%string
 | HardwareSiteBinary _=>"the result is mul.rn(numerator, r) for a reciprocal r permitted by rcp.approx.f32: NaN divisor gives a NaN r; +-infinity gives r=+-0; +-0 gives r=+-infinity; a subnormal divisor may give the infinity of its sign; NaN products follow the strict multiplication"%string end.
