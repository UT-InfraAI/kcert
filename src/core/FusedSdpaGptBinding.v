(** The six captured GPT score/softmax/value stages consume packed K and a
    pitched, external float mask. An active causal mask has +1 words inside
    the prefix and either signed zero outside. Its values are checked anew
    for each deployment caller; no shape or stage name establishes it. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding RuntimeTypes FloatingBits FloatingConversions.
From Kcert.Spec.machine Require Import Memref ByteEncoding FiniteMemory ByteMemory.
From Kcert.Spec.problem Require Import ValuePremise InputContract.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.attention Require Import SdpaSourceTemplate SdpaGptSource SdpaGptTf32Source.
From Kcert.Framework Require Import SourceApi SourcePipeline.
From Kcert.Core Require Import WgmmaRnaGroupNormSource WgmmaStridedReductionFusion FusedSdpaBinding FusedSdpaNormBinding.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Framework Require Import SourceSubgroupAdmission.
Import ListNotations.
Local Open Scope Z_scope.

Record sdpa_gpt_plan:={
 gpt_pairs:Z;gpt_dim:Z;gpt_scale:Z;gpt_packet:nat;
 gpt_q:nat;gpt_k:nat;gpt_v:nat;gpt_o:nat;gpt_mask:nat;
 gpt_scores:nat;gpt_maskbytes:nat;gpt_scaled:nat;gpt_masked:nat;gpt_probability:nat}.
Definition sdpa_gpt_discarded p := [gpt_scores p;gpt_maskbytes p;gpt_scaled p;gpt_masked p;gpt_probability p].
Definition sdpa_gpt_parameters (extent:Z) (is_float:bool) id (p:nat*runtime_type) :=
 Nat.eqb (fst p) id &&
 let checked ty := match constraint_space ty,constraint_extents ty,constraint_strides ty with
 | GlobalSpace,[Some count],[Some stride]=>Z.eqb count extent && Z.eqb stride 1 |_,_,_=>false end in
 match snd p with
 | FloatingMemrefType Binary32 ty=>is_float && checked ty
 | MemrefType ty=>negb is_float && match constraint_element ty with Store8=>checked ty|_=>false end
 | _=>false end.
Definition gpt_float_or_byte (extent:Z) (flt:bool) := Some(extent,flt).
Fixpoint gpt_stage_parameters id expected actual := match expected,actual with
 | [],[]=>true | e::es,a::args=>(match e with
 | None=>sdpa_parameter id None a|Some (n,f)=>sdpa_gpt_parameters n f id a end) && gpt_stage_parameters (S id) es args
 | _,_=>false end.
Definition sdpa_gpt_link pairs dim scale packet qargs eargs sargs margs aargs vargs :=
 let rows:=pairs*512 in let n:=rows*512 in match qargs,eargs,sargs,margs,aargs,vargs with
 | [PipelineArgument q;PipelineArgument k;PipelineArgument u;PipelineIndex qr;PipelineIndex qc;PipelineIndex qd],
   [PipelineArgument mask;PipelineArgument bits;PipelineIndex en],
   [PipelineArgument u';PipelineArgument s;PipelineIndex sn],
   [PipelineArgument s';PipelineArgument bits';PipelineArgument m;PipelineIndex mn],
   [PipelineArgument m';PipelineArgument a;PipelineIndex ar],
   [PipelineArgument a';PipelineArgument v;PipelineArgument o;PipelineIndex vr;PipelineIndex vd;PipelineIndex vl]=>
   if Nat.eqb u u' && Nat.eqb bits bits' && Nat.eqb s s' && Nat.eqb m m' && Nat.eqb a a' &&
    (qr=?rows) && (qc=?512) && (qd=?dim) && (en=?512*512) && (sn=?n) && (mn=?n) && (ar=?rows) &&
    (vr=?rows) && (vd=?dim) && (vl=?512)
   then Some {|gpt_pairs:=pairs;gpt_dim:=dim;gpt_scale:=scale;gpt_packet:=packet;
     gpt_q:=q;gpt_k:=k;gpt_v:=v;gpt_o:=o;gpt_mask:=mask;gpt_scores:=u;gpt_maskbytes:=bits;
     gpt_scaled:=s;gpt_masked:=m;gpt_probability:=a|} else None
 | _,_,_,_,_,_=>None end.
Definition sdpa_gpt_bind target (stages:list(source_pipeline_component target)) powers vp normals wide use_mma source_tf32 norm_input pairs dim scale :=
 let origin st:=source_api_native_origin target (pipeline_session _ st) in let body st:=subgroup_origin_body (origin st) in
 let params st:=subgroup_origin_parameters (origin st) in let args:=pipeline_arguments target in
 let f n:=gpt_float_or_byte n true in let byte n:=gpt_float_or_byte n false in let rows:=pairs*512 in let score:=rows*512 in let data:=rows*dim in
 match stages with [q;e;s;m;a;v]=>
 if (negb source_tf32 || use_mma) && (negb norm_input || sdpa_norm_gptb pairs 512 dim scale) && (0<?pairs) && (0<?dim) && (dim<=?128) && (score<?2^31) && (data<?2^31) && sdpa_sscale_ok (Some scale) &&
 (sdpa_shared_bytes use_mma dim<=? Z.of_nat (subgroup_origin_optin_workgroup_bytes (origin q))) && sdpa_mode_ok use_mma normals dim &&
 sdpa_powerb powers 0%nat (if norm_input then 2 else sdpa_input_power wide dim (Some scale)) && sdpa_powerb powers 1%nat (if norm_input then 2 else sdpa_input_power wide dim (Some scale)) && sdpa_powerb vp 1%nat (if norm_input then 2 else 0) &&
 gpt_stage_parameters O [f data;f data;f score;None;None;None] (params q) &&
 gpt_stage_parameters O [f 523776;byte 262144;None] (params e) && gpt_stage_parameters O [f score;f score;None] (params s) &&
 gpt_stage_parameters O [f score;byte 262144;f score;None] (params m) &&
 gpt_stage_parameters O [f score;f score;None] (params a) && gpt_stage_parameters O [f score;f data;f data;None;None;None] (params v) &&
 structured_region_equalb (body q) (gpt_qk_template source_tf32 dim) &&
 structured_region_equalb (body e) (sdpa_gpt_eq_body 512 1024) && structured_region_equalb (body s) (sdpa_gpt_scale_body scale) &&
 structured_region_equalb (body m) (sdpa_gpt_fill_body 512) && structured_region_equalb (body v) (gpt_pv_template source_tf32 dim)
 then match sdpa_gpt_softmax (params a) (body a) with
 | Some packet=>sdpa_gpt_link pairs dim scale packet (args q) (args e) (args s) (args m) (args a) (args v) | None=>None end
 else None | _=>None end.

Definition sdpa_gpt_byte_range values entries position := match argument_view values position with
 | Some v=>match view_element v,view_space v,view_extents v,view_strides v,listed_memory entries (view_allocation v) with
 | Store8,GlobalSpace,[n],[st],Some a=>let addr:=allocation_base a in
   if (n=?262144) && (view_offset v=?0) && (st=?1) && (addr mod 16=?0) && (0<=?addr) && (262144<=?allocation_size a) && allocation_live a
   then Some(view_allocation v,addr,addr+262144) else None|_,_,_,_,_=>None end | None=>None end.
Definition sdpa_gpt_caller target p (retained:list (source_pipeline_component target)) values entries :=
 let rows:=gpt_pairs p*512 in let data:=Z.to_nat (rows*gpt_dim p) in let score:=Z.to_nat (rows*512) in
 match wgn_pointer_ranges entries values [gpt_o p;gpt_scores p;gpt_scaled p;gpt_masked p;gpt_probability p] [data;score;score;score;score],
       wgn_pointer_ranges entries values [gpt_q p;gpt_k p;gpt_v p;gpt_mask p] [data;data;data;523776%nat],
       sdpa_gpt_byte_range values entries (gpt_maskbytes p) with
 | Some floats,Some reads,Some flag=>let writes:=flag::floats in wgn_ranges_disjoint writes &&
    forallb(fun w=>forallb(wgn_ranges_separate w)reads)writes &&
    forallb(fun scratch=>forallb(fun st=>forallb(gr_dead_binding values entries scratch)(pipeline_arguments _ st))retained)(sdpa_gpt_discarded p)
 | _,_,_=>false end.
Definition sdpa_gpt_mask_wordb row col raw := if (col<=?row)%nat then Z.eqb raw 1065353216 else Z.eqb (raw mod 2^31) 0.
Definition sdpa_gpt_mask_scan n pitch (word:Z->option Z) := forallb(fun row=>forallb(fun col=>
 match word (Z.of_nat row*pitch+Z.of_nat col) with Some raw=>sdpa_gpt_mask_wordb row col raw|None=>false end)(seq 0 n))(seq 0 n).
Definition sdpa_gpt_mask_caller target p values entries := match argument_view values (gpt_mask p) with
 | Some v=>sdpa_gpt_mask_scan 512 1024 (premise_word (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) v)
 | None=>false end.
Theorem sdpa_gpt_mask_scan_sound : forall n pitch word,
 sdpa_gpt_mask_scan n pitch word=true -> forall row col,(row<n)%nat -> (col<n)%nat ->
 exists raw,word (Z.of_nat row*pitch+Z.of_nat col)=Some raw /\
 (if (col<=?row)%nat then raw=1065353216 else raw mod 2^31=0).
Proof.
 intros n pitch word H row col R C;unfold sdpa_gpt_mask_scan in H;rewrite forallb_forall in H.
 specialize(H row ltac:(apply in_seq;lia));rewrite forallb_forall in H;specialize(H col ltac:(apply in_seq;lia)).
 destruct(word _)as[w|]eqn:E;try discriminate;exists w;split;[reflexivity|].
 unfold sdpa_gpt_mask_wordb in H;destruct (col<=?row)%nat;apply Z.eqb_eq;assumption.
Qed.

Theorem sdpa_gpt_mask_word_matches_source : forall row col raw,
 (0<=raw<2^32)%Z -> sdpa_gpt_mask_wordb row col raw=true ->
 exists lo hi,floating_compute_compare Binary32 FloatOrderedLessEqual raw 0=Some lo /\
    floating_compute_compare Binary32 FloatOrderedLessEqual 0 raw=Some hi /\ andb lo hi=Nat.ltb row col.
Proof.
 intros row col raw Range H;unfold sdpa_gpt_mask_wordb in H;destruct (col<=?row)%nat eqn:C;apply Z.eqb_eq in H.
 - subst;apply Nat.leb_le in C;assert (E:Nat.ltb row col=false) by (apply Nat.ltb_ge;lia);rewrite E;exists false,true;vm_compute;auto.
 - apply Nat.leb_gt in C;assert (E:Nat.ltb row col=true) by (apply Nat.ltb_lt;lia);rewrite E.
   change (raw mod 2147483648=0)%Z in H;assert (Cases:raw=0 \/ raw=2147483648).
   { pose proof (Z.div_mod raw 2147483648 ltac:(lia));change (0<=raw<4294967296)%Z in Range;lia. }
   destruct Cases as[->| ->];exists true,true;vm_compute;auto.
Qed.

Theorem sdpa_gpt_bind_source_bodies : forall target q e s m a v powers vp normals wide use_mma source_tf32 norm_input pairs dim scale p,
 sdpa_gpt_bind target [q;e;s;m;a;v] powers vp normals wide use_mma source_tf32 norm_input pairs dim scale=Some p ->
 let body st:=subgroup_origin_body(source_api_native_origin target(pipeline_session _ st)) in
 body q=gpt_qk_template source_tf32 dim /\ body e=sdpa_gpt_eq_body 512 1024 /\ body s=sdpa_gpt_scale_body scale /\
 body m=sdpa_gpt_fill_body 512 /\ body v=gpt_pv_template source_tf32 dim /\
 exists packet,sdpa_gpt_softmax (subgroup_origin_parameters(source_api_native_origin target(pipeline_session _ a))) (body a)=Some packet.
Proof.
 intros target q e s m a v powers vp normals wide use_mma source_tf32 norm_input pairs dim scale p;unfold sdpa_gpt_bind.
 destruct (_ && _)%bool eqn:Checks;[|discriminate];destruct(sdpa_gpt_softmax _ _)as[packet|]eqn:Tree;[|discriminate];intros _.
 repeat rewrite Bool.andb_true_iff in Checks;cbn zeta;repeat split;try(apply structured_region_equalb_spec;tauto).
 exists packet;reflexivity.
Qed.
