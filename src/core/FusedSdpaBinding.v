(** Guarded binding of QK, stable row statistics, direct-division softmax and
    PV. The two GEMMs use a depth-major K and row-major V. All eight index
    arguments must be the full static dimensions of their respective stages. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR FloatingBits RuntimeBinding RuntimeTypes.
From Kcert.Spec.machine Require Import Memref.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.attention Require Import SdpaSourceTemplate.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Framework Require Import SourceApi SourcePipeline.
From Kcert.Core Require Import WgmmaRnaGroupNormSource WgmmaStridedReductionFusion.
From Kcert.Emit Require Import FusedSdpaCompositePrinter.
Import ListNotations.
Local Open Scope Z_scope.

Definition sdpa_pv_shared_bytes (dim : Z) : Z := ((3*64*dim*4+64*64*4)+64*dim*4+64*4)%Z.

Record sdpa_plan := {
 sdpa_pairs:Z;sdpa_length:Z;sdpa_dim:Z;
 sdpa_q:nat;sdpa_k:nat;sdpa_v:nat;sdpa_out:nat;
 sdpa_scores:nat;sdpa_maxima:nat;sdpa_sums:nat;sdpa_probs:nat
}.
Definition sdpa_discarded p := [sdpa_scores p;sdpa_maxima p;sdpa_sums p;sdpa_probs p].
Definition sdpa_rows p := sdpa_pairs p*sdpa_length p.
Definition sdpa_grid p := Z.to_nat (sdpa_pairs p*((sdpa_length p+63)/64)).
Definition sdpa_shared_bytes (use_mma:bool) dim := if use_mma then sdpa_pv_shared_bytes dim else 768*dim.
Definition sdpa_bytes use_mma p := Z.to_nat (sdpa_shared_bytes use_mma (sdpa_dim p)).
Definition sdpa_mode_ok (use_mma:bool) (normals:list nat) dim :=
 if use_mma then Z.eqb (dim mod 32) 0 && existsb (Nat.eqb O) normals && existsb (Nat.eqb (S O)) normals
 else true.
Definition sdpa_warp_capacity target (st:source_pipeline_component target) dim :=
 (0 <? dim) && (dim <=? 128) && (dim mod 32 =? 0) &&
 (sdpa_pv_shared_bytes dim <=? Z.of_nat (subgroup_origin_optin_workgroup_bytes
    (source_api_native_origin target (pipeline_session _ st)))).
Definition sdpa_arguments p := map PipelineArgument [sdpa_q p;sdpa_k p;sdpa_v p;sdpa_out p] ++ [PipelineIndex (sdpa_rows p)].
Definition sdpa_emission round_qk use_mma p := snd (sdpc_labelled_text (sdpa_pairs p) (sdpa_length p) (sdpa_dim p) None false true (round_qk || use_mma) use_mma false false).

Definition sdpa_powerb (clauses:list value_premise) arg maximum :=
 existsb (fun c=>Nat.eqb (premise_argument c) arg && (premise_magnitude_power c <=? maximum)) clauses.
Definition sdpa_parameter id expected (p:nat*runtime_type) := Nat.eqb (fst p) id &&
 match expected,snd p with
 | None,ScalarType Index=>true
 | Some n,FloatingMemrefType Binary32 ty=>
   match constraint_space ty,constraint_extents ty,constraint_offset ty,constraint_strides ty with
   | GlobalSpace,[Some extent],Some off,[Some stride]=>
      constraint_identity ty && Z.eqb extent n && Z.eqb off 0 && Z.eqb stride 1
   | _,_,_,_=>false end
 | _,_=>false end.
Fixpoint sdpa_parameters id expected params := match expected,params with
 | [],[]=>true
 | n::ns,p::ps=>sdpa_parameter id n p && sdpa_parameters (S id) ns ps
 | _,_=>false end.

Definition sdpa_shapesb pairs len dim qk stats apply pv :=
 let rows:=pairs*len in let data:=rows*dim in let score:=rows*len in
 (0<?pairs) && (0<?len) && (len<=?16384) && (0<?dim) && (dim<=?128) &&
 (data<?2^31) &&
 sdpa_parameters O [Some data;Some data;Some score;None;None;None] qk &&
 sdpa_parameters O [Some score;Some rows;Some rows;None] stats &&
 sdpa_parameters O [Some score;Some rows;Some rows;Some score;None] apply &&
 sdpa_parameters O [Some score;Some data;Some data;None;None;None] pv.

Definition sdpa_link pairs len dim (a s f b:list source_pipeline_argument) :=
 match a,s,f,b with
 | [PipelineArgument q;PipelineArgument k;PipelineArgument score;PipelineIndex am;PipelineIndex an;PipelineIndex ak],
   [PipelineArgument x;PipelineArgument mx;PipelineArgument sum;PipelineIndex sm],
   [PipelineArgument y;PipelineArgument xm;PipelineArgument xs;PipelineArgument prob;PipelineIndex fm],
   [PipelineArgument p;PipelineArgument v;PipelineArgument out;PipelineIndex bm;PipelineIndex bn;PipelineIndex bk]=>
   let rows:=pairs*len in
   if Nat.eqb score x && Nat.eqb score y && Nat.eqb mx xm && Nat.eqb sum xs && Nat.eqb prob p &&
      Z.eqb am rows && Z.eqb an len && Z.eqb ak dim && Z.eqb sm rows && Z.eqb fm (rows*len) &&
      Z.eqb bm rows && Z.eqb bn dim && Z.eqb bk len then
   Some {|sdpa_pairs:=pairs;sdpa_length:=len;sdpa_dim:=dim;sdpa_q:=q;sdpa_k:=k;sdpa_v:=v;sdpa_out:=out;
          sdpa_scores:=score;sdpa_maxima:=mx;sdpa_sums:=sum;sdpa_probs:=prob|} else None
 | _,_,_,_=>None end.

Definition sdpa_bind target (stages:list (source_pipeline_component target)) qk_powers pv_powers normals wide use_mma pairs len dim :=
 match stages with
 | [a;s;f;b]=>
   let origin c:=source_api_native_origin target (pipeline_session _ c) in
   let params c:=subgroup_origin_parameters (origin c) in let body c:=subgroup_origin_body (origin c) in
   if sdpa_shapesb pairs len dim (params a) (params s) (params f) (params b) &&
      ((sdpa_shared_bytes use_mma dim <=? Z.of_nat (subgroup_origin_optin_workgroup_bytes (origin a))) && sdpa_mode_ok use_mma normals dim) &&
      sdpa_bodiesb len dim (body a) (body s) (body f) (body b) &&
      sdpa_powerb qk_powers O (sdpa_input_power wide dim None) && sdpa_powerb qk_powers 1%nat (sdpa_input_power wide dim None) && sdpa_powerb pv_powers 1%nat 0
   then sdpa_link pairs len dim (pipeline_arguments _ a) (pipeline_arguments _ s) (pipeline_arguments _ f) (pipeline_arguments _ b)
   else None
 | _=>None end.

Definition sdpa_caller_check target p (retained:list (source_pipeline_component target)) values entries :=
 let rows:=sdpa_rows p in let scores:=Z.to_nat (rows*sdpa_length p) in let data:=Z.to_nat (rows*sdpa_dim p) in
 match wgn_pointer_ranges entries values (sdpa_out p::sdpa_discarded p) [data;scores;Z.to_nat rows;Z.to_nat rows;scores],
       wgn_pointer_ranges entries values [sdpa_q p;sdpa_k p;sdpa_v p] [data;data;data] with
 | Some writes,Some reads=>wgn_ranges_disjoint writes &&
    forallb (fun w=>forallb (wgn_ranges_separate w) reads) writes &&
    forallb (fun scratch=>forallb (fun st=>forallb (gr_dead_binding values entries scratch)
      (pipeline_arguments _ st)) retained) (sdpa_discarded p)
 | _,_=>false end.

Theorem sdpa_bind_source_bodies : forall target stages qa va normals wide use_mma pairs len dim plan,
 sdpa_bind target stages qa va normals wide use_mma pairs len dim=Some plan ->
 exists qk stats apply pv,stages=[qk;stats;apply;pv] /\
 let body c:=subgroup_origin_body (source_api_native_origin target (pipeline_session _ c)) in
 body qk=sdpa_bmm_template len dim len /\ body stats=sdpa_stats_template len /\
 (body apply=sdpa_apply_template len \/ body apply=sdpa_plain_apply_template len) /\ body pv=sdpa_bmm_template len len dim.
Proof.
 intros target stages qa va normals wide use_mma pairs len dim plan Bind.
 destruct stages as [|q [|s [|a [|p [|extra tail]]]]];try discriminate.
 cbn [sdpa_bind] in Bind;destruct (_ && _ && _ && _ && _ && _)%bool eqn:E;[|discriminate].
 repeat rewrite Bool.andb_true_iff in E;destruct E as [[[[[_ _] Bodies] _] _] _].
 exists q,s,a,p;split;[reflexivity|];apply sdpa_bodiesb_sound;exact Bodies.
Qed.

(** Fused Q/K/V/O addresses fit signed 32-bit indexing. The pre-fusion
    score buffer is only a caller range and has a 64-bit byte extent. *)
Lemma sdpa_dense_address_limits : forall pairs len dim,
 0<pairs -> 0<len<=16384 -> 0<dim -> pairs*len*dim<2^31 ->
 pairs*len*len*4 < 2^47.
Proof.
 intros pairs len dim P L D Data.
 assert (pairs*len<=pairs*len*dim) by nia.
 replace (2^47) with (2^31*16384*4) by reflexivity;nia.
Qed.

Record sdpa_scalar_plan := {
 sdpa_spairs:Z; sdpa_slen:Z; sdpa_sdim:Z; sdpa_sscale:option Z; sdpa_scausal:bool;
 sdpa_sq:nat; sdpa_sk:nat; sdpa_sv:nat; sdpa_so:nat; sdpa_sactive:source_pipeline_argument
}.
Definition sdpa_sargs p := map PipelineArgument [sdpa_sq p;sdpa_sk p;sdpa_sv p;sdpa_so p] ++ [sdpa_sactive p].
Definition sdpa_scalar_bind target (st:source_pipeline_component target) powers normals wide use_mma pairs len dim scale causal :=
 let origin:=source_api_native_origin target (pipeline_session _ st) in
 let size:=pairs*len*dim in
 match pipeline_arguments _ st with
 | [PipelineArgument q;PipelineArgument k;PipelineArgument v;PipelineArgument o;a] =>
 if (0<?pairs) && (0<?len) && (len<=?16384) && (0<?dim) && (dim<=?128) && (size<?2^31) &&
    (sdpa_shared_bytes use_mma dim<=?Z.of_nat (subgroup_origin_optin_workgroup_bytes origin)) && sdpa_mode_ok use_mma normals dim && sdpa_sscale_ok scale &&
    sdpa_parameters O [Some size;Some size;Some size;Some size;None] (subgroup_origin_parameters origin) &&
    sdpa_powerb powers 0%nat (sdpa_input_power wide dim scale) && sdpa_powerb powers 1%nat (sdpa_input_power wide dim scale) && sdpa_powerb powers 2%nat 0 &&
    structured_region_equalb (subgroup_origin_body origin) (sdpa_scalar_template len dim scale causal)
 then Some {|sdpa_spairs:=pairs;sdpa_slen:=len;sdpa_sdim:=dim;sdpa_sscale:=scale;sdpa_scausal:=causal;
             sdpa_sq:=q;sdpa_sk:=k;sdpa_sv:=v;sdpa_so:=o;sdpa_sactive:=a|} else None
 | _=>None end.
Definition sdpa_scalar_emission round_qk use_mma p :=
 snd (sdpc_labelled_text (sdpa_spairs p) (sdpa_slen p) (sdpa_sdim p) (sdpa_sscale p) (sdpa_scausal p) false (round_qk || use_mma) use_mma false false).
Definition sdpa_scalar_caller p values entries :=
 let rows:=sdpa_spairs p*sdpa_slen p in let size:=Z.to_nat (rows*sdpa_sdim p) in
 match wgn_bound_index values (sdpa_sactive p),wgn_view_bytes entries values (sdpa_so p) size,
       wgn_pointer_ranges entries values [sdpa_sq p;sdpa_sk p;sdpa_sv p] [size;size;size] with
 | Some a,Some o,Some reads=>(0<=?a)&&(a<=?rows)&&forallb (wgn_ranges_separate o) reads
 | _,_,_=>false end.
Theorem sdpa_scalar_checked_body : forall target st powers normals wide use_mma pairs len dim scale causal plan,
 sdpa_scalar_bind target st powers normals wide use_mma pairs len dim scale causal=Some plan ->
 subgroup_origin_body (source_api_native_origin target (pipeline_session _ st))=sdpa_scalar_template len dim scale causal.
Proof.
 intros target st powers normals wide use_mma pairs len dim scale causal plan;unfold sdpa_scalar_bind.
 destruct (pipeline_arguments target st) as [|q [|k [|v [|o [|a [|extra tail]]]]]];try discriminate.
 all: repeat match goal with x : source_pipeline_argument |- _ => destruct x end; try discriminate.
 all: destruct (_ && _)%bool eqn:Bound;[|discriminate];intros _;
 apply Bool.andb_true_iff in Bound as [_ E];apply structured_region_equalb_spec;exact E.
Qed.
