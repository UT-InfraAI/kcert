(** Decidable checks for every structural fact of the warp-fold refinement. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeTypes StructuredIR StaticStructured StaticTypes
 FloatingValue NormalizedOrderedTree NormalizedPrimitive.
From Kcert.Spec.machine Require Import AddressBinding.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.vector Require Import VectorScalarRenaming Fp16LoadRunExecution.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames ScopedStructuredRenaming StructuredEquality.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.integer Require Import SubgroupSourceKernel SubgroupSourceRecipe SubgroupCallerViews SubgroupInputPositions.
From Kcert.Analyses.reduction Require Import OrderedSourceTree.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldSyntax WarpFoldFold WarpFoldTail WarpFoldEvent
 WarpFoldKernel WarpFoldPlan.
Import ListNotations.
Open Scope nat_scope.

Section Component.
Variable syntax:warp_fold_syntax.
Variable families shared size:nat.
Variable captures:list(nat*Z).
Definition wf_scopeb id:=negb(wf_inb id(wf_arguments syntax))&&negb(wf_inb id(map fst captures)).
Lemma wf_scopeb_sound:forall id,wf_scopeb id=true->wf_scope syntax captures id.
Proof.
 intros id Checked;unfold wf_scopeb in Checked;apply Bool.andb_true_iff in Checked as[Arguments Names].
 apply Bool.negb_true_iff,wf_inb_false in Arguments,Names;split;assumption.
Qed.
Definition wf_ids_inb support instruction:=match elementwise_instruction_ids instruction with
 | Some ids=>forallb(fun id=>wf_inb id support)ids|None=>false end.
Fixpoint wf_renamedb support rename(source target:list structured_instruction):bool:=match source,target with
 | [],[]=>true
 | instruction::rest,renamed::others=>wf_ids_inb support instruction&&
   match vector_rename_instruction rename instruction with
   | Some actual=>if structured_instruction_eq_dec actual renamed then true else false|None=>false end&&
   wf_renamedb support rename rest others
 | _,_=>false end.
Lemma wf_renamedb_sound:forall support rename source target,wf_renamedb support rename source target=true->
 Forall2(warp_fold_renamed_instruction(fun id=>In id support)rename)source target.
Proof.
 intros support rename source;induction source as[|instruction rest IH];intros[|renamed others]Checked;cbn in Checked;
 try discriminate;constructor.
 - repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as[[Ids Renamed]_].
   unfold wf_ids_inb in Ids;destruct(elementwise_instruction_ids instruction)as[ids|]eqn:Known;[|discriminate].
   split;[exists ids;split;[exact Known|apply Forall_forall;intros id Member;
    apply wf_inb_spec;rewrite forallb_forall in Ids;exact(Ids id Member)]|].
   destruct(vector_rename_instruction rename instruction)as[actual|];[|discriminate].
   destruct(structured_instruction_eq_dec actual renamed);[subst;reflexivity|discriminate].
 - repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as[_ Rest];apply IH;exact Rest.
Qed.
Definition wf_classifyb lane id:=
 let rename:=wf_rename syntax shared size lane in
 let segment:=runtime_prefix_result_ids(wf_segment_at syntax shared size lane) in
 let shared_results:=runtime_prefix_result_ids(wf_shared_part syntax shared) in
 let early:=runtime_prefix_result_ids(wf_shared_part syntax shared++wf_before syntax shared size lane) in
 let before:=runtime_prefix_result_ids(wf_before syntax shared size lane) in
 (wf_inb id segment&&wf_scopeb(rename id)&&negb(wf_inb(rename id)shared_results)&&
   wf_inb(rename id)(runtime_prefix_result_ids(wf_segment_at syntax shared size 0))) ||
 (existsb(fun family=>Nat.eqb id(nth(wf_lanes*family+lane)(wf_arguments syntax)0)&&
   Nat.eqb(rename id)(nth(wf_lanes*family)(wf_arguments syntax)0))(seq 0 families)&&
   negb(wf_inb id early)&&negb(wf_inb(rename id)shared_results)) ||
 (wf_inb(rename id)(map fst captures)&&negb(wf_inb id early)&&negb(wf_inb(rename id)shared_results)&&
   negb(wf_inb id(wf_induction syntax::wf_arguments syntax))&&negb(wf_inb(rename id)(wf_induction syntax::wf_arguments syntax))) ||
 (Nat.eqb(rename id)id&&wf_scopeb id&&negb(wf_inb id before)).
Definition wf_componentb lane:=
 let support:=wf_support syntax shared size lane in let rename:=wf_rename syntax shared size lane in
 forallb(fun position=>wf_inb(nth position(wf_yields syntax)0)(runtime_prefix_result_ids(wf_segment_at syntax shared size lane)))
  (wf_positions families lane)&&
 wf_renamedb support rename(wf_segment_at syntax shared size lane)(wf_segment_at syntax shared size 0)&&
 scoped_injectiveb support rename&&
 list_equalb Nat.eqb(wf_lane_yields syntax families)(map rename(wf_component_ids(wf_yields syntax)families lane))&&
 forallb(fun position=>wf_inb(nth position(wf_yields syntax)0)support)(wf_positions families lane)&&
 forallb(wf_classifyb lane)support.
Lemma wf_nat_list_equalb:forall a b,list_equalb Nat.eqb a b=true->a=b.
Proof. intros a b;apply list_equalb_spec;intros;apply Nat.eqb_eq. Qed.
Theorem wf_componentb_sound:forall lane,wf_componentb lane=true->wf_component_facts syntax families shared size captures lane.
Proof.
 intros lane Checked;unfold wf_componentb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[Defined Renamed]Injective]Yields]Supported]Classify].
 constructor.
 - apply Forall_forall;intros position Member;rewrite forallb_forall in Defined;apply wf_inb_spec,Defined,Member.
 - apply wf_renamedb_sound;exact Renamed.
 - apply scoped_injectiveb_sound;exact Injective.
 - apply wf_nat_list_equalb;exact Yields.
 - apply Forall_forall;intros position Member;rewrite forallb_forall in Supported;apply wf_inb_spec,Supported,Member.
 - intros id Member;rewrite forallb_forall in Classify;specialize(Classify id Member);unfold wf_classifyb in Classify.
   repeat rewrite Bool.orb_true_iff in Classify;repeat rewrite Bool.andb_true_iff in Classify.
   destruct Classify as[[[[[[Defined' Scope]NotShared]Zero]|[[Carry NotEarly]NotLane]]|[[[[Capture NotEarly]NotLane]NotSource]NotTarget]]|[[Fixed Scope]NotBefore]].
   + left;split;[apply wf_inb_spec;exact Defined'|split;[apply wf_scopeb_sound;exact Scope|split;
     [apply wf_inb_false,Bool.negb_true_iff;exact NotShared|apply wf_inb_spec;exact Zero]]].
   + right;left;apply existsb_exists in Carry as[family[Family Same]];apply Bool.andb_true_iff in Same as[Source Target].
     apply Nat.eqb_eq in Source,Target;apply in_seq in Family.
     exists family;split;[lia|split;[exact Source|split;[exact Target|split;
      [apply wf_inb_false,Bool.negb_true_iff;exact NotEarly|apply wf_inb_false,Bool.negb_true_iff;exact NotLane]]]].
   + right;right;left.
     apply wf_inb_spec,in_map_iff in Capture as[[name scale][Name Inside]];cbn in Name;subst name.
     exists scale;split;[exact Inside|split;[apply wf_inb_false,Bool.negb_true_iff;exact NotEarly|split;
      [apply wf_inb_false,Bool.negb_true_iff;exact NotLane|split;
      [apply wf_inb_false,Bool.negb_true_iff;exact NotSource|apply wf_inb_false,Bool.negb_true_iff;exact NotTarget]]]].
   + right;right;right;apply Nat.eqb_eq in Fixed;split;[exact Fixed|split;
     [apply wf_scopeb_sound;exact Scope|apply wf_inb_false,Bool.negb_true_iff;exact NotBefore]].
Qed.
End Component.

Section Facts.
Variable syntax:warp_fold_syntax.
Variable plan:wf_plan.
Variable parameters:list(nat*runtime_type).
Variable out_position:nat.
Variable columns count:Z.
Notation families:=(wfp_families plan).
Notation shared:=(wfp_shared plan).
Notation size:=(wfp_size plan).
Notation captures:=(wfp_captures plan).
Notation trees:=(wfp_trees plan).
Notation epilogue:=(wfp_epilogue plan).
Notation roots:=(wfp_roots plan).
Notation out_base:=(wfp_out_base plan).

Definition wf_fold_checkb:=
 Nat.ltb 0 families&&Nat.eqb(List.length(wf_arguments syntax))(wf_lanes*families)&&
 Nat.eqb(List.length(wf_yields syntax))(wf_lanes*families)&&
 list_equalb runtime_type_eqb(wf_types syntax)(repeat warp_fold_f32(wf_lanes*families))&&
 forallb warp_fold_straightb(wf_body syntax)&&
 readonly_prefix_checkb(wf_shared_part syntax shared++wf_segment_at syntax shared size 0)&&
 forallb(fun instruction=>match elementwise_instruction_ids instruction with
  | Some ids=>forallb(wf_scopeb syntax captures)ids|None=>false end)(wf_shared_part syntax shared)&&
 forallb(wf_componentb syntax families shared size captures)(seq 0 wf_lanes).
Theorem wf_fold_checkb_sound:wf_fold_checkb=true->wf_fold_facts syntax families shared size captures.
Proof.
 intros Checked;unfold wf_fold_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[Families Arity]Yields]Types]Straight]Readonly]Scope]Components].
 constructor.
 - apply Nat.ltb_lt;exact Families.
 - apply Nat.eqb_eq;exact Arity.
 - apply Nat.eqb_eq;exact Yields.
 - apply(list_equalb_spec _ _ runtime_type_eqb_spec);exact Types.
 - exact Straight.
 - exact Readonly.
 - apply Forall_forall;intros instruction Member;rewrite forallb_forall in Scope;specialize(Scope instruction Member).
   destruct(elementwise_instruction_ids instruction)as[ids|]eqn:Ids;[|discriminate].
   exists ids;split;[exact Ids|apply Forall_forall;intros id Inside;rewrite forallb_forall in Scope;apply wf_scopeb_sound,Scope,Inside].
 - intros lane Lane;rewrite forallb_forall in Components;apply wf_componentb_sound,Components,in_seq;lia.
Qed.

Definition wf_instructions_eqb(first second:list structured_instruction):=
 if list_eq_dec structured_instruction_eq_dec first second then true else false.
Definition wf_tail_checkb:=
 wf_instructions_eqb(wf_tail syntax)(trees++epilogue)&&forallb wf_pureb trees&&forallb wf_pureb epilogue&&
 Nat.eqb(List.length roots)families&&
 forallb(fun family=>match wf_decode_nodes(wf_family_block trees family)with
  | Some nodes=>ordered_tree_rootb(wf_family_ids(wf_results syntax)family)nodes(nth family roots 0)|None=>false end)(seq 0 families)&&
 forallb(fun root=>wf_inb root(runtime_prefix_result_ids trees))roots&&
 forallb(fun id=>wf_inb id(runtime_prefix_result_ids epilogue)||wf_inb id roots||
  (negb(wf_inb id(wf_results syntax))&&negb(wf_inb id(runtime_prefix_result_ids trees))))(wf_segment_names epilogue).
Lemma wf_decode_nodes_members:forall instructions nodes,wf_decode_nodes instructions=Some nodes->
 Forall(fun node=>In(ordered_node_instruction node)instructions)nodes.
Proof.
 induction instructions as[|instruction rest IH];intros nodes Decoded;cbn in Decoded.
 - injection Decoded as <-;constructor.
 - destruct(ordered_node_of_instruction instruction)as[node|]eqn:Node;[|discriminate].
   destruct(wf_decode_nodes rest)as[tail|];[|discriminate];injection Decoded as <-.
   constructor;[left;symmetry;symmetry;apply ordered_node_instruction_exact;exact Node|].
   eapply Forall_impl;[|apply IH;reflexivity];intros other Member;right;exact Member.
Qed.
Theorem wf_tail_checkb_sound:wf_tail_checkb=true->wf_tail_facts syntax families trees epilogue roots.
Proof.
 intros Checked;unfold wf_tail_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[Split Trees]Epilogue]Length]Families]Roots]Support].
 constructor.
 - unfold wf_instructions_eqb in Split;destruct(list_eq_dec _ _ _);[exact e|discriminate].
 - exact Trees.
 - exact Epilogue.
 - apply Nat.eqb_eq;exact Length.
 - intros family Family;rewrite forallb_forall in Families;specialize(Families family ltac:(apply in_seq;lia)).
   destruct(wf_decode_nodes(wf_family_block trees family))as[nodes|]eqn:Decoded;[|discriminate].
   exists nodes;split;[|exact Families].
   eapply Forall_impl;[|apply wf_decode_nodes_members;exact Decoded];intros node Member.
   unfold wf_family_block in Member.
   rewrite <-(firstn_skipn(31*family)trees);apply in_or_app;right.
   rewrite <-(firstn_skipn 31(skipn(31*family)trees));apply in_or_app;left;exact Member.
 - intros id Member;rewrite forallb_forall in Roots;apply wf_inb_spec,Roots,Member.
 - intros id Member;rewrite forallb_forall in Support;specialize(Support id Member).
   repeat rewrite Bool.orb_true_iff in Support;repeat rewrite Bool.andb_true_iff in Support.
   destruct Support as[[Result|Root]|[NotResult NotTree]].
   + left;apply wf_inb_spec;exact Result.
   + right;left;apply wf_inb_spec;exact Root.
   + right;right;split;[apply wf_inb_false,Bool.negb_true_iff;exact NotResult|apply wf_inb_false,Bool.negb_true_iff;exact NotTree].
Qed.
End Facts.

Section Whole.
Variable syntax:warp_fold_syntax.
Variable plan:wf_plan.
Variable parameters:list(nat*runtime_type).
Variable out_position:nat.
Variable columns count:Z.
Notation families:=(wfp_families plan).
Notation shared:=(wfp_shared plan).
Notation size:=(wfp_size plan).
Notation captures:=(wfp_captures plan).
Notation trees:=(wfp_trees plan).
Notation epilogue:=(wfp_epilogue plan).
Notation roots:=(wfp_roots plan).
Notation out_base:=(wfp_out_base plan).

Definition wf_index_instructionb instruction:=match instruction with
 | ScalarInstruction result operation[base;column]=>Nat.eqb result(wf_index syntax)&&Nat.eqb base out_base&&
   Nat.eqb column(wf_column syntax)&&
   match scalar_instruction operation,scalar_result operation with Binary Add,Index=>true|_,_=>false end
 | _=>false end.
Definition wf_source_checkb:=
 wf_fold_checkb syntax plan&&wf_tail_checkb syntax plan&&mapping_ids_distinctb roots&&
 Nat.eqb(List.length(wf_results syntax))(wf_lanes*families)&&Nat.eqb(List.length(wf_initial syntax))(wf_lanes*families)&&
 forallb(fun lane=>forallb(fun position=>Nat.eqb(nth position(wf_initial syntax)0)(nth(wf_lanes*(position/wf_lanes))(wf_initial syntax)0))
  (wf_positions families lane))(seq 0 wf_lanes)&&
 (wf_inb(wf_value syntax)(runtime_prefix_result_ids epilogue)||wf_inb(wf_value syntax)roots)&&
 existsb wf_index_instructionb epilogue&&wf_inb(wf_index syntax)(runtime_prefix_result_ids epilogue)&&
 negb(wf_inb out_base roots)&&negb(wf_inb(wf_column syntax)roots)&&negb(wf_inb(wf_view syntax)roots)&&
 negb(wf_inb out_base(runtime_prefix_result_ids epilogue))&&negb(wf_inb(wf_column syntax)(runtime_prefix_result_ids epilogue))&&
 negb(wf_inb(wf_view syntax)(runtime_prefix_result_ids(wf_tail syntax)))&&negb(wf_inb(wf_view syntax)(wf_results syntax))&&
 forallb pure_prefix_instruction(wf_column_prefix syntax).
Theorem wf_source_checkb_sound:wf_source_checkb=true->wf_source_facts syntax families shared size captures trees epilogue roots out_base.
Proof.
 intros Checked;unfold wf_source_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[[[[[[[[[Fold Tail]Roots]Results]Initial]Seeds]Value]Index]IndexResult]BaseRoot]ColumnRoot]ViewRoot]
  BaseEpilogue]ColumnEpilogue]ViewTail]ViewResults]Column].
 constructor.
 - apply wf_fold_checkb_sound;exact Fold.
 - apply wf_tail_checkb_sound;exact Tail.
 - apply mapping_ids_distinctb_spec;exact Roots.
 - apply Nat.eqb_eq;exact Results.
 - apply Nat.eqb_eq;exact Initial.
 - intros lane position Lane Member;rewrite forallb_forall in Seeds;specialize(Seeds lane ltac:(apply in_seq;lia)).
   rewrite forallb_forall in Seeds;apply Nat.eqb_eq,Seeds,Member.
 - apply Bool.orb_true_iff in Value as[Result|Root];[left|right];apply wf_inb_spec;assumption.
 - apply existsb_exists in Index as[instruction[Member Checked]].
   destruct instruction as[result operation[|base[|column[|]]]| | | | | | | | | | |];cbn in Checked;try discriminate.
   repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as[[[Result Base]Same]Kind].
   apply Nat.eqb_eq in Result,Base,Same;subst.
   exists operation;split;[exact Member|].
   destruct(scalar_instruction operation)as[bits|opcode|predicate|cast| |name];try discriminate;destruct opcode;try discriminate;
   destruct(scalar_result operation);try discriminate;auto.
 - apply wf_inb_spec;exact IndexResult.
 - split;[apply wf_inb_false,Bool.negb_true_iff;exact BaseRoot|split;
   [apply wf_inb_false,Bool.negb_true_iff;exact ColumnRoot|apply wf_inb_false,Bool.negb_true_iff;exact ViewRoot]].
 - split;[apply wf_inb_false,Bool.negb_true_iff;exact BaseEpilogue|apply wf_inb_false,Bool.negb_true_iff;exact ColumnEpilogue].
 - apply wf_inb_false,Bool.negb_true_iff;exact ViewTail.
 - apply wf_inb_false,Bool.negb_true_iff;exact ViewResults.
 - exact Column.
Qed.

Definition wf_out_base_instructionb instruction:=match instruction with
 | ScalarInstruction result operation[row;cols]=>Nat.eqb result out_base&&Nat.eqb row(wf_row syntax)&&Nat.eqb cols(wf_columns syntax)&&
   match scalar_instruction operation,scalar_result operation with Binary Mul,Index=>true|_,_=>false end
 | _=>false end.
Definition wf_capture_rootb(capture:nat*Z):=match wf_root_index_value(wf_root syntax)(fst capture)with
 | Some raw=>subgroup_source_has_constant(wf_root syntax)(fst capture)Index raw&&Z.leb 0 raw&&Z.ltb raw 4611686018427387904
 | None=>false end.
Definition wf_capture_laneb lane id:=forallb(fun capture=>
 if Nat.eqb(fst capture)(wf_rename syntax shared size lane id)then
 match wf_root_index_value(wf_root syntax)(fst capture)with
 | Some raw0=>subgroup_source_has_constant(wf_root syntax)(fst capture)Index raw0&&
   subgroup_source_has_constant(wf_root syntax)id Index(raw0+snd capture*Z.of_nat lane)&&Z.leb 0 raw0&&Z.ltb raw0 4611686018427387904
 | None=>false end else true)captures.
Definition wf_kernel_checkb:=
 forallb wf_constantb(wf_root syntax)&&forallb wf_pureb(wf_row_prefix syntax)&&
 subgroup_source_has_constant(wf_root syntax)(wf_zero syntax)Index 0&&
 subgroup_source_has_constant(wf_root syntax)(wf_one syntax)Index 1&&
 subgroup_source_has_constant(wf_root syntax)(wf_columns syntax)Index columns&&Z.ltb 0 columns&&Z.ltb columns 2147483648&&
 subgroup_source_has_constant(wf_root syntax)(wf_count syntax)Index count&&Z.leb 0 count&&Z.ltb count 2147483648&&
 existsb wf_out_base_instructionb(wf_row_prefix syntax)&&
 mapping_ids_distinctb(map fst captures)&&forallb wf_capture_rootb captures&&
 forallb(fun lane=>forallb(wf_capture_laneb lane)(wf_support syntax shared size lane))(seq 0 wf_lanes)&&
 forallb(fun family=>wf_inb(nth(wf_lanes*family)(wf_initial syntax)0)(runtime_prefix_result_ids(wf_root syntax)))(seq 0 families)&&
 subgroup_caller_fp32_viewb parameters(wf_view syntax)&&
 match nth_error parameters out_position with Some(id,_)=>Nat.eqb id(wf_view syntax)|None=>false end&&
 subgroup_parameter_read_views_checkb parameters out_position
  (readonly_prefix_views(wf_shared_part syntax shared++wf_segment_at syntax shared size 0))&&
 forallb(fun id=>wf_scopeb syntax captures id&&negb(Nat.eqb id(wf_induction syntax)))
  (readonly_prefix_views(wf_shared_part syntax shared++wf_segment_at syntax shared size 0)).
Theorem wf_kernel_checkb_sound:wf_kernel_checkb=true->
 wf_kernel_facts syntax families shared size captures out_base parameters out_position columns count.
Proof.
 intros Checked;unfold wf_kernel_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[[[[[[[[[[[Root Row]Zero]One]Columns]ColumnsLow]ColumnsHigh]Count]CountLow]CountHigh]Base]Names]
  CaptureRoots]CaptureLanes]Seeds]View]Position]Inputs]Views].
 constructor.
 - exact Root.
 - apply wf_pure_prefix;exact Row.
 - apply wf_pure_readonly;exact Row.
 - apply subgroup_source_has_constant_checked;exact Zero.
 - apply subgroup_source_has_constant_checked;exact One.
 - apply subgroup_source_has_constant_checked;exact Columns.
 - apply Z.ltb_lt in ColumnsLow,ColumnsHigh;lia.
 - apply subgroup_source_has_constant_checked;exact Count.
 - apply Z.leb_le in CountLow;apply Z.ltb_lt in CountHigh;lia.
 - apply existsb_exists in Base as[instruction[Member Checked]].
   destruct instruction as[result operation[|row[|cols[|]]]| | | | | | | | | | |];cbn in Checked;try discriminate.
   repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as[[[Result Same]Cols]Kind].
   apply Nat.eqb_eq in Result,Same,Cols;subst.
   exists operation;split;[exact Member|].
   destruct(scalar_instruction operation)as[bits|opcode|predicate|cast| |name];try discriminate;destruct opcode;try discriminate;
   destruct(scalar_result operation);try discriminate;auto.
 - apply mapping_ids_distinctb_spec;exact Names.
 - intros capture Member;rewrite forallb_forall in CaptureRoots;specialize(CaptureRoots capture Member).
   unfold wf_capture_rootb in CaptureRoots.
   destruct(wf_root_index_value(wf_root syntax)(fst capture))as[raw|];[|discriminate].
   repeat rewrite Bool.andb_true_iff in CaptureRoots;destruct CaptureRoots as[[Constant Low]High].
   exists raw;split;[apply subgroup_source_has_constant_checked;exact Constant|apply Z.leb_le in Low;apply Z.ltb_lt in High;lia].
 - intros lane id scale Lane Member Capture.
   rewrite forallb_forall in CaptureLanes;specialize(CaptureLanes lane ltac:(apply in_seq;lia)).
   rewrite forallb_forall in CaptureLanes;specialize(CaptureLanes id Member).
   unfold wf_capture_laneb in CaptureLanes;rewrite forallb_forall in CaptureLanes;specialize(CaptureLanes _ Capture).
   cbn[fst snd]in CaptureLanes;rewrite Nat.eqb_refl in CaptureLanes.
   destruct(wf_root_index_value(wf_root syntax)(wf_rename syntax shared size lane id))as[raw0|];[|discriminate].
   repeat rewrite Bool.andb_true_iff in CaptureLanes;destruct CaptureLanes as[[[First Second]Low]High].
   exists raw0;split;[apply subgroup_source_has_constant_checked;exact First|split;
    [apply subgroup_source_has_constant_checked;exact Second|apply Z.leb_le in Low;apply Z.ltb_lt in High;lia]].
 - intros family Family;rewrite forallb_forall in Seeds;apply wf_inb_spec,Seeds,in_seq;lia.
 - exact View.
 - exact Position.
 - exact Inputs.
 - intros id Member;rewrite forallb_forall in Views;specialize(Views id Member).
   apply Bool.andb_true_iff in Views as[Scope Induction].
   split;[apply wf_scopeb_sound;exact Scope|apply Bool.negb_true_iff,Nat.eqb_neq in Induction;exact Induction].
Qed.
End Whole.
