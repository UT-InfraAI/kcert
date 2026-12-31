(** * Build-time admission registration and recursive region composition.
    An extension returns a semantic certificate. Data cannot supply a proof or
    add a rule to the registry. Diagnostics identify a zero-based source path. *)
From Stdlib Require Import Lists.List Strings.String NArith.NArith ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar StructuredIR SequenceAdmission.
From Kcert.Analyses Require Import admission.ProgramAdmission admission.LoopAdmission admission.AdmissionCertificate execution.LoopComposition admission.ValueRegionAdmission admission.MappedLoopAdmission admission.DynamicValueRegionAdmission admission.ConditionalAdmission admission.FloatGuardedRegionAdmission.
Import ListNotations.
Open Scope string_scope.
Close Scope Z_scope.

Record admission_rejection := {
  admission_rejection_path:list nat;
  admission_rejection_reason:string;
}.
Inductive admission_result (A:Type) :=
  | AdmissionAccepted (certificate:A)
  | AdmissionRejected (rejection:admission_rejection).
Arguments AdmissionAccepted {A} _.
Arguments AdmissionRejected {A} _.
Definition reject_admission {A} prefix position reason : admission_result A :=
  AdmissionRejected {|admission_rejection_path:=prefix++[position];admission_rejection_reason:=reason|}.

Fixpoint certify_composed_region (rules:list admission_rule) iw expected facts (prefix:list nat) (position:nat) (region:structured_region) {struct region} :
  admission_result (region_admission iw expected facts region).
Proof.
  destruct region as [kind ids|instruction following].
  - destruct ids;[|exact (reject_admission prefix position "unsupported-region-results")].
    destruct (exit_eqb kind expected) eqn:E;[|exact (reject_admission prefix position "wrong-region-terminator")].
    exact (AdmissionAccepted (admit_empty_region iw expected facts kind E)).
  - destruct instruction as [result operation operands|result view indices|view value indices|
      result view dimension|result source ty|result source offsets sizes steps ty|
      result operation operands|operation operands|condition results types yes no|
      lower upper step induction arguments initial results types body|result operation operands|name].
    all:try (match goal with
      | |- admission_result (region_admission _ _ _ (RegionDo ?node _))=>
        lazymatch node with
        | ForInstruction _ _ _ _ _ _ _ _ _=>fail
        | _=>destruct (certify_registered_instruction rules iw facts node) as [first|];
          [destruct (certify_composed_region rules iw expected (instruction_admission_next _ _ _ first)
            prefix (S position) following) as [rest|failure];
            [exact (AdmissionAccepted (admit_sequence iw expected facts node following first rest))|exact (AdmissionRejected failure)]
          |exact (reject_admission prefix position "no-instruction-admission-rule")]
        end
      end).
    destruct arguments;[|exact (reject_admission prefix position "unsupported-loop-carried-values")].
    destruct initial;[|exact (reject_admission prefix position "unsupported-loop-carried-values")].
    destruct results;[|exact (reject_admission prefix position "unsupported-loop-carried-values")].
    destruct types;[|exact (reject_admission prefix position "unsupported-loop-carried-values")].
    destruct (derive_loop_geometry facts lower upper step) as [geometry|] eqn:Egeometry;
      [|exact (reject_admission prefix position "missing-loop-bound-facts")].
    destruct (check_loop_geometry iw facts lower upper step geometry) eqn:Hgeometry;
      [|exact (reject_admission prefix position "invalid-loop-geometry")].
    destruct (admission_bind facts induction
      (AdmissionIndex (geometry_lower geometry) (geometry_upper_bound geometry))) as [local|] eqn:Ebind;
      [|exact (reject_admission prefix position "loop-induction-is-not-fresh")].
    destruct (certify_composed_region rules iw YieldExit local (prefix++[position])%list 0 body) as [checked|failure];
      [|exact (AdmissionRejected failure)].
    pose (first:=admit_bounded_loop iw facts lower upper step induction body geometry local Hgeometry Ebind checked).
    destruct (certify_composed_region rules iw expected facts prefix (S position) following) as [rest|failure];
      [|exact (AdmissionRejected failure)].
    exact (AdmissionAccepted (admit_sequence iw expected facts _ following first rest)).
Defined.

(** A typed region certificate composes the same registered instruction rules.
    Types suffice for scalar carries. Memref carries need additional view facts. *)
Fixpoint certify_value_region (rules:list admission_rule) iw expected facts value_types
  (prefix:list nat) (position:nat) (region:structured_region) {struct region} :
  admission_result (value_region_admission iw expected facts value_types region).
Proof.
  destruct region as [kind ids|instruction following].
  - destruct (exit_eqb kind expected) eqn:E;[|exact (reject_admission prefix position "wrong-region-terminator")].
    destruct (admission_runtime_operands_check facts ids value_types) eqn:Hids;
      [exact (AdmissionAccepted (admit_value_terminator iw expected facts value_types kind ids E Hids))|].
    destruct value_types;[exact (reject_admission prefix position "unsupported-region-results")|
      exact (reject_admission prefix position "region-result-type-or-arity")].
  - destruct instruction as [result operation operands|result view indices|view value indices|
      result view dimension|result source ty|result source offsets sizes steps ty|
      result operation operands|operation operands|condition results types yes no|
      lower upper step induction arguments initial results types body|result operation operands|name].
    all:try (match goal with
      | |- admission_result (value_region_admission _ _ _ _ (RegionDo ?node _))=>
        lazymatch node with
        | ForInstruction _ _ _ _ _ _ _ _ _=>fail
        | IfInstruction _ _ _ _ _=>fail
        | _=>destruct (certify_registered_instruction rules iw facts node) as [first|];
          [destruct (certify_value_region rules iw expected (instruction_admission_next _ _ _ first) value_types
            prefix (S position) following) as [rest|failure];
            [exact (AdmissionAccepted (admit_value_sequence iw expected facts value_types node following first rest))|exact (AdmissionRejected failure)]
          |exact (reject_admission prefix position "no-instruction-admission-rule")]
        end
      end).
    { destruct (certify_dynamic_exact_alias iw facts(IfInstruction condition results types yes no))as[first|].
      { destruct(certify_value_region rules iw expected(instruction_admission_next _ _ _ first)value_types
          prefix(S position)following)as[rest|failure];[|exact(AdmissionRejected failure)].
        exact(AdmissionAccepted(admit_value_sequence iw expected facts value_types _ following first rest)). }
      destruct (admission_runtime_operands_check facts [condition] [ScalarType (Integer W1)]) eqn:Hcondition;
        [|exact (reject_admission prefix position "conditional-condition-type-or-facts")].
      destruct (admission_bind_typed facts results types) as [resultfacts|] eqn:Eresults;
        [|exact (reject_admission prefix position "conditional-result-type-arity-or-freshness")].
      destruct (certify_value_region rules iw YieldExit facts types (prefix++[position;0])%list 0 yes) as [yes_checked|failure];
        [|exact (AdmissionRejected failure)].
      destruct (certify_value_region rules iw YieldExit facts types (prefix++[position;1])%list 0 no) as [no_checked|failure];
        [|exact (AdmissionRejected failure)].
      pose (first:=admit_dynamic_typed_if iw facts condition results types yes no resultfacts
        Hcondition Eresults yes_checked no_checked).
      destruct (certify_value_region rules iw expected resultfacts value_types prefix (S position) following) as [rest|failure];
        [|exact (AdmissionRejected failure)].
      exact (AdmissionAccepted (admit_value_sequence iw expected facts value_types _ following first rest)). }
    destruct (derive_loop_geometry facts lower upper step) as [geometry|] eqn:Egeometry;
      [|exact (reject_admission prefix position "missing-loop-bound-facts")].
    destruct (check_mapped_loop_geometry iw facts lower upper step geometry) eqn:Hgeometry;
      [|exact (reject_admission prefix position "invalid-loop-geometry")].
    destruct (admission_bind facts induction
      (AdmissionIndex (geometry_lower geometry) (dynamic_loop_induction_upper_bound facts lower geometry))) as [inductionfacts|] eqn:Einduction;
      [|exact (reject_admission prefix position "loop-induction-is-not-fresh")].
    destruct (admission_bind_typed inductionfacts arguments types) as [localfacts|] eqn:Earguments;
      [|exact (reject_admission prefix position "loop-argument-type-arity-or-freshness")].
    destruct (admission_bind_typed facts results types) as [resultfacts|] eqn:Eresults;
      [|exact (reject_admission prefix position "loop-result-type-arity-or-freshness")].
    destruct (admission_runtime_operands_check facts initial types) eqn:Hinitial;
      [|exact (reject_admission prefix position "loop-initial-type-or-arity")].
    destruct (Z.leb (geometry_upper_bound geometry) (geometry_lower geometry)) eqn:Hempty.
    + apply Z.leb_le in Hempty.
      pose (first:=admit_dynamic_empty_typed_loop iw facts lower upper step induction arguments initial results types body geometry
        resultfacts Hgeometry Hempty (admission_bind_typed_length _ _ _ _ Earguments) Eresults Hinitial).
      destruct (certify_value_region rules iw expected resultfacts value_types prefix (S position) following) as [rest|failure];
        [|exact (AdmissionRejected failure)].
      exact (AdmissionAccepted (admit_value_sequence iw expected facts value_types _ following first rest)).
    + destruct (certify_value_region rules iw YieldExit localfacts types (prefix++[position])%list 0 body) as [checked|failure];
      [|exact (AdmissionRejected failure)].
    pose (first:=admit_dynamic_stepped_typed_bounded_loop iw facts lower upper step induction arguments initial results types body geometry
      inductionfacts localfacts resultfacts Hgeometry Einduction Earguments Eresults Hinitial checked).
    destruct (certify_value_region rules iw expected resultfacts value_types prefix (S position) following) as [rest|failure];
      [|exact (AdmissionRejected failure)].
    exact (AdmissionAccepted (admit_value_sequence iw expected facts value_types _ following first rest)).
Defined.

Record admission_extension := {
  admission_extension_name:string;
  admission_extension_version:nat;
  admission_extension_capability:string;
  admission_extension_check:forall iw expected facts region,
    admission_result (region_admission iw expected facts region);
}.
Definition bounded_serial_admission_extension : admission_extension :=
  {|admission_extension_name:="region.bounded-serial";admission_extension_version:=1;
    admission_extension_capability:="Sequences and nested bounded serial loops; empty yields; no carried values";
    admission_extension_check:=fun iw expected facts region=>
      certify_composed_region default_admission_rules iw expected facts [] 0 region|}.
Definition typed_serial_admission_extension : admission_extension.
Proof.
  refine {|admission_extension_name:="region.typed-serial";admission_extension_version:=1;
    admission_extension_capability:="Sequences and nested bounded serial loops with bounded dynamic starts, typed scalar carries and typed conditional results with exact same-yield aliases"|}.
  intros iw expected facts region.
  destruct (certify_value_region default_admission_rules iw expected facts [] [] 0 region) as [checked|failure].
  - exact (AdmissionAccepted (empty_value_region_admission iw expected facts region checked)).
  - exact (AdmissionRejected failure).
Defined.
Definition float_guarded_serial_admission_extension : admission_extension.
Proof.
  refine {|admission_extension_name:="region.float-guarded-serial";admission_extension_version:=1;
    admission_extension_capability:="Sequences, bounded loops, and typed conditionals with range-checked float-to-integer conversions"|}.
  intros iw expected facts region.
  destruct (certify_fg_value_region default_admission_rules iw expected facts [] [] region) as [checked|].
  - exact (AdmissionAccepted (fg_empty_region_admission iw expected facts region checked)).
  - exact (reject_admission [] 0 "float-guarded-region-rejected").
Defined.
Definition source_admission_extensions := [typed_serial_admission_extension;float_guarded_serial_admission_extension;bounded_serial_admission_extension].
Fixpoint certify_region_extensions extensions iw expected facts region :
  admission_result (region_admission iw expected facts region) :=
  match extensions with
  | []=>reject_admission [] 0 "no-region-admission-extension"
  | extension::rest=>match admission_extension_check extension iw expected facts region with
    | AdmissionAccepted checked=>AdmissionAccepted checked
    | AdmissionRejected failure=>match rest with
      | []=>AdmissionRejected failure
      | _=>match certify_region_extensions rest iw expected facts region with
        | AdmissionAccepted checked=>AdmissionAccepted checked | AdmissionRejected _=>AdmissionRejected failure end end end
  end.
Definition source_region_admission iw expected facts region :=
  certify_region_extensions source_admission_extensions iw expected facts region.
Definition admission_rule_descriptions : list (string*nat*string) :=
  map (fun extension=>(admission_extension_name extension,admission_extension_version extension,
    admission_extension_capability extension)) source_admission_extensions ++
  map (fun rule=>(admission_rule_name rule,admission_rule_version rule,admission_rule_capability rule)) default_admission_rules.
