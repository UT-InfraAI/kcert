(** * Reuse checked caller evidence and certify a candidate serial body.
    Exact decoded signatures preserve the original contract witness.
    Candidate execution, target rules, and serial launch rules are checked. *)
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceContractTransport.
Definition reintake_serial_source target source next selector schema
    (checked:checked_serial_source target source selector schema)
    : option (checked_serial_source target next selector schema) :=
  match transport_source_input_contract target source next selector schema
    (plan_contract _ _ _ _ (serial_source_plan _ _ _ _ checked)) with
  | None=>None
  | Some contract=>match certify_source_plan target next selector schema contract with
    | None=>None
    | Some plan=>certify_serial_source target next selector schema plan
    end
  end.
