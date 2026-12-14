"""Keep the generic source engine independent of kernels, profiles, and passes."""
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[2]
GENERIC = (
    "src/analyses/affine/UnsignedIntegerRanges.v", "src/analyses/memory/BoundedIndexArithmetic.v", "src/analyses/memory/BoundedIndexNarrowing.v",
    "src/analyses/execution/BoundedIndexControl.v", "src/analyses/readonly/ReadonlyIndexNarrowing.v", "src/analyses/readonly/ReadonlyIndexNarrowPath.v",
    "src/forms/index_narrow/Rewrite.v", "src/forms/index_narrow/Extension.v",
    "src/analyses/rewrite/ScalarReplayRewrite.v", "src/forms/index_lanes/Rewrite.v", "src/forms/index_lanes/Extension.v",
    "src/analyses/execution/ExecutionBudget.v", "src/analyses/execution/ControlBudget.v", "src/analyses/base/BoundedBindingDomain.v",
    "src/analyses/rewrite/ScalarReplayFacts.v", "src/analyses/rewrite/ScalarReplayMemory.v",
    "src/analyses/memory/ZeroIndexFacts.v", "src/analyses/memory/ZeroIndexRewrite.v",
    "src/forms/index_zero/Rewrite.v", "src/forms/index_zero/Extension.v",
    "src/analyses/execution/BoundedStructured.v", "src/analyses/execution/BoundedExecution.v",
    "src/analyses/rewrite/ScalarRematerialization.v", "src/analyses/affine/AffineIndexEquality.v",
    "src/spec/ir/NormalizedPacketExpansion.v", "src/analyses/memory/StoreScheduling.v",
    "src/analyses/memory/MemoryInstructionScheduling.v", "src/forms/fp16_packet/Rewrite.v",
    "src/forms/fp16_packet/Extension.v",
    "src/spec/ir/FloatingTransportTotality.v", "src/spec/ir/FloatingMemoryTotality.v", "src/spec/ir/SequenceAdmission.v",
    "src/framework/SourceAdmission.v", "src/framework/SourceInputContract.v", "src/framework/SourceFamily.v",
    "src/framework/SourcePass.v", "src/framework/SourceStepCheck.v", "src/framework/SerialRefinement.v", "src/framework/SourceApi.v",
    "src/framework/CompleteRefinement.v", "src/framework/ForwardSerialRefinement.v", "src/analyses/base/ScalarEffects.v",
    "src/analyses/rewrite/SequenceScheduling.v", "src/analyses/memory/StoreSchedulingFacts.v", "src/analyses/memory/StoreSchedulingCheck.v",
    "src/forms/store_schedule/Rewrite.v", "src/forms/store_schedule/Extension.v",
    "src/analyses/base/EnvironmentAgreement.v", "src/analyses/readonly/ReadonlyScheduling.v", "src/analyses/memory/LoadScheduling.v",
    "src/analyses/memory/LoadSchedulingCheck.v", "src/forms/load_schedule/Rewrite.v", "src/forms/load_schedule/Extension.v",
    "src/analyses/rewrite/BatchScheduling.v", "src/forms/batch_schedule/Checked.v", "src/forms/batch_schedule/Extension.v",
    "src/framework/SourceLaunch.v", "src/framework/LaunchRefinement.v", "src/spec/machine/SourceInitialization.v",
    "src/spec/machine/BinaryPhaseSchedule.v",
    "src/analyses/admission/ArgumentAdmission.v", "src/analyses/admission/ProgramAdmission.v", "src/analyses/admission/SourceAdmission.v",
    "src/analyses/admission/AdmissionCertificate.v", "src/analyses/execution/LoopComposition.v", "src/analyses/admission/AdmissionRegistry.v",
    "src/analyses/admission/ValueRegionAdmission.v", "src/analyses/contextual/ContextualValueAdmission.v",
    "src/analyses/contextual/ContextualValueAdmissionTree.v", "src/analyses/contextual/ContextualValueControlAdmission.v",
    "src/analyses/contextual/ContextualValueSourceAdmission.v", "src/analyses/readonly/ReadonlyRegion.v", "src/analyses/readonly/ReadonlyValueRegion.v",
    "src/analyses/execution/RegionComparison.v", "src/analyses/base/OperationQueries.v", "src/analyses/memory/MemoryQueries.v",
    "src/analyses/admission/LaunchAdmission.v", "src/analyses/admission/MappedLoopAdmission.v", "src/analyses/admission/MappedProgramAdmission.v",
    "src/analyses/admission/MappedSourceAdmission.v", "src/analyses/admission/BinaryProgramAdmission.v", "src/analyses/base/InitializationEvidence.v",
    "src/spec/machine/CompactMemory.v", "src/spec/machine/CompactParticipants.v",
    "src/analyses/execution/IterationFootprints.v", "src/analyses/execution/IterationIndependence.v",
    "src/analyses/execution/StructuredBindingFrame.v", "src/analyses/execution/StructuredControlFrame.v",
    "src/analyses/execution/StructuredFootprints.v", "src/analyses/mapping/OutputFoldAccess.v",
    "src/analyses/contextual/ContextualValueCollectiveAdmission.v",
    "src/analyses/execution/FoldAccessEvents.v",
    "src/analyses/execution/FoldAccessIndependence.v",
    "src/analyses/collective/FoldCollectiveIndependence.v",
    "src/analyses/collective/FoldCollectiveOwnership.v",
    "src/analyses/execution/FoldControlOwnership.v",
    "src/analyses/execution/FoldIndexOwnership.v",
    "src/analyses/admission/IndependentCollectiveAdmission.v",
    "src/analyses/execution/ScopedFoldFrame.v",
    "src/analyses/mapping/SerialOutputFoldForm.v",
    "src/analyses/execution/StructuredBodyCorrespondence.v",
    "src/analyses/mapping/StructuredMappingRefinement.v",
    "src/forms/loop_output_fold/Admission.v",
    "src/forms/loop_output_fold/Decoded.v",
    "src/forms/loop_output_fold/Extension.v",
    "src/forms/loop_output_fold/Initialization.v",
    "src/forms/loop_output_fold/Preparation.v",
    "src/forms/loop_output_fold/Refinement.v",
    "src/forms/loop_output_fold/Rewrite.v",
    "src/forms/loop_output_fold/SourceRefinement.v",
    "src/forms/loop_output_fold/Structure.v",
    "src/forms/integer_operands/Rewrite.v", "src/forms/integer_operands/Certification.v",
)


class SourceDependencies(unittest.TestCase):
    def test_generic_modules_do_not_select_kernels_or_profiles(self):
        for relative in GENERIC:
            source = (ROOT / relative).read_text()
            imports = re.findall(r"From\s+(Kdsl(?:\.\w+)+)\s+Require\s+Import\s+([^.]*)\.", source)
            for namespace, names in imports:
                with self.subTest(module=relative, imported=namespace):
                    self.assertFalse(namespace.startswith("Kcert.Policies"))
                    self.assertFalse(namespace.startswith("Kcert.Spec.profiles"))
                    if relative.startswith("src/core/"):
                        self.assertFalse(namespace.startswith("Kcert.Forms"))
                    if namespace == "Kcert.Core" and relative != "src/framework/SourceApi.v":
                        self.assertNotIn("StrictPassCatalog", names.split())
        registry = (ROOT / "src/core/StrictPassCatalog.v").read_text()
        self.assertIn("From Kcert.Forms.integer_operands Require Import Add Multiply.", registry)


if __name__ == "__main__":
    unittest.main()
