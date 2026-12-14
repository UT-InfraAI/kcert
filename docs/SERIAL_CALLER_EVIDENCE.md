# Reuse checked caller evidence through serial passes

A caller contract states initial input conditions. These conditions include buffer sizes, permissions, alignment, initialized regions, scalar bounds, and allocation separation.
The source intake checks one witness and proves that the contract has a permitted input.
Execution admission then proves that every permitted input has a complete modeled source execution.

A pass usually changes the body and retains the decoded parameter list.
The existing witness can supply the same initial conditions for that candidate.
The compiler checks this equality before it carries the witness forward.

## Checked construction

The shared [serial re-intake constructor](../src/framework/SerialSourceReintake.v) performs these steps:

1. Decode the candidate module and select the same kernel.
2. Compare the complete decoded parameter list. Each parameter identity, type, position, and memref shape must agree.
3. Transport the original checked contract and witness through that equality.
4. Check candidate execution admission under the original caller schema.
5. Check the candidate target instructions, kernel structure, serial launch, and caller allocation headers.

[SourceContractTransport.v](../src/framework/SourceContractTransport.v) implements step 3.
Its `transport_contract_witness_preserves` theorem establishes equality of the carried values and allocation entries.
[SourceAdmission.v](../src/framework/SourceAdmission.v) supplies the shared execution constructor.
[SourceFamily.v](../src/framework/SourceFamily.v) supplies the serial target and launch constructor.
The result has the same `checked_serial_source` type used by the source-stage interface.

The compiler does not scan the witness's initialized bytes again during this construction.
Pattern buffers, segmented buffers, and file snapshots retain their checked evidence.
Initial intake and validation of a different caller still check that caller's actual evidence.

## Example

A wide AWQ contract requires initialized weights, zero points, and scales.
Its compact witness describes these regions without a dense byte list.
Consider one legal source exchange:

```mlir
memref.store %result6, %output[%output_index6] : memref<16777216xf16>
%w_shift7 = arith.shrui %packed_weight, %shift7 : i32
```

The store-sink law permits the shifted-weight computation to move before the store.
The candidate has the same entry parameters.
Serial re-intake therefore carries the existing witness forward and checks the candidate body.
The scheduling consumer separately checks the move's premises and supplies complete source refinement.
A fresh replay constructs these certificates again from the original problem and recorded requests.

```python
from bench.problems.awq_dequantize.wide.suite import load
from kcert import Session

source, contract, witness = load()
s0 = Session(source, contract, witness=witness, target="a100@v0", device=device_uuid)
stage = s0.stages()[0].id
s1 = s0.lower(stage, "sequence.schedule", at=[22], integers=[84], strings=["store-sink"])
```

## Consumers and refusal conditions

The common equality checker, scheduling batch, store movement, load movement, zero-index substitution, and lane rematerialization use this constructor.
FP16 packing and integer operand exchange use it through the common equality checker.
Grouped GPU mapping uses the same checked contract transport with its mapped execution constructor.

A changed signature, missing selected kernel, unsupported candidate instruction, or unsafe candidate loop fails the relevant check.
Successful re-intake establishes candidate admission.
Each accepted pass must also provide its transformation law and compose source refinement.
The [formal regression](../test/problem/SerialSourceReintakeRegression.v) includes an admitted changed body that fails the equality pass's refinement check.
The [public regression](../test/compiler/test_serial_contract_reuse_api.py) exercises 64 MiB buffers, three storage representations, exact observations, fresh replay, and invalid initialization.

The request record preserves the earlier overflow and the shared repair.
