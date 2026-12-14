# Glossary

This page defines the terms and abbreviations that the KCert documentation uses.
Each term has one meaning in these pages.
The full list for contributors is in the [style guide](https://github.com/ut-infraai/kcert/blob/main/docs/DOCUMENTATION_STYLE.md).

## Terms

Admission
:   The proof that a source program executes completely and validly — no invalid access, no deadlock, termination — under the caller contract and the target contract. KCert requires **total** admission: the proof covers every caller that the contract permits. See [admission and refinement](../concepts/admission.md).

Admission rule
:   A shared, proved rule that builds admission evidence for one kind of instruction or region. The compiler composes admission rules to admit a complete program.

Alignment guard
:   A runtime test of an actual address against the alignment that a vector access needs. When the test fails, a scalar fallback runs.

Aliasing
:   Two pointers or memref descriptors that refer to overlapping bytes of one allocation. The caller contract states which arguments may alias.

Analysis query
:   A typed request for a fact about the current candidate, for example "these loop iterations are independent". The answer is `proved`, `violated`, `unproved` or `stale`.

Backend recipe
:   The versioned tools, passes, flags, ABI and binary settings that turn emitted MLIR into a GPU binary.

Build receipt
:   A record of the inputs, outputs, inspection results and launch settings of one native build.

Candidate
:   A proposed program, together with its launch plan and proof evidence. Each accepted pass produces a new candidate.

Capability
:   A target feature with stated semantics, for example TF32 `mma.sync`. A capability selects which instructions a printer may use. It is not evidence that a device implements them correctly; that is a device premise.

Certificate
:   A record that binds data to proofs of stated properties.

Coarsening
:   A transformation that assigns the work of several logical threads to one physical thread.

Compiler-owned stage
:   A GPU launch whose scratch memory and complete execution certificate the compiler constructs. The caller supplies only the original source inputs.

Contract (caller contract, input contract)
:   The conditions that every caller's inputs must satisfy: scalar ranges, buffer sizes, permissions, initialization, alignment and allowed aliasing. See [caller contracts](../concepts/contracts.md).

Device premise
:   A named hypothesis about the behavior of a GPU instruction, for example that TF32 `mma.sync` results are within a stated error envelope. Proofs take device premises as explicit hypotheses, not axioms. Each premise has recorded measurement evidence on a device.

Emission
:   The MLIR text that the compiler prints for a candidate. The pinned MLIR, LLVM and CUDA tools then build it.

Envelope (numerical envelope)
:   The stated set of results that a hardware instruction may return for given inputs, as a bound around the exact result.

Exact pass
:   A pass whose candidate gives the same output bits as the source. It adds zero numerical error.

Fold
:   A serial loop that combines values into a carried result, for example a sum or a maximum. "Ordered" means the source combination order is kept.

Footprint
:   The bytes that an operation, or one loop iteration, can read or write.

Framing
:   The guarantee that execution does not change data outside its declared outputs.

Iteration independence
:   The absence of memory dependencies between loop iterations that would make parallel execution change the result.

Lane
:   One element of a vector value, or one logical iteration inside a grouped computation.

Launch geometry
:   The three-dimensional grid and block sizes of a GPU launch.

Lowering
:   Conversion of a program to a more concrete representation.

Native observation descriptor
:   Data derived from the source that select how a native result is compared with the model, and which arguments are compared.

Numerical policy
:   The permitted numerical relation between source and candidate results. `exact` permits no difference. Other policies, such as `fp16-rounded-dot/v1` or `a100-tf32-mma/v1`, permit a proved per-output error budget. See [numerical correctness](../concepts/numerics.md).

Observation
:   The part of a program's behavior that the correctness relation compares, normally the final contents of caller memory.

Oracle
:   An independent calculation of expected values, used for finite comparison tests.

Pass
:   A transformation with parameters, premises, a checker and a rewrite. See the [pass catalogue](passes.md).

Poison
:   A special MLIR value with operation-specific propagation and use rules. KCert models poison exactly.

Premise
:   A proposition that a theorem requires as a hypothesis.

Problem
:   The immutable inputs of a compiler session: source, contract, witness, numerical policy and target profile.

Refinement
:   The stated relation between source and candidate behavior: for every permitted caller, the candidate produces the source's observations (exactly, or within the numerical policy).

Replay
:   Reconstruction of a candidate and all its checks from a recorded list of pass proposals. A replay record lets anyone rebuild the exact emitted text.

Scalar fallback
:   A scalar execution path that runs when the conditions for a vector access do not hold.

Sealed API
:   A public interface that hides the internal constructors of candidates and proofs, so a client cannot build a candidate without the checks.

Site
:   The location of a transformation in a candidate, given as an instruction path such as `[3, 1]`.

Source family
:   A nonempty caller contract with proofs of initialization and reachable states for every permitted input.

Subnormal
:   A floating-point value with a zero exponent field and a nonzero fraction field.

Target profile
:   A named GPU target: architecture data, limits, capabilities and device premises. The current profiles are `a100@v0` and `h100@v0`. See [targets](../guides/targets.md).

Trust boundary
:   The points where a guarantee depends on an assumption instead of a proof, for example the correspondence between emitted MLIR and the LLVM backend. See [trust boundary](../concepts/trust-boundary.md).

Vectorization
:   A transformation that groups scalar computations or memory accesses into vector operations.

Witness (satisfiability witness)
:   One complete caller that satisfies the contract. It shows that the contract is not empty. It does not replace the proof for all callers, and it cannot supply a pass premise.

## Abbreviations

| Abbreviation | Meaning |
| --- | --- |
| ABI | Application binary interface: argument, memory and entry-point conventions |
| API | Application programming interface |
| AST | Abstract syntax tree |
| AWQ | Activation-aware weight quantization |
| BF16 | Bfloat16, a 16-bit floating-point format |
| CTA | Cooperative thread array: a CUDA thread block |
| cubin | A CUDA device binary |
| FMA | Fused multiply-add: multiplication and addition with one rounding |
| FP16, FP32 | IEEE 754 binary16 and binary32 floating-point formats |
| FTZ | Flush-to-zero: a mode that replaces subnormal values with zero |
| GEMM | General matrix multiplication |
| GEMV | General matrix-vector multiplication |
| IR | Intermediate representation |
| MLIR | Multi-Level Intermediate Representation, the compiler infrastructure that KCert reads and emits |
| MMA | Matrix multiply-accumulate |
| NaN | Not a number |
| PTX | Parallel Thread Execution, NVIDIA's virtual instruction set |
| Rocq | The proof assistant (formerly Coq) in which the semantics and proofs are written |
| SCF | Structured control flow, an MLIR dialect |
| `sm_80`, `sm_90a` | NVIDIA target identifiers for the A100 and the H100/GH200 |
| SSA | Static single assignment: one definition per value identifier |
| TF32 | TensorFloat-32: an FP32 range with a 10-bit fraction, used by tensor cores |
| W4A16 | 4-bit weights with 16-bit activations |
