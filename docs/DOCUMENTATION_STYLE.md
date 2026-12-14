# Documentation style and technical terms

Use [ASD-STE100 Issue 9](https://www.asd-ste100.org/assets/files/ASD-STE100_ISSUE9.pdf) for new and revised documentation.
The standard gives writing rules and an approved dictionary.
Use the project terms below for compiler and proof concepts.

## Writing rules

- Keep the technical meaning unchanged.
- Use approved words with their approved meanings and parts of speech.
- Use a technical term only for its specified concept.
- Use one term for one concept.
- Use American English spelling.
- Use active voice.
- Write instructions in the imperative form.
- Put a necessary condition before its instruction.
- Give one instruction in each sentence.
- Use no more than 20 words in an instruction.
- Use no more than 25 words in a descriptive sentence.
- Keep each paragraph to one topic and no more than six sentences.
- Use lists for complex information.
- Keep articles and other necessary words.
- Do not use contractions, figurative language, or unnecessary noun groups.

Do not change code, commands, identifiers, file paths, or theorem names to satisfy a prose rule.
Before completion, examine word choices, grammar, sentence lengths, and technical accuracy against the standard.
A sentence-length check alone is not an ASD-STE100 compliance check.

## Abbreviations

| Term | Meaning |
| --- | --- |
| ABI | Application binary interface: argument, memory, and entry-point conventions |
| API | Application programming interface: operations available to a caller |
| AST | Abstract syntax tree: the structured representation of a program |
| AWQ | Activation-aware weight quantization: the proposed quantization workload family |
| BF16 | Bfloat16: a 16-bit floating-point format |
| CI | Continuous integration: automated project checks |
| CTA | Cooperative thread array: a CUDA thread block |
| FP16, FP32 | The selected 16-bit and 32-bit floating-point formats |
| FMA | Fused multiply-add: multiplication and addition with one final rounding step |
| FTZ | Flush-to-zero: a mode that replaces specified subnormal values with zero |
| GEMM | General matrix multiplication |
| GEMV | General matrix-vector multiplication |
| GPU | Graphics processing unit |
| IEEE | Institute of Electrical and Electronics Engineers |
| IR | Intermediate representation: a compiler's program representation |
| KCert | The project: the verified compiler and its kernel source language |
| ML | Machine learning |
| MLIR | Multi-Level Intermediate Representation: the external compiler infrastructure |
| MMA | Matrix multiply-accumulate operation |
| NaN | Not a number: a floating-point representation for a nonnumeric result |
| PTX | Parallel Thread Execution: NVIDIA's virtual instruction set |
| ReLU | Rectified linear unit: an activation that replaces nonpositive numerical values with zero |
| SCF | Structured control flow: an MLIR dialect |
| SSA | Static single assignment: a program representation with one definition per value identifier |
| W4A16 | A workload with 4-bit weights and 16-bit activations |

LLVM, NVVM, CUDA, NVIDIA, A100, Rocq, OCaml, Python, KernelBench, PyTorch, NumPy, and ASD-STE100 are product or organization names.
`sm_80` is the target identifier for the selected A100 architecture.
A cubin is a CUDA device binary.

## Project nouns

Use these nouns and their compound forms only for the specified project concepts.
Mathematical names, operation names, and product names keep their field meanings.

| Term | Meaning |
| --- | --- |
| Access event | A record of an actual byte access with its owner, allocation, domain, interval, typed value, and bytes |
| Attribution instance | The binding of one declared static scratch attribution to the reservation for its block or thread owner |
| Attribution key | The pair of a declared scratch SSA identity and its owned memory domain |
| Scratch reservation | The selected identity, owner, byte size, abstract base, and canonical virtual base for a new owned allocation |
| Retirement | The model transition that sets selected scratch allocations to dead states at the invocation boundary |
| Source family | A nonempty input contract with initialization and reachable-state proofs for every permitted input |
| Source admission | Establishment of source safety, framing, and progress under the declared input and target contracts |
| Total source admission | Source admission established for every input permitted by the declared caller contract |
| Conditional refinement | Candidate admission and observation preservation restricted to the immutable source's defined input domain |
| Defined input domain | Inputs whose source behavior and observations are defined under the selected semantics and policies |
| Admission rule | A shared checked rule that constructs execution validity evidence from stated facts and conditions |
| Admission rule registry | A build-time composition of proved admission rules through a common certificate interface |
| Admission composition | Establishment of region admission from sound evidence for its instructions, nested regions, and execution conditions |
| Admission capability | The accepted program fragment described by a registered admission rule |
| Target capability | A specified execution property supplied by a target contract |
| Certificate | A record that binds data to proofs of specified properties |
| Oracle | An independent expected-value calculation used for finite comparison |
| Native observation descriptor | Source-derived data that select the finite native comparison relation and its argument positions |
| Loop unrolling | Expansion of a loop body into multiple ordered body copies with checked remainder handling |
| Guarantee mode | The selected total or conditional compiler guarantee with its specified input domain |
| Loop admission | Source admission for a loop through shared invariant, bounds, memory, and progress checks |
| Loop invariant | A predicate established before a loop and preserved by every admitted iteration |
| Admission fact | A checked description of all values or memory accesses allowed at an SSA site |
| Compact byte source | A bounded total byte function, uninitialized region, or concatenation that constructs actual allocation cells |
| Initialization evidence | A proved checker that establishes initialized cells in its exact allocation table |
| Participant representation | An explicit context list or a complete-launch descriptor with coordinate lookup |
| Observation window | An allocation identity, starting byte offset, and byte count selected for finite result inspection |
| Binary execution budget | An interpreter bound stored as a binary natural number during admission |
| Initialization preservation | The condition that a memory update preserves allocation headers and the validity of previously initialized bytes |
| Trip count | The number of iterations selected by the loop bounds and step |
| Invariant schema | A restricted predicate form whose proposed instances have a shared soundness checker |
| Iteration guard | A condition that selects physical threads corresponding to admitted source iterations |
| Iteration executor | A proved relation from an existing reference body to actual machine transitions and their next saved-loop control |
| Iteration frontier | The least unexecuted index for one owner at or above a serial execution cutoff |
| Shifted owner | The residue of a loop base plus its physical owner modulo the loop stride |
| Iteration footprint | The symbolic byte ranges that one loop iteration can read or write |
| Iteration independence | Absence of cross-iteration memory dependencies that prohibit the proposed parallel execution |
| Parallelization | An AST and launch transformation that maps sequential work to physical GPU threads |
| Verification condition | A predicate whose validated evidence permits a shared rule or transformation to apply |
| Phase source certificate | Source proofs of safety, uniform barriers, operational independence, layout injectivity, and actual phase order |
| Canonical source refinement | A kernel proof that canonical execution satisfies an independent result specification |
| Native call | An external entry point, launch, argument-byte sequence, and canonical mapping table |
| External conformance | A separately stated relation between an independent external execution and the selected model |
| Symbol scope | The module symbol table that contains a declared function or nested module |
| Kernel marker | The checked `gpu.kernel` unit attribute that identifies a selected GPU entry |
| Known launch size | A retained function assertion that specifies three positive signed-i32 launch dimensions |
| Declaration correspondence | A relation between normalized module or function data and their checked internal representation |
| Parameter signature | The declared ordered list of parameter identities and runtime types |
| Argument table | The typed caller bindings used to construct the common initial argument environment |
| Input contract schema | Data-only scalar, buffer, initialization, and allocation-separation requirements with checked logical meaning |
| Satisfiability witness | A checked input that establishes a nonempty contract without establishing universal source admission |
| Allocation table | A finite list of allocation identities, allocation objects, and canonical virtual bases that defines complete modeled caller memory |
| Allocation identity | The object identifier shared by pointers and descriptors that refer to the same allocated bytes |
| Aliasing | The condition that different descriptors or pointers refer to overlapping bytes in the same allocation |
| Allocation header | Allocation metadata with no byte-cell contents |
| Alias proxy | The PTX access-proxy distinction necessary for synchronization through different virtual mappings of the same bytes |
| Analysis | A computation that gives facts or witnesses about a candidate |
| Analysis query | A typed request for candidate facts through a registered analysis interface |
| Evidence invalidation | Removal of analysis reuse permission when its bound candidate or semantic conditions change |
| Registered extension | A proved pass or analysis module assembled through the extracted composition root |
| Backend | The target-specific compiler and deployment components |
| Backend IR | The proposed stage with selected target operations |
| Backend recipe | The versioned tools, passes, flags, ABI, and binary settings |
| Barrier arrival | A thread transition that records a dynamic barrier occurrence and puts the thread in a wait state |
| Barrier occurrence | A barrier site with its dynamic execution context |
| Barrier release | A collective transition that resumes a block after all participants arrive at a matching barrier occurrence |
| Canonical mapping | The one selected virtual address mapping used by all descriptors for a modeled allocation |
| Byte conflict | Overlapping physical byte intervals in the same memory domain with at least one write |
| Causal visibility | Per-byte read-source conditions imposed by logical happens-before |
| Recorded value consistency | Agreement of an event scalar value with its encoded or decoded bytes |
| Typed read reconstruction | Computation of a load scalar value from the independent visible-byte witness |
| Read source | The initial allocation byte or write event that supplies a recorded read byte |
| Sequential byte visibility | Agreement of read bytes with the latest preceding covering write or initial byte |
| Byte-trace admission | Combined checks for one supplied byte trace, independent of universal program and invocation obligations |
| Publication provenance | Evidence that a publication record comes from a legal collective release |
| Byte order | The order of bytes in the selected scalar bit-container representation |
| Floating-point format | The specified widths and interpretation of sign, exponent, and fraction fields |
| Raw representation | The complete stored scalar bit pattern, independent of its numerical interpretation |
| Storage kind | The integer width or floating-point format retained by a typed storage value |
| NaN payload | The fraction bits retained in a NaN representation |
| Subnormal | A floating-point representation with a zero exponent field and nonzero fraction field |
| Roundtrip | An encoding followed by decoding, or decoding followed by encoding, that preserves the original data |
| Build receipt | A runtime record of build inputs, outputs, inspection, and launch settings |
| Cache key | The identity of inputs necessary for reuse of a stored result |
| Candidate | A proposed program with its plan and formal evidence |
| Launch adapter | A function that changes launch dimensions and thread contexts while preserving caller values, allocations, and scratch instances |
| Launch plan | The static launch dimensions, participant representation, and dynamic workgroup byte request bound to an admitted source stage |
| Logical input | The input to an immutable caller problem before launch adaptation |
| Adapted input | The physical invocation input that a launch adapter constructs from a logical input |
| Source-certified candidate | A candidate with source-family and canonical refinement proofs that apply under a later checked binary resource request |
| Resource binding | The admitted relation between a source candidate, target identity, supplied binary identity, and resource receipt |
| Capability | A target feature with specified semantics and laws |
| Lane | One element of a vector value or one logical iteration within a grouped computation |
| Vector transport | A memory operation that transfers multiple element values with specified byte effects and permitted access orders |
| Vectorization | A program transformation that groups scalar computation or memory operations into vector operations |
| Alignment guard | A runtime condition that checks the actual access address against the selected native alignment requirement |
| Scalar fallback | A scalar execution path used when the applicable vector execution conditions do not hold |
| Coarsening | A transformation that assigns multiple logical elements to one physical thread |
| Contiguous mapping | A mapping that assigns consecutive logical elements to each physical thread |
| Memory layout | The selected scalar index width, domain pointer widths, byte order, and storage alignment |
| Pointer capacity | The number of representable pointer values for a selected address width |
| Memory equivalence | Pointwise equality of allocation presence, metadata, and each byte cell |
| Cell equivalence | Equality of memory cells and metadata without a memory-list order condition |
| Closed proof | A completed proof without an unfinished proof obligation |
| Completion gate | The conditions necessary for a milestone |
| Composition root | The module that connects concrete implementations to generic interfaces |
| Contract | A predicate that gives inputs, conditions, or guarantees |
| Structural weight | A nonnegative integer measure derived from source regions and saved continuations |
| Progress variant | A natural-number measure that decreases for each successful modeled transition |
| Byte permission | Shared read access or exclusive access by one physical owner at a specified byte address |
| Canonical phase schedule | The deterministic modeled schedule that completes the first listed unfinished block before selecting another block |
| Frontier | The set of thread advances enabled in one collective state |
| Frontier independence | The source condition that distinct enabled thread advances have nonconflicting byte accesses |
| Operational confluence | Agreement of complete modeled results after different permitted schedule choices |
| Local safety | The source condition that each nonwaiting unfinished thread has a successful next modeled step |
| Uniform participation | The source condition that a pending barrier has matching peers or unfinished nonwaiting peers in its block |
| Release credit | The part of a waiting thread weight consumed by collective release |
| Noncollective execution | Thread execution without collective barrier arrival or release |
| Continuation | The saved parent region and execution conditions used after a nested region yields |
| Coordinate | A block or thread position on a specified launch axis |
| Definedness | The conditions that give an operation defined behavior |
| Deadlock | A nonterminal execution state without a possible forward step |
| Divergence | An infinite execution |
| Descriptor | Runtime memref metadata with allocation identity, element type, memory space, offset, extents, and strides |
| Environment | The modeled map from SSA identifiers to scalar values or memref descriptors |
| Execution trace | The chronological access and publication events from a reference schedule |
| Runtime adapter | A function that connects a typed storage operation to a shared SSA binding |
| Evaluator | The executable interpretation of the modeled program |
| Evaluator exhaustion | The absence of enough interpreter fuel to continue execution |
| Evaluator fuel | A natural-number bound on the declared interpreter recursion or loop iterations |
| Fair schedule | A schedule without indefinite starvation of an enabled thread or runnable block |
| Generation counter | A per-thread binary natural number that increases after each block barrier release |
| Footprint | The byte intervals that an operation reads or writes |
| Bit container | An integer representation that holds raw scalar storage bits without numerical interpretation |
| Foundation policy | The exact mathematical assumptions permitted for a specified proof group |
| Gradual underflow | Rounding that retains subnormal results below the normal range |
| Quiet NaN | A NaN whose quiet bit indicates non-signaling behavior |
| Significand | The part of a floating-point value that holds its significant digits |
| Framing | The condition that execution does not change specified non-output data |
| Input contract | The conditions that a caller's inputs must satisfy |
| Happens-before | The execution order from thread steps and synchronization |
| Initialization | The presence of a canonical stored byte value before a modeled read |
| Invariant | A predicate that holds at a specified program stage |
| Inference | Model execution that computes outputs without gradient computation |
| Launch context | The modeled launch shape and the current block and thread coordinates |
| Launch geometry | The three-dimensional grid and block sizes of a launch |
| Legality | The transformation conditions for correctness on a specified target |
| Loop-carried value | A region argument with its initial value from a loop operand and its next value from yield |
| Lowering | A conversion to a more concrete program representation |
| Mapped GPU IR | The proposed stage with thread, block, memory, and synchronization operations |
| Modeled program | A target-bound normalized module with its entry point, resource request, and launch adapter |
| Memory domain | The global address domain or the address domain owned by a specified block or thread |
| Memory visibility | The target guarantee that specified writes can be observed by the declared participating threads |
| Memory namespace | The distinct address domain owned by a block or thread |
| Memory race | Conflicting accesses from different threads without the required synchronization order |
| Memory ownership | The access rights for a thread or phase over specified memory |
| Native address | A target pointer value associated with a canonical allocation mapping |
| Numerical source coupling | A proved relation that connects reference states to states with permitted arithmetic result choices |
| Typed output slot | An allocation identity, byte offset, and format for a declared floating-point output value |
| Numerical policy | The permitted numerical relation between source and candidate results |
| Observation | The part of execution behavior that a correctness relation compares |
| Observation policy | A declared observation relation with its definedness and composition laws |
| Operation manifest | The current registry of operation names and effect metadata |
| Owner identity | The modeled block identity or block and thread identity used for owned memory access |
| Pass | A transformation with parameters, premises, a checker, and a rewrite |
| Phase | A block execution interval between matching collective barrier releases |
| Physical execution | Execution with modeled or actual thread and launch context |
| Participant | One represented physical thread with its context and execution state |
| Poison | A special MLIR value with operation-specific propagation and use rules |
| Premise | A proposition necessary for a theorem |
| Problem | The immutable source, contract, observations, numerical policy, and profile |
| Progress | The successful execution condition in the stated model |
| Publication | A reference synchronization event that records a block, barrier occurrence, and participating owners for later ordering and visibility proofs |
| Reference IR | The proposed stage for logical source computation |
| Reference interleaving | Scheduled thread transitions with stores that immediately change the modeled shared byte-memory state |
| Region | An MLIR program unit with blocks, arguments, operations, and a terminator in each block |
| Refinement | The stated relation between source and candidate behavior |
| Replay | Reconstruction of a candidate and its checks from a recorded proposal |
| Safety | The absence of invalid accesses or other specified execution faults |
| Schedule | An ordered selection of participants or events in a specified execution model |
| Sealed API | A public interface that hides candidate constructors and private records |
| Site | An identified location for a transformation in a candidate |
| Source certificate | Proof of the declared source admission conditions for every permitted input |
| Strided layout | A memref address mapping with an explicit element offset and element stride for each dimension |
| Striped mapping | A mapping whose successive per-thread elements are separated by the block's thread count |
| Successful execution | Bounded evaluator execution that returns a result for an accepted input |
| Target contract | The capability conditions and laws supplied by a GPU profile |
| Target profile | A named instance of architecture data, guarantees, and assumptions |
| Terminator | An operation that ends a block and transfers control or result values to its declared context |
| Thread transition | One primitive instruction or structured control action in a thread's execution state |
| Transfer rule | A proved rule that relates facts before an instruction to facts after that instruction |
| Test fixture | A controlled example for a test, without a production role |
| Wait state | A saved barrier occurrence and continuation that prevents a thread from advancing until block release |
| Warmup launch | An untimed invocation used to prepare a device operation before measurement |
| Trace erasure | The projection that removes recorded events and keeps the original execution result or failure |
| Trust boundary | The point where guarantees depend on an external assumption |

The current code uses the term `form` for transformation interfaces.
Use `form` for those identifiers and interfaces.
Use `pass` for the proposed common compiler interface.

## Technical verbs

Use these verbs only for the specified computer or mathematical process.
Use an approved general verb when it gives the same precise meaning.

| Verb | Meaning |
| --- | --- |
| Bind | Associate formal evidence or a record with exact immutable inputs |
| Build | Compile and assemble the declared program artifacts with a backend recipe |
| Certify | Supply checked proof evidence for a stated program property |
| Compile | Translate a program with a compiler |
| Classify | Determine a representation class from its exponent and fraction fields |
| Canonicalize | Replace a representation with one selected representative under a stated equivalence |
| Decode | Convert scalar bit-container bytes or an external operation representation to its specified internal value |
| Emit | Produce the selected program representation |
| Encode | Convert a scalar bitvector to its specified byte representation |
| Execute | Perform the operations of a program or evaluator |
| Extract | Produce executable code from the checked Rocq definitions |
| Generalize | Replace a concrete theorem or interface with one over explicit parameters |
| Import | Declare a module dependency |
| Implement | Add executable definitions for a specified software operation |
| Unroll | Expand a loop body into multiple ordered copies through a specified transformation |
| Instrument | Attach faithful access and publication events to pure modeled execution |
| Invalidate | Remove permission to reuse evidence after its bound inputs change |
| Parse | Read text into its structured program representation |
| Linearize | Compute an element or byte offset from indices and explicit strides |
| Normalize | Compute the canonical bitvector representative with the specified width |
| Propagate | Apply the specified poison-value rules through a scalar operation |
| Project | Apply the stated mathematical projection to a program or execution trace |
| Prove | Construct a proof of a mathematical proposition |
| Preserve | Keep a stated invariant or mathematical relation true across execution or transformation |
| Refine | Satisfy the declared behavioral refinement relation |
| Replay | Reconstruct a candidate and do its checks again from a recorded proposal |
| Resume | Continue thread execution from its saved barrier or region continuation |
| Rewrite | Change a program's AST through a specified transformation |
| Serialize | Convert a structured program into its specified text or byte representation |
| Specialize | Supply concrete parameters to a generic definition or theorem |
| Validate | Apply the declared validity checks to structured inputs |

The noun entries and verb entries have different meanings and parts of speech.
Before a new term enters documentation, add its precise meaning to this guide.

`ATTRIBUTED_INVOCATION_MODEL.md` records complete internal invocation execution and scratch retirement.

`RESOURCE_MODEL.md` records portable resource checks, device restrictions, and the A100 instance.

`BASELINE_TARGET_MODEL.md` records selected contract assembly, receipt identities, and conditional invocation admission.

`EVENT_COMMUTATION_MODEL.md` records reference memory diamonds and phase reordering laws.

`PROGRESS_MODEL.md` records maximal execution and fair paused progress with explicit program proof obligations.

Use “static validation” for checks of declared types, SSA bindings, instruction schemas, and region scopes.
Use “relational typing” for the proof judgment established by the static checker.

Use “row-major” for storage whose strides follow products of the inner extents.
Use “identity layout” for the MLIR layout requirement retained by normalized type decoding.

Use “normalized declaration” for explicit operation data retained by parsing and normalization.
Use “operand segment” for the ordered dynamic operands associated with one subview attribute list.

Use “envelope operation” for a module or function declaration that contains a checked body.
Use “block argument” for a typed SSA value supplied at region entry.
