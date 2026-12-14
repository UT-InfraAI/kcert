# Detailed model references

The current manual explains how the public compiler uses the formal model.
The notes below give deeper definitions, theorem families, and checkpoint evidence.
Some notes retain their original integration plans and audit counts.
Use the current [compiler reference](COMPILER_REFERENCE.md) and [Pipeline Session API](reference/pipeline-session.md) for present public support.

## Language and normalized source

| Reference | Subject |
| --- | --- |
| [Scalar model](SCALAR_MODEL.md) | Typed scalar operation schemas and integer semantics |
| [Structured model](STRUCTURED_MODEL.md) | Regions, SSA environments, loops, and control |
| [Normalized types](NORMALIZED_TYPE_MODEL.md) | Retained type and layout declarations |
| [Normalized primitives](NORMALIZED_PRIMITIVE_MODEL.md) | Primitive decoding and operation correspondence |
| [Normalized structured control](NORMALIZED_STRUCTURED_MODEL.md) | Region and structured-operation correspondence |
| [Normalized declarations](NORMALIZED_DECLARATION_MODEL.md) | Modules, functions, arguments, and kernel selection |
| [Static validation](STATIC_VALIDATION_MODEL.md) | Type, scope, and instruction-schema checks |

## Memory and invocation

| Reference | Subject |
| --- | --- |
| [Byte memory](BYTE_MEMORY_MODEL.md) | Allocations, byte cells, bounds, permissions, and liveness |
| [Memory layout](MEMORY_LAYOUT_MODEL.md) | Pointer bounds, alignment, byte order, and target layout |
| [Finite memory](FINITE_MEMORY_MODEL.md) | Finite allocation tables and validated mappings |
| [Typed memory](TYPED_MEMORY_MODEL.md) | Integer and floating storage, typed reads, and inverse laws |
| [Typed views](TYPED_VIEW_MODEL.md) | Ranked memref descriptors and addressing |
| [Address binding](ADDRESS_BINDING_MODEL.md) | Canonical virtual mappings and allocation identity |
| [Access events](ACCESS_EVENT_MODEL.md) | Actual typed byte accesses and conflict relations |
| [Invocation](INVOCATION_MODEL.md) | Prepared invocation and caller transport |
| [Attributed invocation](ATTRIBUTED_INVOCATION_MODEL.md) | Complete execution with owned scratch retirement |
| [Static scratch](STATIC_SCRATCH_MODEL.md) | Scratch declarations, reservations, owners, and lifetimes |
| [Static attribution](STATIC_ATTRIBUTION_MODEL.md) | Declared SSA attributions and instance correspondence |
| [Vector transport](VECTOR_TRANSPORT_MODEL.md) | Grouped lane bytes, alignment, target contracts, and scalar correspondence |

## Launch, synchronization, and progress

| Reference | Subject |
| --- | --- |
| [Launch context](LAUNCH_CONTEXT_MODEL.md) | Physical coordinates and runtime query semantics |
| [Launch coverage](LAUNCH_COVERAGE_MODEL.md) | Source-index ownership and work coverage |
| [Complete launch](COMPLETE_LAUNCH_ADMISSION.md) | Symbolic participants and shared constructor laws |
| [Shared launch and buffers](SHARED_LAUNCH_AND_BUFFER_SUPPORT.md) | Compact memory, initialization evidence, and scalable participants |
| [Thread correspondence](THREAD_CORRESPONDENCE_MODEL.md) | Structured evaluation and actual thread transitions |
| [Thread rank](THREAD_RANK_MODEL.md) | Finite per-thread control measures |
| [Collective rank](COLLECTIVE_RANK_MODEL.md) | Finite collective execution measures |
| [Barrier](BARRIER_MODEL.md) | Dynamic occurrences, arrivals, wait states, releases, and publication |
| [Interleaving](INTERLEAVING_MODEL.md) | Collective transition schedules |
| [Ordering](ORDERING_MODEL.md) | Causal access and synchronization relations |
| [Visibility](VISIBILITY_MODEL.md) | Permitted read reconstruction and target visibility |
| [Concurrency](CONCURRENCY_MODEL.md) | Reference concurrent behavior and independent operations |
| [Block commutation](BLOCK_COMMUTATION_MODEL.md) | Block-level independent execution laws |
| [Event commutation](EVENT_COMMUTATION_MODEL.md) | Reference memory diamonds and phase ordering |
| [Operational memory](OPERATIONAL_MEMORY_MODEL.md) | Actual transition memory effects |
| [Operational commutation](OPERATIONAL_COMMUTATION_MODEL.md) | Actual independent-step commutation |
| [Operational confluence](OPERATIONAL_CONFLUENCE_MODEL.md) | Agreement across permitted execution orders |
| [Phase schedules](PHASE_SCHEDULE_MODEL.md) | Canonical phase execution and certificates |
| [Progress](PROGRESS_MODEL.md) | Maximal completion and stated fairness obligations |

## Floating point

| Reference | Subject |
| --- | --- |
| [Representation](FLOATING_REPRESENTATION_MODEL.md) | FP16/FP32 fields, classification, validity, and storage |
| [Arithmetic](FLOATING_ARITHMETIC_MODEL.md) | Reference addition, multiplication, FMA, and rounding |
| [Conversions](FLOATING_CONVERSION_MODEL.md) | Comparisons, format conversions, and integer conversions |
| [NaN contract](FLOATING_NAN_CONTRACT.md) | Permitted arithmetic NaN encodings and exact transport |
| [Compute relations](FLOATING_COMPUTE_MODEL.md) | Reference and permitted pure numerical outcomes |
| [SSA transport](FLOATING_SSA_MODEL.md) | Floating bindings through shared execution |
| [Memref execution](FLOATING_MEMREF_MODEL.md) | Actual floating memory operations |
| [Operation dispatch](FLOATING_OPERATION_MODEL.md) | Typed primitives in structured and resumable execution |
| [Admission](FLOATING_ADMISSION_MODEL.md) | Normalized numerical declarations and model-level admission |
| [Execution](FLOATING_EXECUTION_MODEL.md) | Permitted choices, typed observations, source families, and acceptance |
| [Foundations](FLOATING_FOUNDATIONS.md) | Exact reviewed mathematical dependencies |

## Compiler interfaces and validation records

| Reference | Subject |
| --- | --- |
| [Iteration analyses](ITERATION_ANALYSES.md) | Source-derived footprints and independence |
| [Resource model](RESOURCE_MODEL.md) | Declared, inspected, and loaded resource checks |
| [Baseline target](BASELINE_TARGET_MODEL.md) | Contract assembly and bound target requests |
| [Byte trace admission](BYTE_TRACE_ADMISSION.md) | Internal byte and trace evidence |
| [Validation records](validation/) | Hardware premise probes and PTX validation artifacts |
