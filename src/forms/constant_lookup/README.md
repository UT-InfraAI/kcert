# Source-derived constant lookups

`memory.constant_lookup` takes no sites, integers, or strings. It recognizes
15 linked `cmpi eq` / `select` pairs with FP32 or i32 values whose keys are the literal integers
0 through 14. The final default supplies entry 15. All 16 raw words are
inferred from lexical source constants and constant branch results; unsupported
values or keys refuse. Every pair must have the same value type. Signed i32
literals normalize to their complete 32-bit representation. The pass uses no workload name or fixed codebook.

The macro retains the complete primitive expansion. Serial, launched and owned stages
use their existing decoded-step checker, so acceptance retains the total source
refinement and complete caller-memory observations, including every intermediate
SSA definition. Native emission retains the original chain and guards the fast
result with all actual key and value bits. A mismatch selects the original
result. LLVM freeze permits unselected poison operands without adding undefined
control dependence. Word selection and the defined-result freeze contract are
closed proofs in `analyses/lookup/ConstantTable.v`.

Native emission adds one hidden 64-byte workgroup table per distinct codebook.
At function entry, lane `l` writes slots `l + T*r < 16`, where `T` is the positive
physical workgroup size. All threads then execute an unconditional workgroup
barrier before any source control flow. Subsequent accesses only read these
slots. The index is unsigned and clamped to 15, preserving the scalar default
for every other i32 value. Stores, loads and bitcasts retain every raw word,
including signed zeros and NaN payloads. No floating arithmetic changes.

`LookupPublication.v` proves bounded unique ownership, complete initialization
from actual byte-store effects in any order, framing of other slots and complete
caller allocations, and retention across the ordinary publication barrier.
Hidden attribution names are separate from normalized source and macro SSA
names. Actual cubin resources, including added shared memory, pass the existing
physical deployment check. As with the other native macros, modeled source
refinement is closed; native execution retains the compiler's external
correspondence premises for MLIR/LLVM lowering and target instructions.

Tests cover two distinct codebooks, all 16 codes, default indices, zero and
partial counts, full caller bytes and guards, invalid keys/values/parameters,
changed-codebook replay refusal, and independent replay. Native evidence is
tracked in #206, part of NF4 #200 and quantized GEMV #196.
