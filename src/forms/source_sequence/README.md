# Compose checked source transformations

`source.transform_sequence/v1` applies a finite list from the immutable base
source catalog. Each element invokes the existing pass constructor. A late
failure rejects the entire sequence. Accepted sequences retain the original
parameter signature and compose the complete-memory refinement proofs. They
produce one public generation and one replay entry.

The sequence cannot call itself: the compiled base catalog excludes the sequence
entry. Versions and compiler stages are checked independently for every element.
Runtime input contains pass data, never an AST or proof constructor.

Use an empty site list. The integer list begins with the number of elements,
from 1 through 256. Each element then contains its version, site count, integer
count, string count, sites, and integer parameters. The string list contains
that element's registered name followed by its string parameters. Site depth
is at most 64; integer and string counts are at most 4096 per element. All
payload must be consumed exactly. Original component checks retain their limits.

```python
numbers, words = [len(steps)], []
for name, sites, integers, strings in steps:
    numbers += [1, len(sites), len(integers), len(strings), *sites, *integers]
    words += [name, *strings]
compiler.apply(compiler.propose("source.transform_sequence", [],
                               integers=numbers, strings=words))
```

This supports long preparations such as checked load scheduling, index
rematerialization, and FP16 packet formation across independent loop bodies.
It avoids repeating every intermediate public handle in the outer schedule.
Fresh replay still runs every component constructor from the original source.

The implementation constructs ordinary `source_step` values and composes their
existing refinement fields. No new semantic law or caller condition is assumed.
The public regressions compare packet batches against individual passes,
exercise aliases and unaligned callers, reject recursive and invalid late
requests, and prepare packets after a real carried loop.
