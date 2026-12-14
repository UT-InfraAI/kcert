# Exact floating literals

Public text intake supports FP16 and FP32 constants. A decimal literal rounds
once to the declared format with nearest-even rounding. A hexadecimal literal
specifies that format's raw bits:

```mlir
%slope = arith.constant 0x3C23D70A : f32
%padding = arith.constant 0xFF800000 : f32
%minus_zero = arith.constant 0x8000 : f16
%signaling_nan = arith.constant 0x7D01 : f16
```

The first constant is the FP32 encoding of the default LeakyReLU slope 0.01.
The second is negative infinity. The last two preserve negative zero and the
selected signaling NaN bits. The emitted generic MLIR uses fixed-width
hexadecimal attributes for nonzero raw values; positive zero retains `0.0`.

The [literal converter](../runtime/compiler/floating_literals.py) uses integer
ratios to avoid rounding through Python binary64. It bounds literal length and
exponent work. The normalization identity includes this helper's source bytes.
Malformed text, unsupported formats, and hexadecimal values outside the
declared width reject conversion. The normalized decoder still checks format,
raw range, operand types, result types, and fresh SSA identity.

The shared [emission proofs](../src/emit/FloatingLiteral.v) establish numeric
roundtrip, exact raw bits, valid encodings and printed width. Existing
`construct_floating_core_sound`, `floating_transport_total`, and instruction
admission supply execution for every valid raw constant. No new numerical
foundation or target premise is needed. External parser/printer/backend
correspondence remains part of native acceptance.

Literal support composes with serial admission, mapping and supported
vectorization bodies. LeakyReLU and fixed-coefficient multiplication use the
same path. FP16/FP32 constant transports demonstrate exceptional-value reuse.

Run the focused formal and public checks:

```sh
make floating-literal-regression
python3 test/compiler/test_floating_literals_source_api.py
python3 -m unittest discover -s test/local -p test_floating_literals.py
```

The shared flat arithmetic observation scan also follows same-format compares
and selects. At least one selected branch must have arithmetic provenance before
the result can enter arithmetic-output scope. Unrelated transported stores
remain unsupported when the source has unused arithmetic. The existing finite
NaN relation applies only to active declared output cells; modeled refinement
stays exact. The request
states the proof and native comparison boundary.
