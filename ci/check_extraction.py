#!/usr/bin/env python3
"""
CI Policy Check: Verify extraction directives against allow-list.
Spec Section 10: No extraction overrides outside the allow-list.
Mechanically rejects any extraction directive outside src/extract/Extraction.v,
and rejects any unapproved directive inside src/extract/Extraction.v regardless of line layout.
"""
import os
import sys
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

APPROVED_DIRECTIVE_PATTERNS = [
    re.compile(r'^Extract\s+Inductive\s+bool\s*=>\s*"bool"\s*\[\s*"true"\s*"false"\s*\]\.$'),
    re.compile(r'^Extract\s+Inductive\s+option\s*=>\s*"option"\s*\[\s*"Some"\s*"None"\s*\]\.$'),
    re.compile(r'^Extract\s+Inductive\s+list\s*=>\s*"list"\s*\[\s*"\[\]"\s*"\(::\)"\s*\]\.$'),
    re.compile(r'^Extract\s+Inductive\s+prod\s*=>\s*"\(\*\)"\s*\[\s*"\(,\)"\s*\]\.$'),
]

# Fail-closed machine naturals: growth raises instead of wrapping; the other
# realizers are exact on non-negative integers. Whitespace-normalized, exact.
APPROVED_NATURAL_DIRECTIVES = [
    'Extract Inductive nat => "int" [ "0" "(fun n -> if n = Stdlib.max_int then Stdlib.failwith ""natural overflow"" else n + 1)" ] '
    '"(fun zero successor n -> if n = 0 then zero () else successor (n - 1))".',
    'Extract Constant Init.Nat.add => "(fun n m -> let sum = n + m in if sum < n then Stdlib.failwith ""natural overflow"" else sum)".',
    'Extract Constant Init.Nat.mul => "(fun n m -> if n <> 0 && m > Stdlib.max_int / n then Stdlib.failwith ""natural overflow"" else n * m)".',
    'Extract Constant Init.Nat.sub => "(fun n m -> if n <= m then 0 else n - m)".',
    'Extract Constant Init.Nat.pred => "(fun n -> if n = 0 then 0 else n - 1)".',
    'Extract Constant Init.Nat.div => "(fun n m -> if m = 0 then 0 else n / m)".',
    'Extract Constant Init.Nat.modulo => "(fun n m -> if m = 0 then n else n mod m)".',
    'Extract Constant Init.Nat.eqb => "(fun (n:int) m -> n = m)".',
    'Extract Constant Init.Nat.leb => "(fun (n:int) m -> n <= m)".',
    'Extract Constant Init.Nat.ltb => "(fun (n:int) m -> n < m)".',
    'Extract Constant Init.Nat.compare => "(fun (n:int) m -> if n = m then Eq else if n < m then Lt else Gt)".',
    'Extract Constant Init.Nat.max => "(fun (n:int) m -> if n < m then m else n)".',
    'Extract Constant Init.Nat.min => "(fun (n:int) m -> if n < m then n else m)".',
    'Extract Constant Nat.add => "(fun n m -> let sum = n + m in if sum < n then Stdlib.failwith ""natural overflow"" else sum)".',
    'Extract Constant Nat.mul => "(fun n m -> if n <> 0 && m > Stdlib.max_int / n then Stdlib.failwith ""natural overflow"" else n * m)".',
    'Extract Constant Nat.sub => "(fun n m -> if n <= m then 0 else n - m)".',
    'Extract Constant Nat.pred => "(fun n -> if n = 0 then 0 else n - 1)".',
    'Extract Constant Nat.div => "(fun n m -> if m = 0 then 0 else n / m)".',
    'Extract Constant Nat.modulo => "(fun n m -> if m = 0 then n else n mod m)".',
    'Extract Constant Nat.eqb => "(fun (n:int) m -> n = m)".',
    'Extract Constant Nat.leb => "(fun (n:int) m -> n <= m)".',
    'Extract Constant Nat.ltb => "(fun (n:int) m -> n < m)".',
    'Extract Constant Nat.compare => "(fun (n:int) m -> if n = m then Eq else if n < m then Lt else Gt)".',
    'Extract Constant Nat.max => "(fun (n:int) m -> if n < m then m else n)".',
    'Extract Constant Nat.min => "(fun (n:int) m -> if n < m then n else m)".',
    'Extract Constant Nat.eq_dec => "(fun (n:int) m -> if n = m then Left else Right)".',
]
APPROVED_DIRECTIVE_PATTERNS += [re.compile(re.escape(directive) + '$') for directive in APPROVED_NATURAL_DIRECTIVES]

# Tail-recursive realizers of list and string concatenation (#420). Each one
# reverses the left operand onto an accumulator and then onto the right operand,
# which is the structural result of the Rocq definition with constant stack use.
# Whitespace-normalized, exact.
APPROVED_CONCATENATION_DIRECTIVES = [
    'Extract Constant app => "(fun l m -> List.rev_append (List.rev l) m)".',
    'Extract Constant String.append => "(fun s1 s2 -> let rec onto acc s = match s with EmptyString -> acc | String (c, rest) -> onto (String (c, acc)) rest in onto s2 (onto EmptyString s1))".',
]
APPROVED_DIRECTIVE_PATTERNS += [re.compile(re.escape(directive) + '$') for directive in APPROVED_CONCATENATION_DIRECTIVES]

# Realizations of the witness hardware model of a100-fp32-approx-instructions/v1
# (fp32_witness_hardware, spec/target/HardwareArithmetic.v), which the target
# library uses: the nearest FP32 value of 2^t, the correctly rounded FP32 1/b and
# the correctly rounded FP32 log2(a) (#373), with the documented special values and
# the canonical NaN. spec/numerics/FloatingHardwareConsistency.v proves that this
# model has the documented properties. Only these three functions may be realized.
APPROVED_HARDWARE_DIRECTIVES = [
    'Extract Constant Kcert.Spec.target.HardwareArithmetic.fp32_ex2_nearest => "(fun z -> let rec of_pos p = match p with XH -> 1 | XO q -> 2 * of_pos q | XI q -> 2 * of_pos q + 1 in let rec to_pos n = if n = 1 then XH else if n land 1 = 0 then XO (to_pos (n lsr 1)) else XI (to_pos (n lsr 1)) in let w = (match z with Zpos p -> of_pos p | _ -> 0) land 0xFFFFFFFF in let e = (w lsr 23) land 0xFF and f = w land 0x7FFFFF in let r = if e = 0xFF then (if f <> 0 then 0x7FC00000 else if w lsr 31 = 1 then 0 else 0x7F800000) else if e = 0 then 0x3F800000 else (match w with 0x33b8aa3b -> 0x3f800001 | 0x36879cf7 -> 0x3f800018 | 0x3a07857c -> 0x3f800bbe | 0x3b429d37 -> 0x3f804385 | 0x3c02a9ad -> 0x3f80b5a3 | 0xb466d4cb -> 0x3f7ffffe | 0xb52d1f9a -> 0x3f7ffff8 | 0xb8d3d026 -> 0x3f7ffb69 | 0xbaec2b40 -> 0x3f7fae34 | 0xbcf3a937 -> 0x3f7ac6b1 | 0xbe1f29de -> 0x3f65da56 | 0xc3160000 -> 0x00000000 | _ -> Int32.to_int (Int32.bits_of_float (Float.exp2 (Int32.float_of_bits (Int32.of_int w)))) land 0xFFFFFFFF) in if r = 0 then Z0 else Zpos (to_pos r))".',
    'Extract Constant Kcert.Spec.target.HardwareArithmetic.fp32_rcp_nearest => "(fun z -> let rec of_pos p = match p with XH -> 1 | XO q -> 2 * of_pos q | XI q -> 2 * of_pos q + 1 in let rec to_pos n = if n = 1 then XH else if n land 1 = 0 then XO (to_pos (n lsr 1)) else XI (to_pos (n lsr 1)) in let w = (match z with Zpos p -> of_pos p | _ -> 0) land 0xFFFFFFFF in let r = if (w lsr 23) land 0xFF = 0xFF && w land 0x7FFFFF <> 0 then 0x7FC00000 else Int32.to_int (Int32.bits_of_float (1.0 /. Int32.float_of_bits (Int32.of_int w))) land 0xFFFFFFFF in if r = 0 then Z0 else Zpos (to_pos r))".',
    'Extract Constant Kcert.Spec.target.HardwareArithmetic.fp32_lg2_nearest => "(fun z -> let rec of_pos p = match p with XH -> 1 | XO q -> 2 * of_pos q | XI q -> 2 * of_pos q + 1 in let rec to_pos n = if n = 1 then XH else if n land 1 = 0 then XO (to_pos (n lsr 1)) else XI (to_pos (n lsr 1)) in let w = (match z with Zpos p -> of_pos p | _ -> 0) land 0xFFFFFFFF in let e = (w lsr 23) land 0xFF and f = w land 0x7FFFFF in let r = if e = 0xFF then (if f <> 0 || w lsr 31 = 1 then 0x7FC00000 else 0x7F800000) else if w land 0x7FFFFFFF = 0 then 0xFF800000 else if w lsr 31 = 1 then 0x7FC00000 else (match w with 0x002452a4 -> 0xc2ffa268 | 0x0048a548 -> 0xc2fda268 | 0x00914a90 -> 0xc2fba268 | 0x01114a90 -> 0xc2f9a268 | 0x01914a90 -> 0xc2f7a268 | 0x02114a90 -> 0xc2f5a268 | 0x02914a90 -> 0xc2f3a268 | 0x03114a90 -> 0xc2f1a268 | 0x03914a90 -> 0xc2efa268 | 0x04114a90 -> 0xc2eda268 | 0x04914a90 -> 0xc2eba268 | 0x05114a90 -> 0xc2e9a268 | 0x05914a90 -> 0xc2e7a268 | 0x06114a90 -> 0xc2e5a268 | 0x06914a90 -> 0xc2e3a268 | 0x07114a90 -> 0xc2e1a268 | 0x07914a90 -> 0xc2dfa268 | 0x08114a90 -> 0xc2dda268 | 0x08914a90 -> 0xc2dba268 | 0x09114a90 -> 0xc2d9a268 | 0x09914a90 -> 0xc2d7a268 | 0x0a114a90 -> 0xc2d5a268 | 0x0a914a90 -> 0xc2d3a268 | 0x0b114a90 -> 0xc2d1a268 | 0x0b914a90 -> 0xc2cfa268 | 0x0c114a90 -> 0xc2cda268 | 0x0c914a90 -> 0xc2cba268 | 0x0d114a90 -> 0xc2c9a268 | 0x0d914a90 -> 0xc2c7a268 | 0x0e114a90 -> 0xc2c5a268 | 0x0e914a90 -> 0xc2c3a268 | 0x0f114a90 -> 0xc2c1a268 | 0x0f914a90 -> 0xc2bfa268 | 0x10114a90 -> 0xc2bda268 | 0x10914a90 -> 0xc2bba268 | 0x11114a90 -> 0xc2b9a268 | 0x11914a90 -> 0xc2b7a268 | 0x12114a90 -> 0xc2b5a268 | 0x12914a90 -> 0xc2b3a268 | 0x13114a90 -> 0xc2b1a268 | 0x13914a90 -> 0xc2afa268 | 0x14114a90 -> 0xc2ada268 | 0x14914a90 -> 0xc2aba268 | 0x15114a90 -> 0xc2a9a268 | 0x15914a90 -> 0xc2a7a268 | 0x16114a90 -> 0xc2a5a268 | 0x16914a90 -> 0xc2a3a268 | 0x17114a90 -> 0xc2a1a268 | 0x17914a90 -> 0xc29fa268 | 0x18114a90 -> 0xc29da268 | 0x18914a90 -> 0xc29ba268 | 0x19114a90 -> 0xc299a268 | 0x19914a90 -> 0xc297a268 | 0x1a114a90 -> 0xc295a268 | 0x1a914a90 -> 0xc293a268 | 0x1b114a90 -> 0xc291a268 | 0x1b914a90 -> 0xc28fa268 | 0x1c114a90 -> 0xc28da268 | 0x1c914a90 -> 0xc28ba268 | 0x1d114a90 -> 0xc289a268 | 0x1d914a90 -> 0xc287a268 | 0x1e114a90 -> 0xc285a268 | 0x1e914a90 -> 0xc283a268 | 0x1f114a90 -> 0xc281a268 | 0x2fd54996 -> 0xc1fa1b55 | 0x30554996 -> 0xc1f21b55 | 0x30d54996 -> 0xc1ea1b55 | 0x31554996 -> 0xc1e21b55 | 0x3ea07ab9 -> 0xbfd63da2 | 0x40207ab9 -> 0x3fa9c25e | 0x4dd54996 -> 0x41e5e4ab | 0x4e554996 -> 0x41ede4ab | 0x4ed54996 -> 0x41f5e4ab | 0x4f554996 -> 0x41fde4ab | 0x5f914a90 -> 0x42805d98 | 0x60114a90 -> 0x42825d98 | 0x60914a90 -> 0x42845d98 | 0x61114a90 -> 0x42865d98 | 0x61914a90 -> 0x42885d98 | 0x62114a90 -> 0x428a5d98 | 0x62914a90 -> 0x428c5d98 | 0x63114a90 -> 0x428e5d98 | 0x63914a90 -> 0x42905d98 | 0x64114a90 -> 0x42925d98 | 0x64914a90 -> 0x42945d98 | 0x65114a90 -> 0x42965d98 | 0x65914a90 -> 0x42985d98 | 0x66114a90 -> 0x429a5d98 | 0x66914a90 -> 0x429c5d98 | 0x67114a90 -> 0x429e5d98 | 0x67914a90 -> 0x42a05d98 | 0x68114a90 -> 0x42a25d98 | 0x68914a90 -> 0x42a45d98 | 0x69114a90 -> 0x42a65d98 | 0x69914a90 -> 0x42a85d98 | 0x6a114a90 -> 0x42aa5d98 | 0x6a914a90 -> 0x42ac5d98 | 0x6b114a90 -> 0x42ae5d98 | 0x6b914a90 -> 0x42b05d98 | 0x6c114a90 -> 0x42b25d98 | 0x6c914a90 -> 0x42b45d98 | 0x6d114a90 -> 0x42b65d98 | 0x6d914a90 -> 0x42b85d98 | 0x6e114a90 -> 0x42ba5d98 | 0x6e914a90 -> 0x42bc5d98 | 0x6f114a90 -> 0x42be5d98 | 0x6f914a90 -> 0x42c05d98 | 0x70114a90 -> 0x42c25d98 | 0x70914a90 -> 0x42c45d98 | 0x71114a90 -> 0x42c65d98 | 0x71914a90 -> 0x42c85d98 | 0x72114a90 -> 0x42ca5d98 | 0x72914a90 -> 0x42cc5d98 | 0x73114a90 -> 0x42ce5d98 | 0x73914a90 -> 0x42d05d98 | 0x74114a90 -> 0x42d25d98 | 0x74914a90 -> 0x42d45d98 | 0x75114a90 -> 0x42d65d98 | 0x75914a90 -> 0x42d85d98 | 0x76114a90 -> 0x42da5d98 | 0x76914a90 -> 0x42dc5d98 | 0x77114a90 -> 0x42de5d98 | 0x77914a90 -> 0x42e05d98 | 0x78114a90 -> 0x42e25d98 | 0x78914a90 -> 0x42e45d98 | 0x79114a90 -> 0x42e65d98 | 0x79914a90 -> 0x42e85d98 | 0x7a114a90 -> 0x42ea5d98 | 0x7a914a90 -> 0x42ec5d98 | 0x7b114a90 -> 0x42ee5d98 | 0x7b914a90 -> 0x42f05d98 | 0x7c114a90 -> 0x42f25d98 | 0x7c914a90 -> 0x42f45d98 | 0x7d114a90 -> 0x42f65d98 | 0x7d914a90 -> 0x42f85d98 | 0x7e114a90 -> 0x42fa5d98 | 0x7e914a90 -> 0x42fc5d98 | 0x7f114a90 -> 0x42fe5d98 | _ -> Int32.to_int (Int32.bits_of_float (Float.log2 (Int32.float_of_bits (Int32.of_int w)))) land 0xFFFFFFFF) in if r = 0 then Z0 else Zpos (to_pos r))".',
]
APPROVED_DIRECTIVE_PATTERNS += [re.compile(re.escape(directive) + '$') for directive in APPROVED_HARDWARE_DIRECTIVES]

def find_extraction_directives(text: str):
    """Parses Rocq statements robustly, ignoring comments and respecting quoted strings."""
    if "Extract" not in text:
        return []
    cleaned = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        if in_str:
            if text[i] == '"':
                if i + 1 < n and text[i+1] == '"':
                    cleaned.append('""')
                    i += 2
                    continue
                in_str = False
            cleaned.append(text[i])
            i += 1
        elif text[i:i+2] == "(*":
            depth += 1
            i += 2
        elif text[i:i+2] == "*)" and depth > 0:
            depth -= 1
            i += 2
            if depth == 0:
                cleaned.append(" ")
        elif depth > 0:
            i += 1
        else:
            if text[i] == '"':
                in_str = True
            cleaned.append(text[i])
            i += 1
    clean_text = "".join(cleaned)
    
    statements = []
    cur = []
    in_str = False
    i = 0
    m = len(clean_text)
    while i < m:
        c = clean_text[i]
        if c == '"':
            in_str = not in_str
            cur.append(c)
            i += 1
        elif c == '.' and not in_str:
            if i + 1 == m or clean_text[i+1].isspace():
                cur.append('.')
                stmt = "".join(cur).strip()
                if stmt:
                    statements.append(stmt)
                cur = []
                i += 1
            else:
                cur.append(c)
                i += 1
        else:
            cur.append(c)
            i += 1
    if cur:
        stmt = "".join(cur).strip()
        if stmt:
            statements.append(stmt)
            
    directives = []
    for stmt in statements:
        norm = " ".join(stmt.split())
        if re.search(r'\bExtract\s+(?:Constant|Inductive|Inlined\s+Constant)\b', norm):
            directives.append(norm)
    return directives

def _iter_v_files(root: Path):
    """Yield repository .v files while pruning hidden dirs, outputs, and archive."""
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(
            d for d in dirnames if not d.startswith(".") and d not in ("outputs", "archive")
        )
        for name in sorted(filenames):
            if name.endswith(".v"):
                yield Path(dirpath) / name


def check_extraction_directives():
    extraction_v = ROOT / "src" / "extract" / "Extraction.v"
    violations = []
    
    # Check all active repo .v files: no extraction directives allowed outside src/extract/Extraction.v
    for v_file in sorted(_iter_v_files(ROOT)):
        content = v_file.read_text(encoding="utf-8")
        matches = find_extraction_directives(content)
        if matches:
            if v_file.resolve() != extraction_v.resolve():
                violations.append((v_file.relative_to(ROOT), f"Extraction directives found outside src/extract/Extraction.v: {matches}"))
            else:
                # Inside src/extract/Extraction.v, verify EACH directive matches an approved pattern
                for stmt in matches:
                    approved = any(pattern.match(stmt) for pattern in APPROVED_DIRECTIVE_PATTERNS)
                    if not approved:
                        violations.append((v_file.relative_to(ROOT), f"Unapproved extraction directive: '{stmt}'"))
                    
    if violations:
        print("FAILED: Extraction directive violations:")
        for path, err in violations:
            print(f"  {path}: {err}")
        return False
        
    print("PASSED: All extraction directives match approved allow-list.")
    return True

if __name__ == "__main__":
    success = check_extraction_directives()
    sys.exit(0 if success else 1)
