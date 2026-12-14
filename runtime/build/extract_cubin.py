#!/usr/bin/env python3
"""
Extracts binary cubin from MLIR gpu.binary module.
"""

import sys
import re
from pathlib import Path

def unescape_mlir_string(s: str) -> bytes:
    """Decodes MLIR byte string escape sequences like \7FELF or \00."""
    result = bytearray()
    i = 0
    n = len(s)
    while i < n:
        if s[i] == '\\':
            if i + 1 < n and s[i+1] in ('\\', '"'):
                result.append(ord(s[i+1]))
                i += 2
            elif i + 2 < n and all(c in '0123456789ABCDEFabcdef' for c in s[i+1:i+3]):
                result.append(int(s[i+1:i+3], 16))
                i += 3
            else:
                result.append(ord(s[i]))
                i += 1
        else:
            result.append(ord(s[i]))
            i += 1
    return bytes(result)

def extract_cubin_from_mlir(mlir_path: Path, output_cubin_path: Path):
    content = mlir_path.read_text(encoding="latin1")
    # Search for ELF binary within gpu.binary
    m = re.search(r'#gpu\.object<[^,]+,\s*(?:properties\s*=\s*\{[^}]*\},\s*)?"([^"]*\\7FELF[^"]*)"', content)
    if not m:
        # Fallback search for any embedded ELF
        m = re.search(r'"([^"]*\\7FELF[^"]*)"', content)
    
    if not m:
        raise ValueError(f"Could not locate embedded ELF cubin in {mlir_path}")

    raw_str = m.group(1)
    # Find start of \7FELF
    elf_idx = raw_str.find(r"\7FELF")
    raw_str = raw_str[elf_idx:]
    cubin_bytes = unescape_mlir_string(raw_str)
    output_cubin_path.write_bytes(cubin_bytes)
    print(f"Extracted {len(cubin_bytes)} bytes of sm_80 cubin to {output_cubin_path}")

if __name__ == "__main__":
    if len(sys.argv) > 2:
        extract_cubin_from_mlir(Path(sys.argv[1]), Path(sys.argv[2]))
    else:
        print("Usage: extract_cubin.py <mlir_binary_path> <output_cubin_path>")
