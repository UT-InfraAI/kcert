"""Collect compact, hash-bound records from the own-tree registered study."""
import gzip
import hashlib
import json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
BASE=ROOT/'outputs/gemm-tiling'
OUT=Path(__file__).resolve().parent/'evidence'
paths=['source-tests/result.json','source-tests/arithmetic-distinction.json','native-tests/result.json',
 'native-memcheck/result.json','native-memcheck.log','memcheck.log','base-proof.log','serial-tile-proof.log','native-build.log','assumptions.log']
for seed in (731,19):
 paths += [f'full-seed{seed}/result.json',f'full-seed{seed}/torch.json']
 for plan in ('baseline-u8','tile32-u32'):
  paths += [f'full-seed{seed}/{plan}/candidate.mlir',f'full-seed{seed}/{plan}/replay.json',f'full-seed{seed}/{plan}/result.json']
  if seed==731:
   paths += [f'full-seed{seed}/{plan}/native/{name}' for name in ('build.json','candidate.ptx','candidate.sass','inspection.txt')]
records=[]
for name in paths:
 data=(BASE/name).read_bytes();compressed=gzip.compress(data,mtime=0)
 target='records/'+name.replace('/','__')+'.gz';(OUT/target).write_bytes(compressed)
 records.append({'source':name,'record':target,'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),
                 'compressed_sha256':hashlib.sha256(compressed).hexdigest()})
(OUT/'manifest.json').write_text(json.dumps({'schema':'kcert.serial-tiling-evidence/v1','records':records},indent=2)+'\n')
print(f'Collected {len(records)} own-tree records')
