#!/usr/bin/env python3
"""Run the compiler merge gate with shared, content-addressed proof/audit caches.

Phases, in three stages (every phase runs unless --skip names it; the record lists skipped phases).
Phases of one stage run concurrently: the six source checks, then proof, then audit with
public_native. Pass --with-freeze to also run ci/freeze_core.py.

  protected         ci/check_protected_paths.py: hashes of the protected paths match the manifest
  admitted          ci/check_admitted.py: no Admitted command or admit tactic in library sources
  layers            ci/check_layers.py: no new upward layer imports
  hygiene           ci/check_public_hygiene.py: no internal hosts, local paths, usernames, UUIDs, or .log files
  extraction        ci/check_extraction.py: extraction directives match the allow-list
  declarations      ci/hardware_axioms.py --declarations-only: no axiom declarations in library sources
  proof             scripts/proof_cache.py build: the complete proof target, including the extraction
  audit             ci/check_assumptions.py: strict closure, numerical dependency sets, hardware hypotheses
  public_native     src/extract/build_public.py --backend native: the shipped compiler from the checked extraction

Finally, the gate checks that the proof sources, the proof objects and the
extracted core stayed byte-identical from the proof build to the end.
"""
import argparse
import concurrent.futures
import fcntl
import json
import os
from pathlib import Path
import shlex
import signal
import subprocess
import sys
import tempfile
import time

from proof_cache import atomic_json, digest


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CACHE = ROOT / 'outputs/gate-cache'
CACHE_ENV = 'KCERT_CACHE_ROOT'
OPTIONAL = ('admitted', 'layers', 'hygiene', 'extraction', 'declarations', 'public_native')
EXTRACTED = ('src/extract/kcert_core.ml', 'src/extract/kcert_core.mli')
NATIVE_COMPILER = 'outputs/public-native/source_core'


def resolve_cache_root(cli_root):
    if cli_root is not None:
        return Path(cli_root).expanduser().resolve()
    env_root = os.environ.get(CACHE_ENV)
    if env_root:
        return Path(env_root).expanduser().resolve()
    return DEFAULT_CACHE.resolve()


# Phases in one stage are independent and run at the same time. The static checks read
# only sources, so they finish before the proof build writes objects; the audit and the
# native build both read the finished proof build (the extraction digest is checked first).
STAGES = (('protected', 'admitted', 'layers', 'hygiene', 'extraction', 'declarations'),
          ('proof',),
          ('audit', 'public_native'))


def run_concurrently(group, environment):
    """Run the phases of one stage together; print each one's output whole when it ends.

    A single phase streams its output. When a phase fails, the others are stopped.
    Returns one record per phase in stage order."""
    if len(group) == 1:
        name, command = group[0]
        print(f'--- [merge gate] {name}', flush=True)
        start = time.monotonic()
        result = subprocess.run(command, cwd=ROOT, env=environment)
        record = {'phase': name, 'seconds': time.monotonic() - start, 'returncode': result.returncode}
        print(f"--- [merge gate] {name}: {'passed' if result.returncode == 0 else 'FAILED'} "
              f"in {record['seconds']:.1f}s", flush=True)
        return [record]
    print('--- [merge gate] ' + ', '.join(name for name, _ in group) + ' (concurrently)', flush=True)
    running, records = {}, {}
    for name, command in group:
        log = tempfile.TemporaryFile()
        running[name] = (subprocess.Popen(command, cwd=ROOT, env=environment, stdout=log, stderr=subprocess.STDOUT,
                                          start_new_session=True), log, time.monotonic())
    failed = False
    while running:
        for name, (process, log, start) in list(running.items()):
            code = process.poll()
            if code is None:
                continue
            del running[name]
            records[name] = {'phase': name, 'seconds': time.monotonic() - start, 'returncode': code,
                             **records.get(name, {})}
            log.seek(0)
            print(f'--- [merge gate] {name}', flush=True)
            sys.stdout.buffer.write(log.read())
            log.close()
            outcome = 'passed' if code == 0 else 'stopped' if records[name].get('stopped') else 'FAILED'
            print(f"--- [merge gate] {name}: {outcome} in {records[name]['seconds']:.1f}s", flush=True)
            if code and not failed:
                failed = True
                for other_name, (other, _, _) in running.items():
                    records[other_name] = {'stopped': True}
                    os.killpg(other.pid, signal.SIGTERM)
        time.sleep(0.5)
    return [records[name] for name, _ in group]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=48)
    parser.add_argument('--cache-root', type=Path, default=None,
                        help=f'root directory for proof, audit, and native caches (default: ${CACHE_ENV}, else outputs/gate-cache)')
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--compare-full', action='store_true', help='also run the uncached audit and require exact agreement and passing checks')
    modes.add_argument('--uncached', action='store_true', help='fully compile proofs and use the uncached audit')
    parser.add_argument('--skip', action='append', default=[], choices=OPTIONAL, metavar='PHASE',
                        help='skip an optional phase (repeatable): ' + ', '.join(OPTIONAL)
                             + '; a gate with skipped phases is recorded as incomplete')
    parser.add_argument('--with-freeze', action='store_true',
                        help='also run ci/freeze_core.py in stage 1')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    output = ROOT / 'outputs/ci/merge_gate.json'
    output.parent.mkdir(parents=True, exist_ok=True)
    with (output.parent / 'merge_gate.lock').open('w') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print('FAILED: a compiler merge gate is already running in this worktree')
            return 1
        return run_gate(args, output)


def run_gate(args, output):
    environment = os.environ.copy()
    environment['PYTHONDONTWRITEBYTECODE'] = '1'
    output.unlink(missing_ok=True)
    project = (ROOT / '_CoqProject').read_text()
    project_args = shlex.split(project, comments=True)
    python = [sys.executable, '-B']
    skip = set(args.skip)
    cache_root = resolve_cache_root(args.cache_root)
    print(f'--- [merge gate] cache root: {cache_root}', flush=True)
    commands = [
        ('protected', python + ['ci/check_protected_paths.py']),
        ('freeze', python + ['ci/freeze_core.py']),
        ('admitted', python + ['ci/check_admitted.py']),
        ('layers', python + ['ci/check_layers.py']),
        ('hygiene', python + ['ci/check_public_hygiene.py']),
        ('extraction', python + ['ci/check_extraction.py']),
        ('declarations', python + ['ci/hardware_axioms.py', '--declarations-only']),
        ('proof', python + ['scripts/proof_cache.py', 'build', '--jobs', str(args.jobs),
                           '--cache', str(cache_root / 'proof-v1')] + (['--uncached'] if args.uncached else [])),
        ('audit', python + ['ci/check_assumptions.py', '--cache-dir', str(cache_root / 'audit-v2')]
                  + (['--full'] if args.uncached else ['--compare-full'] if args.compare_full else [])),
        ('public_native', python + ['src/extract/build_public.py', '--backend', 'native',
                                    '--cache-dir', str(cache_root / 'native-v1')]),
    ]
    started, phases, proof, extracted = time.monotonic(), [], None, None
    commands = dict(commands)
    stages = ((('freeze',) + STAGES[0],) + STAGES[1:]) if args.with_freeze else STAGES
    for stage in stages:
        group = []
        for name in stage:
            if name in skip:
                print(f'--- [merge gate] {name}: SKIPPED (--skip)')
                phases.append({'phase': name, 'skipped': True})
            else:
                group.append(name)
        if 'public_native' in group and {path: digest(ROOT / path) for path in EXTRACTED} != extracted:
            print('FAILED: the extracted core changed between the proof build and the native build')
            return 1
        results = run_concurrently([(name, commands[name]) for name in group], environment)
        phases.extend(results)
        failed = next((phase for phase in results if phase['returncode'] and not phase.get('stopped')), None)
        if failed:
            return failed['returncode']
        if 'proof' in group:
            proof = json.loads((ROOT / 'outputs/proof-cache/report.json').read_text())
            missing = [path for path in EXTRACTED if not (ROOT / path).is_file()]
            if missing:
                print('FAILED: the proof build did not extract ' + ', '.join(missing))
                return 1
            extracted = {path: digest(ROOT / path) for path in EXTRACTED}
    # Bind the audit to exactly the source and object bytes the proof build checked,
    # including edits that happened in the gap between the two phases.
    sources = {str(path.relative_to(ROOT))
               for directory in project_args[1::3]
               for path in (ROOT / directory).rglob('*.v')}
    if (ROOT / '_CoqProject').read_text() != project or sources != set(proof['sources']):
        print('FAILED: proof source set or load paths changed before the gate completed')
        return 1
    expected = dict(proof['sources'])
    expected.update(extracted)
    expected.update({str(Path(row['source']).with_suffix('.vo')): row['vo_sha256']
                     for row in proof['modules']})
    def _verify_one(item):
        relative, sha256 = item
        path = ROOT / relative
        if not path.is_file() or digest(path) != sha256:
            return relative
        return None

    with concurrent.futures.ThreadPoolExecutor(max_workers=16) as pool:
        bad = next((rel for rel in pool.map(_verify_one, expected.items()) if rel is not None), None)
    if bad is not None:
        print('FAILED: proof input/object changed before the gate completed: ' + bad)
        return 1
    skipped = [phase['phase'] for phase in phases if phase.get('skipped')]
    record = {'passed': True, 'complete': not skipped, 'skipped': skipped,
              'seconds': time.monotonic() - started, 'phases': phases, 'extracted_sha256': extracted,
              'mode': 'uncached' if args.uncached else 'compare-full' if args.compare_full else 'cached'}
    if 'public_native' not in skip:
        record['native_compiler_sha256'] = digest(ROOT / NATIVE_COMPILER)
    atomic_json(output, record)
    for phase in phases:
        print(f"  {phase['phase']:<16} " + ('skipped' if phase.get('skipped') else f"{phase['seconds']:8.1f}s"))
    print(f"Compiler merge gate passed in {record['seconds']:.1f}s"
          + (f" with skipped phases: {', '.join(skipped)} (incomplete)." if skipped else "."))
    return 0


if __name__ == '__main__':
    sys.exit(main())
