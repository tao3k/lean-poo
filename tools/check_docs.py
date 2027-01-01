#!/usr/bin/env python3
"""Parse every maintained Org file with Pandoc, without installing an editor.

Pandoc supplies the full Org reader; this module only enumerates the existing
scope and delegates to it. Parsing is not Org execution, link-target validation,
or an assertion of an identical Emacs AST. The independent paper audit stays in
just check-docs. JSON is discarded, not saved as a generated repository artifact.
"""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def org_documents(root):
    """Retain the four indexes and every recursive docs/*.org input exactly."""
    if not (root / 'docs').is_dir():
        raise FileNotFoundError(root / 'docs')
    return [root / name for name in ('README.org', 'Examples/README.org',
            'Tests/README.org', 'Benchmarks/README.org')] + sorted((root / 'docs').rglob('*.org'))


def _parse_batch(paths, command='pandoc', seconds=90):
    """Run one bounded Pandoc batch with independent file scopes."""
    cmd = [command, '--sandbox', '--from=org', '--to=json', '--file-scope',
           '--output=/dev/null', *map(str, paths)]
    try:
        result = subprocess.run(cmd, timeout=seconds)
        return result.returncode
    except subprocess.TimeoutExpired:
        return 124


def parse_documents(paths, command='pandoc', seconds=90, workers=None):
    """Use independent file scopes across bounded parallel Pandoc workers."""
    paths = list(paths)
    if not paths:
        return 0
    max_workers = workers if workers is not None else min(8, os.cpu_count() or 1)
    if max_workers <= 1 or len(paths) < 16:
        return _parse_batch(paths, command=command, seconds=seconds)
    batch_count = min(max_workers, len(paths))
    batches = [paths[i::batch_count] for i in range(batch_count)]
    with ThreadPoolExecutor(max_workers=batch_count) as pool:
        codes = list(pool.map(lambda batch: _parse_batch(batch, command=command, seconds=seconds), batches))
    for code in codes:
        if code != 0:
            return code
    return 0


def main():
    """Require all maintained inputs and propagate every reader failure/timeout."""
    paths = org_documents(ROOT)
    print(f'ORG-PARSE files={len(paths)} reader=pandoc', flush=True)
    code = parse_documents(paths)
    if code == 0:
        print(f'ORG-OK files={len(paths)}', flush=True)
    return code


if __name__ == '__main__':
    raise SystemExit(main())
