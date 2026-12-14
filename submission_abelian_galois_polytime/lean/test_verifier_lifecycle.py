"""Ensure a failed fresh verification invalidates an earlier PASS receipt."""
from pathlib import Path
import json
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent


def main():
    manifest = json.loads((ROOT / 'SOURCE_MANIFEST.json').read_text())
    names = set(manifest['module_sha256']) | set(manifest['project_file_sha256'])
    names.update(['SOURCE_MANIFEST.json', 'AxiomAudit.lean', 'Paper2_Lean_Companion.lean'])
    with tempfile.TemporaryDirectory(prefix='paper2_verifier_lifecycle_') as temporary:
        target = Path(temporary)
        for name in names:
            destination = target / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, destination)
        (target / 'verification').mkdir()
        receipt = target / 'verification/verification_summary.json'
        receipt.write_text(json.dumps({'status': 'PASS', 'run_id': 'stale-pass'}))
        changed = target / next(iter(manifest['module_sha256']))
        changed.write_text(changed.read_text() + '\n-- intentional integrity probe\n')
        result = subprocess.run([sys.executable, str(target / 'verify.py'),
            '--lake', 'deliberately-unused-lake'], cwd=target, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=30)
        after = json.loads(receipt.read_text())
        assert result.returncode != 0, result.stdout
        assert after['status'] == 'FAIL', after
        assert after['run_id'] != 'stale-pass', after
        assert 'Source changed:' in after['error'], after
        assert after['completed_stages'] == [], after
        assert not receipt.with_suffix('.json.tmp').exists()
    print('VERIFIER_LIFECYCLE_OK: stale PASS replaced by a fresh FAIL on source tampering.')


if __name__ == '__main__':
    main()
