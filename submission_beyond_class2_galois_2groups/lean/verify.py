"""Build and audit the Paper IV Lean companion. Requires the pinned Lean environment."""
from pathlib import Path
import argparse
import datetime as dt
import hashlib
import json
import re
import subprocess
import sys
import tempfile
import time
import uuid

ROOT = Path(__file__).resolve().parent
LOGS = ROOT / 'verification'
RUN_METADATA = None


def write_summary(payload):
    """Replace status atomically, so an interrupted rerun cannot retain old PASS."""
    LOGS.mkdir(exist_ok=True)
    destination = LOGS / 'verification_summary.json'
    temporary = destination.with_suffix('.json.tmp')
    temporary.write_text(json.dumps(payload, indent=2) + '\n')
    temporary.replace(destination)


def record_stage(stage):
    RUN_METADATA['completed_stages'].append(stage)
    write_summary({'status': 'RUNNING', **RUN_METADATA})


def strip_comments_and_strings(text):
    out = []
    i = 0
    depth = 0
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                depth += 1
                i += 2
            elif text.startswith('-/', i):
                depth -= 1
                i += 2
            else:
                out.append('\n' if text[i] == '\n' else ' ')
                i += 1
        elif text.startswith('/-', i):
            depth = 1
            i += 2
        elif text.startswith('--', i):
            j = text.find('\n', i)
            i = len(text) if j < 0 else j
        elif text[i] == '"':
            i += 1
            while i < len(text):
                if text[i] == '\\':
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            out.append(' ')
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise RuntimeError('Unclosed block comment in Lean source')
    return ''.join(out)


def run(command, logfile, expected_failure=False, require_marker=None):
    started = time.perf_counter()
    result = subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=900)
    elapsed = time.perf_counter() - started
    (LOGS / logfile).write_text(result.stdout)
    if expected_failure:
        if result.returncode == 0:
            raise RuntimeError(f'Negative test unexpectedly accepted: {logfile}')
    elif result.returncode != 0:
        raise RuntimeError(f'Command failed; inspect verification/{logfile}')
    if require_marker and require_marker not in result.stdout:
        raise RuntimeError(f'Missing required audit marker in verification/{logfile}')
    return result.stdout, result.returncode, round(elapsed, 3)


def main():
    global RUN_METADATA
    parser = argparse.ArgumentParser()
    parser.add_argument('--lake', default='lake', help='Lake executable, normally supplied by elan')
    args = parser.parse_args()
    LOGS.mkdir(exist_ok=True)
    total_start = time.perf_counter()
    RUN_METADATA = {
        'run_id': str(uuid.uuid4()),
        'started_at_utc': dt.datetime.now(dt.timezone.utc).isoformat(),
        'completed_stages': [],
        'source_manifest_sha256': hashlib.sha256(
            (ROOT / 'SOURCE_MANIFEST.json').read_bytes()).hexdigest()
            if (ROOT / 'SOURCE_MANIFEST.json').exists() else None,
    }
    write_summary({'status': 'RUNNING', **RUN_METADATA})
    manifest = json.loads((ROOT / 'SOURCE_MANIFEST.json').read_text())
    for name, expected in manifest['module_sha256'].items():
        actual = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        if actual != expected:
            raise RuntimeError(f'Source changed: {name}; regenerate with prepare_bundle.py')
    for name, expected in manifest['project_file_sha256'].items():
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != expected:
            raise RuntimeError(f'Project file changed: {name}; regenerate with prepare_bundle.py')
    for name, key in [('Paper4_Lean_Companion.lean', 'combined_source_sha256'),
                      ('AxiomAudit.lean', 'axiom_audit_sha256')]:
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != manifest[key]:
            raise RuntimeError(f'Source changed: {name}; regenerate with prepare_bundle.py')
    sources = list((ROOT / 'Paper4').glob('*.lean')) + [ROOT / 'Paper4.lean',
               ROOT / 'Paper4_Lean_Companion.lean', ROOT / 'AxiomAudit.lean']
    forbidden = re.compile(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b')
    for source in sources:
        found = forbidden.search(strip_comments_and_strings(source.read_text()))
        if found:
            raise RuntimeError(f'Forbidden proof/source construct {found.group()} in {source.name}')
    print('PASS: source hashes and absence of admitted proofs/custom axioms/native decisions', flush=True)
    record_stage('source_integrity')
    _, _, lifecycle_seconds = run([sys.executable, 'test_verifier_lifecycle.py'],
        'verifier_lifecycle_test.txt', require_marker='VERIFIER_LIFECYCLE_OK')
    record_stage('failure_status_regression')

    compiler, _, _ = run([args.lake, 'env', 'lean', '--version'], 'compiler_version.txt')
    if 'version 4.19.0,' not in compiler:
        raise RuntimeError('Expected the pinned Lean 4.19.0 compiler')
    lock = json.loads((ROOT / 'lake-manifest.json').read_text())
    mathlib = next(p for p in lock['packages'] if p['name'] == 'mathlib')
    if mathlib['rev'] != manifest['mathlib_commit']:
        raise RuntimeError('Mathlib revision differs from the source manifest')
    _, _, build_seconds = run([args.lake, 'build'], 'build_output.txt')
    installed_revision, _, _ = run(
        ['git', '-C', str(ROOT / '.lake/packages/mathlib'), 'rev-parse', 'HEAD'],
        'installed_mathlib_revision.txt')
    if installed_revision.strip() != mathlib['rev']:
        raise RuntimeError('Installed Mathlib revision differs from the pinned revision')
    installed_status, _, _ = run(
        ['git', '-C', str(ROOT / '.lake/packages/mathlib'), 'status', '--short',
         '--untracked-files=no'], 'installed_mathlib_status.txt')
    if installed_status.strip():
        raise RuntimeError('Installed Mathlib has modified tracked source files')
    print('PASS: modular project build', flush=True)
    record_stage('modular_build_and_dependency_pin')
    combined, _, combined_seconds = run(
        [args.lake, 'env', 'lean', 'Paper4_Lean_Companion.lean'],
        'combined_source_output.txt', require_marker='AXIOM_AUDIT_OK')
    print('PASS: combined source and its automatic axiom audit', flush=True)
    record_stage('combined_source_and_axiom_audit')
    audit, _, audit_seconds = run([args.lake, 'env', 'lean', 'AxiomAudit.lean'],
                                  'axiom_audit.txt', require_marker='AXIOM_AUDIT_OK')
    count = int(re.search(r'THEOREM_COUNT=(\d+)', audit).group(1))
    combined_count = int(re.search(r'THEOREM_COUNT=(\d+)', combined).group(1))
    # Lean can share generated proof helpers across file boundaries in the
    # combined source. Their names and counts need not match. Every safe
    # declaration is audited independently in each build; compare the complete
    # inventory of explicitly written mathematical theorems instead.
    expected_theorems = set(manifest['explicit_theorem_names'])
    if len(expected_theorems) != manifest['explicit_theorem_declarations']:
        raise RuntimeError('Explicit theorem names are duplicated or inconsistent')
    safe_count = int(re.search(r'(?m)^DECLARATION_COUNT=(\d+)', audit).group(1))
    unsafe_match = re.search(r'UNSAFE_(?:COMPILER_)?DECLARATION_COUNT=(\d+)', audit)
    unsafe_count = int(unsafe_match.group(1)) if unsafe_match else None
    def read_inventory(output):
        # Lean may pretty-print a bracketed axiom list over multiple lines.
        # Preserve the complete list and normalize whitespace for the TSV.
        return [(name, ' '.join(axioms.split())) for name, axioms in
                re.findall(r'THEOREM (\S+) AXIOMS=(\[[^\]]*\])', output)]

    inventory = read_inventory(audit)
    combined_inventory = read_inventory(combined)
    for label, entries, total in [('modular', inventory, count),
                                  ('combined', combined_inventory, combined_count)]:
        names = {name for name, _ in entries}
        if not expected_theorems <= names:
            missing = sorted(expected_theorems - names)
            raise RuntimeError(f'Missing explicit theorems in {label} build: {missing}')
        if len(entries) != total:
            raise RuntimeError(f'{label} theorem inventory line count is inconsistent')
        filename = 'theorem_inventory.tsv' if label == 'modular' else 'combined_theorem_inventory.tsv'
        (LOGS / filename).write_text('theorem\texplicit_source_theorem\taxioms\n' +
            ''.join(f'{name}\t{name in expected_theorems}\t{axioms}\n'
                    for name, axioms in entries))
    if len(inventory) != count:
        raise RuntimeError('Theorem inventory line count is inconsistent')
    print(f'PASS: {count} theorem declarations and {safe_count} safe declarations audited', flush=True)
    print(f'PASS: all {len(expected_theorems)} explicit theorems present in both audited source forms', flush=True)
    record_stage('modular_axiom_audit_and_complete_inventory')

    # Intentionally invalid probes exist only in temporary files. Each must
    # reach the axiom audit and be rejected by it, not merely fail to parse.
    audit_source = (ROOT / 'AxiomAudit.lean').read_text()
    match = re.search(r'(?m)^audit_paper4\s*$', audit_source)
    if not match:
        raise RuntimeError('Reusable audit invocation was not found')
    negative_probes = {
        'unused_external_axiom': 'axiom ExternalUnusedAuditProbe.unproved : False\n',
        'unused_project_axiom': 'axiom Paper4.AuditProbe.unproved : False\n',
        'external_axiom_dependency':
            'theorem Paper4.AuditProbe.external : False := ExternalImportedAuditProbe.unproved\n',
        'admitted_proof': 'theorem Paper4.AuditProbe.admitted : False := by sorry\n',
        'native_decision': 'theorem Paper4.AuditProbe.native : (2 : Nat) + 2 = 4 := by native_decide\n',
    }
    negatives = {}
    with tempfile.TemporaryDirectory(prefix='paper4_audit_probes_', dir=ROOT) as temporary:
        directory = Path(temporary)
        # Compile the external axiom into a separate, non-project module so
        # this probe exercises dependency traversal rather than the initial
        # check rejecting current-module axiom declarations.
        external_module = 'ExternalAuditFixture_' + directory.name.rsplit('_', 1)[-1]
        external_source = directory / (external_module + '.lean')
        external_source.write_text('axiom ExternalImportedAuditProbe.unproved : False\n')
        external_olean = ROOT / '.lake/build/lib/lean' / (external_module + '.olean')
        try:
            run([args.lake, 'env', 'lean', '--root=' + str(directory),
                 '-o', str(external_olean), str(external_source)],
                'negative_external_fixture_compile.txt')
            for name, probe in negative_probes.items():
                fixture = directory / (name + '.lean')
                extra_import = f'import {external_module}\n' if name == 'external_axiom_dependency' else ''
                fixture.write_text(extra_import + audit_source[:match.start()] + probe + '\naudit_paper4\n')
                output, exit_code, seconds = run([args.lake, 'env', 'lean', str(fixture)],
                    f'negative_{name}.txt', expected_failure=True, require_marker='AXIOM_AUDIT_FAILED')
                if name in {'external_axiom_dependency', 'admitted_proof', 'native_decision'}:
                    if 'depends on forbidden axioms' not in output:
                        raise RuntimeError(f'{name} did not reach transitive dependency rejection')
                negatives[name] = {'status': 'correctly_rejected', 'exit_code': exit_code, 'seconds': seconds}
                print(f'PASS: rejected {name}', flush=True)
                record_stage('rejected_' + name)
        finally:
            external_olean.unlink(missing_ok=True)

    summary = {
        'status': 'PASS',
        **RUN_METADATA,
        'scope': 'Partial formalization; full structured reconstruction and complexity theorems not formalized.',
        'verified_at_utc': dt.datetime.now(dt.timezone.utc).isoformat(),
        'lean_version': compiler.strip(),
        'mathlib_commit': mathlib['rev'],
        'installed_mathlib_revision_verified': True,
        'installed_mathlib_tracked_sources_clean': True,
        'mathematical_modules': manifest['module_count'],
        'explicit_theorem_declarations': manifest['explicit_theorem_declarations'],
        'audited_theorem_declarations_including_generated': count,
        'combined_audited_theorem_declarations_including_generated': combined_count,
        'all_explicit_theorems_present_in_both_source_forms': True,
        'audited_safe_declarations': safe_count,
        'combined_audited_safe_declarations': int(re.search(
            r'(?m)^DECLARATION_COUNT=(\d+)', combined).group(1)),
        'unsafe_runtime_artifacts_excluded_from_logical_inventory': unsafe_count,
        'allowed_foundational_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
        'custom_logical_axioms': 0,
        'admitted_proofs': 0,
        'native_decision_proofs': 0,
        'source_hashes_verified': True,
        'build_seconds': build_seconds,
        'combined_check_seconds': combined_seconds,
        'axiom_audit_seconds': audit_seconds,
        'negative_audit_tests': negatives,
        'external_dependency_probe_uses_separately_compiled_import': True,
        'failure_status_regression_seconds': lifecycle_seconds,
        'failure_status_regression_passed': True,
        'total_seconds': round(time.perf_counter() - total_start, 3),
    }
    write_summary(summary)
    print('VERIFICATION_COMPLETE: all build, proof-dependency, and rejection gates passed.', flush=True)


if __name__ == '__main__':
    try:
        main()
    except (Exception, KeyboardInterrupt) as exc:
        if RUN_METADATA is not None:
            write_summary({'status': 'FAIL', **RUN_METADATA,
                'failed_at_utc': dt.datetime.now(dt.timezone.utc).isoformat(),
                'error_type': type(exc).__name__, 'error': str(exc)})
        print(f'VERIFICATION_FAILED: {exc}', file=sys.stderr)
        sys.exit(1)
