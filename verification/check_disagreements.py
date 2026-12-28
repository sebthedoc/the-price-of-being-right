#!/usr/bin/env python3
"""Compiles the Lean files of proofs/disagreements and reads the axioms behind every theorem they declare.

  check_disagreements.py [FILE.lean ...]     without files, all of proofs/disagreements

LEAN_DIR names a Lean project with Mathlib already built (default proofs/lean). A file fails if Lean stops, if it
contains sorry, admit, native_decide or an axiom, or if a theorem rests on anything but the three standard axioms."""
import os, pathlib, re, sys, tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_open_problems as c

ROOT = pathlib.Path(__file__).resolve().parent.parent
project = pathlib.Path(os.environ.get('LEAN_DIR') or ROOT / 'proofs/lean').resolve()


def check(f):
    source = f.read_text(encoding='utf-8')
    bad = ['line %d: %s' % (n, line.strip()) for n, line in enumerate(c.strip_comments(source).splitlines(), 1) if c.FORBIDDEN.search(line)]
    theorems = {x for x in c.declared(f)}
    if not theorems:
        bad.append('no theorem found')
    with tempfile.TemporaryDirectory() as t:
        copy = pathlib.Path(t) / 'Ask.lean'
        ask = sorted(theorems)
        copy.write_text(source + '\nset_option pp.fullNames true' + ''.join('\n#print axioms _root_.%s' % x for x in ask) + '\n', encoding='utf-8')
        r = c.compile_([str(copy)], cwd=project)
    out = r.stdout + r.stderr
    if r.returncode:
        return bad + ['Lean stops with an error\n' + out[-3000:]]
    answered = len(re.findall(r"(?:depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)", out))
    if answered < len(ask):
        bad.append('%d theorems asked, %d answers' % (len(ask), answered))
    used = {a.strip() for q in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', out) for a in q.split(',') if a.strip()}
    if used - c.ALLOWED or 'declaration uses' in out:
        bad.append('rests on %s' % ', '.join(sorted(used - c.ALLOWED)) if used - c.ALLOWED else 'Lean warns of an unfinished proof')
    if not bad:
        print('%s: %d declarations, axioms: %s' % (f.relative_to(ROOT), len(ask), ', '.join(sorted(used)) or 'none'), flush=True)
    return bad


files = [pathlib.Path(a).resolve() for a in sys.argv[1:]] or sorted((ROOT / 'proofs/disagreements').glob('*/*.lean'))
faults = ['%s: %s' % (f.relative_to(ROOT), b) for f in files for b in check(f)]
print('Disagreement files: %d checked; faults: %d' % (len(files), len(faults)))
for x in faults:
    print('  ' + x)
sys.exit(bool(faults))
