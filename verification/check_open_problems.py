#!/usr/bin/env python3
"""The open problems in proofs/open-problems-solved/, one folder for each, and their Lean files.

  python3 -B verification/check_open_problems.py                quick: the files are there, no forbidden word outside comments
  python3 -B verification/check_open_problems.py --lean [DIR]   also runs Lean on each Main.lean and reads the axioms behind the
                                                                named theorems. DIR is a Lean project with Mathlib already
                                                                fetched; without it proofs/lean/ is used. LEAN_JOBS sets how many problems are
                                                                compiled side by side (default: up to 4)

With --lean: --cache DIR remembers every problem that passed, under a fingerprint of its Lean files, the theorems asked, the toolchain,
the Mathlib manifest, the lakefile and this script; a problem whose fingerprint is there is not compiled again. Only a pass is written
down, never an error or a forbidden axiom. --fresh compiles everything even so (and writes the passes anew). --shard I/N takes the
I-th of N parts (1 <= I <= N); a problem stays in the same part as others are added. --pending only prints how many problems of the
part would have to be compiled.

problems.json names the folders and, for each, the theorems that answer the question. Lean is asked for the axioms of just these
theorems at the end of a copy of the file, so the answer does not rest on what the file prints. Allowed are propext,
Classical.choice and Quot.sound. An answer with a written proof only has its text as "main" and no Lean file: Lean is not run for it, and the run says so.
Entries of "theorems" that start with "paper-only:" are remarks on what Lean did not check.

Whether the formal statement says what the authors asked is not checked here: a reader has to
compare the two, and the page of each problem sets them side by side.

Most answers are one file, Main.lean. A longer one is a project of several files: problems.json then names the file with the answer in "main", such as
"TSU/Main.lean", and all files of the folder are compiled, each after those that it imports. Two answers may share their files: the
second then names the folder of the first in "lean_in", and its theorems are asked when the files of that folder are compiled."""
import concurrent.futures
import hashlib
import inspect
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
HOME = ROOT / 'proofs/open-problems-solved'
FORBIDDEN = re.compile(r'\b(sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|trustCompiler|skipKernelTC|implemented_by|extern'
                       r'|unsafe|opaque)\b')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
TIMEOUT = 45 * 60   # seconds for one Lean call
HEAVY = 150_000   # bytes of Lean above which a problem is compiled alone


def strip_comments(src):
    out, i, depth, in_line = [], 0, 0, False
    while i < len(src):
        c, pair = src[i], src[i:i + 2]
        if in_line:
            if c == "\n":
                in_line = False
                out.append(c)
            i += 1
        elif pair == "/-":
            depth += 1
            i += 2
        elif depth and pair == "-/":
            depth -= 1
            i += 2
        elif depth:
            if c == "\n":
                out.append(c)
            i += 1
        elif pair == "--":
            in_line = True
            i += 2
        else:
            out.append(c)
            i += 1
    return "".join(out)


def quick(p):
    d, bad = HOME / p['name'], []
    for g, f in ((d, 'README.md'), (HOME / p.get('lean_in', p['name']), p.get('main', 'Main.lean'))):
        if not (g / f).is_file():
            bad.append('%s: %s is missing' % (p['name'], f))
    if bad:
        return bad
    if written(p):
        if list(d.rglob('*.lean')):   # a Lean file must never be passed over as a written proof
            bad.append('%s: "main" is not a Lean file, but the folder has Lean files' % p['name'])
    else:
        for x in asked_of_lean(p['theorems']):
            if not re.fullmatch(r"[\w'.]+", x):
                bad.append('%s: not the name of a theorem (start a remark with "paper-only:"): %s' % (p['name'], x[:80]))
    if not p['theorems']:
        bad.append('%s: no theorem is named' % p['name'])
    for f in sorted(d.rglob('*.lean')):
        text = strip_comments(f.read_text(encoding='utf-8'))
        for n, line in enumerate(text.splitlines(), 1):
            if FORBIDDEN.search(line):
                bad.append('%s/%s:%d: %s' % (p['name'], f.relative_to(d), n, line.strip()))
    return bad


def written(p):
    """A written proof with no Lean file: "main" then names that text, and there is nothing for Lean to compile."""
    return 'lean_in' not in p and not p.get('main', 'Main.lean').endswith('.lean')


def asked_of_lean(theorems):
    """The entries of "theorems" that are Lean names; those that start with "paper-only:" describe what Lean did not check."""
    return [x for x in theorems if not x.startswith('paper-only:')]


def imports(d, f):
    """The files of the folder that the file f imports."""
    names = [m.replace('.', '/') + '.lean' for m in re.findall(r'^import +([\w.]+)', (d / f).read_text(encoding='utf-8'), re.M)]
    return [g for g in names if (d / g).is_file()]


def declared(f):
    """The full names of the theorems that a file proves, and of the examples that it defines."""
    spaces, names = [], set()
    for line in strip_comments(f.read_text(encoding='utf-8')).split('\n'):
        m = re.match(r'(namespace|section|noncomputable section)\b *(\S*)', line)
        if m:
            spaces.append((m[1], m[2]))
        elif re.match(r'end\b', line) and spaces:
            spaces.pop()
        m = re.match(r'\s*(?:@\[[^\]]*\] *)?(?:protected |noncomputable )*(?:theorem|lemma|def|abbrev|instance) +([^\s:({\[]+)', line)
        if m:
            names.add('.'.join([n for k, n in spaces if k == 'namespace'] + [m[1]]))
    return names


def in_order(d, main):
    """All Lean files of the folder, each after those that it imports."""
    done = []

    def visit(f):
        if f in done:
            return
        for g in imports(d, f):
            visit(g)
        done.append(f)
    visit(main)
    for f in sorted(d.rglob('*.lean')):
        visit(str(f.relative_to(d)))
    return done


def compile_(args, **kw):
    """One Lean call with a time limit: a proof that does not finish fails its own problem, not the whole job."""
    try:
        return subprocess.run(['lake', 'env', 'lean'] + args, capture_output=True, text=True, timeout=TIMEOUT, **kw)
    except subprocess.TimeoutExpired:
        return subprocess.CompletedProcess(args, 124, '', 'no answer within %d minutes' % (TIMEOUT // 60))


def heavy(p):
    """A problem whose Lean sources are large needs many gigabytes of memory, so it is compiled with nothing beside it."""
    return sum(f.stat().st_size for f in (HOME / p['name']).rglob('*.lean')) > HEAVY


def lean(p, project):
    d, main = HOME / p['name'], p.get('main', 'Main.lean')
    ask = '\nset_option pp.fullNames true' + ''.join('\n#print axioms %s' % x for x in p['theorems']) + '\n'   # full names also where the file opens a namespace
    out = ''
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        env = dict(os.environ, LEAN_PATH=str(t))
        last = t / 'Ask.lean'
        files = in_order(d, main)
        single = len(files) == 1
        if single:
            last.write_text((d / files[0]).read_text(encoding='utf-8') + '\n' + ask, encoding='utf-8')
        else:
            print('  %s: %d files' % (p['name'], len(files)), flush=True)
            step = {}   # a file can be compiled as soon as those that it imports are done: two at a time within a step
            for f in files:
                step[f] = 1 + max([step[g] for g in imports(d, f)], default=0)

            def one(f):
                o = (t / f).with_suffix('.olean')
                o.parent.mkdir(parents=True, exist_ok=True)
                return f, compile_(['-R', str(d), '-o', str(o), str(d / f)], cwd=project, env=env)
            for k in range(1, max(step.values()) + 1):
                with concurrent.futures.ThreadPoolExecutor(1 if heavy(p) else 2) as pool:
                    for f, r in pool.map(one, [f for f in files if step[f] == k]):
                        out += r.stdout + r.stderr
                        if r.returncode:
                            return ['%s: Lean stops with an error in %s\n%s' % (p['name'], f, (r.stdout + r.stderr)[-3000:])]
            # each theorem is asked where it is proved; files that do not import each other may use the same names, so each gets a question of its own
            answer, asked = '', set()
            for f in files:
                here = [x for x in p['theorems'] if x in declared(d / f)]
                if not here:
                    continue
                asked.update(here)
                last.write_text('import %s\n\nset_option pp.fullNames true' % '.'.join(q if q.isidentifier() else '«%s»' % q for q in f[:-5].split('/')) + ''.join('\n#print axioms %s' % x for x in here) + '\n', encoding='utf-8')
                r = compile_([str(last)], cwd=project, env=env)
                answer += r.stdout + r.stderr
                if r.returncode:
                    return ['%s: Lean stops with an error at the theorems of %s\n%s' % (p['name'], f, (r.stdout + r.stderr)[-3000:])]
            missing = [x for x in p['theorems'] if x not in asked]
            if missing:
                return ['%s: no file proves %s' % (p['name'], ', '.join(missing))]
        if single:
            r = compile_([str(last)], cwd=project, env=env)
            answer = r.stdout + r.stderr
    out, bad = out + answer, []
    if r.returncode:
        return ['%s: Lean stops with an error\n%s' % (p['name'], answer[-3000:])]
    if 'declaration uses' in out:
        bad.append('%s: Lean warns of an unfinished proof' % p['name'])
    for x in p['theorems']:
        name = re.escape("'%s'" % x)
        # a file may ask the same itself, with short names: then only the last answer is the one to our question
        said = re.findall(name + r'(?: depends on axioms:\s*\[[^\]]*\]| does not depend on any axioms)', answer)
        said = said[-1:] if single else said
        found = [q.split('[', 1)[1].rstrip(']') for q in said if '[' in q]
        none = [q for q in said if '[' not in q]
        used = {a.strip() for q in found for a in q.split(',') if a.strip()}
        if not found and not none:
            bad.append('%s: no answer for %s' % (p['name'], x))
        elif used - ALLOWED:
            bad.append('%s: %s rests on %s' % (p['name'], x, ', '.join(sorted(used - ALLOWED))))
        else:
            print('  %s: %s, axioms: %s' % (p['name'], x, ', '.join(sorted(used)) or 'none'))
    return bad


def fingerprint(p, project):
    """What the result of compiling a problem depends on."""
    h = hashlib.sha256()

    def add(label, data):
        h.update(('%s %d\n' % (label, len(data))).encode('utf-8') + data)
    # the pins of this repository, also when another Lean project is used to compile; that project's own are added below
    for where in (ROOT / 'proofs/lean', project):
        for f in ('lean-toolchain', 'lake-manifest.json', 'lakefile.lean', 'lakefile.toml'):
            if (where / f).is_file():
                add(f, (where / f).read_bytes())
    add('verdict', ''.join([inspect.getsource(f) for f in (compile_, lean, imports, declared, in_order, strip_comments)]
                           + [repr(sorted(ALLOWED)), FORBIDDEN.pattern]).encode('utf-8'))
    add('problem', json.dumps([p['name'], p.get('main', 'Main.lean'), sorted(p['theorems'])]).encode('utf-8'))
    d = HOME / p['name']
    for f in sorted(d.rglob('*.lean')):
        add(str(f.relative_to(d)), f.read_bytes())
    return h.hexdigest()


def option(name):
    return sys.argv[sys.argv.index(name) + 1] if name in sys.argv else None


def run(todo, project):
    """Compiles the problems that have no remembered pass, and returns the faults."""
    cache = pathlib.Path(option('--cache')).resolve() if option('--cache') else None
    shard = option('--shard')
    if shard:
        i, n = (int(x) for x in shard.split('/'))
        if not 1 <= i <= n:
            sys.exit('--shard I/N needs 1 <= I <= N')
        todo = [p for p in todo if int(hashlib.sha256(p['name'].encode('utf-8')).hexdigest(), 16) % n == i - 1]
    mark = {p['name']: cache / fingerprint(p, project) for p in todo} if cache else {}
    pending = [p for p in todo if '--fresh' in sys.argv or not cache or not mark[p['name']].is_file()]
    print('Lean: %d problems to compile, %d reused from earlier passes' % (len(pending), len(todo) - len(pending)), flush=True)
    if '--pending' in sys.argv:
        print('pending=%d' % len(pending))
        return []
    if not pending:
        return []
    if not shutil.which('lake'):
        sys.exit('lake is not installed: see https://github.com/leanprover/elan')
    if not (project / '.lake/packages/mathlib').exists():
        sys.exit('Mathlib is not there yet: run "lake exe cache get" in proofs/lean/')

    keep = option('--on-pass')

    def one(p):
        faults = lean(p, project)
        if cache:
            if faults:
                mark[p['name']].unlink(missing_ok=True)
                print('  %s: FAILED' % p['name'], flush=True)
            else:   # written and handed on at once, so that a run that is cut off keeps what it has proved
                cache.mkdir(parents=True, exist_ok=True)
                mark[p['name']].write_text(p['name'] + '\n', encoding='utf-8')
                if keep and subprocess.run([keep, str(mark[p['name']])]).returncode:
                    print('  %s: passed, but the pass could not be stored; it will be compiled again next time' % p['name'], flush=True)
        return faults
    # one problem at a time takes longer than a CI job may run; each has its own temporary folder, so small ones go side by side
    jobs = int(os.environ.get('LEAN_JOBS') or min(4, os.cpu_count() or 1))
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        bad = [f for faults in pool.map(one, [p for p in pending if not heavy(p)]) for f in faults]
    for p in pending:
        if heavy(p):
            bad += one(p)
    print('Lean: %d compiled, %d reused' % (len(pending), len(todo) - len(pending)))
    return bad


def main():
    problems = json.loads((HOME / 'problems.json').read_text(encoding='utf-8'))
    names = [p['name'] for p in problems]
    bad = [] if len(set(names)) == len(names) else ['a name stands twice in problems.json']
    bad += ['%s is not in problems.json' % d.name for d in sorted(HOME.iterdir()) if d.is_dir() and d.name not in names]
    for p in problems:
        bad += quick(p)
        if 'lean_in' in p and not [q for q in problems if q['name'] == p['lean_in'] and 'lean_in' not in q]:
            bad.append('%s: its Lean files stand in %s, which is not in problems.json' % (p['name'], p['lean_in']))
    print('Open problems: %d; faults: %d' % (len(problems), len(bad)))
    if '--lean' in sys.argv and not bad:
        i = sys.argv.index('--lean') + 1
        project = pathlib.Path(sys.argv[i]).resolve() if i < len(sys.argv) and not sys.argv[i].startswith('--') else ROOT / 'proofs/lean'
        todo = []
        for p in problems:
            if 'lean_in' in p:
                print('  %s: its theorems are asked with the files of %s' % (p['name'], p['lean_in']))
                continue
            if written(p):
                print('  %s: written proof only, NOT checked by Lean' % p['name'])
                continue
            guests = [x for q in problems if q.get('lean_in') == p['name'] for x in q['theorems'] if x not in p['theorems']]
            todo.append(dict(p, theorems=asked_of_lean(p['theorems'] + list(dict.fromkeys(guests)))))
        print('Written proofs only, not checked by Lean: %d' % sum(written(p) for p in problems))
        bad += run(todo, project)
        print('Lean: %s' % ('faults found' if bad else 'all right'))
    for b in bad:
        print('  ' + b)
    return bool(bad)


if __name__ == '__main__':
    sys.exit(main())
