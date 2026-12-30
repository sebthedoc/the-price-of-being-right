#!/usr/bin/env python3
"""The figures of README.md and of the pages of the site, computed from the tree.

  readme_figures.py --check   fail if a figure or a page is out of date (the default)
  readme_figures.py --write   write the figures into the pages
  readme_figures.py --pin     record that the pages written by hand (site_pages.HAND) agree with their sources as they are now
  readme_figures.py --pages   first count the pages of the PDFs with pdfinfo and write pages.json, then as --write

The list of chapters in README.md and on the first page of the site, and the text the site recommends to begin with, come from
the table in monograph/README.md. The state of a chapter there decides: "Written ..." gives a link to the PDF in the folder of
the chapter, anything else gives none. When Chapter 1 is written the site recommends it too. The pages of the chapters, the menu
and the edition at the foot of each page are made by site_pages.py, which this program calls with --check and --write.

A figure stands between <!--n:KEY--> and <!--/n-->. No other program and no hand writes there.
pages.json holds the number of pages of each PDF with its sha256, so that --check needs no PDF program: it fails if a
PDF is no longer the one that was counted. work.json holds the count of runs and tokens; it is made at each release
from the logs of the AI sessions, which are not published. Its
entry "counted" holds the figures of the first paragraph of README.md and of the site, all of one moment: they are frozen there, so a
new record in the ledger does not change them before the next count. Only the standard library is used."""
import datetime, hashlib, html, importlib.util, json, pathlib, re, subprocess, sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_open_problems, site_pages

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent
PAGES = ('README.md', 'OPEN_PROBLEMS_SOLVED.md', 'docs/our-results.html', 'docs/solved-problems.html', 'docs/disagreements.html', 'docs/index.html', 'docs/method.html', 'docs/background.html', 'docs/checked.html', 'docs/open-science.html', 'docs/history.html')
MARK = re.compile(r'<!--n:([a-z0-9_]+)-->(.*?)<!--/n-->', re.S)
WORDS = 'no one two three four five six seven eight nine ten eleven twelve thirteen fourteen fifteen sixteen seventeen eighteen nineteen twenty'.split()
MONTHS = 'January February March April May June July August September October November December'.split()
START, BOOK, SITE_BOOK = 'monograph/introduction/background/how-wrong-can-a-price-be.pdf', 'proofs/the-theory-as-one-book.pdf', 'docs/the-theory-as-one-book.pdf'
CORE, NEW, PARTS = 'proofs/core-text/the-core-text.pdf', 'proofs/new-results/the-new-results.pdf', 'proofs/parts'
GUIDE = 'monograph/QUESTIONS.md'


def word(n):
    return WORDS[n] if n < len(WORDS) else str(n)


def day(iso):
    y, m, d = iso[:10].split('-')
    return '%d %s %s' % (int(d), MONTHS[int(m) - 1], y)


def sha(p):
    return hashlib.sha256((ROOT / p).read_bytes()).hexdigest()


def pdfs():
    """The PDFs that are published: not figures, not what a build leaves beside its source."""
    return sorted(str(p.relative_to(ROOT)) for d in ('monograph', 'proofs', 'findings', 'docs') for p in (ROOT / d).rglob('*.pdf')
                  if p.is_file() and not {'fig', 'build', '.lake'} & set(p.relative_to(ROOT).parts) and not p.with_suffix('.tex').exists())


def reviews():
    """The reviews of published work say so under their title."""
    return [p for p in (ROOT / 'monograph').rglob('main.tex') if r'\large A review of' in p.read_text(encoding='utf-8')]


def count_pages():
    out = {}
    for p in pdfs():
        r = subprocess.run(['pdfinfo', str(ROOT / p)], capture_output=True, text=True, check=True).stdout
        out[p] = {'pages': int(re.search(r'^Pages:\s+(\d+)', r, re.M).group(1)), 'sha256': sha(p)}
    (HERE / 'pages.json').write_text(json.dumps(out, indent=1) + '\n', encoding='utf-8')


def lean():
    """Files, lines and declarations of the modules in the seven libraries of proofs/lean/: the files that `lake build`
    compiles and scan_lean.py reads (core-results/ is in none of them). Comments and blank lines count; lakefile.lean and the three lists of axioms do not."""
    files = [p for p in (ROOT / 'proofs/lean').rglob('*.lean')
             if not {'.lake', 'core-results'} & set(p.parts) and p.name not in ('lakefile.lean', 'AxiomAudit.lean')]
    text = [p.read_bytes() for p in files]
    return len(files), sum(b.count(b'\n') for b in text), \
        sum(len(re.findall(rb'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec)\s+)*(?:theorem|lemma)\s', b, re.M)) for b in text)


def start(rows, pages):
    """The sentence on what to read first."""
    link = lambda p, text: '<a href="%sblob/main/%s">%s</a>' % (site_pages.GITHUB, p, text)
    s = 'read %s (PDF, %d pages)' % (link(START, 'How wrong can a price be?'), pages[START]['pages'])
    first = site_pages.pdf_of(rows[0], pages)
    if first:
        s = 'read the %s (PDF, %d pages), which gives the answers in short, or %s, which gives them at length' % (
            link(first, html.escape(rows[0][1])), pages[first]['pages'], s.removeprefix('read '))
    return s


def checks(items, ledger, claims):
    """The figures of HOW_IT_IS_CHECKED.md: what the records of the ledger say, and the kinds of evidence of the register of the book."""
    rs = [r for v in items.values() for r in v]
    n = lambda test: format(sum(map(bool, map(test, rs))), ',')
    role, model = lambda r: r['by'].get('role', ''), lambda r: r['by']['model'].lower().replace(' ', '-').replace('.', '-')
    claude = lambda r: 'claude' in model(r) or 'opus' in model(r)
    follow = lambda r: re.search(r'no(?:t a)? new reading|no reading of the mathematics', role(r))
    saved = lambda r: "the program's own saved run" in role(r) or 'saved Lean build' in role(r)
    f = {'ck_' + k.replace('-', '_'): n(lambda r: r['verdict'] == k) for k in ('pass', 'pass-with-changes', 'partial', 'fail')}
    f.update({'ck_' + k.replace('-', '_'): n(lambda r: r['kind'] == k) for k in ('proof-read', 'own-derivation', 'program-run', 'lean', 'source-check', 'numbers', 'build')})
    for k in ('proof-read', 'own-derivation', 'program-run', 'lean', 'source-check', 'numbers', 'build'):
        f['ck_bad_' + k.replace('-', '_')] = n(lambda r: r['kind'] == k and r['verdict'] == 'fail')
    f.update({'ck_' + k: n(lambda r: model(r) == 'claude-' + k.replace('_', '-')) for k in ('opus_5_6', 'opus_5_5', 'sonnet_5_6', 'sonnet_5_5')})
    known = ('claude-opus-5-6', 'claude-opus-5-5', 'claude-sonnet-5-6', 'claude-sonnet-5-5')
    f.update(ck_claude_unclear=n(lambda r: claude(r) and model(r) not in known), ck_nomodel=n(lambda r: model(r) == 'not-recorded'),
             ck_others=n(lambda r: not claude(r) and model(r) != 'not-recorded'), ck_follow=n(follow), ck_saved=n(saved), ck_backfilled=n(lambda r: r['backfilled']),
             ck_nomodel_share='%.0f per cent' % (100 * sum(model(r) == 'not-recorded' for r in rs) / len(rs)),
             ck_only_follow=format(sum(ledger.state(v) == 'verified' and all(follow(r) or saved(r) for r in v) for v in items.values()), ','))
    failed = [v for v in items.values() if any(r['verdict'] == 'fail' for r in v)]
    printed = lambda r: any(t.get('sha256') for t in r['targets'])
    f['ck_unmarked'] = n(lambda r: not printed(r))
    f['ck_unmarked_verified'] = format(sum(ledger.state(v) == ledger.NOWHERE and not any(map(printed, ledger.latest(v))) for v in items.values()), ',')
    f['ck_private_verified'] = format(sum(ledger.state(v) == ledger.NOWHERE and any(map(printed, ledger.latest(v))) for v in items.values()), ',')
    last_fail = lambda v: max(r['when'] for r in v if r['verdict'] == 'fail')
    f['ck_failed_follow'] = format(sum(ledger.state(v) == 'verified' and any(r['when'] > last_fail(v) for r in v) and all(map(follow, (r for r in v if r['when'] > last_fail(v)))) for v in failed), ',')
    f['ck_failed_items'] = format(len(failed), ',')
    for key, state in (('verified', 'verified'), ('nowhere', ledger.NOWHERE), ('gone', 'not found in the published text'), ('withdrawn', 'withdrawn')):
        f['ck_failed_' + key] = format(sum(ledger.state(v) == state for v in failed), ',')
    f['ck_failed_rest'] = format(sum(ledger.state(v) not in ('verified', ledger.NOWHERE, 'not found in the published text', 'withdrawn') for v in failed), ',')
    f['ck_state_nowhere'] = format(sum(ledger.state(v) == ledger.NOWHERE for v in items.values()), ',')
    for state in ('changed', 'partial', 'repair', 'failed', 'open', 'withdrawn', 'repaired, not read again', 'repaired, wording only', 'not found in the published text'):
        f['ck_state_' + re.sub(r'\W+', '_', state)] = format(sum(ledger.state(v) == state for v in items.values()), ',')
    for key, kind in (('prose', 'analytic-prose'), ('lean', 'lean-core'), ('interval', 'interval-cert'), ('numeric', 'numeric')):
        f['ck_head_' + key] = str(sum(x['evidence_class'] == kind for x in claims['headlines']))
        f['ck_stat_' + key] = str(sum(x['evidence_class'] == kind for x in claims['statements']))
    return f


def evidence():
    """The figures of the same page on published studies, from the counts that verification/evidence.py makes."""
    p = ROOT / 'monograph/counts.json'
    if not p.exists():
        return {}
    c = json.loads(p.read_text(encoding='utf-8'))
    own, second = c['own_results_by_verdict'], c['second_reading']
    f = {'chapters': c['chapters'], 'different_studies': c['different_studies'], 'own_results': c['own_results'],
         'changed': second['changed'], 'kinder': second['by_direction'].get('kinder', 0), 'read': second['verdicts'],
         'changed_whole': second['whole_results'], 'changed_studies': second['changed'] - second['whole_results'],
         'kinder_whole': second['whole_by_direction'].get('kinder', 0)}
    f.update({'own_' + k: own.get(v, 0) for k, v in (('against', 'speaks against'), ('mixed', 'mixed'), ('cannot', 'cannot tell'),
                                                     ('supports', 'supports'), ('none', 'no study found'), ('nothing', 'nothing to see'))})
    return {'ev_' + k: format(v, ',') for k, v in f.items()}


def counts():
    """Entries of the solved list by kind and the disagreement cases, counted from the rows of the two pages."""
    kinds = re.findall(r'<tr data-kind="([a-z]+)"', (ROOT / 'docs/solved-problems.html').read_text(encoding='utf-8'))
    c = {k: kinds.count(k) for k in ('whole', 'part', 'earlier', 'withdrawn', 'own')}
    cases = len(re.findall(r'<tr id="disagreement-\d+"', (ROOT / 'docs/disagreements.html').read_text(encoding='utf-8')))
    listed = json.loads((ROOT / 'proofs/open-problems-solved/problems.json').read_text(encoding='utf-8'))
    c['written'] = sum(check_open_problems.written(x) and not (x.get('earlier') or x.get('withdrawn') or x.get('own')) for x in listed)
    for p in sorted((ROOT / 'docs').glob('*.html')):
        for x in re.findall(r'\b(\d+) of them have a written proof only', ' '.join(re.findall(r'content="[^"]*"', p.read_text(encoding='utf-8')))):
            if int(x) != c['written']:
                sys.exit('%s: a description says %s have a written proof only, problems.json has %d' % (p.name, x, c['written']))
        for m in re.finditer(r'content="[^"]*"', p.read_text(encoding='utf-8')):
            for x in re.findall(r'\b(\d+) (?:solved open problems|Lean-checked open-problem results)', m.group()):
                if int(x) != c['whole'] + c['part']:
                    sys.exit('%s: a description says %s solved, the list has %d' % (p.name, x, c['whole'] + c['part']))
    return {'solved': c['whole'] + c['part'], 'solved_full': c['whole'], 'solved_part': c['part'], 'solved_written': c['written'], 'earlier': c['earlier'],
            'withdrawn': c['withdrawn'], 'own': c['own'], 'entries': len(kinds), 'cases': cases}


def figures():
    bad = []
    pages = json.loads((HERE / 'pages.json').read_text(encoding='utf-8'))
    now = set(pdfs())
    bad += ['pages.json does not know ' + p for p in sorted(now - set(pages))] + ['pages.json names a missing file: ' + p for p in sorted(set(pages) - now)]
    bad += ['pages.json counted another version of ' + p for p in sorted(now & set(pages)) if sha(p) != pages[p]['sha256']]
    if bad:
        sys.exit('\n'.join(bad))
    n = lambda p: pages[p]['pages']
    cff = (ROOT / 'CITATION.cff').read_text(encoding='utf-8')
    work = json.loads((HERE / 'work.json').read_text(encoding='utf-8'))
    spec = importlib.util.spec_from_file_location('ledger', HERE / 'ledger' / 'ledger.py')
    ledger = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True
    spec.loader.exec_module(ledger)
    items = ledger.grouped()
    files, lines, decls = lean()
    claims = json.loads((ROOT / 'releases/claims/claims_v410.json').read_text(encoding='utf-8'))
    guide = (ROOT / GUIDE).read_text(encoding='utf-8')
    rows = guide[guide.index('| If you ask |'):].split('\n\n')[0].split('\n')[2:]
    f = {
        'edition': re.search(r'^version: "(.*)"', cff, re.M).group(1),
        'date': day(re.search(r'^date-released: "(.*)"', cff, re.M).group(1)),
        'pages_start': n(START),
        'pages_core': n(CORE), 'pages_new': n(NEW), 'pages_book': n(BOOK),
        'book_bytes': format((ROOT / SITE_BOOK).stat().st_size, ','), 'book_sha256': sha(SITE_BOOK),
        'works': word(len(set(re.findall(r'lab@W(\d)@', (ROOT / 'monograph/common/labels.tex').read_text(encoding='utf-8'))))),
        'reviews': word(len(reviews())),
        'guide_questions': len(rows),
        'claims_headline': len(claims['headlines']), 'claims_statement': len(claims['statements']), 'claims_open': len(claims['open_problems']),
        'lean_files': files, 'lean_lines': format(lines, ','), 'lean_declarations': format(decls, ','),
        'ledger_items': format(len(items), ','), 'ledger_records': format(sum(map(len, items.values())), ','),
        'ledger_verified': format(sum(ledger.state(r) == 'verified' for r in items.values()), ','),
        'tokens_before': work['before']['tokens'].removeprefix('about '), 'lean_before': format(work['before']['lean_lines'], ','),
        'hours_before': format(work['before']['agent_hours'], ','),
        'tokens_again': '%.0f per cent' % (100 * work['tokens_by_kind']['cache_read'] / work['tokens']), 'tokens_written': '%.0f million' % (work['tokens_by_kind']['output'] / 1e6),
    }
    c = work.get('counted')
    if c:   # the first paragraph
        at, until = (datetime.datetime.fromisoformat(x) for x in (c['at'], work['until']))
        if not datetime.timedelta(0) <= at - until <= datetime.timedelta(hours=1):
            sys.exit('work.json: "counted" is not of the same moment as the count of runs and tokens; count both again')
        before = float(re.search(r'[\d.]+(?= billion)', work['before']['tokens']).group())
        f.update(tokens_all='%.1f billion' % (before + work['tokens'] / 1e9), count_tokens='%.1f billion' % (before + work['tokens'] / 1e9),
                 count_lean=format(c['lean_lines'], ','), count_verified=format(c['ledger_verified'], ','),
                 count_time='%s at %s UTC' % (day(at.astimezone(datetime.timezone.utc).isoformat()), at.astimezone(datetime.timezone.utc).strftime('%H:%M:%S')))
        if 'agent_hours' in c:
            f['count_hours'] = format(c['agent_hours'], ',')
    rows = site_pages.rows()
    f['chapters'], f['contents'], f['start'] = site_pages.site_rows(rows, pages, 'chapters/'), site_pages.front_table(rows), start(rows, pages)
    f['latest'] = site_pages.latest()
    f.update(checks(items, ledger, claims))
    f.update(evidence())
    f.update(counts())
    for i in range(1, 10):
        f['pages_part%d' % i] = n(str(next((ROOT / PARTS).glob('the-theory-part-%d-*.pdf' % i)).relative_to(ROOT)))
    for k in ('reviews', 'works'):
        f[k + '_cap'] = f[k].capitalize()
    return {k: str(v) for k, v in f.items()}


def main(a):
    if '--pages' in a:
        count_pages()
    f, out, seen = figures(), [], 0
    own = [x for x in site_pages.OWN if (ROOT / x).exists()]   # they carry the marks, and site_pages.py makes their pages
    for page in [x for x in PAGES if x[5:] not in [site_pages.OWN[y][0] for y in own if site_pages.OWN[y][0] not in site_pages.HAND]] + own:
        s = (ROOT / page).read_text(encoding='utf-8')
        if s.count('<!--n:') != len(MARK.findall(s)) or s.count('<!--/n-->') != len(MARK.findall(s)):
            sys.exit(page + ': a mark is not closed')

        def put(m):
            if m.group(1) not in f:
                sys.exit('%s: no figure is called %s' % (page, m.group(1)))
            if m.group(2) != f[m.group(1)]:
                out.append('%s: %s is out of date' % (page, m.group(1)) if '\n' in f[m.group(1)] else
                           '%s: %s is %s and should be %s' % (page, m.group(1), m.group(2), f[m.group(1)]))
            return '<!--n:%s-->%s<!--/n-->' % (m.group(1), f[m.group(1)])
        new = MARK.sub(put, s)
        seen += len(MARK.findall(s))
        if ('--write' in a or '--pages' in a) and new != s:
            (ROOT / page).write_text(new, encoding='utf-8')
    write = '--write' in a or '--pages' in a
    out += site_pages.run(json.loads((HERE / 'pages.json').read_text(encoding='utf-8')), f['edition'], f['date'], write, '--pin' in a)
    print('\n'.join(out + ['%d figures on %d pages, %d %s' % (seen, len(PAGES), len(out), 'written' if '--write' in a or '--pages' in a else 'out of date')]))
    return 1 if out and '--write' not in a and '--pages' not in a else 0


if __name__ == '__main__':
    if '--write' in sys.argv or '--pages' in sys.argv:   # the ledger may know a file that was just written, so the figures are counted once more
        main(sys.argv[1:])
    sys.exit(main(sys.argv[1:]))
