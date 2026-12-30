#!/usr/bin/env python3
"""The pages of the chapters on the web site, and the menu and the edition on every page of it.

  docs/chapters/index.html      from monograph/README.md
  docs/chapters/CHAPTER.html    from monograph/CHAPTER/README.md; the page of Chapter 13 also shows the pages of its parts

  docs/take-part.html           from CONTRIBUTING.md
  docs/checked.html and others  from HOW_IT_IS_CHECKED.md and the other files in OWN, as soon as these files are there

The text has one home, the README. Nobody writes in docs/chapters/ by hand. readme_figures.py calls this program:
with --write it writes the pages, with --check it fails if one of them is behind.

Of Markdown it knows what these files use: headings, paragraphs, lists with "- " or with "1. ", tables, links, *emphasis*, **strong**,
`code`, commands between two lines of ```, and formulas between dollar signs ($V=2k$, or by themselves between two lines of $$), which
tex_mathml.py turns into MathML. At anything else it stops and names the line, so that nothing comes out wrong unseen.
The page of a written chapter has nine parts in a fixed order (PARTS; the third is the box, which this program makes: how settled
the answer is, the PDF and its pages). A README without "## The short answer" is still shown in the older
form. In the new form the program also checks that the list of parts has the numbers and titles of chapter.tex, that the last change
names the edition of chapter.tex, and that each doi stands in the sources.bib of the chapter.
Every page of a chapter begins with a line that says which version it is: the edition of "text last changed in vX.Y" in chapter.tex and
the time of its release. verification/chapter_versions.json keeps the fingerprint of the sections with that edition: if the sections
change and the line in chapter.tex does not, the program stops.
A chapter whose state does not begin with "Written" gets no link to a PDF in its own folder. Only the standard library is used."""
import hashlib, html, json, os.path, pathlib, re, sys

import release_times, site_head, tex_mathml

ROOT = pathlib.Path(__file__).resolve().parent.parent
DOCS, CONTENTS = ROOT / 'docs', 'monograph/README.md'
GITHUB, SITE = 'https://github.com/sebthedoc/the-price-of-being-right/', 'https://sebthedoc.github.io/the-price-of-being-right/'
MENU = (('index.html', 'Overview'), ('chapters/index.html', 'The monograph'), ('open-questions.html', 'Open questions'), ('checked.html', 'How it is checked'),
        ('open-science.html', 'Open science'), ('history.html', 'Releases'), ('take-part.html', 'Take part'), ('about.html', 'About'))
UNDER = {'method.html': 'checked.html', 'results-lean.html': 'checked.html', 'finding-5-verification.html': 'checked.html'}   # the other old pages have no mark in the menu; background.html lists them
REPO = '<a class="repo" href="%s">View on GitHub</a>' % GITHUB.rstrip('/')
NAV = re.compile(r'(?:<a class="repo"[^>]*>[^<]*</a>\s*)?<nav class="nav" aria-label="Main navigation">.*?</nav>', re.S)
EDITION = re.compile(r'Edition v\d+\.\d+, \d+ [A-Z][a-z]+ \d{4}\.')
ROW = re.compile(r'^\| (\d+) \| \[(.+?)\]\((.+?)/\) \| (.+?) \| (.+?) \| (.+?) \| (.+?) \|$', re.M)
UNKNOWN = re.compile(r'\$|<|\\|!\[|^\s*(?:~~~|>|\d+\) |[*+] |---+$|===+$)|^\s+\S')
REPEATED = ('This is a part of Chapter 13,', 'This part is not yet written as one text.', 'To correct or extend this part,')   # said once, by the page of the chapter


def read(p):
    return (ROOT / p).read_text(encoding='utf-8')


SCALE = ('Mostly settled', 'Partly settled', 'Disputed', 'Little studied', 'Open')   # the only words for how settled an answer is
SETTLED = 'Consensus in existing literature'
# A page of docs/ with a text of its own in the repository, one line for each: file, page, title, what it tells, and its place in the menu
# (its name there, and the item that it follows; None if it has none). The page and its item in the menu come when the file is there.
OWN = {
    'RESULTS.md': ('our-results.html', 'Results', 'What this project has found, each result with its conditions, its proof and what was known before.', ('Results', 'index.html')),
    'OPEN_PROBLEMS_SOLVED.md': ('solved-problems.html', 'Open problems solved', 'Problems that others called open in print, solved here, most of them checked by Lean: the exact words, the theorem, and what was known before.', ('Open problems solved', 'our-results.html')),
    'HOW_IT_IS_CHECKED.md': ('checked.html', 'How it is checked', 'How a result goes from a question to an edition, who reads it, what a machine checks, and what is not checked.', None),
    'HOW_THE_SWARM_WORKS.md': ('swarm.html', 'How the swarm works', 'What an AI agent of this project is, how many of them work together, and how a text becomes a published edition.', ('Swarm', 'checked.html')),
    'monograph/EVIDENCE.md': ('evidence.html', 'Held against published studies', 'What others have measured, held against each result: for, against, and what cannot tell.', None)}
for file, (to, _, _, place) in OWN.items():
    if place and (ROOT / file).exists():
        at = [x for x, _ in MENU].index(place[1]) + 1
        MENU = MENU[:at] + ((to, place[0]),) + MENU[at:]
# Pages of OWN that are now designed by hand and can no longer be made from their source. The program does not write their
# text; verification/hand_pages.json keeps the fingerprint of each source, and the check fails when a source has changed
# since somebody last brought the page up to date (readme_figures.py --pin records that).
HAND = {'our-results.html': 'RESULTS.md', 'solved-problems.html': 'OPEN_PROBLEMS_SOLVED.md', 'swarm.html': 'HOW_THE_SWARM_WORKS.md',
        'take-part.html': 'CONTRIBUTING.md'}
PINS = ROOT / 'verification/hand_pages.json'
INTRO = ROOT / 'verification/chapters_index_intro.html'
MATH = re.compile(r'(?<![\w$\\])\$(?![\s$])([^$\n]+?)(?<!\s)\$(?![\w$])')   # as GitHub finds a formula in a line
DISPLAY = re.compile(r'^\$\$\n([^$]+?)\n\$\$$', re.M)                       # and one that stands by itself: $$, the formula, $$, each on a line of its own
FENCE = re.compile(r'^```\w*\n(.*?)\n```$', re.M | re.S)
ADDS = {}   # what we add, by chapter, from the contents page


def rows():
    """(number, title, folder, what it tells, how settled the answer is, state of the text) of each chapter, from the contents page.

    The contents page has what we add in a column of its own (ADDS). The line "How settled is the answer?" on the page of a chapter
    is that of the contents page, and may go on with "Ours: ..."; it is given here in full."""
    r = []
    for number, title, folder, tells, adds, settled, state in ROW.findall(read(CONTENTS)):
        line = re.search('^%s: (.+)$' % SETTLED, read('monograph/%s/README.md' % folder), re.M)
        if not line or line[1] != settled and not line[1].startswith(settled + ' Ours: '):
            sys.exit('monograph/%s/README.md: how settled the answer is, is not said as in %s' % (folder, CONTENTS))
        if not re.match(r'\*(%s)\.\* [A-Z]' % '|'.join(SCALE), settled):
            sys.exit('%s, chapter %s: how settled the answer is begins with one of these words: %s' % (CONTENTS, number, ', '.join(SCALE)))
        ADDS[folder] = adds
        r.append((number, title, folder, tells, line[1], state))
    if [int(x[0]) for x in r] != list(range(1, 15)):
        sys.exit(CONTENTS + ': the table does not have the chapters 1 to 14, one in each line')
    return r


def scale():
    """What the words of SCALE mean: the sentence and the list under the table of contents, whose home is the contents page."""
    b = blocks(CONTENTS)
    at = [i for i, x in enumerate(b) if x.startswith(SETTLED + ' says ')]
    if len(at) != 1 or tuple(re.findall(r'^- \*(.+?):\* .+\.$', b[at[0] + 1], re.M)) != SCALE or b[at[0] + 1].count('\n') != len(SCALE) - 1:
        sys.exit('%s: under the table stands the sentence "How settled the answer is says ..." and a list of these words: %s' % (CONTENTS, ', '.join(SCALE)))
    return b[at[0]], b[at[0] + 1]


def linked(settled, base, to):
    """How settled the answer is, with its word leading to what the word means."""
    return re.sub(r'^<em>(.+?)\.</em>', r'<a href="%s#settled"><em>\1.</em></a>' % to, inline(settled, base))


def written(state):
    return state.startswith('Written')


def short(state):
    return 'Being rewritten.' if state.startswith('Being rewritten') else state


def pdf_of(row, pages):
    """The PDF of a written chapter: exactly one in its folder. None for the others."""
    number, _, folder, _, _, state = row
    if not written(state):
        return None
    found = [p for p in pages if str(pathlib.PurePosixPath(p).parent) == 'monograph/' + folder]
    if len(found) != 1:
        sys.exit('%s: chapter %s is called written, and monograph/%s/ has %d PDFs and not one' % (CONTENTS, number, folder, len(found)))
    return found[0]


def address(target, base):
    """Where a link of a README in the folder base leads, seen from docs/chapters/."""
    if re.match(r'(https?|mailto):', target):
        return target
    if target.startswith('#'):
        return target
    path, _, part = target.partition('#')
    p = os.path.normpath(os.path.join(base, path))
    if p.startswith('..') or not (ROOT / p).exists():
        sys.exit('%s/README.md: the link %s leads nowhere' % (base, target))
    if p == 'CONTRIBUTING.md':
        return '../take-part.html' + ('#' + part if part else '')
    if p in OWN:
        return '../' + OWN[p][0] + ('#' + part if part else '')
    if p in ('monograph', CONTENTS):
        return 'index.html'
    m = re.fullmatch(r'monograph/([\w-]+)(?:/README\.md)?', p)
    if m and (ROOT / p).is_dir() | p.endswith('README.md') and m[1] in FOLDERS:
        return m[1] + '.html'
    m = re.fullmatch(r'monograph/markets/([\w-]+)(?:/README\.md)?', p)
    if m and m[1] != 'background' and (ROOT / 'monograph/markets' / m[1] / 'README.md').exists():
        return 'markets.html#' + m[1]
    return GITHUB + ('tree' if (ROOT / p).is_dir() else 'blob') + '/main/' + p + ('#' + part if part else '')


def formula(tex, base, display=False):
    try:
        return tex_mathml.mathml(tex, display)
    except tex_mathml.Unknown as e:
        sys.exit('A formula in a text of %s: %s' % ('the front folder' if base == '.' else base, e))


def inline(text, base):
    def code(m):
        name = m[1]
        c = '<code>%s</code>' % html.escape(name, quote=False)
        there = re.fullmatch(r'[\w./-]+', name) and (ROOT / base / name).exists()
        return keep('<a href="%s">%s</a>' % (address(name, base), c) if there else c)
    kept = []

    def keep(s):
        kept.append(s)
        return '\0%d\0' % (len(kept) - 1)
    text = re.sub(r'`([^`]+)`', code, text)
    text = MATH.sub(lambda m: keep(formula(m[1], base)), text)
    text = html.escape(text, quote=False)
    text = re.sub(r'\]\(([^)\s]+)\)', lambda m: '](' + keep(html.escape(address(html.unescape(m[1]), base))) + ')', text)
    text = re.sub(r'\*\*([^*]+)\*\*', r'<strong>\1</strong>', text)
    text = re.sub(r'\*([^*]+)\*', r'<em>\1</em>', text)
    text = re.sub(r'\[([^\[\]]+)\]\((\0\d+\0)\)', r'<a href="\2">\1</a>', text)
    if re.search(r'[*`\[\]]', text):
        sys.exit('%s/README.md: a mark is left over in: %s' % (base, text[:120]))
    while '\0' in text:
        text = re.sub(r'\0(\d+)\0', lambda m: kept[int(m[1])], text)
    return text


def table(lines, base):
    cells = [[c.strip() for c in l.strip().strip('|').split('|')] for l in lines]
    if len(cells) < 3 or not all(re.fullmatch(r':?-+:?', c) for c in cells[1]) or len({len(c) for c in cells}) != 1:
        sys.exit('%s/README.md: a table that is not even: %s' % (base, lines[0]))
    put = lambda tag, row: '<tr>%s</tr>' % ''.join('<%s>%s</%s>' % (tag, inline(c, base), tag) for c in row)
    return '<div class="table-wrap"><table class="stack">\n<thead>%s</thead>\n<tbody>\n%s\n</tbody>\n</table></div>' % (put('th', cells[0]), '\n'.join(put('td', c) for c in cells[2:]))


def blocks(path):
    """The blocks of a file, parted by empty lines; commands between two lines of ``` are one block."""
    kept = []

    def put(m):
        kept.append(m[0])
        return '\1%d\1' % (len(kept) - 1) + '\n' * m[0].count('\n')
    text = DISPLAY.sub(put, FENCE.sub(put, re.sub(r'<!--/?n[^>]*-->', '', read(path))))   # without the marks of readme_figures.py; their figures stay
    for n, line in enumerate(text.split('\n'), 1):
        if '```' in line or UNKNOWN.search(MATH.sub('x', re.sub(r'`[^`]+`', '', line))):   # what stands in `code` is shown as it is
            sys.exit('%s, line %d: verification/site_pages.py does not know how to show this on the site: %s' % (path, n, line[:80]))
    text = re.sub('(\1\\d+\1)', r'\n\n\1\n\n', text).strip()
    return [kept[int(b.strip('\1'))] if b.startswith('\1') else b for b in re.split(r'\n\s*\n', text)]


def show(block, base, down=0):
    m = FENCE.fullmatch(block)
    if m:
        return '<pre><code>%s</code></pre>' % html.escape(m[1], quote=False)
    m = DISPLAY.fullmatch(block)
    if m:
        return '<div class="formula">%s</div>' % formula(m[1], base, True)
    lines = block.split('\n')
    m = re.fullmatch(r'(#+) (.+)', lines[0])
    if m and len(lines) == 1:
        return '<h%d>%s</h%d>' % (len(m[1]) + down, inline(m[2], base), len(m[1]) + down)
    if lines[0].startswith('|'):
        return table(lines, base)
    if all(l.startswith('- ') for l in lines):
        return '<ul>\n%s\n</ul>' % '\n'.join('<li>%s</li>' % inline(l[2:], base) for l in lines)
    if all(re.match(r'\d+\. ', l) for l in lines):
        if [int(l.split('.')[0]) for l in lines] != list(range(1, len(lines) + 1)):
            sys.exit('%s/README.md: a numbered list does not go 1, 2, 3: %s' % (base, lines[0][:80]))
        return '<ol>\n%s\n</ol>' % '\n'.join('<li>%s</li>' % inline(l.split('. ', 1)[1], base) for l in lines)
    if any(l.startswith(('#', '|', '- ')) or re.match(r'\d+\. ', l) for l in lines):
        sys.exit('%s/README.md: an empty line is missing near: %s' % (base, lines[0][:80]))
    return '<p>%s</p>' % inline(' '.join(lines), base)


def menu(page):
    """The menu as seen from docs/PAGE."""
    here = page if page in dict(MENU) else 'chapters/index.html' if page.startswith('chapters/') else UNDER.get(page)
    up = '../' if page.startswith('chapters/') else ''
    return REPO + '\n      <nav class="nav" aria-label="Main navigation">\n%s\n      </nav>' % '\n'.join(
        '        <a %shref="%s">%s</a>' % ('class="active" ' if to == here else '', up + to, name) for to, name in MENU)


def take_part(edition):
    """docs/take-part.html, from CONTRIBUTING.md: each way and each ready task in a block of its own, with an address."""
    out, way = [], False
    for x in blocks('CONTRIBUTING.md'):
        h = re.match(r'(##+) (.+)', x)
        if h and way:
            out.append('</div>')
            way = False
        s = show(x, '.')
        if h:
            s = s.replace('>', ' id="%s">' % re.sub(r'[^a-z0-9]+', '-', h[2].lower()).strip('-'), 1)
            if h[1] == '###':
                out.append('<div class="way">')
                way = True
        out.append(s)
    body = '\n'.join(out + ['</div>'] * way)
    # address() speaks from docs/chapters/, and this page stands one step higher
    body = re.sub(r'href="(?!https?:|mailto:)', 'href="chapters/', body)
    s = page('', 'How to take part', 'Discussions, issues, pull requests, e-mail, ready tasks for your own agents, and computing time.', body, edition)
    s = s.replace('"../', '"').replace('from the README of the same subject under monograph/. Change the README, not this file.', 'from CONTRIBUTING.md. Change that file, not this one.')
    return NAV.sub(lambda m: menu('take-part.html'), s)


def labelled(table):
    """A phone does not show the headings of a table: with three columns or more, each cell after the first says what it is."""
    heads = re.findall(r'<th>(.*?)</th>', table[0])
    if len(heads) < 3:
        return table[0]
    return re.sub(r'<tr>(<td>.*?)</tr>', lambda r: '<tr>%s</tr>' % ''.join(
        '<td>%s%s</td>' % ('<span class="phone-label">%s: </span>' % heads[i] if i else '', c) for i, c in enumerate(re.findall(r'<td>(.*?)</td>', r[1]))), table[0])


def folded(out):
    """The parts "Chapter N" of a long page are closed until somebody opens them. The heading stays in sight, so that its address works."""
    done, inside = [], False
    for x in out:
        if x.startswith('<h2 '):
            if inside:
                done.append('</details>')
            inside = re.match(r'<h2 id="chapter-\d+-', x) is not None or x.startswith('<h2 id="problem-') and sum(y.startswith('<h2 id="problem-') for y in out) > 3
            if inside:
                x = '<details class="chapter">\n<summary>%s</summary>' % x
        done.append(x)
    return done + ['</details>'] * inside


def own_page(source, edition):
    """A page of docs/ from a file of its own (OWN). A heading has the address that GitHub gives it, so that [text](#heading) works in both."""
    name, title, tells, _ = OWN[source]
    out, seen = [], set()
    for x in blocks(source):
        s, h = show(x, os.path.dirname(source) or '.'), re.fullmatch(r'##+ (.+)', x)
        if h:
            if '$' in x:
                sys.exit('%s: a formula in a heading has no fixed address: %s' % (source, x))
            at = re.sub(r'[^\w\- ]', '', re.sub(r'\]\([^)]*\)', '', h[1]).lower()).replace(' ', '-')
            if at in seen:
                sys.exit('%s: two headings have the same address: %s' % (source, h[1]))
            seen.add(at)
            s = s.replace('>', ' id="%s">' % at, 1)
        out.append(s)
    body = re.sub(r'<table class="stack">.*?</table>', labelled, '\n'.join(folded(out)), flags=re.S)
    lost = [x for x in re.findall(r'href="#([^"]+)"', body) if x not in seen]
    if lost:
        sys.exit('%s: no heading has this address: #%s' % (source, lost[0]))
    body = re.sub(r'href="(?!https?:|mailto:|#)', 'href="chapters/', body)   # address() speaks from docs/chapters/
    body = body.replace('href="chapters/../', 'href="')
    s = page('', title, tells, body, edition).replace('"../', '"')
    s = s.replace('from the README of the same subject under monograph/. Change the README, not this file.', 'from %s. Change that file, not this one.' % source)
    return NAV.sub(lambda m: menu(name), s)


def page(name, title, tells, body, edition):
    return '''<!DOCTYPE html>
<html lang="en">
<!-- Made by verification/site_pages.py from the README of the same subject under monograph/. Change the README, not this file. -->
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>%s | The Price of Being Right</title>
  <meta name="description" content="%s">
  <link rel="stylesheet" href="../style.css">
</head>
<body>
  <header class="site-header">
    <div class="header-inner">
      <a class="brand" href="../index.html">The Price of Being Right</a>
      %s
    </div>
  </header>

  <main>
%s
  </main>

  <footer class="site-footer">
    <p>Sebastian Sonntag, Tampere University. %s Text CC BY 4.0; code Apache 2.0.
    No independent human referee has examined the results.</p>
  </footer>
</body>
</html>
''' % (html.escape(title), html.escape(tells), menu('chapters/' + name), body, edition)


def chapter(i, all_rows, pages, edition):
    row = all_rows[i]
    number, title, folder, tells, settled, state = row
    base, pdf = 'monograph/' + folder, pdf_of(row, pages)
    b = blocks(base + '/README.md')
    if b[0] != '# %s. %s' % (number, title) or b[2] != SETTLED + ': ' + settled or b[3] != 'Text: ' + state:
        sys.exit('%s/README.md: it does not begin with the title, the question, how settled the answer is and the state of the text, as they stand in %s' % (base, CONTENTS))
    full = '## The short answer' in b
    if full:
        if not pdf:
            sys.exit(base + '/README.md: the page in nine parts is for a written chapter')
        new_form(b, base, number)
    out = ['<p class="breadcrumb"><a href="index.html">The monograph</a>, Chapter %s of %d</p>' % (number, len(all_rows)),
           show(b[0], base), '<p class="lead">%s</p>' % inline(b[1], base), stamp(row, full, edition),
           '<div class="callout">%s%s</div>' % ('<p><a href="%sblob/main/%s">Read the chapter (PDF, %d pages)</a></p>' % (GITHUB, pdf, pages[pdf]['pages']) if pdf else '',
                                               '<p>%s %s</p>%s' % (SETTLED, linked(settled, base, 'index.html'), '' if pdf else '<p>Text: %s</p>' % inline(short(state), base)))]
    if full:
        box = out.pop()
        at = b.index('## ' + PARTS[2])   # the box stands after the short answer
        out += [show(x, base) for x in b[4:at]] + [box]
        b = b[:4] + b[at:]
    own = re.compile(r'\]\([^)/]+\.pdf\)')
    out += [show(x, base) for x in b[4:] if pdf or not own.search(x)]
    if folder == 'markets':
        last = out.pop()   # how to take part stays at the end
        parts = list(dict.fromkeys(re.findall(r'\]\(([\w-]+)/\)', read(base + '/README.md'))))
        there = {p.parent.name for p in (ROOT / base).glob('*/README.md')}
        if set(parts) != there:
            sys.exit('%s/README.md: its table and the folders beside it do not name the same parts: %s' % (base, ', '.join(sorted(set(parts) ^ there))))
        out.append('<h2 id="one-by-one">One by one</h2>')
        for p in parts:
            sub = base + '/' + p
            c = blocks(sub + '/README.md')
            out.append(show(c[0], sub, 2).replace('<h3>', '<h3 id="%s">' % p, 1))
            # a part that is only a list of what to read needs no heading above the list
            out += [show(x, sub, 2) for x in c[1:] if not x.startswith(REPEATED) and x != '## What to read today']
        out.append(last)
    if full:
        out[out.index('<h2>What changed last</h2>')] = '<h2 id="what-changed-last">What changed last</h2>'
    out.append('<p class="small-note">This page shows <a href="%stree/main/%s">the page of the chapter in the repository</a>.</p>' % (GITHUB, base))
    turn = lambda r, word, cls: '<a class="%s" href="%s.html"><span>%s</span> %s. %s</a>' % (cls, r[2], word, r[0], html.escape(r[1], quote=False))
    out.append('<nav class="turn" aria-label="Previous and next chapter">\n%s\n</nav>' % '\n'.join(
        ([turn(all_rows[i - 1], 'Previous', 'back')] if i else []) + ([turn(all_rows[i + 1], 'Next', 'on')] if i + 1 < len(all_rows) else [])))
    return page(folder + '.html', '%s. %s' % (number, title), tells, '\n'.join(out), edition)


def contents(all_rows, pages, edition):
    out = []
    for x in blocks(CONTENTS):
        if ROW.search(x):
            out.append('<div class="table-wrap"><table class="stack chapters adds">\n<thead><tr><th></th><th>Chapter</th><th>What it tells</th><th>What we add</th><th>%s</th></tr></thead>\n<tbody>%s</tbody>\n</table></div>' % (SETTLED, contents_rows(all_rows, pages)))
        elif x == scale()[0]:
            out.append(show(x, 'monograph').replace('<p>', '<p id="settled">', 1))
        else:
            out.append(show(x, 'monograph'))
    if INTRO.exists():   # paragraphs that only the page has, after its heading
        out.insert(1, INTRO.read_text(encoding='utf-8').rstrip('\n'))
    return page('index.html', 'The monograph', 'What drives market prices towards the right value, and why they can still stay wrong for a long time: one text in fourteen chapters.', '\n'.join(out), edition)


def contents_rows(all_rows, pages):
    """The rows of the list on docs/chapters/index.html: with what we add, and the PDF or the state under the title."""
    out = []
    for r in all_rows:
        pdf = pdf_of(r, pages)
        text = '<a href="%sblob/main/%s">PDF</a>, %d pages' % (GITHUB, pdf, pages[pdf]['pages']) if pdf else html.escape(short(r[5]), quote=False)
        adds = '' if ADDS[r[2]] == 'In preparation.' else '<span class="phone-label">What we add: </span>' + inline(ADDS[r[2]], 'monograph')
        out.append('<tr><td class="num">%s</td><td><a href="%s.html">%s</a><span class="text-state">%s</span></td><td>%s</td><td>%s</td><td>%s</td></tr>' % (
            r[0], r[2], html.escape(r[1], quote=False), text, html.escape(r[3], quote=False), adds or 'In preparation.', '<span class="phone-label">%s: </span>' % SETTLED + linked(r[4].split(' Ours: ')[0], 'monograph', '')))
    return '\n' + '\n'.join(out) + '\n'


def site_rows(all_rows, pages, to):
    """The rows of the list of chapters. to: the way from the page to docs/chapters/."""
    out = []
    for r in all_rows:
        pdf, t = pdf_of(r, pages), [html.escape(r[1], quote=False), html.escape(r[3], quote=False), inline(r[4], 'monograph')]
        out.append('<tr><td class="num">%s</td><td><a href="%s%s.html">%s</a></td><td>%s</td><td>%s</td><td>%s</td></tr>' % (
            r[0], to, r[2], *t, '<a href="%sblob/main/%s">PDF</a>, %d pages' % (GITHUB, pdf, pages[pdf]['pages']) if pdf else html.escape(short(r[5]), quote=False)))
    return '\n' + '\n'.join(out) + '\n'


def front_table(all_rows):
    """The table of contents in README.md of the repository."""
    word = lambda s: 'written' if written(s) else 'being rewritten' if s.startswith('Being rewritten') else 'in preparation'
    return '\n\n| | Chapter | What it tells | %s | Text |\n|---:|---|---|---|---|\n' % SETTLED + ''.join(
        '| %s | [%s](%schapters/%s.html) | %s | %s | %s |\n' % (n, title, SITE, folder, tells, re.match(r'\*(.+?)\.\*', settled)[1], word(state)) for n, title, folder, tells, settled, state in all_rows) + '\n%s\n\n%s\n\n' % scale()


PARTS = ['The question', 'The short answer', 'What research has found', 'What we bring', 'What is open', 'What is in the chapter', 'What changed last', 'Background texts']
EVIDENCE = 'What the evidence says'   # may stand after "What we bring"


def changed(base):
    """(edition, date) in which the text of the chapter last changed: the edition from chapter.tex, its date from the change log."""
    v = re.search(r'text last changed in (v\d+\.\d+)', read(base + '/chapter.tex'))
    d = v and re.search(r'^## %s, (\d+ [A-Z][a-z]+ \d{4})\b' % re.escape(v[1]), read('releases/CHANGELOG.md'), re.M)
    if not d:
        sys.exit(base + '/chapter.tex: no "text last changed in vX.Y" with an edition that stands in releases/CHANGELOG.md')
    return v[1], d[1]


VERSIONS = ROOT / 'verification/chapter_versions.json'


def versions(all_rows, edition):
    """What verification/chapter_versions.json should hold: for each written chapter its edition and the fingerprint of its sections."""
    old = json.loads(VERSIONS.read_text(encoding='utf-8')) if VERSIONS.exists() else {}
    new = {}
    for number, _, folder, _, _, state in all_rows:
        if written(state):
            base = 'monograph/' + folder
            h = hashlib.sha256()
            for f in sorted((ROOT / base / 'sections').glob('*.tex')):
                h.update(f.name.encode() + b'\0' + f.read_bytes() + b'\0')
            new[folder] = {'edition': changed(base)[0], 'sections': h.hexdigest()}
            was = old.get(folder)
            if was and was['sections'] != new[folder]['sections'] and was['edition'] == new[folder]['edition'] != edition:
                sys.exit('%s/chapter.tex: the text has changed since %s, and the line "text last changed in" still says %s' % (base, was['edition'], was['edition']))
    return json.dumps(new, indent=1, sort_keys=True) + '\n'


def when(version, date):
    """The moment at which the edition was released, in UTC, or its date alone as long as it has no release."""
    t = release_times.stored().get(version)
    return release_times.words(t) if t else date


def stamp(row, full, edition):
    """The line under the question: which version this is, and that the work goes on."""
    base, state = 'monograph/' + row[2], row[5]
    goes_on = 'This chapter is work in progress and is updated as the work goes on.'
    if written(state):
        text = 'Version of %s (edition %s). %s <a href="%s">What changed last</a>' % (when(*changed(base)), changed(base)[0], goes_on, '#what-changed-last' if full else '../history.html')
    else:
        v, d = re.fullmatch(r'Edition (\S+), (.+)\.', edition).groups()
        text = 'Page of %s (edition %s). The chapter is %s, and this page is updated as the work goes on. <a href="../history.html">What changed last</a>' % (
            when(v, d), v, 'being rewritten' if state.startswith('Being rewritten') else 'not yet written as one text')
    return '<p class="small-note version">%s</p>' % text


def outline(base, number):
    """The parts of the text as (number, title, kind). A group of subsections has the numbers of its first and its last one."""
    out, sec, sub, tex, before = [], 0, 0, read(base + '/chapter.tex'), None
    while tex != before:   # a part may take in another part
        before, tex = tex, re.sub(r'^\s*\\input\{(sections/[^}]+?)(?:\.tex)?\}', lambda m: read('%s/%s.tex' % (base, m[1])), tex, flags=re.M)
    group = None
    for kind, title in re.findall(r'^\\(section|subsection|group)\{(.+?)\}(?:\\label\{[^}]*\})?\s*$', tex, re.M):
        title = re.sub(r'\\emph\{([^}]*)\}', r'\1', title).replace('`', "'")
        if kind == 'section':
            sec, sub, group = sec + 1, 0, None
            out.append(['%s.%d' % (number, sec), title, kind])
        elif kind == 'group':
            group = [None, title, kind]
            out.append(group)
        else:
            sub += 1
            n = '%s.%d.%d' % (number, sec, sub)
            out.append([n, title, kind])
            if group:
                group[0] = n if group[0] is None else group[0].split(' to ')[0] + ' to ' + n
    return out


def new_form(b, base, number):
    """Stop unless the README has the parts in their order, and says of the text what the text says of itself."""
    heads = [x[3:] for x in b if x.startswith('## ')]
    if heads not in (PARTS, PARTS[:4] + [EVIDENCE] + PARTS[4:]):
        sys.exit('%s/README.md: its headings are not, in this order: %s' % (base, '; '.join(PARTS)))
    part = lambda name: b[b.index('## ' + name) + 1]
    if not part('What changed last').startswith('Edition %s, %s. ' % changed(base)):
        sys.exit('%s/README.md: "What changed last" does not begin with "Edition %s, %s."' % ((base,) + changed(base)))
    tex = outline(base, number)
    names = ['%s %s' % (n, t) for n, t, _ in tex]
    listed = [l.strip('| ').split(' | ')[0] for l in part('What is in the chapter').split('\n')[2:]]
    wrong = [x for x in listed if x not in names]
    if wrong:
        sys.exit('%s/README.md: the text has no part with this number and title: %s' % (base, '; '.join(wrong)))
    if [x for x in names if x in listed] != listed:
        sys.exit(base + '/README.md: the parts of the chapter do not stand in the order of the text')
    for n, t, kind in tex:   # a section is there itself, or something in it is
        if kind == 'section' and not any(x.split(' ')[0] == n or x.startswith(n + '.') for x in listed):
            sys.exit('%s/README.md: "What is in the chapter" leaves out %s %s' % (base, n, t))
    plain = '\n'.join(b[:b.index('## ' + PARTS[2])])
    if '$' in plain:
        sys.exit('%s/README.md: no formula before "%s"; the question and the short answer are for everybody' % (base, PARTS[2]))
    bib = read(base + '/sources.bib')
    for doi in re.findall(r'\]\(https://doi\.org/([^)\s]+)\)', '\n'.join(b)):
        if '{%s}' % doi.replace('%28', '(').replace('%29', ')') not in bib:
            sys.exit('%s/README.md: this doi is not in sources.bib of the chapter: %s' % (base, doi))


FOLDERS = {r[2] for r in rows()}


def brief(text):
    """A paragraph of the change log as HTML: `code`, **strong**, *emphasis*, links to pages of docs/ (../docs/PAGE) and to the web."""
    kept = []

    def keep(s):
        kept.append(s)
        return '\0%d\0' % (len(kept) - 1)
    text = re.sub(r'`([^`]+)`', lambda m: keep('<code>%s</code>' % html.escape(m[1], quote=False)), text)
    text = html.escape(text, quote=False)
    text = re.sub(r'\]\((?:\.\./docs/|(?=https?:))([^)\s]+)\)', lambda m: '](' + keep(m[1]) + ')', text)
    text = re.sub(r'\*\*([^*]+)\*\*', r'<strong>\1</strong>', text)
    text = re.sub(r'(?<!\w)\*([^*\n]+)\*(?!\w)', r'<em>\1</em>', text)
    text = re.sub(r'\[([^\[\]]+)\]\((\0\d+\0)\)', r'<a href="\2">\1</a>', text)
    text = re.sub(r'\[([^\[\]]+)\]\([^)\s]*\)', r'\1', text)   # any other link: its words only
    while '\0' in text:
        text = re.sub(r'\0(\d+)\0', lambda m: kept[int(m[1])], text)
    return text


def latest(n=3):
    """The newest editions for the front page: the time of the release and the first paragraph of each in the change log."""
    log, times, out = read('releases/CHANGELOG.md'), release_times.stored(), []
    for part in re.split(r'^## (?=v\d)', log, flags=re.M)[1:n + 1]:
        head, _, rest = part.partition('\n')
        version, _, date = head.partition(', ')
        first = rest.strip().split('\n')[0]
        if not first.startswith('Edition ') or not date:
            sys.exit('releases/CHANGELOG.md: %s has no date, or does not begin with a paragraph "Edition ..."' % version)
        time = release_times.words(times[version]) if version in times else date
        out.append('<li><span class="time">%s</span> %s</li>' % (time, brief(first)))
    return '\n' + '\n'.join(out) + '\n'


def pins(write):
    """Compare the sources of the pages written by hand with what was recorded, or record them. Returns what was behind."""
    now = {page: hashlib.sha256(read(source).encode()).hexdigest() for page, source in HAND.items()}
    if write:
        PINS.write_text(json.dumps(now, indent=1, sort_keys=True) + '\n', encoding='utf-8')
    was = json.loads(PINS.read_text(encoding='utf-8')) if PINS.exists() else {}
    return ['docs/%s is written by hand and %s has changed: bring the page up to date, then readme_figures.py --pin' % (page, HAND[page])
            for page in HAND if was.get(page) != now[page]]


def run(pages, edition, date, write, pin=False):
    """Compare the site with the repository, or write it. Returns what was behind."""
    if '$' in read(CONTENTS):
        sys.exit(CONTENTS + ': formulas belong on the pages of the chapters')
    all_rows, line = rows(), 'Edition %s, %s.' % (edition, date)
    want = {'chapters/index.html': contents(all_rows, pages, line)}
    if 'take-part.html' not in HAND:
        want['take-part.html'] = take_part(line)
    want.update({OWN[x][0]: own_page(x, line) for x in OWN if (ROOT / x).exists() and OWN[x][0] not in HAND})
    for i, r in enumerate(all_rows):
        want['chapters/%s.html' % r[2]] = chapter(i, all_rows, pages, line)
    heads = {path: new for path, _, new in release_times.headings()}
    for p in sorted(DOCS.glob('*.html')):
        s = p.read_text(encoding='utf-8')
        s = heads.get('docs/' + p.name, s)
        if p.name != '404.html' and p.name not in want:
            if len(NAV.findall(s)) != 1:
                sys.exit('docs/%s: the menu is not there once' % p.name)
            want[p.name] = EDITION.sub(line, NAV.sub(lambda m: menu(p.name), s))
    want = {name: site_head.apply(name, s, line) for name, s in want.items()}
    behind = pins(pin)
    now = versions(all_rows, edition)
    if not VERSIONS.exists() or VERSIONS.read_text(encoding='utf-8') != now:
        behind.append('verification/chapter_versions.json is behind the chapters')
        if write:
            VERSIONS.write_text(now, encoding='utf-8')
    for path, now, new in release_times.headings():   # the times of the releases in the change log; those of docs/history.html are in want
        if now != new and not path.startswith('docs/'):
            behind.append(path + ': a heading does not have the time of the release')
            if write:
                (ROOT / path).write_text(new, encoding='utf-8')
    for name, s in want.items():
        p = DOCS / name
        if not p.exists() or p.read_text(encoding='utf-8') != s:
            behind.append('docs/%s is behind the repository' % name)
            if write:
                p.parent.mkdir(exist_ok=True)
                p.write_text(s, encoding='utf-8')
    extra = sorted(p.name for p in (DOCS / 'chapters').glob('*.html') if 'chapters/' + p.name not in want)
    if extra:
        sys.exit('docs/chapters/ has pages without a chapter: %s. Leave a page there that leads on, outside this folder, or take them out by hand.' % ', '.join(extra))
    return behind
