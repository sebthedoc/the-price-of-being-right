#!/usr/bin/env python3
"""What every page of docs/ shares: the menu, the links in the foot, the edition there, the favicon and the Open Graph tags.

  site_head.py            write them into every page of docs/

site_pages.py applies the same to the pages it makes, so that a new edition does not take them out. Only the standard library is used."""
import html, pathlib, re

ROOT = pathlib.Path(__file__).resolve().parent.parent
DOCS = ROOT / 'docs'
SITE = 'https://sebthedoc.github.io/the-price-of-being-right/'
# the menu: two rows, every page listed; the first is what was found, the second is about the project
ROWS = ((('index.html', 'Overview'), ('our-results.html', 'Results'), ('solved-problems.html', 'Open problems solved'),
         ('disagreements.html', 'Disagreements'), ('chapters/index.html', 'The monograph'), ('test-it.html', 'Empirical tests'),
         ('open-questions.html', 'Open questions')),
        (('open-science.html', 'Open science'), ('swarm.html', 'Swarm'), ('checked.html', 'How it is checked'), ('history.html', 'Releases'),
         ('take-part.html', 'Take part'), ('about.html', 'About'), ('funding.html', 'Funding')))
MORE = (('test-it.html', 'Empirical tests'), ('open-questions.html', 'Open questions'), ('swarm.html', 'Swarm'), ('open-science.html', 'Open science'),
        ('history.html', 'Releases'), ('take-part.html', 'Take part'), ('funding.html', 'Funding and competing interests'))
ICON = ("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 32 32'%3E%3Crect width='32' height='32' rx='6' fill='%231b365d'/%3E"
        "%3Ctext x='16' y='22' font-family='Georgia,serif' font-size='18' text-anchor='middle' fill='white'%3EP%3C/text%3E%3C/svg%3E")
NAV = re.compile(r'(<nav class="nav" aria-label="Main navigation">)(.*?)(\n?[ \t]*</nav>)', re.S)
FOOTER = re.compile(r'(<footer class="site-footer">)(.*?)(</footer>)', re.S)
EDITION = re.compile(r'Edition v\d+\.\d+, \d+ [A-Z][a-z]+ \d{4}\.')


def menu_rows(here, up=''):
    """What stands inside the menu of a page: here is the item to mark, up the way back to docs/."""
    return ''.join('\n        <div class="nav-row%s">%s\n        </div>' % (' nav-row-quiet' if n else '', ''.join(
        '\n          <a %shref="%s%s">%s</a>' % ('class="active" aria-current="page" ' if to == here else '', up, to, text) for to, text in row))
        for n, row in enumerate(ROWS))


def apply(name, s, edition=None):
    """The page docs/NAME with what every page shares. edition: the line "Edition vX.Y, D Month YYYY." for its foot."""
    up = '../' * name.count('/')

    def nav(m):
        active = re.search(r'class="active"(?: aria-current="page")? href="(?:\.\./)*([^"]+)"', m[2])
        here = active[1] if active else name
        if name.startswith('chapters/'):
            here = 'chapters/index.html'
        elif name.startswith('results/'):
            here = 'our-results.html'
        return m[1] + menu_rows(here, up) + m[3]
    s = NAV.sub(nav, s)

    def foot(m):
        body = re.sub(r'\s*<p class="footer-more">.*?</p>', '', m[2], flags=re.S)
        body = re.sub(r'\s*<a href="(?:\.\./)*funding\.html">Funding and competing interests</a>\.', '', body)
        if edition:
            body = EDITION.sub(edition, body)
        more = '\n    <p class="footer-more">%s</p>' % ' &middot; '.join('<a href="%s%s">%s</a>' % (up, to, text) for to, text in MORE)
        return m[1] + more + body + m[3]
    s = FOOTER.sub(foot, s)

    title = re.search(r'<title>(.*?)</title>', s, re.S)
    add = []
    if 'rel="icon"' not in s:
        add.append('<link rel="icon" type="image/svg+xml" href="%s">' % ICON)
    if title and 'property="og:title"' not in s:
        tells = re.search(r'<meta name="description" content="([^"]*)"', s)
        quote = lambda t: html.escape(html.unescape(t.strip()), quote=True)
        text = tells[1] if tells else 'An open research project on why market prices can stay wrong, with Lean 4 machine-checked proofs.'
        url = SITE + ('' if name == 'index.html' else name)
        add += ['<meta property="og:%s" content="%s">' % (k, quote(v)) for k, v in
                (('title', title[1].split(' | ')[0]), ('description', text), ('type', 'website'), ('url', url))]
    if add:
        s = s.replace('</title>', '</title>' + ''.join('\n  ' + x for x in add), 1)
    return s


if __name__ == '__main__':
    version = re.search(r'<!--n:edition-->(.*?)<!--/n-->, <!--n:date-->(.*?)<!--/n-->', (DOCS / 'index.html').read_text(encoding='utf-8'))
    line, n = 'Edition %s, %s.' % version.groups(), 0
    for p in sorted(DOCS.rglob('*.html')):
        s = p.read_text(encoding='utf-8')
        new = apply(p.relative_to(DOCS).as_posix(), s, line)
        if new != s:
            p.write_text(new, encoding='utf-8')
            n += 1
    print('%d pages written, %s' % (n, line))
