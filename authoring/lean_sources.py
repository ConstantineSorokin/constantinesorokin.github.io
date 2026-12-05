"""Render the website's catalog of versioned Lean source downloads."""
from datetime import date
from html import escape
from urllib.parse import urlsplit


def local_url(value):
    value = str(value)
    parsed = urlsplit(value)
    if parsed.scheme or parsed.netloc or value.startswith('/') or '..' in parsed.path.split('/'):
        raise ValueError(f'Expected a relative website URL: {value}')
    return escape(value, quote=True)


def public_url(value):
    parsed = urlsplit(value)
    if parsed.scheme != 'https' or not parsed.netloc or parsed.username or parsed.password:
        raise ValueError('Repository and release URLs must use public HTTPS URLs')
    return escape(value, quote=True)


def release_label(value):
    try:
        d = date.fromisoformat(value)
        return f'{d.day} {d.strftime("%B %Y")}'
    except ValueError:
        return value


def render(page, catalog, research_catalog=None):
    research_projects = {p['slug']: p for p in (research_catalog or {}).get('projects', [])}
    cards = []
    for project in catalog.get('projects', []):
        releases = sorted(project['releases'], key=lambda r: r['version'], reverse=True)
        if not releases:
            continue
        latest = releases[0]
        title = escape(project['title'])
        slug = escape(project['slug'], quote=True)
        version = escape(release_label(latest['version']))
        archive = local_url(latest['archive'])
        browse = local_url(latest['browse'])
        toolchain = escape(latest['toolchain'])
        paper_url = project['paper_url']
        if urlsplit(paper_url).scheme not in ('https', 'http'):
            raise ValueError('Paper URL must use HTTP or HTTPS')
        paper_url = escape(paper_url, quote=True)
        checksum = escape(latest['sha256'])
        source_count = int(latest['lean_files'])
        build_commands = 'cd Lean\n'
        if latest.get('uses_mathlib', False):
            build_commands += 'lake exe cache get\n'
        build_commands += 'lake build'
        description = escape(project.get('description', 'Lean proofs and supporting definitions accompanying the paper.'))
        research_project = research_projects.get(project['slug'], {})
        research_releases = {r['version']: r for r in research_project.get('releases', [])}
        research_release = research_releases.get(latest['version'])
        research_action = ''
        pdf_link = ''
        research_note = ''
        research_checksum = ''
        repository_links = ''
        if project.get('repository_url'):
            repository_links += f' · <a href="{public_url(project["repository_url"])}">GitHub source</a>'
        if latest.get('release_url'):
            repository_links += f' · <a href="{public_url(latest["release_url"])}">GitHub release</a>'
        if research_release:
            research_action = f'<a class="action primary" href="{local_url(research_release["archive"])}" download>Complete research package (ZIP)</a>'
            pdf_link = f'<a href="{local_url(research_release["paper_pdf"])}">Paper and appendix (PDF)</a> · '
            research_note = '<p>The complete package contains the paper and appendix, manuscript sources, Lean proofs, numerical scripts and figures.</p>'
            research_checksum = f'<p class="small">Research package SHA-256: <code class="checksum">{escape(research_release["sha256"])}</code></p>'
        history = ''
        if len(releases) > 1:
            rows = ''
            for r in releases[1:]:
                full = research_releases.get(r['version'])
                extra = f' · <a href="{local_url(full["archive"])}">Complete research package</a>' if full else ''
                if r.get('release_url'):
                    extra += f' · <a href="{public_url(r["release_url"])}">GitHub release</a>'
                rows += (f'<li>{escape(release_label(r["version"]))}: '
                         f'<a href="{local_url(r["archive"])}">Lean ZIP</a> · '
                         f'<a href="{local_url(r["browse"])}">Browse sources</a>{extra}</li>')
            history = f'<details><summary>Earlier releases</summary><ul>{rows}</ul></details>'
        cards.append(f'''<article class="section narrow" id="{slug}">
<p class="eyebrow">Source release · {version}</p>
<h2>{title}</h2><p>{description}</p>{research_note}
<p class="meta">{source_count} Lean source files · <code>{toolchain}</code></p>
<div class="actions">{research_action}<a class="action" href="{archive}" download>Lean project (ZIP)</a><a class="action" href="{browse}">Browse Lean sources</a></div>
<p class="release-paper-links">{pdf_link}<a href="{paper_url}">Paper on arXiv</a>{repository_links}</p>
<details class="release-details"><summary>Build instructions and verification scope</summary>
<p>The archive includes the source files, pinned dependency manifest, licence and attribution, and the project's validation records. From the unpacked archive, run:</p>
<pre><code>{escape(build_commands)}</code></pre>
<p>Lean's package manager downloads the pinned dependencies on the first run. Follow the included README and keep <code>lake-manifest.json</code> unchanged when reproducing this release.</p>
<p>The validation report identifies the formalised statements and exclusions. A source export preserves that record; it does not constitute a new proof audit.</p>
<p class="small">Lean ZIP SHA-256: <code class="checksum">{checksum}</code></p>{research_checksum}
</details>{history}</article>''')
    content = ''.join(cards) or '<p>No source releases are available yet.</p>'
    page('lean.html', 'Research sources | Constantine Sorokin',
         'Papers, reproducibility files and browsable Lean proof projects accompanying Constantine Sorokin’s research.',
         f'''<div class="page-heading"><p class="eyebrow">Lean &amp; reproducibility</p><h1>Research sources</h1>
<p>Papers, supporting research files and formal proofs. Download a versioned research package or explore its Lean sources.</p></div>{content}''')
