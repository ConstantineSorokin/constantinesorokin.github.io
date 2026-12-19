"""Render independently versioned research packages and Lean source downloads."""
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
        day, marker, version = value.partition('-v')
        if marker and not version.isdecimal():
            return value
        d = date.fromisoformat(day)
        suffix = f' · revision {version}' if marker else ''
        return f'{d.day} {d.strftime("%B %Y")}{suffix}'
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
        directory = project.get('package_lean_directory', 'Lean')
        build_commands = f'cd {directory}\n'
        if latest.get('uses_mathlib', False):
            build_commands += 'lake exe cache get\n'
        build_commands += 'lake build'
        instructions = 'From the unpacked archive, run:'
        if directory != 'Lean':
            instructions = ('Run these commands from the unpacked research package. '
                            'For the Lean-only ZIP, use <code>cd Lean</code> on the first line.')
        description = escape(project.get('description', 'Lean proofs and supporting definitions accompanying the paper.'))
        research_project = research_projects.get(project['slug'], {})
        research_releases = {r['version']: r for r in research_project.get('releases', [])}
        research_release = max(research_releases.values(), key=lambda r: r['version'], default=None)
        heading = 'Lean source release'
        heading_version = version
        if research_release:
            heading = 'Research package'
            heading_version = escape(release_label(research_release['version']))
        research_action = ''
        pdf_link = ''
        research_note = ''
        research_checksum = ''
        repository_links = ''
        if project.get('repository_url'):
            repository_links += f' · <a href="{public_url(project["repository_url"])}">GitHub source</a>'
        release_url = research_release.get('release_url') if research_release else latest.get('release_url')
        if not release_url and (not research_release or research_release['version'] == latest['version']):
            release_url = latest.get('release_url')
        if release_url:
            repository_links += f' · <a href="{public_url(release_url)}">GitHub release</a>'
        if research_release:
            research_action = f'<a class="action primary" href="{local_url(research_release["archive"])}" download>Complete research package (ZIP)</a>'
            paper_pdf = local_url(research_release['paper_pdf'])
            if research_release.get('online_pdf'):
                online_pdf = local_url(research_release['online_pdf'])
                pdf_link = (f'<a href="{paper_pdf}">Paper (PDF)</a> · '
                            f'<a href="{online_pdf}">Online appendix (PDF)</a> · ')
            else:
                pdf_link = f'<a href="{paper_pdf}">Paper and appendix (PDF)</a> · '
            research_note = '<p>The complete package contains the paper and appendix, manuscript sources, Lean proofs, numerical scripts and figures.</p>'
            research_checksum = f'<p class="small">Research package SHA-256: <code class="checksum">{escape(research_release["sha256"])}</code></p>'
            if 'package_description' in project:
                research_note = f'<p>{escape(project["package_description"])}</p>'
        history = ''
        lean_releases = {r['version']: r for r in releases}
        versions = sorted(set(lean_releases) | set(research_releases), reverse=True)
        rows = ''
        for release_version in versions:
            lean = lean_releases.get(release_version)
            full = research_releases.get(release_version)
            # Retain any date with an artifact not already featured above.
            if (not lean or lean is latest) and (not full or full is research_release):
                continue
            links = []
            if lean:
                links += [f'<a href="{local_url(lean["archive"])}">Lean ZIP</a>',
                          f'<a href="{local_url(lean["browse"])}">Browse sources</a>']
            if full:
                links.append(f'<a href="{local_url(full["archive"])}">Complete research package</a>')
            release_url = (full or {}).get('release_url') or (lean or {}).get('release_url')
            if release_url:
                links.append(f'<a href="{public_url(release_url)}">GitHub release</a>')
            rows += f'<li>{escape(release_label(release_version))}: {" · ".join(links)}</li>'
        if rows:
            history = f'<details><summary>Earlier releases</summary><ul>{rows}</ul></details>'
        earlier = project.get('earlier_arxiv')
        reference = (f'<a href="{public_url(earlier)}">Earlier version on arXiv</a>' if earlier
                     else f'<a href="{paper_url}">Paper on arXiv</a>')
        cards.append(f'''<article class="section narrow" id="{slug}">
<p class="eyebrow">{heading} · {heading_version}</p>
<h2>{title}</h2><p>{description}</p>{research_note}
<p class="meta">Lean snapshot · {version} · {source_count} Lean source files · <code>{toolchain}</code></p>
<div class="actions">{research_action}<a class="action" href="{archive}" download>Lean project (ZIP)</a><a class="action" href="{browse}">Browse Lean sources</a></div>
<p class="release-paper-links">{pdf_link}{reference}{repository_links}</p>
<details class="release-details"><summary>Build instructions and verification scope</summary>
<p>The archive includes the source files, pinned dependency manifest, licence and attribution, and the project's validation records. {instructions}</p>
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
