#!/usr/bin/env python3
"""Check local HTML links/fragments, Pages-compatible files, and release hashes.

No network requests are made. Run after build_academic_website.py; the optional
--site argument lets the same checks run on a separate export.
"""
import argparse
import hashlib
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import sys
from urllib.parse import unquote, urlsplit


class Document(HTMLParser):
    def __init__(self, text):
        super().__init__(convert_charrefs=True)
        self.links = []
        self.anchors = set()
        self.feed(text)

    def handle_starttag(self, tag, attrs):
        for key, value in attrs:
            if value is None:
                continue
            if key == 'id' or (tag == 'a' and key == 'name'):
                self.anchors.add(value)
            if key in ('href', 'src', 'poster'):
                self.links.append(value)


def contained(root, path):
    target = path.resolve()
    if not target.is_relative_to(root):
        raise ValueError(f'Path escapes the website: {path}')
    return target


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(site):
    site = site.resolve()
    if not site.is_dir():
        raise ValueError('Website directory does not exist.')
    errors = []
    documents = {}
    for path in site.rglob('*'):
        if path.is_symlink():
            errors.append(f'{path.relative_to(site)}: symbolic link is not a static website file')
        elif path.is_file():
            if path.stat().st_nlink > 1:
                errors.append(f'{path.relative_to(site)}: hard-linked file is not a standalone Pages artifact')
            if path.suffix.lower() in ('.html', '.htm'):
                documents[path] = Document(path.read_text(encoding='utf-8'))
    link_count = 0
    for path, document in documents.items():
        for link in document.links:
            url = urlsplit(link)
            if url.scheme or url.netloc:
                continue
            link_count += 1
            decoded = unquote(url.path)
            try:
                target = contained(site, site / decoded.lstrip('/') if decoded.startswith('/')
                                   else path.parent / decoded if decoded else path)
                if target.is_dir():
                    target = target / 'index.html'
                if not target.is_file():
                    raise ValueError(f'missing target {link!r}')
                fragment = unquote(url.fragment)
                if fragment and target.suffix.lower() in ('.html', '.htm'):
                    if fragment not in documents[target].anchors:
                        raise ValueError(f'missing fragment {link!r}')
            except (ValueError, KeyError) as exc:
                errors.append(f'{path.relative_to(site)}: {exc}')
    hash_count = 0
    for checksums in site.rglob('SHA256SUMS'):
        for line in checksums.read_text(encoding='utf-8').splitlines():
            match = re.fullmatch(r'([0-9a-f]{64})  (.+)', line)
            if not match:
                errors.append(f'{checksums.relative_to(site)}: invalid checksum line')
                continue
            expected, name = match.groups()
            try:
                target = contained(site, checksums.parent / name)
                if sha256(target) != expected:
                    raise ValueError(f'checksum mismatch for {name}')
                hash_count += 1
            except (ValueError, OSError) as exc:
                errors.append(f'{checksums.relative_to(site)}: {exc}')
    # Research packages have a JSON manifest, including the archive and PDF hashes.
    for manifest_path in site.glob('research-packages/*/*/manifest.json'):
        manifest = json.loads(manifest_path.read_text(encoding='utf-8'))
        for label in ('archive', 'paper_pdf', 'online_pdf'):
            if label == 'online_pdf' and label not in manifest and not (manifest_path.parent / 'online.pdf').exists():
                continue
            record = manifest.get(label)
            if not isinstance(record, dict) or 'path' not in record:
                errors.append(f'{manifest_path.relative_to(site)}: missing {label} record')
                continue
            try:
                target = contained(site, manifest_path.parent / record['path'])
                if sha256(target) != record['sha256']:
                    raise ValueError(f'{label} checksum mismatch')
                hash_count += 1
            except (ValueError, OSError, KeyError) as exc:
                errors.append(f'{manifest_path.relative_to(site)}: {exc}')
    if errors:
        raise ValueError('\n'.join(errors))
    return len(documents), link_count, hash_count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--site', type=Path,
                        default=Path(__file__).resolve().parents[1] / 'site')
    args = parser.parse_args()
    try:
        pages, links, checksums = check(args.site)
    except (ValueError, OSError, UnicodeError) as exc:
        print(f'Site validation failed:\n{exc}', file=sys.stderr)
        return 1
    print(f'Validated {pages} HTML pages, {links} local links, and {checksums} release checksums.')
    return 0


if __name__ == '__main__':
    sys.exit(main())
