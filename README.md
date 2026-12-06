# Constantine Sorokin — academic website

Source repository for [constantinesorokin.github.io](https://constantinesorokin.github.io/).
The editable website and its generated static export live together here.

## Layout

- `authoring/build_academic_website.py` generates the main pages and hosting metadata.
- `authoring/lean_sources.py` renders the Sources page from the release catalogs.
- `authoring/cv/` contains the editable CV and its compiled PDF.
- `authoring/lean-projects.json` and `authoring/research-packages.json` describe downloadable releases.
- `site/` is the complete public website. Only this directory is deployed.
- `.github/workflows/pages.yml` builds, checks and deploys the website through GitHub Pages.

Python 3.10 or later is sufficient; the website tools use the standard library.
Edit page content in the generator, and edit styles or images in `site/assets/`.
If the CV changes, rebuild its PDF before generating the website.

## Generate, check and preview

From the repository root:

```sh
python3 authoring/build_academic_website.py
python3 authoring/check_site.py
python3 -m http.server 8000 --directory site
```

Open <http://localhost:8000/>. The checker verifies local links and HTML fragments,
rejects links outside the website, and verifies the published release checksums.
It does not request external URLs or rebuild the mathematical proofs.

Commit the authoring changes and regenerated `site/` files together. The root
`.gitignore` includes only the public repository roots; local instructions,
working notes, backups and migration records are not part of this repository.

## Export a Lean release

Use a clean Lean project containing the source files, pinned `lean-toolchain`,
Lake configuration and dependency manifest, licences and validation records:

```sh
python3 authoring/export_lean.py \
  --source /path/to/Lean \
  --slug escalation \
  --release 2026-12-05 \
  --title 'Informational Effects in Conflict Escalation' \
  --paper-url https://arxiv.org/abs/2609.12210
```

The exporter creates `site/lean/<slug>/<release>/source.zip`, a browsable source
index, raw files, a manifest and checksums, and updates `lean-projects.json`.
The ZIP contains a top-level README and the project in `Lean/`. The default
README gives reproduction instructions; `--readme` can instead select a
self-contained UTF-8 file within the source project.

## Export the complete research package

Use the complete manuscript source ZIP and its matching combined paper and
appendix PDF:

```sh
python3 authoring/export_research_package.py \
  --source-zip /path/to/arxiv-source.zip \
  --paper-pdf /path/to/paper-and-appendix.pdf \
  --slug escalation \
  --release 2026-12-05 \
  --title 'Informational Effects in Conflict Escalation' \
  --paper-url https://arxiv.org/abs/2609.12210
```

An optional `--validation-json` supplies a validation record matching both
inputs. Outputs live under `site/research-packages/<slug>/<release>/`, with
metadata in `research-packages.json`. Regenerate and check the website after
adding either kind of release.

Release directories are immutable. Identical exports are idempotent; changed
content requires a new release identifier. Preserve earlier entries and URLs.
A paper-only update can use a new research release while retaining the existing
Lean snapshot; the Sources page labels the two dates separately.
Exporting records source identity and supplied validation; it is not a new
Lean build or proof audit.

Optional project-level `repository_url` and release-level `release_url` fields
in `lean-projects.json` add GitHub source and release links to the Sources page.
The escalation project is maintained in
[conflict-escalation](https://github.com/ConstantineSorokin/conflict-escalation).
These links supplement the website's stable download URLs.

## Deploy with GitHub Pages

Set **Settings → Pages → Build and deployment → Source** to **GitHub Actions**
for this repository. Pushes to `main` and manual `workflow_dispatch` runs build
the pages, run the local checks, upload only `site/`, and deploy the artifact to
the `github-pages` environment. Do not configure branch-root publishing for this
repository layout.

The build job has read-only repository and Pages permissions. The separate
deployment job has `pages: write` and `id-token: write`; the workflow serializes
Pages deployments and does not push generated commits. It follows the official
[GitHub Pages custom-workflow documentation](https://docs.github.com/en/pages/getting-started-with-github-pages/using-custom-workflows-with-github-pages).
