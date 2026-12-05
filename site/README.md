# Constantine Sorokin — academic website

The generated static export of the academic website. It can be served directly; the repository's Python authoring tools regenerate its pages before deployment.

## Pages

- `index.html`: introduction, contact details and recent papers.
- `research.html`: working papers, publications and research in progress.
- `teaching.html`: courses and supervision.
- `cv.html`: academic background and CV download.
- `lean.html`: versioned research packages, Lean projects and source browsers.
- `assets/Constantine-Sorokin-CV.pdf`: public CV.
- `assets/style.css`: shared appearance and mobile layout.

The local authoring generator produces these HTML files. Update its source content and regenerate pages to preserve changes; styles and images are maintained separately. Lean release directories are immutable source snapshots. The main pages share navigation and a footer. Keep the homepage and research page descriptions consistent when changing a paper.

## Publish

The repository contains `authoring/` and this `site/` directory. Choose **GitHub Actions** as the publishing source in **Settings → Pages**. The `.github/workflows/pages.yml` workflow runs the Python generator and local link/checksum checks, uploads only `site/`, and deploys it on pushes to `main` or a manual workflow run. The site address is https://constantinesorokin.github.io/ .

For local generation and preview, run these commands from the repository root:

```sh
python3 authoring/build_academic_website.py
python3 authoring/check_site.py
python3 -m http.server 8000 --directory site
```

The repository README documents release exports and maintenance. Existing release directories and download URLs remain immutable.

## Content

Paper links point to arXiv and journal DOI pages. Working papers are separate from publications; journal submission statuses are omitted. This repository is for public website material only.
