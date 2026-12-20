from pathlib import Path
from html import escape as e
import json, shutil
from lean_sources import local_url, render as render_lean_sources
project=Path(__file__).resolve().parents[1]
site=project/'site'
catalog_path=project/'authoring/lean-projects.json'
lean_catalog=json.loads(catalog_path.read_text()) if catalog_path.exists() else {'projects':[]}
research_catalog_path=project/'authoring/research-packages.json'
research_catalog=json.loads(research_catalog_path.read_text()) if research_catalog_path.exists() else {'projects':[]}
latest_research={p['slug']: max(p['releases'],key=lambda r:r['version'])
                 for p in research_catalog['projects'] if p.get('releases')}
lean_slugs={p['slug'] for p in lean_catalog['projects'] if p.get('releases')}
base='https://constantinesorokin.github.io/'
nav=[('index.html','Home'),('research.html','Research'),('teaching.html','Teaching'),('lean.html','Sources'),('cv.html','CV')]
def page(path,title,description,body):
 links=''.join(f'<a href="{f}"'+(' aria-current="page"' if f==path else '')+f'>{label}</a>' for f,label in nav)
 canonical=base+('' if path=='index.html' else path)
 schema=json.dumps({'@context':'https://schema.org','@type':'Person','name':'Constantine Sorokin','url':base,'jobTitle':'Lecturer in Economics','affiliation':{'@type':'CollegeOrUniversity','name':'University of Glasgow'},'sameAs':['https://www.gla.ac.uk/schools/business/staff/constantinesorokin/','https://orcid.org/0000-0001-5228-5843']})
 html=f'''<!doctype html>
<html lang="en-GB"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>{e(title)}</title><meta name="description" content="{e(description)}"><meta name="theme-color" content="#234f78">
<link rel="canonical" href="{canonical}"><link rel="icon" href="assets/favicon.svg" type="image/svg+xml"><link rel="stylesheet" href="assets/style.css">
<meta property="og:title" content="{e(title)}"><meta property="og:description" content="{e(description)}"><meta property="og:type" content="website"><meta property="og:url" content="{canonical}">
<script type="application/ld+json">{schema}</script></head><body>
<a class="skip" href="#main">Skip to content</a>
<header><div class="wrap header-inner"><a class="brand" href="index.html">Constantine Sorokin</a><nav aria-label="Main navigation">{links}</nav></div></header>
<main id="main"><div class="wrap">{body}</div></main>
<footer><div class="wrap footer-inner"><div>Constantine Sorokin · University of Glasgow</div><div><a href="mailto:constantine.sorokin@gmail.com">Email</a> &nbsp;·&nbsp; <a href="https://orcid.org/0000-0001-5228-5843">ORCID</a> &nbsp;·&nbsp; <a href="https://www.gla.ac.uk/schools/business/staff/constantinesorokin/">University profile</a></div></div></footer>
</body></html>'''
 (site/path).write_text(html)
papers=[
 {'id':'contests','title':'Suppression and Empowerment in Contests','coauthors':'Alexander Matros','arxiv':'2605.26639','description':'How does a leader’s effort change a challenger’s ability to compete? We distinguish suppressive and empowering contests and show why uncertainty and information disclosure can have opposite effects in the two settings.','detail':'A tractable contest model gives closed-form mixed equilibria and an affine Bayesian equilibrium under independent, identically distributed private information. The sign of strategic feedback determines whether an effort-maximising designer prefers to withhold or disclose information.'},
 {'id':'crime','title':'Strategic Fairness in Criminal Networks','coauthors':'Alexander Nesterov and Alexei Savvateev','arxiv':'2608.13327','description':'Why would a criminal organisation pay fairly if no member values fairness? The links that make a key player productive also raise her earnings. If an associate is cheaper to deter, sharing proceeds can protect her and make the whole network harder to stop.','detail':'Compensating members for expected sanctions gives them a reason to exaggerate their losses. We study obviously strategy-proof recruitment procedures, in which each member can decide without predicting the others’ replies. In a linear-quadratic network, offering each member her Shapley share maximises the cost of total deterrence. Whatever the authority saves by choosing a cheaper first target it must spend on those who remain.'},
 {'id':'escalation','title':'Informational Effects in Conflict Escalation','coauthors':'Eyal Winter','arxiv':'2609.12210','description':'Can better information help resolve a conflict? In a symmetric war of attrition, better private information about each side’s own stakes increases the probability of peaceful resolution.','detail':'We distinguish improvements in information from increases in the stakes of a conflict. Higher stakes encourage persistence and can make both sides worse off. The effect of a one-sided information improvement also depends on whether the starting point is symmetric.'}
]
def paper(p,details=False):
 release=latest_research.get(p['id'],{})
 pdf_url=local_url(release['paper_pdf']) if release else f"https://arxiv.org/pdf/{p['arxiv']}"
 earlier=next((x.get('earlier_arxiv') for x in lean_catalog['projects'] if x['slug']==p['id']),None)
 arxiv_url=e(earlier,quote=True) if earlier else f"https://arxiv.org/abs/{p['arxiv']}"
 title_url=pdf_url if earlier else arxiv_url
 arxiv_link=f'<a href="{arxiv_url}">{"Earlier version on arXiv" if earlier else "arXiv"}</a>'
 pdf_links=f'<a href="{pdf_url}" aria-label="PDF: {e(p["title"])}">Paper (PDF)</a>'
 if release.get('online_pdf'):
  pdf_links+=f'<a href="{local_url(release["online_pdf"])}" aria-label="Online appendix for {e(p["title"])}">Online appendix (PDF)</a>'
 lean_link=f'<a href="lean.html#{e(p["id"], quote=True)}">Sources &amp; Lean proofs</a>' if p['id'] in lean_slugs else ''
 paper_links=pdf_links+lean_link+arxiv_link if earlier else arxiv_link+pdf_links+lean_link
 detail=f'<details><summary>More about this paper</summary><p>{e(p["detail"])}</p></details>' if details else ''
 return f'''<article class="paper" id="{p['id']}"><h3><a href="{title_url}">{e(p['title'])}</a></h3><p class="meta">With {e(p['coauthors'])} · Working paper, 2026</p><p>{e(p['description'])}</p><div class="paper-links">{paper_links}</div>{detail}</article>'''
publications=[
 ('Optimal Information Disclosure in Classic Auctions','Dirk Bergemann, Tibor Heumann, Stephen Morris and Eyal Winter','American Economic Review: Insights','2022','4(3), 371–388','https://doi.org/10.1257/aeri.20210504'),
 ('Vote-motivated candidates','Alexei Zakharov','Journal of Economic Theory','2018','176, 232–254','https://doi.org/10.1016/j.jet.2018.03.010'),
 ('Evaluating underlying inflation measures for Russia','Elena Deryugina, Alexey Ponomarenko and Andrey Sinyakov','Macroeconomics and Finance in Emerging Market Economies','2018','11(2), 124–145','https://doi.org/10.1080/17520843.2017.1301511'),
 ('Policy convergence in a two-candidate probabilistic voting model','Alexei Zakharov','Social Choice and Welfare','2014','43, 429–446','https://doi.org/10.1007/s00355-013-0786-3')
]
def publication(p):
 title,coauthors,journal,year,pages,url=p
 return f'<article class="publication"><h3><a href="{url}">{e(title)}</a></h3><p class="meta">With {e(coauthors)}</p><p><em>{e(journal)}</em>, {year}, {e(pages)}.</p></article>'
page('index.html','Constantine Sorokin | Game Theory & Information Economics','Constantine Sorokin is a Lecturer in Economics at the University of Glasgow. Research in game theory, information economics, contests and mechanism design.',f'''
<section class="hero" aria-labelledby="intro-title"><div><p class="eyebrow">Game theory &amp; information economics</p><h1 id="intro-title">Constantine Sorokin</h1><div class="intro"><p>I am a Lecturer in Economics at the University of Glasgow’s Adam Smith Business School.</p><p>My research examines how information and incentives shape strategic behaviour. I work on information design, contests, conflict and collective decision-making.</p></div><div class="actions"><a class="action primary" href="research.html">Explore my research</a><a class="action" href="assets/Constantine-Sorokin-CV.pdf">Download CV (PDF)</a></div></div><aside class="identity" aria-label="Portrait and contact information"><img class="portrait" src="assets/constantine-sorokin.jpg" width="654" height="819" alt="Constantine Sorokin"><div class="contact"><p class="label">Contact</p><p><a href="mailto:constantine.sorokin@gmail.com">constantine.sorokin<wbr>@gmail.com</a></p><p><a href="https://www.gla.ac.uk/schools/business/staff/constantinesorokin/">University profile</a><br><a href="https://orcid.org/0000-0001-5228-5843">ORCID</a></p></div></aside></section>
<section class="section" aria-labelledby="recent"><div class="section-heading"><h2 id="recent">Recent working papers</h2><a href="research.html">All research</a></div>{''.join(paper(p) for p in papers)}</section>
<section class="section narrow" aria-labelledby="about"><h2 id="about">About</h2><p>I joined Glasgow in 2019, following academic appointments at the Higher School of Economics and research positions at the New Economic School. I hold a PhD in Applied Mathematics from Lomonosov Moscow State University.</p><p>I have extensive teaching experience at undergraduate and postgraduate levels, primarily in game theory, operations research and mathematical economics. I also supervise doctoral research in microeconomic theory and related areas.</p><p><a href="cv.html">Academic background</a> &nbsp;·&nbsp; <a href="teaching.html">Teaching and supervision</a></p></section>
''')
page('research.html','Research | Constantine Sorokin','Working papers and publications by Constantine Sorokin on information economics, game theory, contests, conflict and collective decision-making.',f'''
<div class="page-heading"><p class="eyebrow">Research</p><h1>Information, incentives<br>and strategic behaviour</h1><p>My work uses game theory to study how information and institutional rules affect competition, cooperation and collective outcomes.</p><nav class="jump-links" aria-label="Research sections"><a href="#working-papers">Working papers</a><a href="#publications">Publications</a><a href="#in-progress">In progress</a></nav></div>
<section class="section" id="working-papers"><h2>Working papers</h2>{''.join(paper(p,True) for p in papers)}</section>
<section class="section narrow" id="publications"><h2>Selected publications</h2>{''.join(publication(p) for p in publications)}<p class="small">A full publication list is available in my <a href="assets/Constantine-Sorokin-CV.pdf">CV (PDF)</a>.</p></section>
<section class="section" id="in-progress"><h2>Research in progress</h2><div class="directions"><article><h3>Adverse selection in teams</h3><p>Information, incentives and the organisation of work in teams, with Eyal Winter.</p></article><article><h3>War and social networks</h3><p>Research with Sara Herdon and Anna Bogomolnaia on the disruption of social ties around the Russia–Ukraine war.</p></article></div></section>
''')
page('teaching.html','Teaching | Constantine Sorokin','Extensive undergraduate and postgraduate teaching experience in game theory, operations research and mathematical economics.','''
<div class="page-heading"><p class="eyebrow">Teaching &amp; supervision</p><h1>Teaching experience</h1><p>I have extensive experience teaching at undergraduate and postgraduate levels, primarily in game theory, operations research and mathematical economics. My teaching emphasises understanding assumptions, explaining reasoning and applying models to economic decisions.</p></div>
<section class="section narrow" aria-labelledby="glasgow"><h2 id="glasgow">University of Glasgow</h2><p>Since joining Glasgow in 2019, I have taught across undergraduate and postgraduate programmes. My teaching has included:</p>
<ul><li>Mathematics for Economists and mathematical methods, including advanced postgraduate courses</li><li>Introductory Economics</li><li>Contract theory and auction theory</li><li>Economics of Business: Contracts and Governance</li><li>Markets and Competition Policy</li></ul>
<p>In spring 2027, I will teach a redesigned course in Economics of Information and Corporate Governance.</p>
</section>
<section class="section narrow" aria-labelledby="earlier"><h2 id="earlier">Earlier teaching</h2><p>At the Higher School of Economics and, as a visiting lecturer, Perm State University, I taught game theory, advanced game theory, decision theory, mechanism design, social choice, and optimisation and decision-making. This included teaching in English to students in economics, computer science and finance.</p><p>I also led problem sessions accompanying lectures by Eric Maskin, Shmuel Zamir, Claude d’Aspremont and Eyal Winter.</p></section>
<section class="section narrow" aria-labelledby="approach"><h2 id="approach">Teaching and assessment</h2><p>I use assessment to develop students’ ability to explain mathematical reasoning and apply economic theory. In postgraduate mathematical methods, I introduced individual video presentations in which students explain a theorem’s intuition, assumptions, proof and applications.</p><p>My redesigned information economics and corporate governance course uses in-person simulations to connect strategic decision-making with the analysis of economic models.</p>
</section>
<section class="section narrow" aria-labelledby="supervision"><h2 id="supervision">Doctoral supervision</h2><h3>Sara Herdon</h3><p>PhD supervision from autumn 2026, jointly with Anna Bogomolnaia. Research on social networks, informational spillovers and segregation.</p><h3>Tiannan Zhang</h3><p>Second supervisor from 2021; doctorate completed.</p></section>
<section class="section narrow" aria-labelledby="development"><h2 id="development">Teaching development and service</h2><p>I hold a Postgraduate Certificate in Academic Practice from the University of Glasgow and serve as Postgraduate Taught Assessment Officer in the Adam Smith Business School.</p><p><a href="assets/Constantine-Sorokin-CV.pdf">Full teaching record in my CV (PDF)</a></p></section>
''')
page('cv.html','CV | Constantine Sorokin','Academic appointments, education and downloadable curriculum vitae for Constantine Sorokin, University of Glasgow.','''
<div class="page-heading"><p class="eyebrow">Academic background</p><h1>Curriculum vitae</h1><p>Appointments, education, research, teaching and academic service.</p><div class="actions"><a class="action primary" href="assets/Constantine-Sorokin-CV.pdf">Download full CV (PDF)</a></div></div>
<section class="section narrow"><h2>Academic appointments</h2><dl class="timeline">
<div><dt>2019–present</dt><dd>Lecturer in Economics<span>Adam Smith Business School, University of Glasgow</span></dd></div>
<div><dt>2018–2022</dt><dd>Senior Researcher<span>International Laboratory of Game Theory and Decision Making, HSE, St Petersburg</span></dd></div>
<div><dt>2010–2019</dt><dd>Associate Professor (Docent)<span>Higher School of Economics</span></dd></div>
<div><dt>2011–2018</dt><dd>Senior Researcher<span>International Laboratory of Decision Choice and Analysis, HSE</span></dd></div>
<div><dt>2015–2017</dt><dd>Senior Researcher<span>Center for the Study of Diversity and Social Interactions, New Economic School</span></dd></div>
<div><dt>2012–2014</dt><dd>Senior Researcher<span>Institute of Control Sciences, Russian Academy of Sciences</span></dd></div>
</dl></section>
<section class="section narrow"><h2>Education</h2><dl class="timeline"><div><dt>2025</dt><dd>Postgraduate Certificate in Academic Practice<span>University of Glasgow</span></dd></div><div><dt>2010</dt><dd>PhD in Applied Mathematics<span>Lomonosov Moscow State University</span></dd></div><div><dt>2006</dt><dd>MS in Applied Mathematics, summa cum laude<span>Lomonosov Moscow State University</span></dd></div></dl></section>
<section class="section narrow"><h2>Research and academic service</h2><p>Research interests: game theory, information economics, contests, auctions, political economy and Bayesian persuasion.</p><p>Postgraduate Taught Assessment Officer at the Adam Smith Business School; contributor to microeconomic theory and internal research seminars.</p><p><a href="research.html">Research papers and publications</a> &nbsp;·&nbsp; <a href="teaching.html">Teaching and supervision</a></p></section>
''')
render_lean_sources(page, lean_catalog, research_catalog)
(site/'robots.txt').write_text('User-agent: *\nAllow: /\nSitemap: '+base+'sitemap.xml\n')
(site/'sitemap.xml').write_text('<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">'+''.join('<url><loc>'+base+('' if f=='index.html' else f)+'</loc></url>' for f,_ in nav)+'</urlset>\n')
(site/'README.md').write_text('''# Constantine Sorokin — academic website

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
''')
shutil.copyfile(project/'authoring/cv/Constantine-Sorokin-CV.pdf',site/'assets/Constantine-Sorokin-CV.pdf')
print('Generated website pages, Lean catalog, CV copy and hosting metadata at',site)
