# Synthetic Category Theory: library edition

This folder builds the reading edition of *Synthetic Category Theory, Volume I*
for Animarium, under the permanent work ID `synthetic-category-theory`
and the public address `/synthetic-category-theory/`. It replaces the
experimental GitHub Pages edition for reading purposes; the Agda-annotated
pages of Chapters 1 to 3 are not part of this edition yet.

The manuscript is read from `../../Manuscript` and is never modified. Numbers,
cross-reference targets and citations come from the AUX and BBL files of the most
recent full PDF build of `Book_Vol_I.tex`, so compile the PDF first.

## Build

```powershell
node build.mjs       # convert the manuscript; writes output/web-staging and tmp/
node diagrams.mjs    # compile tikz-cd diagrams to SVG (latex + dvisvgm, or pdflatex + pdftocairo)
node finalize.mjs    # install diagrams, validate, promote output/web-staging to output/web
```

`build-web.ps1` runs the three steps in order. The previous bundle is kept as
`output/web-previous` until the next successful build.

Diagram SVGs are cached locally under `tmp/diagram-cache/`. Changes to a command
in the manuscript’s notation block rebuild diagrams that use it, directly or
through another command. Fonts, packages, shared TikZ styles, and unsupported
preamble constructs use conservative invalidation. The diagram report records
how many SVGs were reused and how many were rendered. The first build with a
new cache format populates the cache.

Optional checks:

```powershell
node check-math.mjs output/web PATH_WITH_node_modules   # parse every formula with MathJax 4.1.3
node ../../../Animarium/publication/reader-shell-v1/test-browser.mjs output/web
```

`check-math.mjs` needs `npm install @mathjax/src@4.1.3` somewhere.

## Publication

The Animarium configuration is `Animarium/publication/works/synthetic-category-theory.json`
(entry tags enabled, tag range from `1000`). From the Animarium repository:

```powershell
node publication/entry-tags.mjs --allocate synthetic-category-theory
.\publish-notes.ps1 -WorkId synthetic-category-theory -CheckOnly
.\publish-notes.ps1 -WorkId synthetic-category-theory
```

## How the conversion works

`latex.mjs` is a source adapter for this manuscript, not a general LaTeX
converter. Text is converted to HTML; mathematics is left to MathJax with the
manuscript's own macros (`_assets/mathjax-config.js`); any formula containing
`tikzcd` (or other TikZ) becomes an SVG image. Theorem-like environments are
read from the `\newtheorem` declarations in the preamble, and the counter logic
(including the explicit `\stepcounter`/`\setcounter` calls for axioms) is replayed
and checked against every label in the AUX file.

Pages:

- one page per chapter (introduction and section cards) and per numbered section;
- one **entry** page per labelled result at the top level of a chapter or section,
  with the proofs that follow it. Entry IDs come from the first label of the
  result (`lem:Description_Hom_Groupoid` becomes `description-hom-groupoid`), so they
  survive renumbering. Unlabelled results appear only on their section pages; the
  build report lists them;
- front matter (preface, change log) and a references page.

Author margin notes (`\bastiaan`, `\tashi`, `\denischarles`, `\red`) are omitted.

Every build writes `tmp/build-report.json` (numbering mismatches, unresolved
references, unknown commands and environments, unlabelled results) and
`tmp/diagram-report.json`. All of these should be empty or zero before publishing.

Approximations to check visually: `\pullback`/`\pushout` are drawn with corner
symbols, `\xadjto` and `\xrightrightarrows` with stacked labelled arrows, and
`\mathds`/`\mathbbm` with blackboard bold.
