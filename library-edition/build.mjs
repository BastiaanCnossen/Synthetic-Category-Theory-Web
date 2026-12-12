// Build the reading edition of Synthetic Category Theory, Volume I.
//
//   node build.mjs            convert the manuscript and assemble output/web-staging
//   node diagrams.mjs         compile diagram jobs to SVG (needs LaTeX)
//   node finalize.mjs         install diagrams, validate, promote to output/web
//
// The manuscript is read from ../../Manuscript and is never modified. Numbers,
// cross-reference targets and citations come from the AUX and BBL files of the
// most recent full PDF build of the volume.

import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { Converter, stripComments, readGroup, slug, anchorId, escapeHtml as esc } from './latex.mjs';

const here = path.dirname(fileURLToPath(import.meta.url));
const publication = path.resolve(process.env.SCT_ANIMARIUM_PUBLICATION || process.env.SCT_WEBSITE_PUBLICATION || path.join(here, '../../../Animarium/publication'));
const load = file => import(pathToFileURL(path.join(publication, file)).href);
const { parseAux, mathMacros } = await load('latex-web-v1/source.mjs');
const { parseBbl, renderReferenceHtml, alphabeticLabel, citationName } = await load('latex-web-v1/bibliography.mjs');
const reader = await load('reader-shell-v1/components.mjs');

const book = JSON.parse(fs.readFileSync(path.join(here, 'book.json'), 'utf8'));
// The PDF changes more often than this edition. Each page states when the
// edition was last updated; the build date here is replaced by the
// publication date when Animarium publishes the edition.
const builtOn = new Date();
const editionDate = `<time data-edition-updated datetime="${builtOn.getFullYear()}-${String(builtOn.getMonth() + 1).padStart(2, '0')}-${String(builtOn.getDate()).padStart(2, '0')}">${builtOn.toLocaleDateString('en-GB', { day: 'numeric', month: 'long', year: 'numeric' })}</time>`;
const manuscript = path.resolve(here, book.manuscript);
const volume = path.join(manuscript, book.volume);
// SCT_BUILD_ROOT lets a slow network drive keep only the finished bundle.
const buildRoot = process.env.SCT_BUILD_ROOT ? path.resolve(process.env.SCT_BUILD_ROOT) : here;
const tmp = path.resolve(buildRoot, book.temporary);
const output = path.resolve(buildRoot, `${book.output}-staging`);
const read = file => fs.readFileSync(file, 'utf8');
const sha = value => crypto.createHash('sha256').update(value).digest('hex');

const preamble = read(path.join(manuscript, 'preamble.tex'));
const auxText = read(path.join(volume, `${book.root}.aux`));
const labels = parseAux(auxText);
const bibliography = parseBbl(read(path.join(volume, `${book.root}.bbl`)));

// MathJax macros: the manuscript's own definitions, minus text-mode and
// TikZ-based commands, plus substitutes for packages MathJax does not have.
const macros = mathMacros(preamble);
for (const name of ['nameditem', 'notehelper', 'bastiaan', 'tashi', 'denischarles', 'red', 'catref', 'qednow', 'labelenumi', 'theHchapter', 'thechapter', 'theHsubaxiom', 'theHsubaxiomprime', 'thesubaxiom', 'thesubaxiomprime', 'thethmx', 'theaxiom', 'theintroaxiom', 'thetribeaxiom', 'RepositoryRoot']) delete macros[name];
const substitutes = {
  mathds: ['\\mathbb{#1}', 1], mathbbm: ['\\mathbb{#1}', 1], lightning: '\\text{↯}', mathlarger: ['{#1}', 1], ensuremath: ['{#1}', 1],
  raisebox: ['\\raise{#1}{#2}', 2], textup: ['\\text{#1}', 1], textnormal: ['\\text{#1}', 1], normalfont: '',
  pullback: '\\mathrel{\\lrcorner}', pullbackto: '\\mathrel{\\lrcorner}\\to', pushout: '\\mathrel{\\ulcorner}', pushoutto: '\\mathrel{\\ulcorner}\\to',
  noloc: '\\mathpunct{\\,:}', xadjto: ['\\underset{#2}{\\overset{#1}{\\rightleftarrows}}', 2], xrightrightarrows: ['\\underset{#2}{\\overset{#1}{\\rightrightarrows}}', 2],
  coloneq: '\\coloneqq', emph: ['\\textit{#1}', 1], qedhere: '', nobreak: '', mspace: ['\\mkern#1', 1]
};
Object.assign(macros, substitutes);

const converter = new Converter({ preamble: stripComments(preamble), labels, bibliography, alphabeticLabel, citationName, macros });

// ---------------------------------------------------------------------------
// Manuscript structure

const rootSource = stripComments(read(path.join(volume, `${book.root}.tex`)));
const body = rootSource.slice(rootSource.indexOf('\\begin{document}') + 16, rootSource.lastIndexOf('\\end{document}'));
const mainStart = body.indexOf('\\mainmatter');
const files = [...body.slice(mainStart).matchAll(/\\subfile\{([^}]+)\}/g)].map(m => m[1]);

// Front matter: the starred chapters of the root file before \mainmatter.
const frontSource = body.slice(0, body.indexOf('\\begin{KeepFromToc}') >= 0 ? Math.min(body.indexOf('\\begin{KeepFromToc}'), mainStart) : mainStart);
const frontMatter = [];
{
  const marks = [...frontSource.matchAll(/\\chapter\*\{([^}]+)\}/g)];
  marks.forEach((mark, index) => {
    const content = frontSource.slice(mark.index + mark[0].length, marks[index + 1]?.index ?? frontSource.length);
    frontMatter.push({ id: slug(mark[1]), title: mark[1], tex: content });
  });
}

function chapterSource(file) {
  const text = stripComments(read(path.join(volume, `${file}.tex`)));
  const start = text.indexOf('\\begin{document}'), end = text.lastIndexOf('\\end{document}');
  return text.slice(start + 16, end).replace(/^\\newcommand\{\\[A-Za-z]+\}\{[^\r\n]*\}[ \t]*$/gm, declaration => {
    Object.assign(macros, mathMacros(declaration));
    return '';
  });
}

// Split at numbered \section commands. Starred sections stay in the flow.
function splitSections(text) {
  const pattern = /\\section(\*?)\s*(\[[^\]]*\])?\s*\{/g;
  const marks = [];
  for (const m of text.matchAll(pattern)) if (!m[1]) marks.push(m.index);
  const intro = text.slice(0, marks[0] ?? text.length);
  const sections = marks.map((start, index) => {
    const chunk = text.slice(start, marks[index + 1] ?? text.length);
    const head = /^\\section\s*(\[[^\]]*\])?\s*/.exec(chunk);
    const title = readGroup(chunk, head[0].length);
    let rest = chunk.slice(title.end);
    const label = /^\s*\\label(?:\[[^\]]*\])?\{([^}]+)\}/.exec(rest);
    if (label) rest = rest.slice(label[0].length);
    return { titleTex: title.value, label: label?.[1] || null, tex: rest };
  });
  return { intro, sections };
}

// ---------------------------------------------------------------------------
// Conversion

const chapters = [];
const usedChapterIds = new Set();
const unique = (base, used) => { let id = base || 'untitled', k = 2; while (used.has(id)) id = `${base}-${k++}`; used.add(id); return id; };
const results = [], proofs = [];

for (const file of files) {
  const text = chapterSource(file);
  const m = /\\chapter(\*?)\s*(\[[^\]]*\])?\s*\{/.exec(text);
  if (!m) throw new Error(`No chapter in ${file}`);
  const title = readGroup(text, m.index + m[0].length - 1);
  let rest = text.slice(title.end);
  const labelMatch = /^(?:\s*\\(?:addtocontents\{[^}]*\}\{(?:[^{}]|\{[^{}]*\})*\}|addcontentsline\{[^}]*\}\{[^}]*\}\{(?:[^{}]|\{[^{}]*\})*\}))*\s*\\label(?:\[[^\]]*\])?\{([^}]+)\}/.exec(rest);
  if (labelMatch) rest = rest.slice(labelMatch[0].length);
  const numbered = !m[1];
  converter.location = { chapterId: null, sectionId: null, file, numbered };
  const titleHtml = converter.inline(title.value).replace(/<br>/g, ' ');
  const titlePlain = converter.plainText(title.value);
  let number = '';
  if (numbered) {
    converter.counters.step('chapter');
    number = converter.counters.format('chapter');
    converter.checkNumber(labelMatch?.[1], number, 'chapter');
  }
  const chapter = { file, id: unique(slug(titlePlain), usedChapterIds), label: labelMatch?.[1] || null, number, numbered, title: titlePlain, titleHtml, heading: numbered ? `Chapter ${number}` : titlePlain, sections: [] };
  if (chapter.label) converter.labelHomes.set(chapter.label, { chapterId: chapter.id, sectionId: null, file });
  const { intro, sections } = numbered ? splitSections(rest) : { intro: rest, sections: [] };
  const unit = (tex, sectionId) => {
    converter.location = { chapterId: chapter.id, sectionId, file, numbered };
    const ctx = { results: [], proofs: [], state: { lastResult: null }, unnumberedSections: !numbered };
    const html = converter.blocks(tex, ctx);
    results.push(...ctx.results); proofs.push(...ctx.proofs);
    return html;
  };
  chapter.introHtml = unit(intro, null);
  const usedSectionIds = new Set();
  for (const section of sections) {
    converter.counters.step('section');
    const sectionNumber = converter.counters.format('section');
    converter.location = { chapterId: chapter.id, sectionId: null, file, numbered };
    const sectionTitle = converter.plainText(section.titleTex);
    const record = { id: unique(slug(sectionTitle), usedSectionIds), chapterId: chapter.id, label: section.label, number: sectionNumber, title: sectionTitle, titleHtml: converter.inline(section.titleTex).replace(/<br>/g, ' ') };
    converter.checkNumber(section.label, sectionNumber, 'section');
    if (section.label) converter.labelHomes.set(section.label, { chapterId: chapter.id, sectionId: record.id, file });
    const headingAnchor = section.label ? `<span class="label-anchor" id="${esc(anchorId(section.label))}"></span>` : '';
    record.html = headingAnchor + unit(section.tex, record.id);
    chapter.sections.push(record);
  }
  chapters.push(chapter);
  console.log(`Converted ${chapter.heading}: ${chapter.title} (${chapter.sections.length} sections)`);
}

converter.location = { chapterId: null, sectionId: null, file: `${book.root}.tex`, numbered: false };
for (const item of frontMatter) { console.log(`Front matter: ${item.title}`); item.html = converter.blocks(item.tex); }
console.log('Front matter converted.');

// ---------------------------------------------------------------------------
// Entries: labelled results at the top level of a chapter or section.

const entries = [];
const usedEntryIds = new Set();
const entryByLabel = new Map();
const unlabelled = [];
for (const result of results) {
  if (!result.primary) { unlabelled.push(result); continue; }
  const base = slug(result.primary.replace(/^[^:]*:/, '').replace(/_/g, '-'));
  let id = book.entryIds?.[result.primary] ?? base;
  if (usedEntryIds.has(id)) id = `${base}-${slug(result.env)}`;
  id = unique(id, usedEntryIds);
  const entry = { ...result, id, proofs: [] };
  entries.push(entry);
  for (const label of result.labels) entryByLabel.set(label, entry);
}
console.log(`Entries: ${entries.length}`);
let ownedProofs = 0;
for (const proof of proofs) {
  const entry = proof.owner && entryByLabel.get(proof.owner);
  if (entry) { entry.proofs.push(proof.html); ownedProofs++; }
}

// ---------------------------------------------------------------------------
// Pages

const chapterPage = chapter => `chapter/${chapter.id}/index.html`;
const sectionPage = section => `section/${section.chapterId}/${section.id}/index.html`;
const entryPage = entry => `entry/${entry.id}/index.html`;
const frontPage = item => `${item.id}/index.html`;
const relative = (page, target) => path.posix.relative(path.posix.dirname(page), target) || 'index.html';
const chapterById = new Map(chapters.map(c => [c.id, c]));
const sectionByKey = new Map(chapters.flatMap(c => c.sections.map(s => [`${c.id}/${s.id}`, s])));

function labelTarget(label) {
  const entry = entryByLabel.get(label);
  if (entry) return { page: entryPage(entry), fragment: anchorId(label) };
  const home = converter.labelHomes.get(label);
  if (!home || !home.chapterId) return null;
  const chapter = chapterById.get(home.chapterId);
  if (chapter?.label === label) return { page: chapterPage(chapter), fragment: '' };
  const section = home.sectionId ? sectionByKey.get(`${home.chapterId}/${home.sectionId}`) : null;
  if (section?.label === label) return { page: sectionPage(section), fragment: '' };
  return { page: section ? sectionPage(section) : chapterPage(chapter), fragment: anchorId(label) };
}

const pdfFallbacks = new Map();
const labelsByAttribute = new Map([...labels.keys()].map(label => [esc(label), label]));
const labelAnchors = new Set([...labels.keys()].map(anchorId));
function finish(content, page) {
  content = content.replace(/<a class="source-reference" data-label="([^"]+)">/g, (_, attribute) => {
    const label = labelsByAttribute.get(attribute) ?? attribute;
    const target = labelTarget(label);
    if (target) return `<a class="source-reference" href="${esc(relative(page, target.page) + (target.fragment ? `#${target.fragment}` : ''))}">`;
    const anchor = labels.get(label)?.anchor;
    pdfFallbacks.set(label, (pdfFallbacks.get(label) || 0) + 1);
    return `<a class="source-reference" href="${esc(relative(page, 'book.pdf'))}${anchor ? `#nameddest=${encodeURIComponent(anchor)}` : ''}">`;
  });
  content = content.replace(/<a class="theorem-name entry-link" data-entry-label="([^"]+)">([^<]*)<\/a>/g, (_, label, text) => {
    const entry = entryByLabel.get(label);
    if (!entry || entryPage(entry) === page) return `<span class="theorem-name">${text}</span>`;
    return `<a class="theorem-name" href="${esc(relative(page, entryPage(entry)))}">${text}</a>`;
  });
  content = content.replace(/<a class="citation" data-key="([^"]+)">/g, (_, key) => `<a class="citation" href="${esc(relative(page, 'references/index.html'))}#bib-${esc(key)}">`);
  content = content.replace(/<img data-diagram="([^"]+)"/g, (_, name) => `<img src="${esc(relative(page, `_assets/diagrams/${name}.svg`))}" data-diagram="${name}"`);
  // Keep the first occurrence of a repeated identifier (multiply defined labels).
  const seen = new Set();
  content = content.replace(/\sid="([^"]+)"/g, (match, id) => { if (seen.has(id)) { duplicateIds.add(id); return ''; } seen.add(id); return match; });
  return content;
}
const duplicateIds = new Set();

fs.rmSync(output, { recursive: true, force: true });
fs.mkdirSync(path.join(output, '_assets'), { recursive: true });
const routes = [];
const titleText = html => html.replace(/<br>/g, ' ').replace(/<[^>]*>/g, '').replace(/&nbsp;/g, ' ').replace(/&amp;/g, '&').replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&quot;/g, '"').replace(/\s+/g, ' ').trim();
const metaText = html => titleText(html).replace(/\\\(|\\\)/g, '');
const list = (page, items) => `<ol class="context-entry-list">${items.map(item => `<li><a href="${relative(page, item.page)}"${item.current ? ' aria-current="page"' : ''}><span class="context-entry-heading">${esc(item.heading)}</span><span class="context-entry-title">${esc(item.title)}</span></a></li>`).join('')}</ol>`;

function write(page, title, kind, content, { chapter = null, section = null, entry = null, description = '' } = {}) {
  const assetPrefix = relative(page, '_assets/') + '/';
  const breadcrumbs = [];
  if (chapter) breadcrumbs.push({ label: chapter.heading, href: kind === 'chapter' ? '' : relative(page, chapterPage(chapter)) });
  if (section) breadcrumbs.push({ label: `Section ${section.number}`, href: kind === 'section' ? '' : relative(page, sectionPage(section)) });
  if (entry) breadcrumbs.push({ label: `${entry.name}${entry.number ? ` ${entry.number}` : ''}` });
  const header = reader.renderReaderHeader({ collectionHref: book.collectionPage, collectionLabel: 'Animarium', homeHref: kind === 'work' ? '' : relative(page, 'index.html'), workTitle: book.title, breadcrumbs, location: kind === 'frontmatter' || kind === 'references' ? title : '', title });
  const outline = [...frontMatter.filter(item => item.id !== 'abstract').map(item => ({ page: frontPage(item), heading: item.title, title: '', current: page === frontPage(item) })), ...chapters.map(item => ({ page: chapterPage(item), heading: item.heading, title: item.numbered ? item.title : '', current: item.id === chapter?.id }))];
  const ledgers = [{ key: 'chapters', title: 'Chapters', collapsed: kind !== 'work', content: list(page, outline) }];
  if (chapter && chapter.sections.length) ledgers.push({ key: 'sections', title: 'Sections', collapsed: kind !== 'chapter', content: list(page, chapter.sections.map(item => ({ page: sectionPage(item), heading: `Section ${item.number}`, title: item.title, current: item.id === section?.id }))) });
  if (section) {
    const named = entries.filter(item => item.chapterId === chapter.id && item.sectionId === section.id && item.notePlain);
    if (named.length) ledgers.push({ key: 'named-results', title: 'Named results', collapsed: false, content: list(page, named.map(item => ({ page: entryPage(item), heading: `${item.name} ${item.number}`, title: titleText(converter.inline(item.noteTex)).replace(/\\\(|\\\)/g, '$') }))) });
  }
  const meta = description || `${book.title}, ${book.subtitle}.`;
  const canonical = new URL(page === 'index.html' ? '' : `${path.posix.dirname(page)}/`, book.canonicalBase).href;
  const document = `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>${esc(metaText(title))} | ${esc(book.title)}</title><meta name="description" content="${esc(meta)}"><link rel="canonical" href="${esc(canonical)}"><link rel="stylesheet" href="${assetPrefix}sct.css"><link rel="stylesheet" href="${assetPrefix}style.css"><script src="${assetPrefix}mathjax-config.js"></script><script defer src="${assetPrefix}mathjax/tex-chtml.js"></script>${reader.renderReaderScripts({ assetPrefix, adapterHref: `${assetPrefix}proofs.js`, workId: book.workId })}</head><body class="work-page ${kind}-page has-context-nav" data-proof-mode="displayed">${reader.renderUtilityDock(reader.renderReaderSettings() + reader.renderManuscriptControl(relative(page, 'book.pdf')))}${header}<main class="reader-layout">${reader.renderContextNavigationToggle({ label: 'Navigation' })}<article class="notes-page ${kind === 'chapter' ? 'chapter-landing' : kind === 'work' ? 'work-landing' : ''}">${finish(content, page)}</article>${reader.renderContextNavigation({ ledgers })}</main>${reader.renderEditionFooter({ pdfHref: relative(page, 'book.pdf'), sourceNote: 'Generated from the LaTeX source of the manuscript.' }).replace('</footer>', `  <span class="edition-updated">Web edition last updated ${editionDate}. The <a href="${esc(relative(page, 'book.pdf'))}">PDF on Google Drive</a> is always the latest version.</span>\n</footer>`)}</body></html>`;
  fs.mkdirSync(path.dirname(path.join(output, page)), { recursive: true });
  fs.writeFileSync(path.join(output, page), document);
  const fragments = [...new Set([...document.matchAll(/\bid="([^"]+)"/g)].map(m => m[1]).filter(id => labelAnchors.has(id)))].map(Id => ({ Id, Kind: 'latex-label' }));
  routes.push({ Kind: kind, Path: page === 'index.html' ? '/' : `/${path.posix.dirname(page)}/`, ...(entry || section || chapter ? { SourceId: (entry || section || chapter).id } : {}), Fragments: fragments });
}

const card = (page, item) => `<article class="chapter-card">${item.heading ? `<p class="section-card-meta">${esc(item.heading)}</p>` : ''}<h3><a href="${relative(page, item.page)}">${item.titleHtml}</a></h3>${item.meta ? `<p>${esc(item.meta)}</p>` : ''}</article>`;
const count = (n, word) => `${n} ${word}${n === 1 ? '' : 's'}`;
// Each chapter card on the landing page carries a short description from
// book.json, as in the other Animarium works.
const chapterDescription = chapter => {
  const description = book.chapterDescriptions?.[chapter.id];
  if (!description) console.warn(`No description in book.json for chapter ${chapter.id}.`);
  return description || '';
};

{
  const abstract = frontMatter.find(item => item.id === 'abstract');
  const others = frontMatter.filter(item => item.id !== 'abstract');
  const intro = `<div class="landing-introduction"><p class="work-authors">${esc(book.authors)}</p><p class="work-subtitle">${esc(book.subtitle)}</p>${abstract ? abstract.html : `<p>${esc(book.overview)}</p>`}<p class="edition-note">This web edition is generated automatically from the LaTeX source of the book, which is under active development. The most up-to-date version is always the <a href="book.pdf">PDF on Google Drive</a>. This web edition was last updated on ${editionDate}. Changes made to the PDF after that date appear here only when the web edition is next updated, so compare the two dates to see whether the PDF is newer. Up to such changes, theorem and section numbers here agree with the PDF. The conversion programs behind this edition were written with AI assistance; the mathematical text itself is extracted unchanged from the authors’ manuscript.</p>${others.length ? `<nav class="frontmatter-links" aria-label="Front matter">${others.map(item => `<a href="${frontPage(item)}">${esc(item.title)}</a>`).join(' · ')}</nav>` : ''}</div>`;
  const grid = `<div class="chapter-card-grid">${chapters.map(chapter => card('index.html', { page: chapterPage(chapter), heading: chapter.numbered ? chapter.heading : '', titleHtml: chapter.titleHtml, meta: chapterDescription(chapter) })).join('')}</div>`;
  write('index.html', book.title, 'work', intro + grid, { description: book.overview });
}
for (const item of frontMatter) if (item.id !== 'abstract') write(frontPage(item), item.title, 'frontmatter', item.html, { description: `${item.title} of ${book.title}, ${book.subtitle}.` });
for (const chapter of chapters) {
  const page = chapterPage(chapter);
  const sectionCards = chapter.sections.length ? `<section class="available-sections"><h2>Sections</h2><div class="section-card-grid">${chapter.sections.map(section => card(page, { page: sectionPage(section), heading: `Section ${section.number}`, titleHtml: section.titleHtml, meta: count(entries.filter(e => e.chapterId === chapter.id && e.sectionId === section.id).length, 'numbered result') })).join('')}</div></section>` : '';
  write(page, chapter.title, 'chapter', `<div class="chapter-introduction">${chapter.introHtml}</div>${sectionCards}`, { chapter, description: `${chapter.heading} of ${book.title}: ${chapter.title}.` });
  for (const section of chapter.sections) write(sectionPage(section), section.title, 'section', section.html, { chapter, section, description: `Section ${section.number} of ${book.title}: ${section.title}.` });
}
for (const entry of entries) {
  const chapter = chapterById.get(entry.chapterId);
  const section = entry.sectionId ? sectionByKey.get(`${entry.chapterId}/${entry.sectionId}`) : null;
  const heading = `${entry.name}${entry.number ? ` ${entry.number}` : ''}`;
  const title = entry.noteTex ? `${heading} (${titleText(converter.inline(entry.noteTex))})` : heading;
  const context = `<p class="sct-entry-context">From ${section ? `<a href="${relative(entryPage(entry), sectionPage(section))}">Section ${esc(section.number)}, ${section.titleHtml}</a>` : `<a href="${relative(entryPage(entry), chapterPage(chapter))}">${esc(chapter.heading)}</a>`}.</p>`;
  write(entryPage(entry), title, 'entry', entry.html + entry.proofs.join('') + context, { chapter, section, entry, description: `${heading} in ${book.title}${entry.notePlain ? `: ${entry.notePlain}` : ''}.` });
}
{
  converter.cited.add('Cnossen_Efimov_K_Theory');
  const cited = [...converter.cited].sort((a, b) => alphabeticLabel(bibliography.get(a)).localeCompare(alphabeticLabel(bibliography.get(b))));
  write('references/index.html', 'References', 'references', `<ol class="reference-list">${cited.map(key => `<li id="bib-${esc(key)}"><span class="reference-label">[${esc(alphabeticLabel(bibliography.get(key)))}]</span><div class="reference-body">${renderReferenceHtml(bibliography.get(key))}</div></li>`).join('')}</ol>`, { description: `References cited in ${book.title}.` });
}

// ---------------------------------------------------------------------------
// Assets, contract and navigation

fs.cpSync(path.join(publication, 'latex-web-v1/vendor/mathjax-4.1.3'), path.join(output, '_assets/mathjax'), { recursive: true });
fs.copyFileSync(path.join(publication, 'latex-web-v1/proofs.js'), path.join(output, '_assets/proofs.js'));
fs.copyFileSync(path.join(here, 'sct.css'), path.join(output, '_assets/sct.css'));
const mathjaxConfig = `window.MathJax={loader:{paths:{fonts:new URL('mathjax/fonts',document.currentScript.src).href},load:['[tex]/mathtools','[tex]/boldsymbol']},tex:{packages:{'[+]':['ams','mathtools','boldsymbol']},macros:${JSON.stringify(macros).replaceAll('<', '\\u003c')}},options:{enableMenu:false}};\n`;
fs.writeFileSync(path.join(output, '_assets/mathjax-config.js'), mathjaxConfig);
fs.copyFileSync(path.join(volume, `${book.root}.pdf`), path.join(output, 'book.pdf'));
reader.installReaderShell(output, '_assets');
fs.writeFileSync(path.join(output, '_meta/public-contract.json'), JSON.stringify({ SchemaVersion: 1, WorkId: book.workId, CanonicalBase: book.canonicalBase, Routes: routes }, null, 2));
reader.applyReadingNavigation(output, {
  chapters: chapters.map(chapter => ({ id: chapter.id, page: chapterPage(chapter), title: chapter.title, heading: chapter.heading, sections: chapter.sections.map(section => ({ id: section.id, page: sectionPage(section), title: section.title, heading: `Section ${section.number}` })) })),
  entries: entries.map(entry => ({ page: entryPage(entry), chapterId: entry.chapterId, ...(entry.sectionId ? { sectionId: entry.sectionId } : {}) }))
});

// Diagram jobs and the build report.
fs.mkdirSync(tmp, { recursive: true });
fs.writeFileSync(path.join(tmp, 'diagram-jobs.json'), JSON.stringify([...converter.diagrams].map(([name, job]) => ({ name, ...job })), null, 1));
const sources = { [`${book.root}.tex`]: sha(read(path.join(volume, `${book.root}.tex`))), 'preamble.tex': sha(preamble), [`${book.root}.aux`]: sha(auxText) };
for (const file of files) sources[`${file}.tex`] = sha(read(path.join(volume, `${file}.tex`)));
fs.writeFileSync(path.join(output, '_meta/source-build.json'), JSON.stringify({ SchemaVersion: 1, Sources: sources }, null, 2));
const asObject = map => Object.fromEntries([...map].sort((a, b) => b[1].count - a[1].count).map(([key, value]) => [key, { count: value.count, where: [...value.where] }]));
const report = {
  generated: new Date().toISOString(),
  pages: routes.length, chapters: chapters.length, sections: chapters.reduce((n, c) => n + c.sections.length, 0),
  entries: entries.length, results: results.length, unlabelledTopLevelResults: unlabelled.length, proofs: proofs.length, proofsOnEntryPages: ownedProofs,
  diagrams: converter.diagrams.size, citedReferences: converter.cited.size, authorNotesHidden: converter.report.authorNotes,
  numberingMismatches: converter.report.numbering,
  unresolvedReferences: asObject(converter.report.unresolvedReferences),
  referencesToPdf: Object.fromEntries(pdfFallbacks),
  missingCitations: asObject(converter.report.missingCitations),
  unknownCommands: asObject(converter.report.unknownCommands),
  unknownEnvironments: asObject(converter.report.unknownEnvironments),
  duplicateIds: [...duplicateIds],
  unlabelledResults: unlabelled.map(r => ({ file: r.file, kind: r.env, number: r.number, title: r.notePlain }))
};
fs.writeFileSync(path.join(tmp, 'build-report.json'), JSON.stringify(report, null, 1));
console.log(`Assembled ${routes.length} pages (${entries.length} entries, ${converter.diagrams.size} diagram jobs) into ${output}`);
console.log(`Numbering mismatches: ${report.numberingMismatches.length}; unresolved references: ${Object.keys(report.unresolvedReferences).length}; unknown commands: ${Object.keys(report.unknownCommands).length}; unknown environments: ${Object.keys(report.unknownEnvironments).length}`);
