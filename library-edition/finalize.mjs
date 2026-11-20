// Install the compiled diagrams into the staged edition, validate it, and
// promote it to output/web. The previous bundle is kept as output/web-previous.
//
//   node finalize.mjs

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const book = JSON.parse(fs.readFileSync(path.join(here, 'book.json'), 'utf8'));
const buildRoot = process.env.SCT_BUILD_ROOT ? path.resolve(process.env.SCT_BUILD_ROOT) : here;
const tmp = path.resolve(buildRoot, book.temporary);
const stage = path.resolve(buildRoot, `${book.output}-staging`);
const final = path.resolve(buildRoot, book.output);
const publication = path.resolve(process.env.SCT_ANIMARIUM_PUBLICATION || process.env.SCT_WEBSITE_PUBLICATION || path.join(here, '../../../Animarium/publication'));
const { validateReaderShell } = await import(pathToFileURL(path.join(publication, 'reader-shell-v1/install.mjs')).href);

const svgDirectory = path.join(tmp, 'svg');
const target = path.join(stage, '_assets/diagrams');
fs.mkdirSync(target, { recursive: true });
const SCALE = 1.4;
const sizes = new Map();
const missing = new Set();

const pages = [];
(function visit(directory) {
  for (const item of fs.readdirSync(directory, { withFileTypes: true })) {
    const file = path.join(directory, item.name);
    if (item.isDirectory() && !item.name.startsWith('_')) visit(file);
    else if (item.name === 'index.html') pages.push(file);
  }
})(stage);

function size(name) {
  if (sizes.has(name)) return sizes.get(name);
  const file = path.join(svgDirectory, `${name}.svg`);
  if (!fs.existsSync(file)) { missing.add(name); sizes.set(name, null); return null; }
  let svg = fs.readFileSync(file, 'utf8');
  const dimension = key => {
    const match = svg.match(new RegExp(`<svg[^>]*\\b${key}="([\\d.]+)(pt|px)?"`));
    // 10pt diagram text, scaled to the reader's body text size (about 19px).
    return match ? Math.max(1, Math.round(Number(match[1]) * (match[2] === 'px' ? 1 : 4 / 3) * SCALE)) : null;
  };
  const result = { width: dimension('width'), height: dimension('height') };
  fs.writeFileSync(path.join(target, `${name}.svg`), svg);
  sizes.set(name, result);
  return result;
}

for (const file of pages) {
  let html = fs.readFileSync(file, 'utf8');
  html = html.replace(/<img src="([^"]+)" data-diagram="([^"]+)"([^>]*)>/g, (tag, src, name, rest) => {
    const dimensions = size(name);
    if (!dimensions) return `<span class="diagram-missing">[Diagram: see the PDF]</span>`;
    return `<img src="${src}" width="${dimensions.width}" height="${dimensions.height}"${rest}>`;
  });
  fs.writeFileSync(file, html);
}

// Validation
const contract = JSON.parse(fs.readFileSync(path.join(stage, '_meta/public-contract.json'), 'utf8'));
const expected = new Set(contract.Routes.map(route => path.resolve(stage, `.${route.Path}`, 'index.html')));
if (pages.length !== expected.size || pages.some(page => !expected.has(page))) throw new Error('Generated pages and the public contract differ.');
const problems = [];
let links = 0;
const idCache = new Map();
const ids = file => {
  if (!idCache.has(file)) idCache.set(file, new Set([...fs.readFileSync(file, 'utf8').matchAll(/\bid="([^"]+)"/g)].map(m => m[1])));
  return idCache.get(file);
};
for (const file of pages) {
  const html = fs.readFileSync(file, 'utf8');
  const where = path.relative(stage, file);
  if (/data-label=|data-entry-label=|data-key=|\u0000/.test(html)) problems.push(`Conversion residue on ${where}`);
  if (!html.includes('name="description"')) problems.push(`Missing description on ${where}`);
  const seen = new Set();
  for (const m of html.matchAll(/\bid="([^"]+)"/g)) { if (seen.has(m[1])) problems.push(`Duplicate id ${m[1]} on ${where}`); seen.add(m[1]); }
  for (const match of html.matchAll(/\b(?:href|src)="([^"]+)"/g)) {
    const value = match[1];
    if (/^(?:https?:|mailto:|data:)/.test(value) || value === book.collectionPage) continue;
    const [url, fragment] = value.split('#');
    const resolved = path.resolve(path.dirname(file), decodeURIComponent(url || 'index.html'));
    if (!fs.existsSync(resolved)) { problems.push(`Broken link ${value} on ${where}`); continue; }
    const page = fs.statSync(resolved).isDirectory() ? path.join(resolved, 'index.html') : resolved;
    if (fragment && page.endsWith('.html') && !fragment.startsWith('nameddest=') && !ids(page).has(decodeURIComponent(fragment))) problems.push(`Broken fragment ${value} on ${where}`);
    links++;
  }
}
validateReaderShell(stage);
const validation = { pages: pages.length, diagramsInstalled: [...sizes.values()].filter(Boolean).length, diagramsMissing: [...missing], checkedLinks: links, problems: problems.slice(0, 200), problemCount: problems.length };
fs.writeFileSync(path.join(stage, '_meta/validation.json'), JSON.stringify(validation, null, 1));
console.log(`Validated ${pages.length} pages and ${links} local links; ${validation.diagramsInstalled} diagrams installed, ${missing.size} missing; ${problems.length} problems.`);
if (problems.length) { console.log(problems.slice(0, 20).join('\n')); throw new Error('Validation failed; the previous bundle was kept.'); }

const previous = `${final}-previous`;
fs.rmSync(previous, { recursive: true, force: true });
if (fs.existsSync(final)) fs.renameSync(final, previous);
fs.renameSync(stage, final);
console.log(`Promoted the candidate to ${final}.`);
