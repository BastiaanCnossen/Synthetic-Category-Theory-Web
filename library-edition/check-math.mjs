// Parse every formula of a generated edition with MathJax 4 (the version the
// pages load) and report TeX errors and undefined macros.
//
//   node check-math.mjs OUTPUT_ROOT [MATHJAX_SRC_ROOT]
//
// Needs the @mathjax/src package (npm install @mathjax/src@4.1.3); pass the
// folder containing node_modules as the second argument if it is elsewhere.

import fs from 'node:fs';
import path from 'node:path';
import { createRequire } from 'node:module';
import { pathToFileURL } from 'node:url';

const [outputRoot, mathjaxRoot = process.cwd()] = process.argv.slice(2);
if (!outputRoot) throw new Error('Usage: node check-math.mjs OUTPUT_ROOT [MATHJAX_SRC_ROOT]');
const require = createRequire(path.join(path.resolve(mathjaxRoot), 'package.json'));
const base = path.dirname(require.resolve('@mathjax/src/package.json'));
const load = file => import(pathToFileURL(path.join(base, 'mjs', file)).href);
const { mathjax } = await load('mathjax.js');
const { TeX } = await load('input/tex.js');
const { liteAdaptor } = await load('adaptors/liteAdaptor.js');
const { RegisterHTMLHandler } = await load('handlers/html.js');
for (const extension of ['base/BaseConfiguration.js', 'ams/AmsConfiguration.js', 'mathtools/MathtoolsConfiguration.js', 'boldsymbol/BoldsymbolConfiguration.js', 'newcommand/NewcommandConfiguration.js', 'configmacros/ConfigMacrosConfiguration.js', 'unicode/UnicodeConfiguration.js', 'color/ColorConfiguration.js', 'html/HtmlConfiguration.js']) await load(`input/tex/${extension}`);

const configText = fs.readFileSync(path.join(outputRoot, '_assets/mathjax-config.js'), 'utf8');
const macros = JSON.parse(configText.match(/macros:(\{[\s\S]*\})\},options/)[1]);
const adaptor = liteAdaptor();
RegisterHTMLHandler(adaptor);
const tex = new TeX({ packages: ['base', 'ams', 'mathtools', 'boldsymbol', 'newcommand', 'configmacros', 'unicode', 'color', 'html'], macros, formatError: (jax, error) => { throw error; } });
const document = mathjax.document('', { InputJax: tex });

const decode = value => value.replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&quot;/g, '"').replace(/&nbsp;/g, ' ').replace(/&amp;/g, '&');
const errors = new Map();
let formulas = 0;
const pages = [];
(function visit(directory) {
  for (const item of fs.readdirSync(directory, { withFileTypes: true })) {
    if (item.name.startsWith('_')) continue;
    const file = path.join(directory, item.name);
    if (item.isDirectory()) visit(file); else if (item.name === 'index.html') pages.push(file);
  }
})(outputRoot);
const seen = new Set();
for (const file of pages) {
  const html = fs.readFileSync(file, 'utf8').replace(/<script[\s\S]*?<\/script>/g, '');
  const text = decode(html.replace(/<[^>]*>/g, ' '));
  const found = [...text.matchAll(/\\\(([\s\S]*?)\\\)|\\\[([\s\S]*?)\\\]|\\begin\{([a-z]+\*?)\}([\s\S]*?)\\end\{\3\}/g)];
  for (const match of found) {
    const source = match[1] ?? match[2] ?? `\\begin{${match[3]}}${match[4]}\\end{${match[3]}}`;
    const display = match[1] === undefined;
    const key = `${display}:${source}`;
    if (seen.has(key)) continue;
    seen.add(key);
    formulas++;
    try { document.convert(source, { display }); }
    catch (error) {
      const message = String(error.message || error).split('\n')[0];
      const entry = errors.get(message) || { count: 0, example: source.slice(0, 200), page: path.relative(outputRoot, file) };
      entry.count++; errors.set(message, entry);
    }
  }
}
const report = { pages: pages.length, distinctFormulas: formulas, errorKinds: errors.size, errors: Object.fromEntries([...errors].sort((a, b) => b[1].count - a[1].count)) };
console.log(JSON.stringify(report, null, 1).slice(0, 6000));
if (errors.size) process.exitCode = 1;
