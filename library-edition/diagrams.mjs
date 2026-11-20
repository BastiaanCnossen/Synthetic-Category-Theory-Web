// Compile the diagram jobs written by build.mjs into SVG files.
//
//   node diagrams.mjs [--engine dvisvgm|pdftocairo]
//
// Diagrams are typeset with the manuscript's own preamble, so macros and
// tikz-cd styles agree with the PDF. Packages listed in tmp/diagram-shims
// (see SHIMS below) are replaced by minimal stand-ins when they are not
// installed. SVGs are cached by the hash of their source and the preamble.

import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const book = JSON.parse(fs.readFileSync(path.join(here, 'book.json'), 'utf8'));
const buildRoot = process.env.SCT_BUILD_ROOT ? path.resolve(process.env.SCT_BUILD_ROOT) : here;
const tmp = path.resolve(buildRoot, book.temporary);
const manuscript = path.resolve(here, book.manuscript);
const work = path.join(tmp, 'diagrams');
const cache = path.join(tmp, 'diagram-cache');
fs.mkdirSync(work, { recursive: true });
fs.mkdirSync(cache, { recursive: true });
const engineFlag = process.argv.indexOf('--engine');
const has = command => { try { execFileSync(process.platform === 'win32' ? 'where' : 'which', [command], { stdio: 'ignore' }); return true; } catch { return false; } };
const engine = engineFlag > 0 ? process.argv[engineFlag + 1] : has('dvisvgm') ? 'dvisvgm' : 'pdftocairo';
const kpsewhich = name => { try { return execFileSync('kpsewhich', [name], { encoding: 'utf8' }).trim(); } catch { return ''; } };

// Stand-ins for packages that only affect fonts or that a minimal TeX
// installation may lack. They are used only when the real package is missing.
const SHIMS = {
  'dsfont.sty': '\\ProvidesPackage{dsfont}\\providecommand{\\mathds}[1]{\\mathbb{#1}}',
  'bbm.sty': '\\ProvidesPackage{bbm}\\providecommand{\\mathbbm}[1]{\\mathbb{#1}}',
  'newtxtext.sty': '\\ProvidesPackage{newtxtext}',
  'newtxmath.sty': '\\ProvidesPackage{newtxmath}\\providecommand{\\Top}{\\top}\\providecommand{\\Bot}{\\bot}\\providecommand{\\coloneq}{\\mathrel{\\vcentcolon=}}',
  'accents.sty': '\\ProvidesPackage{accents}',
  'quiver.sty': '\\ProvidesPackage{quiver}\\RequirePackage{tikz-cd}\\usetikzlibrary{calc,decorations.pathmorphing}',
  'stmaryrd.sty': '\\ProvidesPackage{stmaryrd}'
};
const shimDirectory = path.join(work, 'shims');
fs.mkdirSync(shimDirectory, { recursive: true });
const shimmed = [];
for (const [name, content] of Object.entries(SHIMS)) {
  if (kpsewhich(name)) continue;
  fs.writeFileSync(path.join(shimDirectory, name), `${content}\n`);
  shimmed.push(name);
}

// The preamble without bibliography, page layout and hyperlink packages.
let preamble = fs.readFileSync(path.join(manuscript, 'preamble.tex'), 'utf8')
  .replace(/\\usepackage\[[^\]]*\]\{biblatex\}/s, '')
  .replace(/\\usepackage\[\s*backend=biber[\s\S]*?\]\{biblatex\}/, '')
  .replace(/\\renewbibmacro\{in:\}\{\}/, '')
  .replace(/\\addbibresource\{[^}]*\}/, '')
  .replace(/\\geometry\{[^}]*\}/, '')
  .replace(/\\usepackage(\[[^\]]*\])?\{geometry\}/, '') // geometry offsets the page and clips standalone boxes
  .replace(/\\graphicspath\{[^\n]*\}/, '')
  .replace(/\\numberwithin\{chapter\}\{part\}/, '')
  .replace(/\\renewcommand\{\\the(?:H)?chapter\}\{[^\n]*\}/g, '');
fs.writeFileSync(path.join(work, 'preamble.tex'), preamble);
const preambleHash = crypto.createHash('sha256').update(preamble + JSON.stringify(shimmed)).digest('hex').slice(0, 16);

const jobs = JSON.parse(fs.readFileSync(path.join(tmp, 'diagram-jobs.json'), 'utf8'));
const pending = jobs.filter(job => !fs.existsSync(path.join(cache, `${job.name}-${preambleHash}.svg`)));
console.log(`${jobs.length} diagrams, ${pending.length} to compile with ${engine}${shimmed.length ? ` (stand-ins: ${shimmed.join(', ')})` : ''}.`);

function body(job) {
  let source = job.source.trim();
  if (job.env) return `\\begin{varwidth}{48em}${source}\\end{varwidth}`;
  if (source.startsWith('\\[')) source = source.slice(2, -2);
  else if (source.startsWith('$')) source = source.slice(1, -1);
  return job.display ? `$\\displaystyle ${source}$` : `$${source}$`;
}

const failures = [];
{ // The preamble must compile on its own before any diagram is attempted.
  const probe = `\\documentclass[multi=sctdiagram,border=1.5pt]{standalone}\n\\providecommand{\\RepositoryRoot}{.}\n\\input{preamble}\n\\usepackage{varwidth}\n\\newenvironment{sctdiagram}{}{}\n\\begin{document}\n\\begin{sctdiagram}$x$\\end{sctdiagram}\n\\end{document}\n`;
  fs.writeFileSync(path.join(work, 'probe.tex'), probe);
  try { execFileSync(engine === 'dvisvgm' ? 'latex' : 'pdflatex', ['-interaction=nonstopmode', '-halt-on-error', 'probe.tex'], { cwd: work, env: { ...process.env, TEXINPUTS: `${shimDirectory}${path.delimiter}${work}${path.delimiter}${process.env.TEXINPUTS || ''}` }, stdio: 'ignore' }); }
  catch { const log = fs.readFileSync(path.join(work, 'probe.log'), 'utf8'); throw new Error(`The diagram preamble does not compile: ${(log.match(/^! .*$/m) || ['see probe.log'])[0]}`); }
}
const BATCH = 64;
const texEnv = { ...process.env, TEXINPUTS: `${shimDirectory}${path.delimiter}${work}${path.delimiter}${process.env.TEXINPUTS || ''}` };
const latex = engine === 'dvisvgm' ? 'latex' : 'pdflatex';
const documentFor = batch => `\\documentclass[multi=sctdiagram,border=1.5pt]{standalone}
\\providecommand{\\RepositoryRoot}{.}
\\input{preamble}
\\usepackage{varwidth}
\\newenvironment{sctdiagram}{}{}
\\begin{document}
${batch.map(job => `\\begin{sctdiagram}${body(job)}\\end{sctdiagram}`).join('\n')}
\\end{document}
`;
// Compile a batch; on failure, bisect to isolate the failing diagrams.
function compile(batch, name) {
  fs.writeFileSync(path.join(work, `${name}.tex`), documentFor(batch));
  try {
    execFileSync(latex, ['-interaction=nonstopmode', '-halt-on-error', `${name}.tex`], { cwd: work, env: texEnv, stdio: 'ignore' });
    convert(name, batch, texEnv);
  } catch {
    if (batch.length === 1) {
      const log = fs.existsSync(path.join(work, `${name}.log`)) ? fs.readFileSync(path.join(work, `${name}.log`), 'utf8') : '';
      failures.push({ name: batch[0].name, error: (log.match(/^! .*$/m) || ['unknown error'])[0], source: batch[0].source.slice(0, 400) });
      return;
    }
    const half = Math.ceil(batch.length / 2);
    compile(batch.slice(0, half), `${name}a`);
    compile(batch.slice(half), `${name}b`);
  }
}
for (let start = 0; start < pending.length; start += BATCH) {
  compile(pending.slice(start, start + BATCH), `batch-${start / BATCH}`);
  console.log(`  compiled ${Math.min(start + BATCH, pending.length)}/${pending.length}`);
}

function convert(name, batch, env) {
  batch.forEach((job, index) => {
    const target = path.join(cache, `${job.name}-${preambleHash}.svg`);
    if (engine === 'dvisvgm') execFileSync('dvisvgm', ['--no-fonts', '--exact-bbox', `--page=${index + 1}`, '-o', target, `${name}.dvi`], { cwd: work, env, stdio: 'ignore' });
    else execFileSync('pdftocairo', ['-svg', '-f', String(index + 1), '-l', String(index + 1), `${name}.pdf`, target], { cwd: work, env, stdio: 'ignore' });
  });
}

const output = path.join(tmp, 'svg');
fs.mkdirSync(output, { recursive: true });
let available = 0;
for (const job of jobs) {
  const source = path.join(cache, `${job.name}-${preambleHash}.svg`);
  if (fs.existsSync(source)) { fs.copyFileSync(source, path.join(output, `${job.name}.svg`)); available++; }
}
fs.writeFileSync(path.join(tmp, 'diagram-report.json'), JSON.stringify({ engine, stand_ins: shimmed, compiled: available, total: jobs.length, failures }, null, 1));
console.log(`\n${available}/${jobs.length} diagrams available; ${failures.length} failures (see diagram-report.json).`);
if (failures.length) process.exitCode = 1;
