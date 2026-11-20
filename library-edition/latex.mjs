// LaTeX-to-HTML conversion for the Synthetic Category Theory manuscript.
//
// This is a source adapter for one manuscript, not a general LaTeX converter.
// It handles the constructs that occur in Volume I and records everything it
// does not understand in the build report instead of guessing silently.
// Mathematics is passed to MathJax verbatim; tikz-cd diagrams become LaTeX
// jobs that are compiled to SVG separately.

import crypto from 'node:crypto';

export const escapeHtml = value => String(value).replaceAll('&', '&amp;').replaceAll('<', '&lt;').replaceAll('>', '&gt;').replaceAll('"', '&quot;');
const esc = escapeHtml;

// ---------------------------------------------------------------------------
// Low-level reading helpers

export function readGroup(text, start, open = '{', close = '}') {
  let i = start;
  while (/[ \t\r\n]/.test(text[i] || '')) i++;
  if (text[i] !== open) return null;
  let depth = 1;
  for (let j = i + 1; j < text.length; j++) {
    const c = text[j];
    if (c === '\\') { j++; continue; }
    if (open === '[' && c === '{') { // brackets inside braces do not count
      let d = 1; j++;
      for (; j < text.length && d; j++) { if (text[j] === '\\') { j++; continue; } if (text[j] === '{') d++; if (text[j] === '}') d--; }
      j--; continue;
    }
    if (c === open) depth++;
    else if (c === close && --depth === 0) return { value: text.slice(i + 1, j), start: i, end: j + 1 };
  }
  throw new Error(`Unclosed ${open} at ${start}: ${text.slice(start, start + 80)}`);
}

// A mandatory argument: a braced group, or else a single token.
export function readArgument(text, start) {
  const braced = readGroup(text, start);
  if (braced) return braced;
  let i = start;
  while (/[ \t\r\n]/.test(text[i] || '')) i++;
  if (text[i] === '\\') {
    const m = /^\\(?:[A-Za-z@]+|.)/.exec(text.slice(i));
    return { value: m[0], start: i, end: i + m[0].length };
  }
  return { value: text[i] || '', start: i, end: i + 1 };
}

export function readOptional(text, start) {
  let i = start;
  while (/[ \t]/.test(text[i] || '')) i++;
  if (text[i] !== '[') return null;
  return readGroup(text, i, '[', ']');
}

// Find the matching \end{name}, allowing nested environments of the same name.
export function findEnvironmentEnd(text, name, start) {
  const begin = `\\begin{${name}}`, end = `\\end{${name}}`;
  let depth = 1, i = start;
  while (i < text.length) {
    const nb = text.indexOf(begin, i), ne = text.indexOf(end, i);
    if (ne < 0) throw new Error(`Missing ${end} after ${start}`);
    if (nb >= 0 && nb < ne) { depth++; i = nb + begin.length; continue; }
    if (--depth === 0) return { bodyEnd: ne, end: ne + end.length };
    i = ne + end.length;
  }
  throw new Error(`Missing ${end}`);
}

export function stripComments(text) {
  return text.split(/(?<=\n)/).map(line => {
    for (let i = 0; i < line.length; i++) {
      if (line[i] !== '%') continue;
      let slashes = 0;
      for (let j = i - 1; j >= 0 && line[j] === '\\'; j--) slashes++;
      // As in TeX, a comment also removes the end of its line.
      if (slashes % 2 === 0) return line.slice(0, i);
    }
    return line;
  }).join('');
}

export function slug(value) {
  return String(value).normalize('NFKD').replace(/[̀-ͯ]/g, '').toLowerCase()
    .replace(/\\[a-z]+/g, ' ').replace(/[^a-z0-9]+/g, '-').replace(/^-+|-+$/g, '');
}

// HTML identifiers for labels: the publisher accepts [A-Za-z0-9:._-] only.
export const anchorId = label => {
  const id = String(label).replace(/[^A-Za-z0-9:._-]/g, '-');
  return /^[A-Za-z0-9]/.test(id) ? id : `l${id}`;
};

const hash = value => crypto.createHash('sha256').update(value).digest('hex');

// ---------------------------------------------------------------------------
// Counters, mirroring the manuscript's \newtheorem and \renewcommand{\the...}.

export class Counters {
  constructor(preamble) {
    this.values = new Map();
    this.within = new Map([['section', 'chapter'], ['subsection', 'section'], ['subsubsection', 'subsection'], ['equation', 'chapter']]);
    this.formats = new Map([
      ['chapter', '\\arabic{chapter}'],
      ['section', '\\arabic{chapter}.\\arabic{section}'],
      ['subsection', '\\arabic{chapter}.\\arabic{section}.\\arabic{subsection}'],
      ['equation', '\\arabic{chapter}.\\arabic{equation}']
    ]);
    this.theorems = new Map();
    let style = 'plain';
    const pattern = /\\theoremstyle\{([^}]+)\}|\\newtheorem(\*?)\{([^}]+)\}(?:\[([^\]]+)\])?\{([^}]+)\}(?:\[([^\]]+)\])?/g;
    for (const m of preamble.matchAll(pattern)) {
      if (m[1]) { style = m[1]; continue; }
      const [, , star, env, shared, name, within] = m;
      const counter = star ? null : (shared || env);
      this.theorems.set(env, { env, name, counter, style });
      if (counter && !shared) {
        if (within) this.within.set(env, within);
        this.formats.set(env, within ? `\\the${within}.\\arabic{${env}}` : `\\arabic{${env}}`);
      }
    }
    for (const m of preamble.matchAll(/\\renewcommand\{\\the([a-zA-Z]+)\}\{((?:[^{}]|\{[^{}]*\})*)\}/g)) {
      if (this.formats.has(m[1]) && !m[1].startsWith('H')) this.formats.set(m[1], m[2]);
    }
    this.formats.set('chapter', '\\arabic{chapter}');
  }
  get(name) { return this.values.get(name) || 0; }
  set(name, value) {
    this.values.set(name, value);
  }
  step(name) {
    this.values.set(name, this.get(name) + 1);
    for (const [child, parent] of this.within) if (parent === name) this.reset(child);
  }
  reset(name) {
    this.values.set(name, 0);
    for (const [child, parent] of this.within) if (parent === name) this.reset(child);
  }
  format(name) {
    const style = (kind, n) => {
      if (kind === 'arabic') return String(n);
      if (kind === 'Alph') return n > 0 && n <= 26 ? String.fromCharCode(64 + n) : String(n);
      if (kind === 'alph') return n > 0 && n <= 26 ? String.fromCharCode(96 + n) : String(n);
      if (kind === 'roman' || kind === 'Roman') {
        const table = [[1000, 'm'], [900, 'cm'], [500, 'd'], [400, 'cd'], [100, 'c'], [90, 'xc'], [50, 'l'], [40, 'xl'], [10, 'x'], [9, 'ix'], [5, 'v'], [4, 'iv'], [1, 'i']];
        let out = '', rest = n;
        for (const [value, letters] of table) while (rest >= value) { out += letters; rest -= value; }
        return kind === 'Roman' ? out.toUpperCase() : out;
      }
      return String(n);
    };
    const template = this.formats.get(name) || `\\arabic{${name}}`;
    return template
      .replace(/\\the([a-zA-Z]+)/g, (_, inner) => this.format(inner))
      .replace(/\\(arabic|Alph|alph|roman|Roman)\{([^}]+)\}/g, (_, kind, counter) => style(kind, this.get(counter)))
      .replace(/[{}]/g, '');
  }
  // After a labelled result, adopt the number LaTeX actually printed.
  resync(name, printed) {
    const template = this.formats.get(name) || '';
    const last = /(\d+)'?$/.exec(printed);
    if (last && /\\arabic\{[^}]+\}'?$/.test(template)) this.values.set(name, Number(last[1]));
    const letter = /^([A-Z])$/.exec(printed);
    if (letter && /^\\Alph\{[^}]+\}$/.test(template)) this.values.set(name, letter[1].charCodeAt(0) - 64);
  }
}

// ---------------------------------------------------------------------------
// The converter

const MATH_ENVIRONMENTS = new Set(['equation', 'equation*', 'align', 'align*', 'gather', 'gather*', 'multline', 'multline*', 'flalign', 'flalign*', 'eqnarray', 'eqnarray*', 'displaymath', 'math', 'alignat', 'alignat*']);
const NUMBERED_SINGLE = new Set(['equation', 'multline']);
const NUMBERED_ROWS = new Set(['align', 'gather', 'flalign', 'eqnarray', 'alignat']);
const DIAGRAM_PATTERN = /\\begin\{tikzcd\}|\\tikz\b|\\begin\{tikzpicture\}|\\begin\{prooftree\}|\\scalebox|\\reflectbox|\\rotatebox|\\includegraphics/;
const ACCENTS = { '"': '̈', "'": '́', '`': '̀', '^': '̂', '~': '̃', '=': '̄', '.': '̇', c: '̧', v: '̌', u: '̆', H: '̋', k: '̨', r: '̊' };
const SYMBOLS = { ldots: '…', dots: '…', textellipsis: '…', S: '§', P: '¶', ss: 'ß', o: 'ø', O: 'Ø', ae: 'æ', AE: 'Æ', aa: 'å', AA: 'Å', i: 'ı', j: 'ȷ', l: 'ł', L: 'Ł', oe: 'œ', OE: 'Œ', textendash: '–', textemdash: '—', textquoteleft: '‘', textquoteright: '’', textbackslash: '\\', textasciitilde: '~', copyright: '©', dag: '†', ddag: '‡', LaTeX: 'LaTeX', TeX: 'TeX', textbullet: '•', quad: ' ', qquad: '  ', enspace: ' ', thinspace: ' ', newline: '<br>' };
const IGNORED = new Set(['noindent', 'indent', 'medskip', 'smallskip', 'bigskip', 'newpage', 'clearpage', 'cleardoublepage', 'centering', 'raggedright', 'raggedleft', 'small', 'footnotesize', 'scriptsize', 'tiny', 'normalsize', 'large', 'Large', 'LARGE', 'huge', 'Huge', 'normalfont', 'itshape', 'bfseries', 'rmfamily', 'sffamily', 'ttfamily', 'upshape', 'slshape', 'scshape', 'mdseries', 'em', 'hfill', 'vfill', 'hfil', 'protect', 'nobreak', 'allowbreak', 'relax', 'phantomsection', 'null', 'ignorespaces', 'leavevmode', 'qed', 'qedhere', 'qednow', 'maketitle', 'tableofcontents', 'frontmatter', 'mainmatter', 'backmatter', 'restoregeometry', 'openany', 'linebreak', 'pagebreak', 'nopagebreak', 'break', 'unskip', 'xspace', 'sloppy', 'fussy', 'appendix', 'hline', 'noalign', 'displaystyle', 'item@', 'makeatletter', 'makeatother']);
const IGNORED_WITH_ARGS = { vspace: 1, hspace: 1, index: 1, pagenumbering: 1, newgeometry: 1, thispagestyle: 1, pagestyle: 1, addtocontents: 2, addcontentsline: 3, enlargethispage: 1, color: 1, label: 1, nocite: 1, vphantom: 1, hphantom: 1, phantom: 1 };
const AUTHOR_NOTES = new Set(['bastiaan', 'tashi', 'denischarles', 'red', 'todo', 'marginpar', 'notehelper']);
const TEXT_WRAPPERS = {
  emph: ['<em>', '</em>'], textit: ['<em>', '</em>'], textsl: ['<em>', '</em>'], textbf: ['<strong>', '</strong>'],
  textup: ['', ''], textrm: ['', ''], textnormal: ['', ''], textsf: ['', ''], mbox: ['', ''], text: ['', ''], hbox: ['', ''], makebox: ['', ''],
  texttt: ['<code>', '</code>'], textsc: ['<span class="small-caps">', '</span>'], underline: ['<u>', '</u>'], enquote: ['“', '”'], textmd: ['', '']
};

export class Converter {
  constructor({ preamble, labels, bibliography, alphabeticLabel, citationName, macros }) {
    this.labels = labels;
    this.bibliography = bibliography;
    this.alphabeticLabel = alphabeticLabel;
    this.citationName = citationName;
    this.macros = macros;
    this.counters = new Counters(preamble);
    this.crefNames = new Map([
      ['equation', ['Equation', 'Equations']], ['chapter', ['Chapter', 'Chapters']], ['section', ['Section', 'Sections']],
      ['subsection', ['Section', 'Sections']], ['subsubsection', ['Section', 'Sections']], ['enumi', ['Item', 'Items']],
      ['enumii', ['Item', 'Items']], ['enumiii', ['Item', 'Items']], ['footnote', ['Footnote', 'Footnotes']], ['part', ['Part', 'Parts']]
    ]);
    for (const m of preamble.matchAll(/\\Crefname\{([^}]+)\}\{([^}]*)\}\{([^}]*)\}/g)) this.crefNames.set(m[1], [m[2], m[3]]);
    for (const m of preamble.matchAll(/\\crefname\{([^}]+)\}\{([^}]*)\}\{([^}]*)\}/g)) if (!this.crefNames.has(m[1])) this.crefNames.set(m[1], [m[2][0].toUpperCase() + m[2].slice(1), m[3][0].toUpperCase() + m[3].slice(1)]);
    this.labelHomes = new Map();      // label -> {chapterId, sectionId}
    this.diagrams = new Map();        // name -> {source, display}
    this.cited = new Set();
    this.report = { unknownCommands: new Map(), unknownEnvironments: new Map(), unresolvedReferences: new Map(), missingCitations: new Map(), numbering: [], authorNotes: 0, notes: [] };
    this.location = { chapterId: null, sectionId: null, file: '' };
  }

  note(map, key, where = this.location.file) {
    const entry = map.get(key) || { count: 0, where: new Set() };
    entry.count++; entry.where.add(where); map.set(key, entry);
  }

  recordLabel(label) {
    if (!this.labelHomes.has(label)) this.labelHomes.set(label, { ...this.location });
  }

  // -------------------------------------------------------------------------
  // References and citations

  referenceName(kind, plural) {
    const names = this.crefNames.get(kind);
    if (names) return names[plural ? 1 : 0];
    if (!kind) return 'Reference';
    return kind[0].toUpperCase() + kind.slice(1) + (plural ? 's' : '');
  }

  referenceNumber(label) {
    const ref = this.labels.get(label);
    if (!ref || !ref.number || ref.number.includes('?')) { this.note(this.report.unresolvedReferences, label); return null; }
    return ref.kind === 'equation' ? `(${ref.number})` : ref.number;
  }

  // Plain-text rendering, used inside mathematics.
  referenceText(command, keys) {
    const parts = keys.map(key => ({ key, number: this.referenceNumber(key), kind: this.labels.get(key)?.kind }));
    const number = part => part.number ?? '??';
    if (command === 'ref' || command === 'labelcref') return parts.map(number).join(', ');
    if (command === 'eqref') return parts.map(part => part.number ? (part.number.startsWith('(') ? part.number : `(${part.number})`) : '??').join(', ');
    if (command === 'pageref') return '';
    return this.groupedReferences(parts, part => number(part));
  }

  referenceHtml(command, keys) {
    for (const key of keys) this.recordReference?.(key);
    const parts = keys.map(key => ({ key, number: this.referenceNumber(key), kind: this.labels.get(key)?.kind }));
    const link = (part, text) => part.number ? `<a class="source-reference" data-label="${esc(part.key)}">${esc(text)}</a>` : `<span class="unresolved-reference" title="${esc(part.key)}">??</span>`;
    if (command === 'pageref') return '';
    if (command === 'ref' || command === 'labelcref') return parts.map(part => link(part, part.number || '')).join(', ');
    if (command === 'eqref') return parts.map(part => link(part, part.number ? (part.number.startsWith('(') ? part.number : `(${part.number})`) : '')).join(', ');
    if (parts.length === 1) return link(parts[0], `${this.referenceName(parts[0].kind, false)} ${parts[0].number || ''}`.trim());
    return this.groupedReferences(parts, part => link(part, part.number || ''), true);
  }

  groupedReferences(parts, render, html = false) {
    const groups = [];
    for (const part of parts) {
      const name = this.referenceName(part.kind, false);
      const last = groups.at(-1);
      if (last && last.name === name) last.items.push(part); else groups.push({ name, kind: part.kind, items: [part] });
    }
    const join = items => items.length < 2 ? items.join('') : `${items.slice(0, -1).join(', ')} and ${items.at(-1)}`;
    return join(groups.map(g => `${esc(this.referenceName(g.kind, g.items.length > 1))} ${join(g.items.map(render))}`));
  }

  citationHtml(command, notes, keys, plain = false) {
    const note = value => value ? (plain ? this.plainText(value) : this.inline(value)) : '';
    const pre = notes.length > 1 ? note(notes[0]) : '';
    const post = notes.length ? note(notes.at(-1)) : '';
    const items = keys.map(key => {
      const entry = this.bibliography.get(key);
      if (!entry) { this.note(this.report.missingCitations, key); return { key, label: '??', name: key }; }
      this.cited.add(key);
      return { key, label: this.alphabeticLabel(entry), name: this.citationName(entry) };
    });
    const link = item => plain ? item.label : `<a class="citation" data-key="${esc(item.key)}">${esc(item.label)}</a>`;
    if (command === 'citet' || command === 'textcite') return items.map(item => `${plain ? item.name : esc(item.name)} [${link(item)}${post ? `, ${post}` : ''}]`).join(', ');
    return `[${pre ? `${pre} ` : ''}${items.map(link).join(', ')}${post ? `, ${post}` : ''}]`;
  }

  // -------------------------------------------------------------------------
  // Mathematics

  prepareMath(body) {
    let tex = body;
    tex = tex.replace(/\\(Cref|cref|ref|eqref|labelcref|autoref|pageref|catref)\*?\s*\{([^}]+)\}/g, (_, command, keys) => {
      const list = keys.split(',').map(k => k.trim()).filter(Boolean);
      if (command === 'catref') return `\\text{(Cat${this.referenceText('ref', list)})}`;
      return `\\text{${this.referenceText(command, list)}}`;
    });
    tex = tex.replace(/\\(citet|citep|cite)\s*((?:\[[^\]]*\])*)\s*\{([^}]+)\}/g, (_, command, notes, keys) => {
      const list = [...notes.matchAll(/\[([^\]]*)\]/g)].map(m => m[1]);
      return `\\text{${this.citationHtml(command, list, keys.split(',').map(k => k.trim()), true)}}`;
    });
    tex = tex.replace(/\\(bastiaan|tashi|denischarles)\s*\{(?:[^{}]|\{[^{}]*\})*\}/g, () => { this.report.authorNotes++; return ''; });
    tex = tex.replace(/\\(qedhere|qednow)\b/g, '');
    return tex;
  }

  // Split an aligned body into top-level rows separated by \\.
  splitRows(tex) {
    const rows = []; let depth = 0, envDepth = 0, start = 0;
    for (let i = 0; i < tex.length; i++) {
      if (tex.startsWith('\\begin{', i)) { envDepth++; i = tex.indexOf('}', i); continue; }
      if (tex.startsWith('\\end{', i)) { envDepth--; i = tex.indexOf('}', i); continue; }
      const c = tex[i];
      if (c === '\\' && tex[i + 1] === '\\' && depth === 0 && envDepth === 0) { rows.push(tex.slice(start, i)); i++; start = i + 1; continue; }
      if (c === '\\') { i++; continue; }
      if (c === '{') depth++; else if (c === '}') depth--;
    }
    rows.push(tex.slice(start));
    return rows;
  }

  numberEquation(labels) {
    const label = labels.find(l => this.labels.get(l)?.kind === 'equation') || labels[0];
    this.counters.step('equation');
    const simulated = this.counters.format('equation');
    const printed = label ? this.labels.get(label)?.number : null;
    if (printed) {
      if (printed !== simulated) this.report.numbering.push({ label, kind: 'equation', simulated, printed, file: this.location.file });
      this.counters.resync('equation', printed);
      return printed;
    }
    return simulated;
  }

  math(body, { display, env = null }) {
    const labels = [];
    let tex = body.replace(/\\label(?:\[[^\]]*\])?\s*\{([^}]+)\}/g, (_, label) => { labels.push(label); this.recordLabel(label); return `\u0000LABEL:${label}\u0000`; });
    tex = this.prepareMath(tex);
    const base = env ? env.replace(/\*$/, '') : null;
    const numbered = env && !env.endsWith('*') && this.location.numbered !== false;
    if (numbered && NUMBERED_SINGLE.has(base)) {
      if (!/\\(?:notag|nonumber)\b/.test(tex) && !/\\tag\b/.test(tex)) {
        const own = labels.filter(l => tex.includes(`\u0000LABEL:${l}\u0000`));
        tex = `${tex}\\tag{${this.numberEquation(own)}}`;
      }
    } else if (numbered && NUMBERED_ROWS.has(base)) {
      tex = this.splitRows(tex).map(row => {
        if (/\\(?:notag|nonumber)\b/.test(row) || /\\tag\b/.test(row) || !row.trim()) return row;
        const own = [...row.matchAll(/\u0000LABEL:([^\u0000]+)\u0000/g)].map(m => m[1]);
        return `${row}\\tag{${this.numberEquation(own)}}`;
      }).join('\\\\');
    }
    // Removing a label can leave a blank line, which TeX would read as \par.
    tex = tex.replace(/\u0000LABEL:[^\u0000]+\u0000/g, '').replace(/\\(?:notag|nonumber)\b/g, '').replace(/\n[ \t\r]*\n/g, '\n');
    const anchors = labels.map(label => `<span class="label-anchor" id="${esc(anchorId(label))}"></span>`).join('');
    if (DIAGRAM_PATTERN.test(tex)) {
      const source = env ? `\\begin{${env}}${tex}\\end{${env}}` : display ? `\\[${tex}\\]` : `$${tex}$`;
      const name = `diagram-${hash(source.replace(/\s+/g, ' ').trim()).slice(0, 20)}`;
      this.diagrams.set(name, { source, display: Boolean(display), env });
      const cls = display ? 'diagram diagram-display' : 'diagram diagram-inline';
      return `${anchors}<span class="${cls}"><img data-diagram="${name}" alt="Commutative diagram; see the PDF for its LaTeX source" loading="lazy"></span>`;
    }
    if (!display) return `${anchors}\\(${esc(tex)}\\)`;
    const content = env && env !== 'displaymath' && env !== 'math' ? `\\begin{${env}}${tex}\\end{${env}}` : `\\[${tex}\\]`;
    return `${anchors}<span class="math-display">${esc(content)}</span>`;
  }

  // Find the end of a math segment opened at `start` (after the delimiter).
  mathEnd(text, start, closer) {
    let depth = 0;
    for (let i = start; i < text.length; i++) {
      const c = text[i];
      if (depth === 0 && text.startsWith(closer, i)) return i;
      if (c === '\\') { i++; continue; }
      if (c === '{') depth++; else if (c === '}') depth--;
    }
    throw new Error(`Unclosed math ${closer} in ${this.location.file}: ${text.slice(start - 20, start + 80)}`);
  }

  // -------------------------------------------------------------------------
  // Text

  // Returns a list of chunks: {t:'i', h} inline, {t:'p'} paragraph break, {t:'b', h} block.
  scan(text, ctx = {}) {
    const out = [];
    let buffer = '';
    const flush = () => { if (buffer) out.push({ t: 'i', h: buffer }); buffer = ''; };
    const push = chunk => { if (chunk.t === 'i') buffer += chunk.h; else { flush(); out.push(chunk); } };
    const pushAll = chunks => chunks.forEach(push);
    let i = 0;
    const n = text.length;
    while (i < n) {
      const c = text[i];
      if (c === '\n') {
        let j = i + 1;
        while (j < n && /[ \t\r]/.test(text[j])) j++;
        if (text[j] === '\n') { push({ t: 'p' }); while (j < n && /\s/.test(text[j])) j++; i = j; continue; }
        buffer += ' '; i++; continue;
      }
      if (c === '$') {
        const display = text[i + 1] === '$';
        const start = i + (display ? 2 : 1), end = this.mathEnd(text, start, display ? '$$' : '$');
        push({ t: 'i', h: this.math(text.slice(start, end), { display }) });
        i = end + (display ? 2 : 1); continue;
      }
      if (c === '\\') {
        const next = text[i + 1];
        if (next === '(' || next === '[') {
          const end = this.mathEnd(text, i + 2, next === '(' ? '\\)' : '\\]');
          push({ t: 'i', h: this.math(text.slice(i + 2, end), { display: next === '[' }) });
          i = end + 2; continue;
        }
        if (/[A-Za-z@]/.test(next || '')) {
          const name = /^[A-Za-z@]+/.exec(text.slice(i + 1))[0];
          let after = i + 1 + name.length;
          const star = text[after] === '*' && !['item'].includes(name);
          if (star) after++;
          const result = this.command(name, star, text, after, ctx);
          pushAll(result.chunks);
          i = result.end;
          // A control word swallows following spaces, unless it produced output that needs them.
          if (result.eatSpace !== false) while (text[i] === ' ' || text[i] === '\t') i++;
          continue;
        }
        // Control symbols
        if (next === '\\') {
          i += 2; if (text[i] === '*') i++;
          const opt = readOptional(text, i); if (opt) i = opt.end;
          push({ t: 'i', h: '<br>' }); continue;
        }
        if (ACCENTS[next] && !/[A-Za-z]/.test(next)) {
          const arg = readArgument(text, i + 2);
          push({ t: 'i', h: esc((this.plainText(arg.value) + ACCENTS[next]).normalize('NFC')) });
          i = arg.end; continue;
        }
        const simple = { ',': ' ', ';': ' ', ':': ' ', '!': '', ' ': ' ', '&': '&amp;', '%': '%', '$': '$', '#': '#', '_': '_', '{': '{', '}': '}', '-': '', '/': '', '@': '', '\n': ' ', '\r': ' ', '\t': ' ', '|': '‖' };
        if (next in simple) { push({ t: 'i', h: simple[next] }); i += 2; continue; }
        this.note(this.report.unknownCommands, `\\${next}`);
        i += 2; continue;
      }
      if (c === '{') {
        const g = readGroup(text, i);
        pushAll(this.scan(g.value, ctx));
        i = g.end; continue;
      }
      if (c === '}') { i++; continue; }
      if (c === '~') { buffer += '&nbsp;'; i++; continue; }
      if (c === '`') { if (text[i + 1] === '`') { buffer += '“'; i += 2; } else { buffer += '‘'; i++; } continue; }
      if (c === "'") { if (text[i + 1] === "'") { buffer += '”'; i += 2; } else { buffer += '’'; i++; } continue; }
      if (c === '-' && text[i + 1] === '-') { if (text[i + 2] === '-') { buffer += '—'; i += 3; } else { buffer += '–'; i += 2; } continue; }
      if (c === '&') { buffer += '&amp;'; i++; continue; }
      if (c === '<') { buffer += '&lt;'; i++; continue; }
      if (c === '>') { buffer += '&gt;'; i++; continue; }
      if (c === '"') { buffer += '&quot;'; i++; continue; }
      buffer += c; i++;
    }
    flush();
    return out;
  }

  paragraphs(chunks) {
    let html = '', paragraph = '';
    const close = () => { if (paragraph.trim()) html += `<p>${paragraph.trim()}</p>`; paragraph = ''; };
    for (const chunk of chunks) {
      if (chunk.t === 'i') paragraph += chunk.h;
      else if (chunk.t === 'p') close();
      else { close(); html += chunk.h; }
    }
    close();
    return html;
  }

  blocks(text, ctx = {}) { return this.paragraphs(this.scan(text, ctx)); }

  inline(text, ctx = {}) {
    return this.scan(text, ctx).map(chunk => chunk.t === 'p' ? ' ' : chunk.h).join('').replace(/\s+/g, ' ').trim();
  }

  plainText(text) {
    return this.inline(text).replace(/<br>/g, ' ').replace(/<[^>]*>/g, '').replace(/&nbsp;/g, ' ').replace(/&amp;/g, '&').replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&quot;/g, '"').replace(/\\\(|\\\)/g, '$').replace(/\s+/g, ' ').trim();
  }

  // -------------------------------------------------------------------------
  // Commands

  command(name, star, text, start, ctx) {
    const chunks = [];
    const done = (end, list = chunks, eatSpace) => ({ chunks: list, end, eatSpace });
    if (name === 'begin') {
      const envGroup = readGroup(text, start);
      const env = envGroup.value;
      const { bodyEnd, end } = findEnvironmentEnd(text, env, envGroup.end);
      return done(end, this.environment(env, text.slice(envGroup.end, bodyEnd), ctx));
    }
    if (name === 'end') { const g = readGroup(text, start); this.note(this.report.unknownEnvironments, `stray \\end{${g?.value}}`); return done(g ? g.end : start); }
    if (name === 'label') {
      const opt = readOptional(text, start); const g = readGroup(text, opt ? opt.end : start);
      this.recordLabel(g.value);
      if (ctx.suppressLabels?.has(g.value)) return done(g.end);
      return done(g.end, [{ t: 'i', h: `<span class="label-anchor" id="${esc(anchorId(g.value))}"></span>` }]);
    }
    if (IGNORED.has(name)) return done(start);
    if (name in IGNORED_WITH_ARGS) {
      let i = start; const opt = readOptional(text, i); if (opt) i = opt.end;
      for (let k = 0; k < IGNORED_WITH_ARGS[name]; k++) i = readArgument(text, i).end;
      return done(i);
    }
    if (name === 'par') return done(start, [{ t: 'p' }]);
    if (name === 'vskip' || name === 'hskip' || name === 'kern') { const m = /^\s*-?[\d.]+\s*(pt|em|ex|mm|cm|in|bp)(\s*(plus|minus)\s*-?[\d.]+\s*(pt|em|ex|fil+))*/.exec(text.slice(start)); return done(start + (m ? m[0].length : 0)); }
    if (AUTHOR_NOTES.has(name)) {
      let i = start; const opt = readOptional(text, i); if (opt) i = opt.end;
      const count = name === 'notehelper' ? 3 : 1;
      for (let k = 0; k < count; k++) i = readArgument(text, i).end;
      this.report.authorNotes++;
      return done(i);
    }
    if (ACCENTS[name] && /^[a-zA-Z]$/.test(name)) {
      const arg = readArgument(text, start);
      return done(arg.end, [{ t: 'i', h: esc((this.plainText(arg.value) + ACCENTS[name]).normalize('NFC')) }], false);
    }
    if (name in SYMBOLS) return done(start, [{ t: 'i', h: SYMBOLS[name] }], !['quad', 'qquad'].includes(name));
    if (name in TEXT_WRAPPERS) {
      let i = start; if (name === 'makebox') { const o = readOptional(text, i); if (o) i = o.end; const o2 = readOptional(text, i); if (o2) i = o2.end; }
      const arg = readArgument(text, i);
      const [open, close] = TEXT_WRAPPERS[name];
      const inner = this.scan(arg.value, ctx);
      if (inner.some(chunk => chunk.t !== 'i')) return done(arg.end, inner, false);
      return done(arg.end, [{ t: 'i', h: `${open}${inner.map(c => c.h).join('')}${close}` }], false);
    }
    if (name === 'textcolor') { const c = readArgument(text, start); const arg = readArgument(text, c.end); return done(arg.end, this.scan(arg.value, ctx), false); }
    if (name === 'texorpdfstring') { const a = readArgument(text, start); const b = readArgument(text, a.end); return done(b.end, this.scan(a.value, ctx), false); }
    if (name === 'href') {
      const url = readGroup(text, start); const arg = readArgument(text, url.end);
      return done(arg.end, [{ t: 'i', h: `<a href="${esc(url.value.replace(/\\([#%&_~])/g, '$1'))}">${this.inline(arg.value, ctx)}</a>` }], false);
    }
    if (name === 'url' || name === 'nolinkurl') {
      const url = readGroup(text, start);
      return done(url.end, [{ t: 'i', h: `<a href="${esc(url.value)}">${esc(url.value)}</a>` }], false);
    }
    if (name === 'footnote') {
      const opt = readOptional(text, start); const arg = readArgument(text, opt ? opt.end : start);
      return done(arg.end, [{ t: 'i', h: `<span class="footnote"><span class="footnote-mark" aria-hidden="true">*</span><span class="footnote-text">${this.inline(arg.value, ctx)}</span></span>` }], false);
    }
    if (['cref', 'Cref', 'ref', 'eqref', 'labelcref', 'autoref', 'pageref', 'nameref', 'catref', 'crefrange', 'Crefrange'].includes(name)) {
      if (name === 'crefrange' || name === 'Crefrange') {
        const a = readGroup(text, start), b = readGroup(text, a.end);
        const first = this.referenceHtml('Cref', [a.value.trim()]), second = this.referenceHtml('ref', [b.value.trim()]);
        return done(b.end, [{ t: 'i', h: `${first} to ${second}` }], false);
      }
      const g = readGroup(text, start);
      const keys = g.value.split(',').map(k => k.trim()).filter(Boolean);
      if (name === 'catref') return done(g.end, [{ t: 'i', h: `(Cat${this.referenceHtml('ref', keys)})` }], false);
      if (name === 'nameref') return done(g.end, [{ t: 'i', h: keys.map(k => `<a class="source-reference" data-label="${esc(k)}">${esc(this.labels.get(k)?.title || k)}</a>`).join(', ') }], false);
      return done(g.end, [{ t: 'i', h: this.referenceHtml(name, keys) }], false);
    }
    if (['cite', 'citep', 'citet', 'textcite', 'parencite'].includes(name)) {
      let i = start; const notes = [];
      for (let o; (o = readOptional(text, i));) { notes.push(o.value); i = o.end; }
      const keys = readGroup(text, i);
      return done(keys.end, [{ t: 'i', h: this.citationHtml(name, notes, keys.value.split(',').map(k => k.trim())) }], false);
    }
    if (['stepcounter', 'refstepcounter', 'setcounter', 'addtocounter'].includes(name)) {
      const counter = readGroup(text, start);
      if (name === 'stepcounter' || name === 'refstepcounter') { this.counters.step(counter.value); return done(counter.end); }
      const value = readGroup(text, counter.end);
      const v = /\\value\{([^}]+)\}/.exec(value.value);
      const number = v ? this.counters.get(v[1]) : Number(value.value.trim());
      if (name === 'setcounter') this.counters.set(counter.value, number); else this.counters.set(counter.value, this.counters.get(counter.value) + number);
      return done(value.end);
    }
    if (['section', 'subsection', 'subsubsection', 'paragraph', 'subparagraph', 'chapter'].includes(name)) {
      const opt = readOptional(text, start);
      const title = readGroup(text, opt ? opt.end : start);
      let i = title.end;
      // Attach an immediately following label to the heading.
      const labelMatch = /^\s*\\label(?:\[[^\]]*\])?\{([^}]+)\}/.exec(text.slice(i));
      let id = '';
      if (labelMatch) { id = labelMatch[1]; this.recordLabel(id); i += labelMatch[0].length; }
      if (name === 'paragraph' || name === 'subparagraph') return done(i, [{ t: 'p' }, { t: 'i', h: `<strong class="paragraph-heading"${id ? ` id="${esc(anchorId(id))}"` : ''}>${this.inline(title.value, ctx)}</strong> ` }]);
      let number = '';
      if (!star && name === 'subsection') { this.counters.step('subsection'); number = this.counters.format('subsection'); this.checkNumber(id, number, 'subsection'); }
      if (!star && (name === 'section' || name === 'chapter')) this.note(this.report.unknownCommands, `unexpected \\${name} inside a unit`);
      const level = name === 'subsubsection' || (name === 'subsection' && star && ctx.unnumberedSections) ? 3 : 2;
      const heading = `<h${level} class="${name}-heading"${id ? ` id="${esc(anchorId(id))}"` : ''}>${number ? `<span class="heading-number">${esc(number)}</span> ` : ''}${this.inline(title.value, ctx)}</h${level}>`;
      return done(i, [{ t: 'b', h: heading }]);
    }
    if (name === 'item' || name === 'nameditem') {
      this.note(this.report.unknownCommands, `\\${name} outside a list`);
      return done(start);
    }
    if (name === 'includegraphics') {
      let i = start; const o = readOptional(text, i); if (o) i = o.end; const g = readGroup(text, i);
      this.note(this.report.unknownCommands, '\\includegraphics');
      return done(g.end);
    }
    // A macro from the preamble used in text mode: render it as mathematics.
    if (this.macros[name] !== undefined) {
      const definition = this.macros[name];
      let count = Array.isArray(definition) ? definition[1] : 0;
      let i = start, source = `\\${name}`;
      if (Array.isArray(definition) && definition.length > 2) { const o = readOptional(text, i); if (o) { source += `[${o.value}]`; i = o.end; } count--; }
      for (let k = 0; k < count; k++) { const a = readArgument(text, i); source += `{${a.value}}`; i = a.end; }
      return done(i, [{ t: 'i', h: this.math(source, { display: false }) }], false);
    }
    this.note(this.report.unknownCommands, `\\${name}`);
    return done(start);
  }

  checkNumber(label, simulated, kind) {
    if (!label) return;
    const printed = this.labels.get(label)?.number;
    if (printed && printed !== simulated) this.report.numbering.push({ label, kind, simulated, printed, file: this.location.file });
  }

  // -------------------------------------------------------------------------
  // Environments

  environment(env, body, ctx) {
    if (MATH_ENVIRONMENTS.has(env)) return [{ t: 'i', h: this.math(body, { display: env !== 'math', env }) }];
    if (env === 'tikzcd' || env === 'tikzpicture' || env === 'prooftree') return [{ t: 'i', h: this.math(`\\begin{${env}}${body}\\end{${env}}`, { display: true }) }];
    const theorem = this.counters.theorems.get(env);
    if (theorem) return [{ t: 'b', h: this.result(theorem, body, ctx) }];
    if (env === 'proof') return [{ t: 'b', h: this.proof(body, ctx) }];
    if (env === 'itemize' || env === 'enumerate' || env === 'description') return [{ t: 'b', h: this.list(env, body, ctx) }];
    if (env === 'framed') return [{ t: 'b', h: `<div class="framed">${this.blocks(body, ctx)}</div>` }];
    if (env === 'quote' || env === 'quotation') return [{ t: 'b', h: `<blockquote>${this.blocks(body, ctx)}</blockquote>` }];
    if (env === 'center' || env === 'flushleft' || env === 'flushright') return [{ t: 'b', h: `<div class="${env}">${this.blocks(body, ctx)}</div>` }];
    if (env === 'minipage') { const g = readGroup(body, 0); return [{ t: 'b', h: `<div class="minipage">${this.blocks(g ? body.slice(g.end) : body, ctx)}</div>` }]; }
    if (env === 'abstract') return [{ t: 'b', h: `<div class="abstract">${this.blocks(body, ctx)}</div>` }];
    if (env === 'KeepFromToc') return [];
    this.note(this.report.unknownEnvironments, env);
    return [{ t: 'b', h: `<div class="environment environment-${esc(slug(env))}">${this.blocks(body, ctx)}</div>` }];
  }

  // Labels attached to this environment itself, not to nested items or equations.
  topLevelLabels(body) {
    const labels = []; let depth = 0, env = 0;
    for (let i = 0; i < body.length; i++) {
      if (body.startsWith('\\begin{', i)) { env++; i = body.indexOf('}', i); continue; }
      if (body.startsWith('\\end{', i)) { env--; i = body.indexOf('}', i); continue; }
      if (body[i] === '$') { // skip inline math
        const display = body[i + 1] === '$';
        try { i = this.mathEnd(body, i + (display ? 2 : 1), display ? '$$' : '$') + (display ? 1 : 0); } catch { }
        continue;
      }
      if (body.startsWith('\\label', i) && depth === 0 && env === 0) {
        const m = /^\\label(?:\[[^\]]*\])?\{([^}]+)\}/.exec(body.slice(i));
        if (m) { labels.push(m[1]); i += m[0].length - 1; continue; }
      }
      if (body.startsWith('\\item', i) || body.startsWith('\\nameditem', i)) break;
      if (body[i] === '\\') { i++; continue; }
      if (body[i] === '{') depth++; else if (body[i] === '}') depth--;
    }
    return labels;
  }

  result(theorem, rawBody, ctx) {
    let body = rawBody;
    const opt = readOptional(body, 0);
    let note = '';
    if (opt && /^\s*\[/.test(body)) { note = opt.value; body = body.slice(opt.end); }
    const labels = this.topLevelLabels(body);
    for (const label of labels) this.recordLabel(label);
    let number = '';
    if (theorem.counter) {
      this.counters.step(theorem.counter);
      number = this.counters.format(theorem.counter);
      const printed = labels.map(l => this.labels.get(l)?.number).find(Boolean);
      if (printed) {
        if (printed !== number) this.report.numbering.push({ label: labels[0], kind: theorem.env, simulated: number, printed, file: this.location.file });
        this.counters.resync(theorem.counter, printed);
        number = printed;
      }
    }
    const topLevel = !ctx.nested;
    const record = { env: theorem.env, name: theorem.name, number, labels, primary: labels[0] || null, noteTex: note, chapterId: this.location.chapterId, sectionId: this.location.sectionId, file: this.location.file };
    const inner = { ...ctx, nested: true, suppressLabels: new Set(labels) };
    const noteHtml = note ? this.inline(note, inner) : '';
    record.notePlain = note ? this.plainText(note) : '';
    let content = this.blocks(body, inner);
    const style = /underlined/.test(theorem.style) ? ` theorem-underlined` : '';
    const italic = /plain|theorem/.test(theorem.style) ? ' theorem-plain' : ' theorem-definition';
    const headingText = `${theorem.name}${number ? ` ${number}` : ''}`;
    const nameHtml = record.primary && topLevel ? `<a class="theorem-name entry-link" data-entry-label="${esc(record.primary)}">${esc(headingText)}</a>` : `<span class="theorem-name">${esc(headingText)}</span>`;
    const head = `<span class="theorem-head">${nameHtml}${noteHtml ? ` <span class="theorem-note">(${noteHtml})</span>` : ''}.</span> `;
    content = content.startsWith('<p>') ? `<p>${head}${content.slice(3)}` : `<p>${head}</p>${content}`;
    const ids = labels.map((label, index) => index ? `<span class="label-anchor" id="${esc(anchorId(label))}"></span>` : '').join('');
    const html = `<div class="theorem-block${italic}${style}" data-kind="${esc(theorem.env)}"${record.primary ? ` id="${esc(anchorId(record.primary))}"` : ''}>${ids}${content}</div>`;
    record.html = html;
    if (topLevel) {
      ctx.results?.push(record);
      if (ctx.state) ctx.state.lastResult = record;
    }
    return html;
  }

  proof(rawBody, ctx) {
    let body = rawBody;
    const opt = readOptional(body, 0);
    let title = 'Proof';
    let owner = null;
    if (opt && /^\s*\[/.test(body)) {
      title = this.inline(opt.value, { ...ctx, nested: true });
      body = body.slice(opt.end);
      const referenced = [...opt.value.matchAll(/\\[cC]ref\{([^}]+)\}/g)].flatMap(m => m[1].split(',')).map(s => s.trim());
      if (referenced.length === 1) owner = { label: referenced[0], explicit: true };
    }
    const inner = { ...ctx, nested: true, state: { lastResult: null } };
    const content = this.blocks(body, inner);
    const html = `<details class="proof" open><summary>${title}</summary><div class="proof-content">${content}</div></details>`;
    if (!ctx.nested && ctx.state) {
      const last = ctx.state.lastResult;
      ctx.proofs?.push({ owner: owner?.label || last?.primary || null, explicit: Boolean(owner), html });
      ctx.state.lastResult = null; // a second proof needs an explicit owner
    }
    return html;
  }

  splitItems(body) {
    const items = []; let depth = 0, env = 0, current = null;
    const startItem = (i, kind) => {
      if (current) current.body = body.slice(current.bodyStart, i);
      let j = i + (kind === 'item' ? 5 : 10);
      let label = null, named = null;
      if (kind === 'item') { const o = readOptional(body, j); if (o) { label = o.value; j = o.end; } }
      else { const a = readGroup(body, j); const b = readGroup(body, a.end); named = { text: a.value, label: b.value }; j = b.end; }
      current = { label, named, bodyStart: j };
      items.push(current);
      return j;
    };
    for (let i = 0; i < body.length; i++) {
      if (body.startsWith('\\begin{', i)) { env++; i = body.indexOf('}', i); continue; }
      if (body.startsWith('\\end{', i)) { env--; i = body.indexOf('}', i); continue; }
      if (depth === 0 && env === 0 && body.startsWith('\\item', i) && !/[A-Za-z]/.test(body[i + 5] || '')) { i = startItem(i, 'item') - 1; continue; }
      if (depth === 0 && env === 0 && body.startsWith('\\nameditem', i) && !/[A-Za-z]/.test(body[i + 10] || '')) { i = startItem(i, 'named') - 1; continue; }
      if (body[i] === '\\') { i++; continue; }
      if (body[i] === '{') depth++; else if (body[i] === '}') depth--;
    }
    if (current) current.body = body.slice(current.bodyStart);
    return items;
  }

  enumerateLabel(template, n) {
    // The counter token is the first unbraced 1, i, I, a or A.
    let depth = 0;
    for (let k = 0; k < template.length; k++) {
      const c = template[k];
      if (c === '{') { depth++; continue; }
      if (c === '}') { depth--; continue; }
      if (depth === 0 && '1iIaA'.includes(c)) {
        const value = c === '1' ? String(n) : c === 'a' ? String.fromCharCode(96 + n) : c === 'A' ? String.fromCharCode(64 + n) : (() => { const t = [[10, 'x'], [9, 'ix'], [5, 'v'], [4, 'iv'], [1, 'i']]; let o = '', r = n; for (const [v, l] of t) while (r >= v) { o += l; r -= v; } return c === 'I' ? o.toUpperCase() : o; })();
        return (template.slice(0, k) + value + template.slice(k + 1)).replace(/[{}]/g, '');
      }
    }
    return template.replace(/[{}]/g, '');
  }

  list(env, rawBody, ctx) {
    let body = rawBody;
    const depth = (ctx.listDepth || 0) + 1;
    let template = null;
    const opt = readOptional(body, 0);
    if (opt && /^\s*\[/.test(body)) { template = opt.value; body = body.slice(opt.end); }
    const enumDepth = env === 'enumerate' ? (ctx.enumDepth || 0) + 1 : (ctx.enumDepth || 0);
    if (env === 'enumerate' && !template) template = ['(1)', '(a)', 'i.', 'A.'][Math.min(enumDepth, 4) - 1];
    const inner = { ...ctx, listDepth: depth, enumDepth };
    const items = this.splitItems(body);
    let n = 0;
    const rendered = items.map(item => {
      let label = '', id = '';
      if (item.named) { label = `(${this.plainText(item.named.text)})`; id = item.named.label; this.recordLabel(id); n++; }
      else if (item.label !== null) label = this.inline(item.label, inner);
      else if (env === 'enumerate') { n++; label = esc(this.enumerateLabel(template, n)); }
      else if (env === 'itemize') label = '•';
      let content = this.blocks(item.body, inner);
      if (env === 'description') return `<dt>${label}</dt><dd>${content}</dd>`;
      const mark = `<span class="item-label">${label}</span> `;
      content = content.startsWith('<p>') ? `<p>${mark}${content.slice(3)}` : `${mark}${content}`;
      return `<li${id ? ` id="${esc(anchorId(id))}"` : ''}>${content}</li>`;
    }).join('');
    if (env === 'description') return `<dl class="latex-description">${rendered}</dl>`;
    return `<${env === 'enumerate' ? 'ol' : 'ul'} class="latex-list latex-${env}">${rendered}</${env === 'enumerate' ? 'ol' : 'ul'}>`;
  }
}
