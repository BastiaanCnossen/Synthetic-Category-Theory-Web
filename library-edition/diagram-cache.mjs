import { readGroup, stripComments } from './latex.mjs';

// This marked block in the SCT preamble contains ordinary notation declarations.
// Packages, font settings, TikZ styles, and all other preamble code stay shared.
const declaration = /^\\(newcommand|renewcommand|DeclareMathOperator)\*?\s*(?:\{\\([A-Za-z]+)\}|\\([A-Za-z]+))\s*(?:\[[0-9]\])?\s*/;
const indirect = /\\(?:csname|ifcsname|@nameuse|@namedef|@ifundefined|ifcsundef|ifcsdef|csuse|csdef|UseName|IfDocumentCommandExistsTF|input|include|includegraphics|scantokens|catcode)\b|\^\^/;

function commandNames(text) {
  const names = [...text.matchAll(/\\([A-Za-z@]+)/g)].map(match => match[1]);
  for (const [, env] of text.matchAll(/\\(?:begin|end)\s*\{([A-Za-z]+)\}/g)) names.push(env, 'end' + env);
  return names;
}

export function diagramPreambleKey(preamble) {
  const full = () => preamble;
  const lines = preamble.split(/\r?\n/);
  const start = lines.indexOf('% Category Theory Operators');
  const end = lines.indexOf('% Miscellaneous', start + 1);
  if (start < 0 || end < 0) return full;

  const owners = new Map(), definitions = new Map();
  for (let i = start + 1; i < end; i++) {
    const line = stripComments(lines[i]).trim();
    lines[i] = line;
    if (!line || /^\\usepackage\{[\w,-]+\}$|^\\let\\[A-Za-z]+\\relax$/.test(line)) continue;
    const match = declaration.exec(line);
    if (!match) return full;
    let group;
    try { group = readGroup(line, match[0].length); } catch { return full; }
    if (!group || group.end !== line.length) return full;
    if (match[1] === 'renewcommand') continue; // May override a package command.
    const name = match[2] || match[3];
    if (definitions.has(name)) return full;
    owners.set(i, name);
    definitions.set(name, group.value);
  }

  const shared = lines.filter((_, i) => !owners.has(i)).join('\n');
  // The named-item helper looks up LaTeX's current enumeration counter.
  const staticShared = shared.replace(/\\csname (?:the|p@)\\@enumctr\\endcsname/g, '');
  if (indirect.test(staticShared)) return full;
  const sharedNames = commandNames(shared);
  for (const name of definitions.keys()) if (name.startsWith('the')) sharedNames.push(name);
  return source => {
    if (indirect.test(source)) return preamble;
    const pending = [...sharedNames, ...commandNames(source)];
    const needed = new Set();
    while (pending.length) {
      const name = pending.pop();
      if (!definitions.has(name) || needed.has(name)) continue;
      needed.add(name);
      const body = definitions.get(name);
      if (indirect.test(body)) return preamble;
      pending.push(...commandNames(body));
    }
    return lines.filter((line, i) => (i <= start || i >= end || line) &&
      (!owners.has(i) || needed.has(owners.get(i)))).join('\n');
  };
}
