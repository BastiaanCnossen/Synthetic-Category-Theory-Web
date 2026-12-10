import assert from 'node:assert/strict';
import test from 'node:test';
import { diagramPreambleKey } from './diagram-cache.mjs';

const preamble = String.raw`\usepackage{tikz-cd}
% Category Theory Operators
\newcommand{\Name}{old}
\newcommand{\Alias}{\Name}
\newcommand{\Indirect}{\csname Name\endcsname}
\DeclareMathOperator{\Style}{Style}
% Miscellaneous
\tikzset{every label/.style={blue,font=\Style}}`;
const change = (a, b, source) =>
  diagramPreambleKey(preamble)(source) !== diagramPreambleKey(preamble.replace(a, b))(source);

test('notation tracks direct and transitive uses, additions and removals', () => {
  assert.equal(change('{old}', '{new}', '\\Name'), true);
  assert.equal(change('{old}', '{new}', '\\Alias'), true);
  assert.equal(change('{old}', '{new}', '\\Unrelated'), false);
  assert.equal(change('\\newcommand{\\Name}{old}', '', '\\Alias'), true);
  assert.equal(change('\\newcommand{\\Name}{old}', '\n% explanatory comment\n\\newcommand{\\Extra}{new}\n\\newcommand{\\Name}{old}', '\\Alias'), false);
});

test('global settings and commands used by shared settings invalidate every diagram', () => {
  assert.equal(change('blue', 'red', 'x'), true);
  assert.equal(change('{Style}', '{OtherStyle}', 'x'), true);
  assert.equal(change('{tikz-cd}', '{other-package}', 'x'), true);
});

test('dynamic control sequences, environments and unsupported declarations stay conservative', () => {
  assert.equal(change('{old}', '{new}', '\\csname Name\\endcsname'), true);
  assert.equal(change('{old}', '{new}', '\\Indirect'), true);
  assert.equal(change('{old}', '{new}', '\\begin{Name}x\\end{Name}'), true);
  for (const extra of ['\\newcommand{\\X}{x}\\global\\def\\Y{y}', '\\newcommand{\\X}{unfinished', '\\iftrue']) {
    const complex = preamble.replace('% Miscellaneous', extra + '\n% Miscellaneous');
    assert.equal(diagramPreambleKey(complex)('x'), complex);
  }
  assert.equal(diagramPreambleKey('other preamble')('x'), 'other preamble');
});
