import { topicsZh } from './topics.mjs'
import { termsZh } from './terms.mjs'
import { pathsZh } from './paths.mjs'
import { theoremsZh } from './theorems.mjs'
import { evidenceZh } from './evidence.mjs'

// Related vocabulary helps discovery without making these terms synonyms.
export const relatedZh = {
  density: '量子态', 'bell-state': '量子纠缠', catalysis: '量子纠缠',
  'knill-laflamme': '量子纠错码', 'bit-flip-code': '量子纠错码', 'css-encoder': '量子纠错码',
  toffoli: '量子门', 'multi-control': '量子门',
}

// Localize words embedded in displays without maintaining duplicate equations.
const formulaWords = {
  'by LOCC': '通过 LOCC', 'but': '但', 'record': '记录', 'inputs': '种输入',
  'settings': '种测量设置', 'clones': '克隆', 'and': '和',
}
export const localizeFormula = equation => equation.replace(/\b(?:by LOCC|but|record|inputs|settings|clones|and)\b/g,
  word => formulaWords[word])

export const subjects = {
  'Quantum information': '量子信息', 'Quantum communication': '量子通信',
  'Quantum computation': '量子计算', 'Quantum algorithms': '量子算法',
  'Quantum error correction': '量子纠错', 'Quantum tomography': '量子层析',
  'Information foundations': '信息论基础', 'Hamiltonian simulation': '哈密顿量模拟',
  'Infinite-dimensional systems': '无限维系统',
}

function required(table, id, fields) {
  const item = table[id]
  if (!item || fields.some(key => !item[key])) throw Error('Missing Chinese translation for ' + id)
  return item
}

export function localize({topics, terms, paths}) {
  const translateResults = list => list?.map(proof => {
    const {title, scope} = required(theoremsZh, proof.name, ['title', 'scope'])
    return {...proof, title, scope}
  })
  return {
    topics: topics.map(t => {
      const copy = required(topicsZh, t.id, ['title', 'summary', 'question', 'answer', 'steps', 'caption'])
      if (!subjects[t.subject] || copy.steps.length !== t.steps.length) throw Error('Check topic ' + t.id)
      const {title, summary, question, answer, steps, caption, reference = t.reference} = copy
      return {...t, title, summary, question, answer, steps, caption, reference,
        english: t.title, libraryResults: translateResults(t.libraryResults)}
    }),
    terms: terms.map(t => {
      const {title, meaning} = required(termsZh, t.id, ['title', 'meaning'])
      return {...t, title, meaning, english: t.title, libraryResults: translateResults(t.libraryResults)}
    }),
    paths: paths.map(p => {
      const {title, summary, notes} = required(pathsZh, p.id, ['title', 'summary', 'notes'])
      if (notes.length !== p.steps.length) throw Error('Check path ' + p.id)
      return {...p, title, summary, steps: p.steps.map(([id], i) => [id, notes[i]])}
    }),
  }
}

// Only replace prose. The audit remains authoritative for status, witnesses and links.
export function translateClaim(id, row) {
  const copy = required(evidenceZh, id, row.convention ? ['title', 'scope', 'convention'] : ['title', 'scope'])
  if (row.improvements?.length && (row.improvements.length !== 1 || !copy.improvement)) {
    throw Error('Check improvements for ' + id)
  }
  return {...row, title: copy.title, scope: copy.scope, convention: copy.convention,
    improvements: row.improvements?.map(i => ({...i, description: copy.improvement})),
    correction: row.correction && translateClaim(id + '-correction', row.correction)}
}
