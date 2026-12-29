import { readFileSync, writeFileSync, mkdirSync, copyFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { topics, terms } from './catalog.mjs'
import { paths, connections } from './paths.mjs'
import { localize, localizeFormula, relatedZh, subjects, translateClaim } from './locales/zh/catalog.mjs'
import { uiZh } from './locales/zh/ui.mjs'
import * as art from './art.mjs'
import { site, repo, metadata, versionLink, sitemap, notFound } from './publishing.mjs'

const here = fileURLToPath(new URL('.', import.meta.url))
const read = file => readFileSync(here + '../' + file, 'utf8')
const write = (file, data) => writeFileSync(here + 'dist/' + file, data)
const quantum = JSON.parse(read('audit/quantum.json'))
const paper = JSON.parse(read('audit/claims.json'))
const escape = s => s.replaceAll('&', '&amp;').replaceAll('<', '&lt;').replaceAll('>', '&gt;')
const list = (items, render) => items.map(render).join('')
const icon = (path, name) => `<svg class="icon ${name}" width="20" height="20" viewBox="0 0 24 24"
  fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round"
  stroke-linejoin="round" aria-hidden="true"><path d="${path}"/></svg>`
const arrow = icon('M4 12h16m-7-7 7 7-7 7', 'arrow')
const back = icon('M20 12H4m7-7-7 7 7 7', 'back-icon')
const external = icon('M6 18 18 6M6 6h12v12', 'external')
const chevron = icon('m6 9 6 6 6-6', 'chevron')
const book = icon('M12 6Q8 3 2 5v14q6-2 10 1 4-3 10-1V5q-6-2-10 1v14', 'book')
const github = '<svg aria-hidden="true" viewBox="0 0 24 24" fill="currentColor" width="19" height="19"><path d="M12 .5a12 12 0 0 0-3.8 23.4c.6.1.8-.3.8-.6v-2.2c-3.3.7-4-1.4-4-1.4-.5-1.4-1.3-1.8-1.3-1.8-1.1-.7.1-.7.1-.7 1.2.1 1.8 1.2 1.8 1.2 1.1 1.9 2.8 1.4 3.5 1 .1-.8.4-1.3.8-1.6-2.7-.3-5.5-1.3-5.5-6a4.6 4.6 0 0 1 1.3-3.2c-.1-.3-.6-1.6.1-3.3 0 0 1-.3 3.3 1.2a11.5 11.5 0 0 1 6 0c2.3-1.5 3.3-1.2 3.3-1.2.7 1.7.2 3 .1 3.3a4.6 4.6 0 0 1 1.3 3.2c0 4.7-2.8 5.7-5.5 6 .5.4.8 1.1.8 2.2v3.3c0 .3.2.7.8.6A12 12 0 0 0 12 .5Z"/></svg>'

mkdirSync(here + 'dist', { recursive: true })
for (const file of ['app.js', 'ranking.js', 'reading.js']) copyFileSync(here + file, here + 'dist/' + file)
// Keep the stylesheet and its fonts portable to a file:// preview.
const fonts = list(['normal', 'italic'], style => list(['latin-ext', 'latin'], subset => {
  const file = `newsreader-500-${style === 'italic' ? 'italic-' : ''}${subset}.woff2`
  const data = readFileSync(here + 'fonts/' + file).toString('base64')
  return `@font-face {
    font-family: Newsreader;
    font-style: ${style};
    font-weight: 500;
    font-display: swap;
    src: url(data:font/woff2;base64,${data}) format("woff2");
  }`
}))
write('style.css', `/*! ${read('portal/fonts/OFL.txt')} */\n${fonts}\n${read('portal/style.css')}`)
write('mark.svg', art.mark)
write('orbit.svg', art.orbit())
for (const t of topics) write(t.id + '.svg', art[t.id] ?? art.illustrations[t.id])

const english = {topics, terms, paths}
const chinese = localize(english)
mkdirSync(here + 'dist/zh', {recursive: true})
const enIndex = buildLocale(english, false)
const zhIndex = buildLocale(chinese, true)

// Both editions search the same subjects, references and evidence titles.
// The display title and alternate title trade places when changing languages.
const zhById = new Map(zhIndex.map(row => [row[2], row]))
for (const en of enIndex) {
  const zh = zhById.get(en[2])
  const related = [...new Set([en[5], zh[5], relatedZh[en[2]]].filter(Boolean))].join(' ')
  en[5] = zh[5] = related
  en[6] = zh[0]
  zh[6] = en[0]
}
write('search.js', 'const searchIndex = ' + JSON.stringify(enIndex))
write('zh/search.js', 'const searchIndex = ' + JSON.stringify(zhIndex))
write('404.html', notFound(art.mark))
write('sitemap.xml', sitemap(['index', ...enIndex.map(row => row[2])]))
for (const image of ['share-en.png', 'share-zh.png']) copyFileSync(here + image, here + 'dist/' + image)

function trZh(key) {
  if (!Object.hasOwn(uiZh, key)) throw Error('Missing Chinese label: ' + key)
  return uiZh[key]
}

function buildLocale({topics, terms, paths}, zh) {
  const entries = new Map([...terms, ...topics].map(t => [t.id, t]))
  const pages = new Map([...entries, ...paths.map(p => [p.id, p])])
  const prefix = zh ? 'zh/' : ''
  const root = zh ? '../' : ''
  const other = zh ? '../' : 'zh/'
  const otherLang = zh ? 'en' : 'zh-CN'
  const tr = key => zh ? trZh(key) : key
  const subjectTitle = subject => zh ? subjects[subject] : subject
  const englishTitle = t => zh && !t.title.includes(t.english.replace(/ Theorem$/, '')) ?
    `<small class="english-title" lang="en">${t.english}</small>` : ''
  const claim = id => zh ? translateClaim(id, quantum[id] || paper[id]) : quantum[id] || paper[id]

  const nav = {index: tr('Home'), paths: tr('Learning paths'), pinnacles: tr('Pinnacles'), dictionary: tr('Dictionary'), errata: tr('Errata')}
  const glass = '<svg width="21" height="21" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" aria-hidden="true"><circle cx="10.5" cy="10.5" r="7.5"/><path d="M16 16l5 5"/></svg>'
  const search = placeholder => `<div class="search">${glass}
    <input type="search" aria-label="${tr('Search the library')}" aria-controls="matches" aria-keyshortcuts="/"
      placeholder="${placeholder}" autocomplete="off">
    <kbd>/</kbd><span class="sr-only" role="status"></span><div class="hits" id="matches" hidden></div></div>`

  function page(id, title, section, html) {
    write(prefix + id + '.html', `<!doctype html>
  <html lang="${zh ? 'zh-CN' : 'en'}"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
  <title>${title} · FQFP</title><link rel="icon" href="${root}mark.svg"><link rel="stylesheet" href="${root}style.css">
  ${metadata(id, title, zh, pages.get(id))}
  <script defer src="search.js"></script><script defer src="${root}ranking.js"></script>
  <script defer src="${root}reading.js"></script><script defer src="${root}app.js"></script></head>
  <body><a class="skip" href="#main">${tr('Skip to content')}</a><header><div class="wrap bar">
  <a class="brand" href="index.html"><img src="${root}mark.svg" width="37" height="37" alt="">FQFP</a>
  <span class="project">${zh ? '量子信息与计算<br>形式化项目' : 'Foresight Quantum<br>Formalization Projects'}</span>
  <nav aria-label="${tr('Main')}">${list(Object.entries(nav), ([key,label]) =>
      `<a href="${key}.html" ${section === key ? 'aria-current="page"' : ''}>${key === 'paths' && !zh ? '<span>Learning </span>Paths' : label}</a>`)}</nav>
  <div class="tools"><a class="language" lang="${otherLang}" hreflang="${otherLang}" href="${other}${id}.html" aria-label="${zh ? 'English' : '简体中文'}">${zh ? 'EN' : '中文'}</a>${id === 'index' ? '' : `<button id="find" aria-label="${tr('Search the library')}" aria-haspopup="dialog" aria-keyshortcuts="/">${glass}</button>`}
  <a class="api" href="${site}docs/" aria-label="${zh ? 'Lean API 文档' : 'Lean API Docs'}">API<span>${zh ? '文档' : 'Docs'}</span></a>
  <a aria-label="GitHub" href="${repo}">${github} <span>GitHub</span> ${external}</a></div>
  </div></header>
  ${id === 'index' ? '' : `<dialog aria-label="${tr('Search the library')}">${search(tr('Search library…'))}<button id="close">${tr('Close')}</button></dialog>`}
  <main class="wrap" id="main">${html}</main>
  <footer class="wrap"><span>Foresight Quantum Formalization Projects</span>
  ${versionLink(zh, id.startsWith('source-') ? title : null)}
  <a href="https://brycet233.github.io/TrotterZoo/">TrotterZoo ${external}</a></footer>
  </body></html>`)
  }

  // Local source views keep the prototype usable offline. Resolve links from the
  // checked-out files so that a moved declaration cannot silently retain an old line.
  const sources = new Map()
  const locations = new Map()
  const product = 'FQFP/Analysis/Normed/Algebra/ProductFormula/'
  const files = [
    ...['Entanglement', 'Simulation', 'Alberti', 'QuantumInformation', 'ErrorCorrection', 'CliffordCSS',
        'MultiControl', 'Measurement', 'ProductFormula'].map(name => 'audit/' + name + '.lean'),
    ...['ResourceTheory/LOCCSeparable', 'ResourceTheory/LOCCTranscript', 'Teleportation/BellDensity',
        'Channel/Capacity/ProductStateCapacity', 'ErrorCorrection/Projector', 'Error/Alberti',
        'Error/QDrift'].map(name => 'FQFP/CQM/Qudit/' + name + '.lean'),
    'FQFP/QuantumProgram/Circuit/Syndrome.lean',
    'FQFP/CQM/NormalState/OscillatorMeasurement.lean',
    ...['ErrorBounds', 'Suzuki/QuinticPrefactor', 'Suzuki/SepticGlobalError'].map(name => product + name + '.lean'),
    ...topics.map(t => t.source).filter(Boolean),
    ...[...topics, ...terms].flatMap(t => (t.libraryResults || []).map(result => result.file)),
    ...terms.map(t => t.file),
  ]
  for (const file of new Set(files)) {
    const id = 'source-' + file.slice(0, -5).replaceAll('/', '-')
    const lines = read(file).split(/\r?\n/)
    sources.set(file, id)
    // Keep the full name, including inline qualifiers and literal '?' characters.
    // This small indexer covers the named namespaces in the selected modules.
    const namespaces = []
    for (const [i, line] of lines.entries()) {
      const open = line.match(/^namespace (\S+)/)
      if (open) namespaces.push(open[1])
      const close = line.match(/^end (\S+)/)
      if (close && close[1] === namespaces.at(-1)) namespaces.pop()
      const decl = line.match(/^(?:@\[[^\]]+\] |public |noncomputable )*(?:def|abbrev|structure|inductive|theorem|lemma) (\S+)/)
      if (!decl) continue
      const name = [...namespaces, decl[1]].join('.')
      if (!locations.has(name)) locations.set(name, [])
      locations.get(name).push({file, href: `${id}.html#L${i+1}`})
    }
    page(id, file, '', `<section class="source">
      <h1>${file}</h1>
      <div class="source-tools">
        <a class="return" href="index.html">${back} ${tr('Library')}</a>
        <strong>${file.split('/').at(-1)}</strong>
        <button id="copy-name" hidden>${tr('Copy name')}</button>
        <label hidden><input type="checkbox" id="wrap-code"> ${tr('Wrap lines')}</label>
      </div>
      <p id="line-help">${tr('Use the up and down arrow keys to move between lines. Select a line number to link to it.')}</p>
      <a class="skip" href="#after-code">${tr('Skip source code')}</a>
      <pre tabindex="0" aria-label="${tr('Lean source')}" aria-describedby="line-help">${list(lines, (line,i) =>
        `<span id="L${i+1}"><a tabindex="-1" href="#L${i+1}">${i+1}</a>${escape(line).replace(
          /^(\s*(?:@\[[^\]]+\] |public |noncomputable )*)(def|theorem|lemma|abbrev|structure|inductive|namespace|import)\b/, '$1<b>$2</b>')}\n</span>`)}</pre>
      <a class="back" id="after-code" href="#main">${back} ${tr('Back to file header')}</a></section>`)
  }

  function declaration(name, file) {
    const matches = (locations.get(name) || []).filter(m => !file || file === m.file)
    if (matches.length !== 1) throw Error(`Expected one local source for ${name}, found ${matches.length}`)
    return `<a class="lean" href="${matches[0].href}"><code>${name}</code>${arrow}</a>`
  }

  const index = []
  const term = id => terms.find(t => t.id === id)
  const termLink = t => `<a href="${t.id}.html">${t.title}${arrow}</a>`
  const studies = topics.filter(t => t.caseStudy)
  const guidePairs = new Map()
  for (const study of studies.filter(t => t.relatedGuide)) {
    guidePairs.set(study.id, entries.get(study.relatedGuide))
    guidePairs.set(study.relatedGuide, study)
  }
  const related = new Map(terms.map(t => [t.id, new Set()]))
  for (const group of connections) {
    for (const id of group) {
      if (!related.has(id)) throw Error('Unknown dictionary term ' + id)
      for (const other of group) if (other !== id) related.get(id).add(other)
    }
  }
  const tracks = paths.map(path => {
    const steps = path.steps.map(([id, note]) => {
      if (!entries.has(id)) throw Error(`Unknown step ${id} in ${path.id}`)
      return { item: entries.get(id), note }
    })
    const terms = new Set(steps.flatMap(({item}) => item.terms || [item.id]))
    return { ...path, steps, terms: [...terms] }
  })
  const guidesFor = id => topics.filter(t => t.terms.includes(id))
  const pathsFor = id => tracks.filter(p => p.terms.includes(id))
  const pathList = `<div class="path-list">${list(tracks, (p, i) =>
      `<a href="${p.id}.html"><span>${String(i + 1).padStart(2, '0')}</span>
        <strong>${p.title}</strong><small>${p.steps.length}${zh ? ' 个步骤' : ' steps'}</small>${arrow}</a>`)}</div>`
  function pathNavigation(id) {
    return list(tracks, p => {
      const position = p.steps.findIndex(step => step.item.id === id)
      if (position === -1) return ''
      const previous = p.steps[position - 1]?.item
      const next = p.steps[position + 1]?.item
      return `<section class="continue-path" data-path="${p.id}">
        <a href="${p.id}.html">${book} ${p.title}</a>
        <span>${zh ? `第 ${position + 1} 步，共 ${p.steps.length} 步` : `Step ${position + 1} of ${p.steps.length}`}</span>
        <p hidden>${p.steps[position].note}</p>
        <div>${previous ? `<a href="${previous.id}.html?path=${p.id}">${back} ${previous.title}</a>` : ''}
        ${next ? `<a href="${next.id}.html?path=${p.id}">${tr('Next')} · ${next.title} ${arrow}</a>`
          : `<a href="paths.html">${tr('All learning paths')} ${arrow}</a>`}</div>
      </section>`
    })
  }
  const pinnacles = topics.filter(t => !t.caseStudy)
  const groups = Object.entries(Object.groupBy(pinnacles, t => t.subject))
  const subjectId = subject => subject.toLowerCase().replaceAll(' ', '-')
  const featured = ['teleportation', 'qdrift', 'no-cloning'].map(id => topics.find(t => t.id === id))
  const cards = list(featured, t => `<a class="card ${t.id}" href="${t.id}.html">
    <img src="${root}${t.id}.svg" alt="" width="400" height="150">
    <div><h3>${t.title}${arrow}</h3><p>${t.summary}</p>
      <span class="subject">${book}${subjectTitle(t.subject)}</span></div></a>`)
  const heading = (label, id) => `<div class="section-title"><h2>${label}</h2>
    <a href="${id}.html">${tr(id === 'pinnacles' ? 'All pinnacles' : 'Full dictionary')} ${arrow}</a></div>`
  page('index', tr('Quantum Library'), 'index', `
    <section class="hero">
      <h1>${zh ? '量子<em>图书馆</em>' : 'Quantum <em>Library</em>'}</h1>
      <img src="${root}orbit.svg" class="orbit" width="600" height="390" alt="">
      <p>${tr('Explore quantum information and computation through key results, definitions, and their proofs in Lean 4.')}</p>
      ${search(tr('Search topics, terms, or Lean…'))}
    </section>
    <section class="shelf">${heading(tr('Featured pinnacles'), 'pinnacles')}<div class="cards">${cards}</div></section>
    <section class="shelf"><div class="section-title"><h2>${tr('Explore by question')}</h2>
      <a href="paths.html">${tr('Learning paths')} ${arrow}</a></div>${pathList}</section>
    <section class="shelf"><h2>${tr('Browse by subject')}</h2><div class="term-grid">
      ${list(groups, ([subject]) => `<a href="pinnacles.html#${subjectId(subject)}">${subjectTitle(subject)}${arrow}</a>`)}
    </div></section>
    <section class="shelf">${heading(tr('Key definitions'), 'dictionary')}<div class="term-grid">
    ${list(['bell-state','diamond-norm','fidelity','channel','density','trace-norm'], id => termLink(term(id)))}</div></section>`)

  const topicLink = t => `<a class="row ${t.id}" href="${t.id}.html">
    <img src="${root}${t.id}.svg" width="400" height="150" alt=""><div><h3>${t.title}</h3><p>${t.question}</p></div>${arrow}</a>`
  index.push(['Pinnacles', 'Index', 'pinnacles', 'guide guides results 专题 导读'])
  page('pinnacles', tr('Pinnacles'), 'pinnacles', `<section class="listing"><h1>${tr('Pinnacles')}</h1>
    <p>${zh ? `从一个问题出发，读懂关键结论并查看形式化证明。这里收录了 ${groups.length} 个学科的 ${pinnacles.length} 项成果。` : `Each pinnacle guides you from a question to a key result and its formal proof. Explore ${pinnacles.length} results across ${groups.length} subjects.`}</p>
    <nav class="term-grid" aria-label="${tr('Subjects')}">${list(groups, ([subject]) =>
      `<a href="#${subjectId(subject)}">${subjectTitle(subject)}${chevron}</a>`)}</nav>
    ${list(groups, ([subject, entries]) => `<section id="${subjectId(subject)}"><h2>${subjectTitle(subject)}</h2>
      ${list(entries, topicLink)}</section>`)}
    <h2>${tr('Related case studies')}</h2>${list(studies, topicLink)}</section>`)

  index.push(['Learning Paths', 'Index', 'paths', '学习路径 学习路线 阅读路线 Explore by question'])
  page('paths', tr('Learning Paths'), 'paths', `<section class="listing"><h1>${tr('Learning Paths')}</h1>
    <p>${tr('Pick a question to follow through the library. Each path suggests a reading order and collects the definitions you’ll meet along the way.')}</p>
    ${pathList}</section>`)
  for (const p of tracks) {
    index.push([p.title, 'Learning path', p.id, '学习路径 ' + p.aliases, [],
      p.steps.map(s => s.item.title).join(' '), '', p.steps.map(s => s.item.id)])
    page(p.id, p.title, 'paths', `<article class="listing path ${p.art}">
      <a class="back" href="paths.html">${back} ${tr('Learning Paths')}</a>
      <div class="intro"><div><h1>${p.title}</h1><p>${p.summary}</p></div>
        <img src="${root}${p.art}.svg" width="400" height="150" alt=""></div>
      <ol>${list(p.steps, ({item, note}) => `<li><a href="${item.id}.html?path=${p.id}">
        <small>${tr(item.terms ? 'Pinnacle' : 'Definition')}</small><h2>${item.title} ${arrow}</h2>
        <p>${note}</p></a></li>`)}</ol>
      <a class="guide-link" href="dictionary.html?guide=${p.id}">${zh ? `查看本路径的全部 ${p.terms.length} 个定义` : `Explore all ${p.terms.length} definitions in this path`} ${arrow}</a>
    </article>`)
  }

  const comparison = `<section class="comparison" hidden>
    <h3>${tr('Compare the bounds')}</h3>
    <p>${tr('Fix λt = 1 and change the number of draws. Both values are upper bounds on the half-diamond error of the averaged channel.')}</p>
    <label for="draws">${tr('Independent draws')} <output id="count" for="draws"></output></label>
    <input id="draws" type="range" min="4" max="64" value="8">
    <div>${tr('Campbell · Eq. (B13)')} <output id="campbell" for="draws"></output></div>
    <div class="track" aria-hidden="true"><span id="campbell-bar"></span></div>
    <div>FQFP · 2/N <output id="fqfp" for="draws"></output></div>
    <div class="track" aria-hidden="true"><span id="fqfp-bar"></span></div>
    <output id="improvement" for="draws"></output>
  </section>`

  const thermalDemo = `<section id="thermal-demo" class="comparison" hidden>
    <h3>${tr('Choose a cutoff')}</h3>
    <p>${zh ? '温度 T 和能级间距 Δ 采用相同的能量单位，取 k<sub>B</sub> = 1、β = 1/T。曲线表示遗漏概率如何随保留能级数增加而变化。' :
      'Use the same energy unit for temperature T and spacing Δ, with k<sub>B</sub> = 1 and β = 1/T. The curve shows the omitted probability as you keep more levels.'}</p>
    <label for="temperature">${tr('Temperature T')} <output for="temperature"></output></label>
    <input id="temperature" type="range" min="0.5" max="5" step="0.1" value="2">
    <label for="spacing">${tr('Level spacing Δ')} <output for="spacing"></output></label>
    <input id="spacing" type="range" min="0.1" max="2" step="0.1" value="1">
    <label for="levels">${tr('Levels kept N')} <output for="levels"></output></label>
    <input id="levels" type="range" min="1" max="20" value="6">
    <div class="plot-title">${tr('Omitted probability')} <output id="cutoff" for="levels"></output></div>
    <svg viewBox="-20 0 420 124" aria-hidden="true">
      <g fill="currentColor" text-anchor="end" font-size="14">
        <text x="6" y="17">1</text><text x="6" y="65">0.5</text><text x="6" y="113">0</text>
      </g>
      <path d="M12 12H388 M12 60H388 M12 108H388" stroke="currentColor" opacity=".22" stroke-dasharray="3 4"/>
      <path id="tail-curve" fill="none" stroke="currentColor" stroke-width="2"/>
      <path id="cutoff-line" stroke="currentColor" stroke-dasharray="3 2"/>
      <circle id="cutoff-point" r="5" fill="currentColor"/>
    </svg>
    <div class="scale"><span>${tr('1 level')}</span><span>${tr('20 levels')}</span></div>
    <div>${tr('Trace distance')} <output id="tail" for="temperature spacing levels"></output></div>
  </section>`

  const claimTitles = {
    'commutator-local': 'Commutator scaling · Theorem 11 and explicit bounds',
    'suzuki-commutator': 'Fourth-order commutator bound · Proposition J.1',
    'suzuki-global-refined': 'Fourth-order global error · Theorem 3.2',
    'qdrift-paths': 'The distribution of sampled paths',
    'qdrift-one-step': 'One step · Eq. (B12)',
    'qdrift-repeated': 'Independent steps · Eq. (B13)',
  }
  const meanings = {
    proved: 'Lean proves the stated claim under the assumptions listed here.',
    refuted: 'A counterexample disproves the original claim.',
    corrected: 'Lean proves the revised claim. The original claim has a separate counterexample.',
    Exact: 'The formal result matches the paper’s claim under the conventions described here.',
    'Implies paper bound': 'The formal bound implies the published bound and may be tighter.',
    'Library theorem': 'This link goes directly to a theorem in the FQFP library.',
  }
  function statusLabel(status) {
    if (!Object.hasOwn(meanings, status)) throw Error('Unknown evidence status ' + status)
    return `<details class="meaning"><summary><span class="status ${status === 'refuted' ? 'warning' : 'ok'}">${tr(status)}</span>${chevron}</summary>
      <p>${tr(meanings[status])}</p></details>`
  }

  function result(row, title, id, keywords) {
    const { witness, statement, library, support = [], improvements = [] } = row
    const names = [statement, witness, ...support, ...improvements.map(i => i.witness),
      ...(typeof library === 'string' ? [library] : Object.keys(library))].filter(Boolean)
    const status = row.status || ({exact: 'Exact', implies: 'Implies paper bound'})[row.relation]
    if (!status || !witness) throw Error('Unsupported evidence for ' + id)
    keywords.titles.push(title)
    keywords.names.push(...names)
    return `<section class="result" id="${id}">
      <div class="result-title"><h3>${escape(title)}</h3>
      ${statusLabel(status)}</div>
      <p>${escape(row.scope)}</p>
      ${row.convention ? `<p class="note">${escape(row.convention)}</p>` : ''}
      ${list(improvements, i => `<p><b>${tr('Improvement.')}</b> ${escape(i.description)}</p>`)}
      <details><summary>${zh ? `Lean 形式化证据 · ${names.length} 条声明` : `Lean evidence · ${names.length} declarations`} ${chevron}</summary>
        ${list(names, name => declaration(name))}</details></section>`
  }

  function erratumResults(t, id, keywords, prefix = id + '-') {
    const row = claim(id)
    const [original, corrected] = t.comparison.map(label => zh ? label.replace(' with ', '，其中 ') : label)
    return result(row, tr('Original statement') + ' · ' + original, prefix + 'original', keywords) +
      result(row.correction, tr('Corrected statement') + ' · ' + corrected, prefix + 'correction', keywords)
  }

  const theorem = proof => `<section class="result"><div class="result-title"><h3>${proof.title}</h3>
    ${statusLabel('Library theorem')}</div><p>${proof.scope}</p>
    ${declaration(proof.name, proof.file)}</section>`

  for (const t of topics) {
    const direct = t.libraryResults || []
    if (!direct.length && !t.claims?.length) throw Error('Missing evidence for ' + t.id)
    const keywords = { titles: direct.map(r => r.title), names: direct.map(r => r.name) }
    const results = list(t.claims || [], id => {
      const row = claim(id)
      if (row.correction) return erratumResults(t, id, keywords)
      return result(row, row.title || claimTitles[id], id, keywords)
    })
    index.push([t.title, t.caseStudy ? 'Case study' : 'Pinnacle', t.id, t.aliases,
      [...new Set(keywords.names)], [subjectTitle(t.subject), t.reference, ...keywords.titles].join(' ')])
    const link = t.url || sources.get(t.source) + '.html'
    const section = t.caseStudy ? 'errata' : 'pinnacles'
    page(t.id, t.title, section, `<article class="${t.id}">
      <a class="back" href="${section}.html${t.caseStudy ? '#' + t.id : ''}">${back} ${nav[section]}</a>
      <div class="intro"><div>
        <h1>${t.title}</h1>${englishTitle(t)}<p>${t.summary}</p><span class="subject">${book}${subjectTitle(t.subject)}</span></div>
        <img src="${root}${t.id}.svg" width="400" height="150" alt=""></div>
      <nav class="sections" aria-label="${tr('On this page')}">
        <a href="#steps">${tr('How it works')}</a><a href="#evidence">${tr('Results &amp; evidence')}</a>
        <a href="#definitions">${tr('Key definitions')}</a><a href="#source">${tr('Source')}</a>
      </nav>
      <div class="columns"><div>
        <h2>${t.question}</h2><p>${t.answer}</p>
        <figure><div>${zh ? localizeFormula(t.equation) : t.equation}</div><figcaption>${t.caption}</figcaption></figure>
        ${t.id === 'qdrift' ? comparison : ''}
        ${t.id === 'thermal-oscillator' ? thermalDemo : ''}
        <h2 id="steps">${tr('How it works')}</h2><ol>${list(t.steps, ([name, body]) =>
          `<li><h3>${name}</h3><p>${body}</p></li>`)}</ol>
        <h2 id="evidence">${tr('Results &amp; evidence')}</h2>
        ${t.caseStudy ? results + list(direct, theorem) : list(direct, theorem) + results}
      </div><aside><h2 id="definitions">${tr('Key definitions')}</h2>${list(t.terms, id => termLink(term(id)))}
        <a class="guide-link" href="dictionary.html?guide=${t.id}">${tr('View in dictionary')} ${arrow}</a>
        <h2 id="source">${tr('Source')}</h2><a href="${link}">${t.reference} ${t.url ? external : arrow}</a>
        ${t.more ? `<a href="${t.more[1]}">${t.more[0]} ${external}</a>` : ''}
        ${t.subject === 'Hamiltonian simulation' ? `<a href="https://brycet233.github.io/TrotterZoo/">${tr('TrotterZoo catalog')} ${external}</a>` : ''}
        ${guidePairs.has(t.id) ? `<h2>${tr('Read next')}</h2>${termLink(guidePairs.get(t.id))}` : ''}
      </aside></div>${pathNavigation(t.id)}</article>`)
  }

  const option = t => `<option value="${t.id}">${t.title}</option>`
  const letters = Object.entries(Object.groupBy(terms, t => (t.english || t.title)[0].toUpperCase()))
  index.push(['Dictionary', 'Index', 'dictionary', 'definitions terms glossary 词典 字典 定义'])
  page('dictionary', tr('Dictionary'), 'dictionary', `<section class="listing"><h1>${tr('Dictionary')}</h1>
    <p>${zh ? `收录 ${terms.length} 个术语，可按学科筛选或按英文首字母浏览。` : `Explore ${terms.length} concepts and the conventions used in FQFP.`}</p>
    <a hidden class="return-guide" href="pinnacles.html">${back}</a>
    <div class="filter" hidden>
      <label for="term-query">${tr('Find a definition')}</label>
      <input id="term-query" type="search" placeholder="${tr('Term, alias or Lean name')}" autocomplete="off">
      <label for="guide">${tr('Filter by subject, path or topic')}</label>
      <select id="guide"><option value="">${tr('All definitions')}</option>
        <optgroup label="${tr('Subjects')}">${list(groups, ([subject]) =>
          option({id: 'subject-' + subjectId(subject), title: subjectTitle(subject)}))}</optgroup>
        <optgroup label="${tr('Learning paths')}">${list(tracks, option)}</optgroup>
        <optgroup label="${tr('Pinnacles')}">${list(pinnacles.toSorted((a, b) => a.title.localeCompare(b.title, zh ? 'zh-CN' : 'en')), option)}</optgroup>
        <optgroup label="${tr('Case studies')}">${list(studies, option)}</optgroup>
      </select>
      <output for="guide term-query"></output><button id="reset-filter" hidden>${tr('Clear filters')}</button>
      <button id="search-all" hidden>${zh ? '在全站搜索' : 'Search the whole library'}</button>
    </div>
    <nav class="letters" id="letters" aria-label="${tr('Jump to letter')}">${list(letters, ([letter]) =>
      `<a href="#letter-${letter}">${letter}</a>`)}</nav>
    ${list(letters, ([letter, group]) => `<section class="letter" id="letter-${letter}">
      <h2>${letter}</h2><a href="#letters">${tr('Back to index')}</a>
      <div class="term-grid dictionary">${list(group, t =>
        `<a id="term-${t.id}" data-subjects="${[...new Set(guidesFor(t.id).map(g => 'subject-' + subjectId(g.subject)))].join(' ')}" data-guides="${[...guidesFor(t.id), ...pathsFor(t.id)].map(p => p.id).join(' ')}"
          href="${t.id}.html"><span>${t.title}${englishTitle(t)}</span>${arrow}</a>`)}</div></section>`)}</section>`)
  for (const t of terms) {
    const guides = guidesFor(t.id)
    const relatedPaths = pathsFor(t.id).filter(p => !p.steps.some(s => s.item.id === t.id))
    index.push([t.title, 'Definition', t.id, t.aliases, [t.name, ...t.libraryResults.map(r => r.name)]])
    page(t.id, t.title, 'dictionary', `<section class="listing">
      <a hidden class="return-guide" href="pinnacles.html">${back}</a>
      <a class="back" href="dictionary.html">${back} ${tr('Dictionary')}</a>
      <h1>${t.title}</h1>${englishTitle(t)}<p>${t.meaning}</p>
      <h2>${tr('Lean definition')}</h2>${declaration(t.name, t.file)}
      ${list(t.libraryResults, theorem)}
      <h2>${tr('Related definitions')}</h2><div class="term-grid">${list([...related.get(t.id)], id => termLink(term(id)))}</div>
      ${pathNavigation(t.id)}
      ${relatedPaths.length ? `<h2>${tr('Learning paths')}</h2><div class="path-links">${list(relatedPaths, termLink)}</div>` : ''}
      ${guides.length ? `<h2>${tr('Related topics')}</h2>${list(guides, topicLink)}` : ''}</section>`)
  }

  const errataEvidence = { names: [], titles: [] }
  page('errata', tr('Errata'), 'errata', `<section class="listing"><h1>${tr('Errata')}</h1>
    <p>${tr('Compare each original claim with its correction. Open the Lean evidence to inspect the counterexample and the proof separately.')}</p>
    <div class="path-links">${list(studies, t => `<a href="#${t.id}">${t.title}${chevron}</a>`)}</div>
    ${list(studies, t => {
      const [id] = t.claims
      return `<section id="${t.id}"><h2>${escape(claim(id).title)}</h2>
        ${erratumResults(t, id, errataEvidence, id === 'alberti' ? '' : id + '-')}${topicLink(t)}</section>`
    })}</section>`)
  index.push(['Errata', 'Index', 'errata', 'correction counterexample 勘误 反例',
    errataEvidence.names, errataEvidence.titles.join(' ')])
  for (const row of index) {
    if (zh && row[1] === 'Index') row[0] = tr(row[0])
    row[4] ??= []
  }
  console.log(`Built ${zh ? 'zh-CN' : 'en'} · ${pinnacles.length} pinnacles, ${studies.length} case studies, ${paths.length} paths, ${terms.length} definitions and ${sources.size} source views in portal/dist/${prefix}`)
  return index
}
