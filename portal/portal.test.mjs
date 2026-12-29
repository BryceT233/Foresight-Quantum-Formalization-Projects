import './build.mjs'
import test from 'node:test'
import assert from 'node:assert/strict'
import { readFileSync, readdirSync } from 'node:fs'
import { runInNewContext } from 'node:vm'
import { posix } from 'node:path'
import { topics, terms } from './catalog.mjs'
import { paths, connections } from './paths.mjs'
import { pending } from './locales/zh/revisions.mjs'
import { site, repo } from './publishing.mjs'

const dist = new URL('dist/', import.meta.url)
const read = file => readFileSync(new URL(file, dist), 'utf8')
const files = new Set(readdirSync(dist, {recursive: true}).map(file => file.replaceAll('\\', '/')))
const index = JSON.parse(read('search.js').replace(/^const searchIndex = /, ''))
const zhIndex = JSON.parse(read('zh/search.js').replace(/^const searchIndex = /, ''))

test('Chinese translations have been checked against the current catalog and cited audit entries', () => {
  assert.deepEqual(pending, [], 'Review Chinese translations for ' + pending.join(', '))
})

test('each local page, asset and fragment resolves', () => {
  for (const file of files) {
    if (!file.endsWith('.html')) continue
    const html = read(file)
    const ids = [...html.matchAll(/ id="([^"]+)"/g)].map(m => m[1])
    assert.equal(new Set(ids).size, ids.length, file)
    for (const [, url] of html.matchAll(/ (?:href|src)="([^"]+)"/g)) {
      if (url.startsWith('https://')) continue
      const [path, anchor] = url.split('#')
      const local = path.split('?')[0]
      const target = local ? posix.join(posix.dirname(file), local) : file
      assert.ok(files.has(target), file + ' → ' + url)
      if (anchor) {
        const content = target === file ? html : read(target)
        assert.ok(content.includes('id="' + anchor + '"'), file + ' → ' + url)
      }
    }
  }
})

test('every page has a counterpart with the same anchors, formulas and Lean evidence', () => {
  const pages = [...files].filter(f => f.endsWith('.html') && f !== '404.html')
  const enPages = pages.filter(f => !f.startsWith('zh/'))
  assert.deepEqual(new Set(pages.filter(f => f.startsWith('zh/'))), new Set(enPages.map(f => 'zh/' + f)))
  for (const file of enPages) {
    const en = read(file)
    const zh = read('zh/' + file)
    assert.match(en, /<html lang="en">/)
    assert.match(zh, /<html lang="zh-CN">/)
    assert.ok(en.includes('class="language" lang="zh-CN" hreflang="zh-CN" href="zh/' + file + '"'), file)
    assert.ok(zh.includes('class="language" lang="en" hreflang="en" href="../' + file + '"'), file)
    const display = html => html.match(/<figure><div>([^]*?)<\/div>/)?.[1]
    // Reverse the prose substitutions independently. Every remaining character,
    // including subscripts, operators and spacing, must match the source.
    const original = display(zh)?.replace('通过 LOCC', 'by LOCC').replace('但', 'but')
      .replace('记录', 'record').replace('种输入', 'inputs').replace('种测量设置', 'settings')
      .replace('克隆', 'clones').replace('和', 'and')
    assert.equal(original, display(en), file)
    if (display(zh)) assert.doesNotMatch(display(zh), /\b(by|but|record|inputs|settings|clones|and)\b/, file)
    for (const pattern of [/ id="[^"]+"/g,
      /class="lean" href="[^"]+"><code>[^<]+/g, /class="status [^"]+"/g, /<pre [^>]+>([^]*?)<\/pre>/g]) {
      const shared = html => Array.from(html.matchAll(pattern), m => m[1] ?? m[0])
      assert.deepEqual(shared(zh), shared(en), file + ' ' + pattern)
    }
  }
})

test('Pages publishes both editions under the repository path with consistent metadata', () => {
  const locations = [...read('sitemap.xml').matchAll(/<loc>([^<]+)<\/loc>/g)].map(m => m[1])
  const expected = new Set()
  for (const file of files) {
    if (!file.endsWith('.html') || file === '404.html') continue
    const zh = file.startsWith('zh/')
    const source = posix.basename(file).startsWith('source-')
    const url = site + file.replace(/\bindex\.html$/, '')
    const html = read(file)
    if (source) assert.match(html, /name="robots" content="noindex,follow"/)
    else expected.add(url)
    const path = url.slice(site.length).replace(/^zh\//, '')
    for (const [lang, prefix] of [['en', ''], ['zh-CN', 'zh/'], ['x-default', '']]) {
      assert.ok(html.includes('hreflang="' + lang + '" href="' + site + prefix + path + '"'), file)
    }
    assert.ok(html.includes('<link rel="canonical" href="' + url + '">'), file)
    assert.ok(html.includes('property="og:url" content="' + url + '"'), file)
    assert.ok(html.includes('property="og:image" content="' + site + (zh ? 'share-zh.png' : 'share-en.png') + '"'), file)
    assert.match(html, /name="description" content="[^"]+"/)
    assert.ok(html.includes('href="' + site + 'docs/"'), file)
    const revision = process.env.PORTAL_REVISION
    if (revision) assert.ok(html.includes(repo + (source ? '/blob/' : '/commit/') + revision), file)
    else assert.ok(!html.includes('class="version"'))
  }
  assert.equal(locations.length, expected.size)
  assert.deepEqual(new Set(locations), expected)
  for (const lang of ['en', 'zh']) {
    const png = readFileSync(new URL('share-' + lang + '.png', dist))
    assert.deepEqual([png.readUInt32BE(16), png.readUInt32BE(20)], [1200, 630])
  }
  const missing = read('404.html')
  assert.match(missing, /noindex/)
  for (const path of ['index.html', 'zh/', 'docs/']) assert.ok(missing.includes('href="' + site + path + '"'))
})

test('both indexes pair translated titles with the same pages and declarations', () => {
  const search = runInNewContext(read('ranking.js') + '\nsearchLibrary')
  assert.equal(zhIndex.length, index.length)
  for (const [i, [title, kind, id, , names, , other]] of index.entries()) {
    const [translated, category, page, , decls, , original] = zhIndex[i]
    assert.deepEqual([translated, category, page, decls, original], [other, kind, id, names, title], id)
    assert.match(translated, /\p{Script=Han}/u, id)
    assert.ok(read('zh/' + id + '.html').includes(translated), id)
  }
  for (const catalog of [index, zhIndex]) {
    for (const [q, id] of Object.entries({
      '量子隐形传态': 'teleportation', teleportation: 'teleportation', '贝尔态': 'bell-state',
      '保真度': 'fidelity', Fidelity: 'fidelity', 'root fidelity': 'fidelity',
      '信道': 'channel', '比特': 'qubit', 'ｑＤＲＩＦＴ': 'qdrift',
      'Qudit.Density.fidelity': 'fidelity', '术语词典': 'dictionary', '学习路径': 'paths',
    })) assert.equal(search(catalog, q)[0]?.id, id, q)
    for (const [q, id] of Object.entries({'量子态': 'density', '量子纠缠': 'bell-state', '量子门': 'toffoli',
      '量子纠错码': 'css-encoder'})) assert.ok(search(catalog, q).some(hit => hit.id === id && hit.indirect), q)
  }
})

test('reading context and subject filters refer to the same steps and definitions in both editions', () => {
  for (const catalog of [index, zhIndex]) {
    for (const path of paths) {
      assert.deepEqual(catalog.find(row => row[2] === path.id)[7], path.steps.map(([id]) => id))
    }
  }
  for (const lang of ['', 'zh/']) {
    const html = read(lang + 'dictionary.html')
    const groups = new Map([...html.matchAll(/id="term-([^"]+)" data-subjects="([^"]*)"/g)]
      .map(([, id, keys]) => [id, keys.split(' ')]))
    for (const topic of topics.filter(t => !t.caseStudy)) {
      const key = 'subject-' + topic.subject.toLowerCase().replaceAll(' ', '-')
      assert.ok(html.includes('value="' + key + '"'))
      for (const id of topic.terms) assert.ok(groups.get(id).includes(key), id)
    }
  }
  assert.doesNotMatch(read('zh/qdrift.html'), /<small[^>]*>qDRIFT<\/small>/)
})

test('both batches of pinnacles are listed separately from the case studies', () => {
  const firstBatch = ['teleportation', 'nielsen', 'catalysis', 'hsw', 'knill-laflamme', 'subsystem',
    'clifford', 'multi-control', 'tomography', 'trotter', 'qdrift', 'suzuki']
  const secondBatch = ['no-cloning', 'fuchs-van-de-graaf', 'holevo-bound', 'bit-flip-code',
    'data-processing', 'strong-subadditivity', 'channel-representations', 'four-qubit-css',
    'qft', 'qpe', 'ising-chain', 'thermal-oscillator']
  const expected = [...firstBatch, ...secondBatch]
  const [main, related] = read('pinnacles.html').split('<h2>Related case studies</h2>')
  for (const id of expected) {
    assert.ok(topics.some(t => t.id === id && !t.caseStudy), id)
  }
  for (const { id } of topics.filter(t => !t.caseStudy)) {
    assert.ok(main.includes(`href="${id}.html"`), id)
    assert.match(read(id + '.svg'), /<svg[\s\S]+<\/svg>/)
    assert.doesNotMatch(read(id + '.svg'), /NaN|undefined|Infinity/)
  }
  for (const id of ['alberti', 'pauli-generators']) {
    assert.ok(!main.includes(`href="${id}.html"`))
    assert.ok(related.includes(`href="${id}.html"`))
  }
  const ids = kind => index.filter(entry => entry[1] === kind).map(entry => entry[2])
  assert.deepEqual(ids('Pinnacle').sort(), topics.filter(t => !t.caseStudy).map(t => t.id).sort())
  assert.deepEqual(ids('Case study'), ['alberti', 'pauli-generators'])
})

const stepsOf = path => path.steps.map(([id]) => id)
const termsOf = path => new Set(stepsOf(path).flatMap(id => topics.find(t => t.id === id)?.terms || [id]))

test('five learning paths have ordered steps with return, previous and next links', () => {
  assert.equal(paths.length, 5)
  for (const path of paths) {
    const ids = stepsOf(path)
    assert.equal(new Set(ids).size, ids.length)
    const html = read(path.id + '.html')
    for (const file of ['index.html', 'paths.html']) assert.ok(read(file).includes(`href="${path.id}.html"`))
    assert.ok(index.some(([title, kind, id]) => id === path.id && title === path.title && kind === 'Learning path'))
    const stepURL = id => id + '.html?path=' + path.id
    assert.deepEqual([...html.matchAll(/<li><a href="([^"]+)"/g)].map(m => m[1]), ids.map(stepURL))
    for (const [i, id] of ids.entries()) {
      const step = read(id + '.html').split(`<section class="continue-path" data-path="${path.id}">`)[1]
        ?.split('</section>')[0]
      assert.ok(step, path.id + ' → ' + id)
      assert.ok(step.includes(`href="${path.id}.html"`))
      assert.ok(step.includes(path.steps[i][1]))
      assert.ok(step.includes(`Step ${i+1} of ${ids.length}`))
      if (i) assert.ok(step.includes(`href="${stepURL(ids[i-1])}"`))
      assert.ok(step.includes(`href="${ids[i+1] ? stepURL(ids[i+1]) : 'paths.html'}"`))
    }
    assert.ok(html.includes(`href="dictionary.html?guide=${path.id}"`))
    assert.ok(html.includes(`Explore all ${termsOf(path).size} definitions`))
  }
  assert.match(read('vqe-estimator.html'), /Sampling.failure_le[^]*VQE.median_failure_le/)
})

test('every definition has distinct reciprocal links to its related concepts', () => {
  for (const term of terms) {
    const expected = new Set(connections.filter(group => group.includes(term.id)).flat())
    expected.delete(term.id)
    assert.ok(expected.size, term.id)
    const section = read(term.id + '.html').split('<h2>Related definitions</h2>')[1].split('</div>')[0]
    const links = [...section.matchAll(/href="([\w-]+)\.html"/g)].map(m => m[1])
    assert.equal(links.length, expected.size)
    assert.deepEqual(new Set(links), expected)
  }
})

test('the dictionary, search index and pinnacles agree', () => {
  const pages = index.map(entry => entry[2])
  assert.equal(new Set(pages).size, pages.length)
  for (const item of [...terms, ...topics, ...paths]) {
    assert.ok(pages.includes(item.id))
    assert.ok(read(item.id + '.html').includes(item.title))
  }
  const dictionary = read('dictionary.html')
  const filters = new Map([...dictionary.matchAll(/data-guides="([^"]+)"\s+href="([^"]+)\.html"/g)]
    .map(([, guides, id]) => [id, guides.split(' ')]))
  assert.equal(filters.size, terms.length)
  for (const topic of topics) {
    assert.ok(topic.terms.length > 0)
    assert.equal(new Set(topic.terms).size, topic.terms.length)
    assert.ok(dictionary.includes(`<option value="${topic.id}">${topic.title}</option>`))
    assert.ok(read(topic.id + '.html').includes(`href="dictionary.html?guide=${topic.id}"`))
  }
  for (const term of terms) {
    const related = topics.filter(topic => topic.terms.includes(term.id))
    const reading = paths.filter(path => termsOf(path).has(term.id))
    assert.ok(related.length || reading.length, term.id)
    assert.deepEqual(filters.get(term.id), [...related, ...reading].map(topic => topic.id))
    for (const path of reading) {
      assert.ok(dictionary.includes(`<option value="${path.id}">${path.title}</option>`))
      assert.ok(read(term.id + '.html').includes(`href="${path.id}.html"`))
    }
    assert.ok(read(term.id + '.html').includes(`<code>${term.name}</code>`))
    assert.ok(index.some(([, kind, id, , names]) =>
      kind === 'Definition' && id === term.id && names.includes(term.name)))
    for (const topic of related) {
      assert.ok(read(topic.id + '.html').includes('href="' + term.id + '.html"'))
      assert.ok(read(term.id + '.html').includes('href="' + topic.id + '.html"'))
    }
  }
})

test('guides distinguish library theorems from independently checked evidence', () => {
  const quantum = JSON.parse(read('../../audit/quantum.json'))
  const claims = JSON.parse(read('../../audit/claims.json'))
  for (const topic of topics) {
    const html = read(topic.id + '.html')
    const direct = topic.libraryResults || []
    assert.ok(topic.claims?.length || direct.length, topic.id)
    assert.equal(html.match(/>Library theorem<\/span>/g)?.length || 0, direct.length)
    for (const proof of direct) {
      assert.ok(html.includes(`<code>${proof.name}</code>`))
      assert.ok(index.find(entry => entry[2] === topic.id)[4].includes(proof.name))
    }
    for (const id of topic.claims || []) {
      const claim = quantum[id] || claims[id]
      for (const row of [claim, claim.correction].filter(Boolean)) {
        assert.ok(row.witness, id)
        const library = typeof row.library === 'string' ? [row.library] : Object.keys(row.library)
        const names = [row.statement, row.witness, ...library, ...(row.support || []),
          ...(row.improvements || []).map(i => i.witness)]
        for (const name of names.filter(Boolean)) {
          assert.ok(html.includes(`<code>${name}</code>`), id + ' → ' + name)
        }
      }
    }
  }
  assert.match(read('suzuki.html'), /Library theorem[^]*isOrderOf_suzukiData[^]*id="suzuki-commutator"/)
})

test('identically named tensor products link to the intended namespace', () => {
  const [, file, line] = read('bipartite-tensor.html').match(
    /href="([^"]+)#L(\d+)"><code>Qudit\.UnitState\.bipartiteTensor<\/code>/)
  const row = read(file).split(`id="L${line}"`)[1].split('\n')[0]
  assert.match(row.replace(/<\/?b>/g, ''), /def bipartiteTensor \(ψ : UnitState/)
})

test('search prioritizes direct matches and every indexed declaration has a source link', () => {
  const search = runInNewContext(read('ranking.js') + '\nsearchLibrary')
  for (const [query, expected] of Object.entries({
    teleportation: 'teleportation', Bell: 'bell-state', 保真度: 'fidelity', 'no cloning': 'no-cloning',
    Dictionary: 'dictionary', Pinnacles: 'pinnacles', 'Learning paths': 'paths', Errata: 'errata',
  })) assert.equal(search(index, query)[0].id, expected, query)
  assert.ok(!search(index, 'Bell').some(hit => hit.id === 'qdrift'))
  assert.equal(search(index, '   ').length, 0)
  assert.equal(search(index, 'no_such_term_12345').length, 0)
  const name = 'Qudit.half_diamondNorm_qDriftStep_pow_sub_le'
  const first = search(index, name)[0]
  assert.equal(first.title, name)
  assert.equal(first.kind, 'Lean declaration')
  assert.equal(first.id, 'qdrift')
  for (const [, , id, , names = []] of index) {
    const html = read(id + '.html')
    const links = [...html.matchAll(/class="lean" href="[^"]+#L\d+"><code>([^<]+)<\/code>/g)]
    assert.deepEqual(new Set(links.map(m => m[1])), new Set(names), id)
  }
})

test('letter navigation covers all dictionary terms exactly once', () => {
  const html = read('dictionary.html')
  const sections = [...html.matchAll(/id="letter-([A-Z])">([^]*?)<\/section>/g)]
  assert.deepEqual(sections.map(m => m[1]), [...new Set(terms.map(t => t.title[0].toUpperCase()))])
  for (const [, letter, body] of sections) {
    assert.ok(html.includes('href="#letter-' + letter + '"'))
    assert.deepEqual([...body.matchAll(/id="term-([^"]+)"/g)].map(m => m[1]),
      terms.filter(t => t.title[0].toUpperCase() === letter).map(t => t.id))
  }
})

test('the correction, counterexample and bounds have separate evidence', () => {
  for (const file of ['alberti.html', 'errata.html']) {
    assert.match(read(file), /refuted[^]*refutesAlbertiOriginal[^]*corrected[^]*provesAlbertiCorrected/)
  }
  for (const file of ['pauli-generators.html', 'errata.html']) {
    assert.match(read(file), /Original statement · U = V[^]*refuted[^]*refutesGeneratorOriginal[^]*Corrected statement · U = cV[^]*corrected[^]*provesGeneratorCorrected/)
  }
  assert.doesNotMatch(read('pauli-generators.html'), /F² = I|refutesAlbertiOriginal/)
  assert.match(read('pauli-generators.html'), /href="clifford.html"/)
  assert.match(read('clifford.html'), /href="pauli-generators.html"/)
  assert.match(read('qdrift.html'), /qDrift_repeated_strict[^]*half_diamondNorm_qDriftStep_pow_sub_le/)
  assert.match(read('teleportation.html'), /teleportationPreservesReference/)
})
