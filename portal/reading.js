const params = new URLSearchParams(location.search)
const isZh = document.documentElement.lang === 'zh-CN'
const pageId = location.pathname.split('/').at(-1).replace(/\.html$/, '')

function showPath() {
  const paths = [...document.querySelectorAll('.continue-path')]
  if (!paths.length) return
  const active = paths.find(section => section.dataset.path === params.get('path'))
  const others = paths.filter(section => section !== active)
  if (active) {
    const header = document.createElement('div')
    header.className = 'path-progress'
    const note = active.querySelector('p')
    note.hidden = false
    header.append(active.querySelector('a').cloneNode(true), active.querySelector('span').cloneNode(true), note)
    document.querySelector('.back').replaceWith(header)
    document.querySelector('.bar [aria-current]')?.removeAttribute('aria-current')
    document.querySelector('.bar [href="paths.html"]').setAttribute('aria-current', 'location')
  }
  if (others.length) {
    const related = document.createElement('div')
    related.className = 'path-links other-paths'
    const title = document.createElement('h2')
    title.textContent = isZh ? (active ? '其他相关路径' : '学习路径') :
      (active ? 'Also included in' : 'Learning paths')
    related.append(title)
    paths.at(-1).after(related)
    for (const section of others) {
      related.append(section.querySelector('a'))
      section.remove()
    }
  }
}

function setupDictionary(guide) {
  const query = document.querySelector('#term-query')
  const reset = document.querySelector('#reset-filter')
  const filter = guide.parentElement
  const entries = document.querySelectorAll('[data-guides]')
  const searchAll = document.querySelector('#search-all')
  const groups = document.querySelectorAll('.letter')
  const letters = document.querySelector('.letters')
  const original = new Map([...entries].map(entry => [entry, entry.parentElement]))
  const results = document.createElement('div')
  results.className = 'term-grid dictionary'
  letters.before(results)
  const text = new Map(searchIndex.filter(row => row[1] === 'Definition').map(
    ([title, , id, aliases, names, related, other]) =>
      ['term-' + id, {direct: normalize([title, other, aliases, ...names].join(' ')), related}]))
  const selected = params.get('guide') || ''
  guide.value = selected
  let invalid = guide.value !== selected
  if (invalid) guide.value = ''
  query.value = params.get('q') || ''
  function filterTerms() {
    const words = normalize(query.value).split(' ')
    const state = readingContext()
    if (guide.value) state.set('guide', guide.value)
    if (query.value.trim()) state.set('q', query.value.trim())
    const filtered = Boolean(guide.value || query.value.trim())
    const matches = []
    const termParams = new URLSearchParams([...state, ['dictionary', '1']])
    for (const entry of entries) {
      const inGroup = !guide.value || (entry.dataset.guides + ' ' + entry.dataset.subjects).split(' ').includes(guide.value)
      const {direct, related} = text.get(entry.id)
      entry.hidden = !inGroup || !words.every(word => direct.includes(word) || related.includes(word))
      entry.querySelector('.reason')?.remove()
      if (entry.hidden) continue
      if (words.some(word => !direct.includes(word))) {
        const note = document.createElement('small')
        note.className = 'reason'
        note.textContent = (isZh ? '关联词 · ' : 'Related to · ') + related
        entry.querySelector('span').append(note)
      }
      matches.push(entry)
      entry.search = termParams
    }
    if (filtered) {
      // Move the real links so fragment IDs, keyboard order and return links agree.
      for (const entry of [...results.children]) original.get(entry).append(entry)
      const ranks = new Map(searchLibrary(searchIndex, query.value).filter(hit => hit.kind === 'Definition')
        .map(hit => ['term-' + hit.id, hit.score]))
      matches.sort((a, b) => (ranks.get(b.id) || 0) - (ranks.get(a.id) || 0))
      results.append(...matches)
    } else if (letters.hidden) {
      for (const [entry, parent] of original) parent.append(entry)
    }
    results.hidden = !filtered
    letters.hidden = filtered
    for (const group of groups) group.hidden = filtered
    const count = matches.length
    filter.querySelector('output').value = isZh ?
      (invalid ? '筛选条件无效，请重新选择。' : '') + (count ? count + ' 个定义' : '未找到匹配项，请缩短关键词或清除筛选。') :
      (invalid ? 'Unknown filter. Choose another topic. ' : '') +
        (count ? count + (count === 1 ? ' definition' : ' definitions') : 'No matches. Try a shorter term or clear filters.')
    reset.hidden = !filtered && !invalid
    searchAll.hidden = count > 0 || !query.value.trim()
    return state
  }
  function change() {
    invalid = false
    const state = filterTerms()
    if (location.protocol === 'file:') return
    const url = new URL(location.href)
    url.hash = ''
    url.search = state
    history.replaceState(history.state, '', url)
  }
  guide.addEventListener('change', change)
  query.addEventListener('input', change)
  reset.addEventListener('click', () => {
    guide.value = query.value = ''
    change()
    query.focus()
  })
  window.addEventListener('pageshow', filterTerms)
  filter.hidden = false
  filterTerms()
}

function setupEvidence() {
  const proof = params.get('proof')
  const file = document.querySelector('aside a[href^="source-"]')
  if (file) {
    const state = new URLSearchParams(params)
    state.delete('proof')
    state.set('from', pageId)
    file.search = state
  }
  for (const link of document.querySelectorAll('.lean')) {
    const name = link.querySelector('code').textContent
    const state = new URLSearchParams(params)
    state.set('from', pageId)
    state.set('proof', name)
    link.search = state
    if (name === proof) {
      const details = link.closest('details')
      if (details) details.open = true
      link.classList.add('matched')
      document.fonts.ready.then(() => {
        link.focus({preventScroll: true})
        link.scrollIntoView({block: 'center'})
      })
    }
  }
}

function setupSource(pre) {
  const wrap = document.querySelector('#wrap-code')
  const copy = document.querySelector('#copy-name')
  const back = document.querySelector('.source-tools a')
  const origin = searchIndex.find(row => row[2] === params.get('from'))
  if (origin) {
    const state = new URLSearchParams(params)
    state.delete('from')
    back.href = origin[2] + '.html'
    back.search = state
    if (!state.has('proof')) back.hash = 'source'
    back.lastChild.textContent = ' ' + origin[0]
  }
  const name = params.get('proof')
  if (name && origin?.[4]?.includes(name)) {
    copy.hidden = false
    copy.title = name
    copy.addEventListener('click', async () => {
      try {
        await navigator.clipboard.writeText(name)
        copy.textContent = isZh ? '已复制' : 'Copied'
        setTimeout(() => { copy.textContent = isZh ? '复制名称' : 'Copy name' }, 1800)
      } catch {
        window.prompt(isZh ? '复制 Lean 声明名称' : 'Copy the Lean declaration name', name)
      }
    })
  }
  wrap.parentElement.hidden = false
  wrap.checked = matchMedia('(max-width: 46rem)').matches
  function applyWrap() {
    pre.classList.toggle('wrapped', wrap.checked)
  }
  applyWrap()
  wrap.addEventListener('change', () => {
    applyWrap()
    pre.querySelector(':target')?.scrollIntoView({block: 'center'})
  })
  const permalink = document.querySelector('footer .version')
  function focusLine() {
    if (permalink) permalink.hash = pre.querySelector(':target') ? location.hash : ''
    if (pre.querySelector(':target')) pre.focus({preventScroll: true})
  }
  window.addEventListener('hashchange', focusLine)
  // Initial fragment navigation resets focus after deferred scripts have run.
  window.addEventListener('pageshow', () => requestAnimationFrame(focusLine))
  pre.addEventListener('keydown', e => {
    if (e.altKey || e.ctrlKey || e.metaKey || !['ArrowUp', 'ArrowDown'].includes(e.key)) return
    e.preventDefault()
    const line = pre.querySelector(':target')
    const next = !line ? pre.firstElementChild :
      e.key === 'ArrowDown' ? line.nextElementSibling : line.previousElementSibling
    if (next) location.replace('#' + next.id)
  })
}

// A definition opened alongside a guide is not a new step in the learning path.
const article = document.querySelector('article aside')
const origin = searchIndex.find(row => row[2] === params.get('via') && ['Pinnacle', 'Case study'].includes(row[1]))
const course = searchIndex.find(row => row[1] === 'Learning path' && row[2] === params.get('course') &&
  origin && row[7].includes(origin[2]))
function readingContext() {
  const state = new URLSearchParams()
  if (origin) state.set('via', origin[2])
  if (course) state.set('course', course[2])
  return state
}
if (article) {
  for (const link of article.querySelectorAll('a')) {
    const id = link.getAttribute('href').split('.')[0]
    if (id !== 'dictionary' && !searchIndex.some(row => row[1] === 'Definition' && row[2] === id)) continue
    const state = new URLSearchParams(link.search)
    state.set('via', pageId)
    if (params.has('path')) state.set('course', params.get('path'))
    link.search = state
  }
}
showPath()
const guide = document.querySelector('#guide')
if (guide) setupDictionary(guide)
const dictionaryBack = document.querySelector('.back[href="dictionary.html"]')
if (origin && (guide || dictionaryBack)) {
  const link = document.querySelector('.return-guide')
  link.hidden = false
  link.classList.add('back')
  link.href = origin[2] + '.html'
  link.hash = 'definitions'
  link.append(origin[0])
  if (course) {
    link.search = new URLSearchParams({path: course[2]})
    const step = course[7].indexOf(origin[2]) + 1
    link.append(isZh ? ' · 第 ' + step + ' 步' : ' · Step ' + step)
  }
  const bar = document.createElement('div')
  bar.className = 'return-links'
  document.querySelector('.listing').prepend(bar)
  bar.append(link)
  if (dictionaryBack) {
    dictionaryBack.querySelector('svg').remove()
    bar.append(dictionaryBack)
    dictionaryBack.search = readingContext()
    for (const related of document.querySelectorAll('.listing .term-grid a')) related.search = readingContext()
  }
}
if (dictionaryBack && params.has('dictionary')) {
  const state = new URLSearchParams(params)
  for (const key of ['dictionary', 'proof', 'path']) state.delete(key)
  dictionaryBack.search = state
  dictionaryBack.hash = 'term-' + pageId
}
const pre = document.querySelector('.source pre')
if (pre) setupSource(pre)
else setupEvidence()
