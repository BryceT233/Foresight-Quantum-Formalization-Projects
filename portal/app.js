const input = document.querySelector('.search input')
const hits = document.querySelector('.hits')
const dialog = document.querySelector('dialog')
const feedback = document.querySelector('.search [role="status"]')
const categories = {
  Index: '目录', Pinnacle: '核心成果', Definition: '定义', 'Learning path': '学习路径',
  'Case study': '勘误案例', 'Lean declaration': 'Lean 声明',
}

const kindLabel = kind => isZh ? categories[kind] : kind
let category = ''
let enterTarget

function showResults() {
  const query = normalize(input.value)
  enterTarget = null
  hits.hidden = !dialog && !query
  hits.replaceChildren()
  feedback.textContent = ''
  if (hits.hidden) return
  const all = searchLibrary(searchIndex, query)
  const kinds = [...new Set(all.map(hit => hit.kind))]
  if (!kinds.includes(category)) category = ''
  const matches = category ? all.filter(hit => hit.kind === category) : all
  if (query) {
    feedback.textContent = isZh ? (matches.length ? matches.length + ' 条结果' : '未找到匹配项，请缩短关键词或浏览以下栏目。') :
      matches.length ? matches.length + (matches.length === 1 ? ' result' : ' results') :
      'No matches. Browse the library or try a shorter search.'
  }
  if (all.length > 1) {
    const header = document.createElement('div')
    header.className = 'matches-head'
    const count = document.createElement('span')
    count.textContent = feedback.textContent
    header.append(count)
    if (kinds.length > 1) {
      const filter = document.createElement('select')
      filter.setAttribute('aria-label', isZh ? '筛选搜索结果类型' : 'Filter results by type')
      for (const kind of ['', ...kinds]) {
        const label = kind ? kindLabel(kind) : isZh ? '全部类型' : 'All types'
        const n = kind ? all.filter(hit => hit.kind === kind).length : all.length
        filter.add(new Option(label + ' (' + n + ')', kind))
      }
      filter.value = category
      filter.addEventListener('change', () => {
        category = filter.value
        showResults()
        hits.querySelector('select').focus()
      })
      header.append(filter)
    }
    hits.append(header)
  }
  const best = matches[0]
  const confident = best && (matches.length === 1 || best.score > matches[1].score)
  if (!matches.length) {
    const prompt = document.createElement('p')
    prompt.textContent = query ? feedback.textContent : isZh ? '浏览图书馆' : 'Browse the library'
    hits.append(prompt)
    for (const [title, kind, id] of searchIndex) {
      if (kind === 'Index') matches.push({title, kind, id})
    }
  }
  for (const hit of matches) {
    const {title, kind, id, topic, alternate, indirect} = hit
    const a = document.createElement('a')
    a.href = id + '.html'
    const text = document.createElement(topic ? 'code' : 'span')
    text.textContent = title
    const label = document.createElement('small')
    label.textContent = kindLabel(kind) + (topic ? ' · ' + topic : '')
    if (isZh && alternate && !title.includes(alternate.replace(/ Theorem$/, ''))) {
      const english = document.createElement('small')
      english.className = 'english-title'
      english.lang = 'en'
      english.textContent = alternate
      text.append(english)
    }
    if (indirect) {
      const reason = document.createElement('small')
      reason.className = 'reason'
      reason.textContent = (isZh ? '关联词 · ' : 'Related to · ') + input.value.trim()
      text.append(reason)
    }
    if (confident && hit === best) {
      enterTarget = a
      const hint = document.createElement('span')
      hint.textContent = isZh ? '回车打开' : 'Enter to open'
      hint.className = 'enter-hint'
      label.append(hint)
    }
    if (topic) {
      a.className = 'declaration'
      a.search = new URLSearchParams({proof: title})
    }
    a.append(text, label)
    hits.append(a)
  }
  hits.scrollTop = 0
}

function openSearch() {
  dialog?.showModal()
  input.focus()
  input.select()
  showResults()
}
document.querySelector('#search-all')?.addEventListener('click', () => {
  input.value = document.querySelector('#term-query').value
  category = ''
  openSearch()
})
document.querySelector('#find')?.addEventListener('click', openSearch)
document.querySelector('#close')?.addEventListener('click', () => dialog.close())
dialog?.addEventListener('click', e => {
  if (e.target === dialog) dialog.close()
})
input.addEventListener('input', () => {
  category = ''
  showResults()
})
input.addEventListener('focus', showResults)
input.addEventListener('click', () => { if (hits.hidden) showResults() })
// Associate the search with this history entry, including under file://.
hits.addEventListener('click', e => {
  const link = e.target.closest('a')
  if (!link) return
  const lookup = {value: input.value, category, top: hits.scrollTop, href: link.href}
  history.replaceState({...history.state, lookup}, '')
})
window.addEventListener('pageshow', () => {
  const lookup = history.state?.lookup
  if (!lookup) return
  input.value = lookup.value
  category = lookup.category
  if (dialog && !dialog.open) dialog.showModal()
  showResults()
  const link = [...hits.querySelectorAll('a')].find(a => a.href === lookup.href)
  link?.focus({preventScroll: true})
  hits.scrollTop = lookup.top
  const state = {...history.state}
  delete state.lookup
  history.replaceState(state, '')
})
document.addEventListener('focusin', e => {
  if (!dialog && !e.target.closest('.search')) hits.hidden = true
})
document.addEventListener('click', e => {
  if (!dialog && !e.target.closest('.search')) hits.hidden = true
})
document.addEventListener('keydown', e => {
  if (e.altKey || e.ctrlKey || e.metaKey || e.isComposing) return
  if (e.key === '/' && !e.target.matches('input, textarea, select, [contenteditable]')) {
    e.preventDefault()
    openSearch()
  } else if (e.key === 'Escape' && dialog?.open) {
    e.preventDefault()
    dialog.close()
  } else if (e.key === 'Escape' && !dialog) {
    if (hits.hidden && e.target !== input) return
    e.preventDefault()
    input.focus({preventScroll: true})
    hits.hidden = true
  } else if (!hits.hidden && (e.target === input || e.target.matches('.hits a'))) {
    if (e.key === 'Enter' && e.target === input) {
      e.preventDefault()
      if (enterTarget) enterTarget.click()
      else hits.querySelector('a')?.focus()
    }
    if (e.key === 'ArrowDown' || e.key === 'ArrowUp') {
      e.preventDefault()
      if (e.target === input) {
        (e.key === 'ArrowDown' ? hits.querySelector('a') : hits.lastElementChild)?.focus()
      } else {
        const next = e.key === 'ArrowDown' ? e.target.nextElementSibling : e.target.previousElementSibling
        const target = next?.matches('a') ? next : input
        target.focus()
      }
    }
  }
})

// Keep explicit links authoritative. Only the bare server entry uses a saved preference.
const language = document.querySelector('.language')
const preferenceKey = 'fqfp.language'
try {
  if (!isZh && location.pathname.endsWith('/') && !location.search && !location.hash &&
      localStorage.getItem(preferenceKey) === 'zh-CN') location.replace(language.href)
} catch { /* Local files and private windows may disable storage. */ }

const controls = document.querySelectorAll('.comparison input[type=range]')
const panels = new Map()
const expanded = new Set((params.get('panels') || '').split(','))
for (const result of document.querySelectorAll('.result')) {
  const id = result.id || result.querySelector('.lean code').textContent
  for (const details of result.querySelectorAll('details')) {
    const key = id + (details.classList.contains('meaning') ? '-status' : '-proof')
    panels.set(key, details)
    if (expanded.has(key)) details.open = true
    details.addEventListener('toggle', updateLanguageLink)
  }
}
if (!dialog && params.has('search')) {
  input.value = params.get('search')
  showResults()
}
for (const control of controls) {
  const value = params.get(control.id)
  if (value && Number.isFinite(Number(value))) control.value = value
}
function updateLanguageLink() {
  const state = new URLSearchParams(location.search)
  if (panels.size) {
    const open = [...panels.keys()].filter(key => panels.get(key).open)
    if (open.length) state.set('panels', open.join(','))
    else state.delete('panels')
  }
  if (!dialog) {
    if (input.value.trim()) state.set('search', input.value.trim())
    else state.delete('search')
  }
  // The offline reader cannot use replaceState to change the file's query.
  for (const [key, selector] of [['guide', '#guide'], ['q', '#term-query']]) {
    const filter = document.querySelector(selector)
    if (filter) {
      if (filter.value) state.set(key, filter.value)
      else state.delete(key)
    }
  }
  for (const control of controls) {
    if (control.value !== control.defaultValue) state.set(control.id, control.value)
    else state.delete(control.id)
  }
  language.search = state
  language.hash = location.hash
}
language.addEventListener('click', () => {
  updateLanguageLink()
  try { localStorage.setItem(preferenceKey, language.hreflang) } catch { /* Optional preference. */ }
})
window.addEventListener('hashchange', updateLanguageLink)
window.addEventListener('pageshow', updateLanguageLink)
document.addEventListener('input', updateLanguageLink)
document.querySelector('#reset-filter')?.addEventListener('click', updateLanguageLink)
updateLanguageLink()

const draws = document.querySelector('#draws')
if (draws) {
  // Both bars use the same fixed scale, with Campbell's largest value at N = 4.
  const maxBound = (2 / draws.min) * Math.exp(2 / draws.min)
  function displayBound(selector, value) {
    const output = document.querySelector(selector)
    output.value = value.toFixed(5)
    document.querySelector(selector + '-bar').style.width = value / maxBound * 100 + '%'
  }
  function compare() {
    const bound = 2 / Number(draws.value)
    document.querySelector('#count').value = 'N = ' + draws.value
    displayBound('#campbell', bound * Math.exp(bound))
    displayBound('#fqfp', bound)
    const improvement = -Math.expm1(-bound) * 100
    document.querySelector('#improvement').value =
      isZh ? 'FQFP 的上界比 Campbell 的上界低 ' + improvement.toFixed(2) + '%。' :
        'The FQFP bound is ' + improvement.toFixed(2) + '% lower than Campbell’s.'
  }
  compare()
  draws.addEventListener('input', compare)
  document.querySelector('.comparison').hidden = false
}

const thermal = document.querySelector('#thermal-demo')
if (thermal) {
  const temperature = thermal.querySelector('#temperature')
  const spacing = thermal.querySelector('#spacing')
  const levels = thermal.querySelector('#levels')
  function drawTail() {
    for (const control of [temperature, spacing, levels]) {
      thermal.querySelector(`output[for="${control.id}"]`).value = control.value
    }
    const tail = n => Math.exp(-spacing.value * n / temperature.value)
    const n = levels.valueAsNumber
    thermal.querySelector('#cutoff').value = 'N = ' + n
    const x = k => 12 + 376 * (k - 1) / (levels.max - 1)
    const y = k => 108 - 96 * tail(k)
    const points = Array.from({length: 191}, (_, i) => {
      const k = 1 + i / 10
      return x(k).toFixed(2) + ' ' + y(k).toFixed(2)
    })
    thermal.querySelector('#tail-curve').setAttribute('d', 'M' + points.join(' '))
    thermal.querySelector('#cutoff-line').setAttribute('d', `M${x(n)} 12V108`)
    const point = thermal.querySelector('#cutoff-point')
    point.setAttribute('cx', x(n))
    point.setAttribute('cy', y(n))
    thermal.querySelector('#tail').value = tail(n).toPrecision(5)
  }
  thermal.addEventListener('input', drawTail)
  drawTail()
  thermal.hidden = false
}
