// Classic script so that the generated site also works directly from disk.
// Rows hold title, kind, page ID, aliases, declarations, related text, alternate title and optional path steps.
const normalize = s => s.normalize('NFKC').toLowerCase().replace(/[’']/g, '').replace(/[-–‑_\s]+/g, ' ').trim()

function searchLibrary(index, value) {
  const query = normalize(value)
  if (!query) return []
  const words = query.split(' ')
  const matches = []
  const declarations = new Set()
  for (const [title, kind, id, aliases = '', names = [], related = '', alternate = ''] of index) {
    const heading = normalize(title)
    const other = normalize(alternate)
    const alias = normalize(aliases)
    const tokens = (heading + ' ' + other).split(/[^\p{L}\p{N}]+/u)
    const keywords = [heading, other, alias, normalize(kind), normalize(related)].join(' ')
    const includesAll = text => words.every(word => text.includes(word))
    // "Bell" is a word in "Bell pair", but not in the surname "Campbell".
    const matchesWords = text => words.every(word => /^[a-z0-9]/.test(word) ?
      text.split(/[^a-z0-9.]+/).some(token => token.startsWith(word)) : text.includes(word))
    let score = 0
    if (heading === query || other === query) score = 100
    else if (kind === 'Definition' && [heading, other].includes('量子' + query)) score = 94
    else if (words.every(word => tokens.includes(word))) score = heading.startsWith(query) || other.startsWith(query) ? 92 : 90
    else if (includesAll(heading) || includesAll(other)) score = 80
    else if ((' ' + alias + ' ').includes(' ' + query + ' ')) score = kind === 'Definition' ? 75 : 70
    else if (matchesWords(alias)) score = 60
    else if (matchesWords(keywords)) score = 40
    if (score) matches.push({title, kind, id, score, alternate, indirect: score < 80})

    for (const name of names) {
      if (declarations.has(name)) continue
      declarations.add(name)
      const full = normalize(name)
      const exact = full === query
      const short = full.split('.').at(-1) === query
      if (exact || short || (query.length >= 3 && includesAll(full))) {
        matches.push({title: name, kind: 'Lean declaration', id, topic: title,
          score: exact ? 110 : short ? 95 : 30})
      }
    }
  }
  // Give each type a turn among equally relevant results. A broad query such
  // as “量子” should not fill the whole mobile preview with learning paths.
  const counts = new Map()
  for (const match of matches) {
    const key = match.score + match.kind
    match.position = counts.get(key) || 0
    counts.set(key, match.position + 1)
  }
  return matches.sort((a, b) => b.score - a.score || a.position - b.position)
}
