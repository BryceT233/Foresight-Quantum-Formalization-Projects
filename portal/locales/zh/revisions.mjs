// Track only the catalog and audit entries used by this edition. Rebuilding the
// site must never silently acknowledge changes to the English sources.
import { createHash } from 'node:crypto'
import { readFileSync, writeFileSync } from 'node:fs'
import { topics, terms } from '../../catalog.mjs'
import { paths } from '../../paths.mjs'

const file = new URL('revisions.json', import.meta.url)
const audit = name => JSON.parse(readFileSync(new URL('../../../audit/' + name + '.json', import.meta.url)))
const quantum = audit('quantum')
const paper = audit('claims')
const current = new Map([...topics, ...terms, ...paths].map(item => {
  const evidence = item.claims?.map(id => quantum[id] || paper[id])
  const content = JSON.stringify([item, evidence])
  return [item.id, createHash('sha256').update(content).digest('hex').slice(0, 16)]
}))
const reviewed = new Map(Object.entries(JSON.parse(readFileSync(file))))
const ids = [...new Set([...current.keys(), ...reviewed.keys()])].sort()
export const pending = ids.filter(id => current.get(id) !== reviewed.get(id))

if (import.meta.main) {
  const [action, ...pages] = process.argv.slice(2)
  if (action !== '--record' || !pages.length) throw Error('Use --record followed by the reviewed page IDs')
  for (const id of pages) {
    if (!ids.includes(id)) throw Error('Unknown page ' + id)
    if (current.has(id)) reviewed.set(id, current.get(id))
    else reviewed.delete(id)
  }
  writeFileSync(file, JSON.stringify(Object.fromEntries(ids.filter(id => reviewed.has(id))
    .map(id => [id, reviewed.get(id)])), null, 2) + '\n')
}
