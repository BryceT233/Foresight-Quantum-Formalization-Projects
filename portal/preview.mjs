import './build.mjs'
import { createServer } from 'node:http'
import { readFile } from 'node:fs/promises'
import { extname } from 'node:path'

const mime = { '.html': 'text/html', '.css': 'text/css', '.svg': 'image/svg+xml', '.js': 'text/javascript',
  '.png': 'image/png', '.xml': 'application/xml' }
const port = Number(process.argv[2] ?? 4173)
createServer(async (req, res) => {
  const [path, query] = req.url.split('?')
  if (path === '/zh') {
    res.writeHead(302, { Location: '/zh/' + (query ? '?' + query : '') })
    return res.end()
  }
  const file = path === '/zh/' ? 'zh/index.html' : path.slice(1) || 'index.html'
  const type = mime[extname(file)]
  if (Object.hasOwn(mime, extname(file)) && /^(?:zh\/)?[a-zA-Z0-9-]+\.[a-z]+$/.test(file)) {
    const data = await readFile(new URL('dist/' + file, import.meta.url)).catch(() => null)
    if (data) {
      res.writeHead(200, { 'Content-Type': type + '; charset=utf-8', 'Cache-Control': 'no-store' })
      return res.end(data)
    }
  }
  res.writeHead(404, { 'Content-Type': 'text/html; charset=utf-8' })
  res.end(await readFile(new URL('dist/404.html', import.meta.url)))
}).listen(port, '127.0.0.1', () => console.log('FQFP at http://127.0.0.1:' + port + '/'))
