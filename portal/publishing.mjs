export const site = 'https://brycet233.github.io/Foresight-Quantum-Formalization-Projects/'
export const repo = 'https://github.com/BryceT233/Foresight-Quantum-Formalization-Projects'
const revision = process.env.PORTAL_REVISION
if (revision !== undefined && !/^[0-9a-f]{40}$/.test(revision)) throw Error('Expected a full Git commit in PORTAL_REVISION')

const descriptions = {
  index: ['Explore quantum information and computation through interactive examples, definitions and proofs in Lean 4.',
    '通过交互演示、术语定义和 Lean 4 形式化证明，探索量子信息与量子计算。'],
  paths: ['Follow guided reading paths through quantum information, quantum algorithms and simulation.',
    '从一个问题出发，循序学习量子信息、量子算法和量子模拟。'],
  pinnacles: ['Explore key results by subject, with step-by-step explanations and links to the Lean proofs.',
    '按学科浏览量子信息与计算的核心成果，阅读分步讲解并查看 Lean 证明。'],
  dictionary: ['Look up quantum computing terminology in English or Chinese and find the corresponding Lean definitions.',
    '用中文或英文查找量子计算术语，对照 FQFP 的记号约定和 Lean 定义。'],
  errata: ['Compare published statements with counterexamples, corrected results and their Lean proofs.',
    '对照文献中的原命题、反例和修正命题，查阅各自的 Lean 证明。'],
}
const attribute = text => text.replace(/<[^>]*>/g, '').replace(/&nbsp;/g, ' ')
  .replace(/&(?!(?:amp|lt|gt|quot);)/g, '&amp;').replaceAll('"', '&quot;').replaceAll('<', '&lt;')
const url = (id, zh) => site + (zh ? 'zh/' : '') + (id === 'index' ? '' : id + '.html')

export function metadata(id, title, zh, item) {
  const source = id.startsWith('source-')
  const description = attribute(item?.summary || item?.meaning || descriptions[id]?.[Number(zh)] ||
    (zh ? '查看 Lean 源码 ' + title : 'Read the Lean source for ' + title))
  const canonical = url(id, zh)
  const image = site + (zh ? 'share-zh.png' : 'share-en.png')
  return `<link rel="canonical" href="${canonical}">
  <link rel="alternate" hreflang="en" href="${url(id, false)}">
  <link rel="alternate" hreflang="zh-CN" href="${url(id, true)}">
  <link rel="alternate" hreflang="x-default" href="${url(id, false)}">
  ${source ? '<meta name="robots" content="noindex,follow">' : ''}
  <meta name="description" content="${description}">
  <meta property="og:site_name" content="FQFP">
  <meta property="og:type" content="${item ? 'article' : 'website'}">
  <meta property="og:title" content="${attribute(title)} · FQFP">
  <meta property="og:description" content="${description}">
  <meta property="og:url" content="${canonical}">
  <meta property="og:locale" content="${zh ? 'zh_CN' : 'en_US'}">
  <meta property="og:locale:alternate" content="${zh ? 'en_US' : 'zh_CN'}">
  <meta property="og:image" content="${image}">
  <meta property="og:image:width" content="1200">
  <meta property="og:image:height" content="630">
  <meta property="og:image:alt" content="${zh ? 'FQFP 量子图书馆' : 'FQFP Quantum Library'}">
  <meta name="twitter:card" content="summary_large_image">
  <meta name="twitter:image" content="${image}">`
}

export function versionLink(zh, file) {
  if (!revision) return ''
  const href = file ? repo + '/blob/' + revision + '/' + file : repo + '/commit/' + revision
  const label = file ? (zh ? '查看原文件' : 'Source file') : zh ? '源码版本' : 'Revision'
  return `<a class="version" href="${href}" title="${revision}">${label} <code>${revision.slice(0, 9)}</code></a>`
}

export function sitemap(ids) {
  const links = ids.flatMap(id => [false, true].map(zh => '  <url><loc>' + url(id, zh) + '</loc></url>'))
  return '<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n' +
    links.join('\n') + '\n</urlset>\n'
}

// Pages serves the same file at any depth, so all destinations must be absolute.
export function notFound(mark) {
  return `<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Page not found · 找不到页面 · FQFP</title><meta name="robots" content="noindex">
<style>
body{margin:0;background:#fdfdff;color:#191932;font:1rem/1.7 "Segoe UI","Microsoft YaHei",sans-serif}
main{width:min(86%,52rem);margin:12vh auto}header,nav,a{display:flex;align-items:center;gap:.65rem}
header{font-weight:650;font-size:1.45rem;border-bottom:1px solid #dbdce8;padding-bottom:1rem}
svg{width:2.4rem}strong{margin-left:auto;color:#4835bd}h1{font:500 clamp(2.5rem,7vw,5rem)/1.1 Georgia,serif;margin:1em 0 .4em}
h1 span{display:block;color:#4835bd;font:500 .68em/1.6 "Songti SC",SimSun,serif}
nav{flex-wrap:wrap;column-gap:2rem;margin-top:2rem}a{min-height:44px;color:#4835bd;text-underline-offset:.25em}
</style></head>
<body><main><header>${mark} FQFP <strong>404</strong></header>
<h1>Page not found<span lang="zh-CN">找不到这个页面</span></h1>
<p>Search the library or look up a declaration in the API documentation.<br>
<span lang="zh-CN">请返回图书馆搜索，或在 API 文档中查找 Lean 声明。</span></p>
<nav><a href="${site}index.html">Quantum Library</a><a href="${site}zh/" lang="zh-CN">量子图书馆</a>
<a href="${site}docs/">Lean API</a></nav></main></body></html>`
}
