# FQFP Quantum Library

[English](https://brycet233.github.io/Foresight-Quantum-Formalization-Projects/) ·
[简体中文](https://brycet233.github.io/Foresight-Quantum-Formalization-Projects/zh/) ·
[Lean API](https://brycet233.github.io/Foresight-Quantum-Formalization-Projects/docs/)

## Local preview

From the repository root, use Node.js 24 to build and start a local preview.

```sh
node portal/preview.mjs
```

Open [the homepage](http://127.0.0.1:4173/). An optional port can follow the command.
The server binds to the loopback interface. Stop it with Ctrl+C. To rebuild after an
edit, run `node portal/build.mjs` and refresh the browser. The generated
`portal/dist/index.html` also opens directly from disk. Search and the source
reader work offline. The API documentation, GitHub, arXiv and TrotterZoo links open external sites.

## Publishing

[Lean Action CI](../.github/workflows/lean_action_ci.yml) runs the portal tests with Node.js 24.
The tests build both languages from the same checkout as the Lean library. On a push to the
default branch, the workflow combines `portal/dist/` with the generated API documentation
in `docs/docs/` and publishes `docs/` as one GitHub Pages artifact. Keep `dist/` out of Git.

The workflow sets `PORTAL_REVISION` to the full commit SHA for the footer links. Local
previews omit them so that uncommitted changes cannot be mistaken for published proofs.
The two share cards are 1200 × 630 PNG files. The sitemap covers the reading pages in
both languages. The source reader stays accessible by direct link and is excluded from
indexing. Keep the project URL in [publishing.mjs](publishing.mjs) in sync with GitHub Pages
when renaming or moving the repository.

## 中文版与双语维护

打开[中文首页](http://127.0.0.1:4173/zh/)，也可以直接打开 `portal/dist/zh/index.html`。
英文版沿用原有网址。点击页头的 **中文** 或 **EN** 即可切换到对应页面，保留首页搜索词、
学习路径、词典筛选、演示参数、证明定位和源码行号。浏览器允许本地存储时，访问预览站根路径
`/` 会沿用上次手动选择的语言。直接打开具体网址或本地文件时，以链接中的语言为准。

两个版本都能搜索中文、英文和 Lean 声明。搜索结果可以按类型筛选。回车打开明确的首选项，
并列时先聚焦首项，用方向键选择后再按回车。Esc 收起搜索结果，保留输入。
中文词典同时列出英文原名，按英文首字母分组。按学科、路径或主题筛选后直接列出匹配项。
从正文查阅术语时，可通过词条上方的链接回到原文的核心定义，继续原有学习路径。
中文排版使用设备上的中文字体。分发离线版时请保留整个 `dist` 目录，两个版本共用字体、
插画、样式和脚本。

在 [locales/zh](locales/zh/) 中维护译文。主题、术语和路径使用原页面 ID，库内定理使用
Lean 全名，审计说明使用审计 ID，修正命题加 `-correction` 后缀。步骤与阅读提示按英文原文
的顺序排列。公式、证明状态、声明及源码行号由同一个构建流程生成。

执行 `node --test portal/portal.test.mjs` 会列出英文目录或引用的审计条目发生变化的页面。
核对译文后，按实际复核的 ID 更新记录。例如，复核 qDRIFT 和保真度后运行以下命令。

```sh
node portal/locales/zh/revisions.mjs --record qdrift fidelity
node --test portal/portal.test.mjs
```

记录用于发现原文变更。译文的准确性仍需人工核对。

## Content

[Pinnacles](http://127.0.0.1:4173/pinnacles.html) groups 24 guides into nine subjects.
[Learning Paths](http://127.0.0.1:4173/paths.html) offers five suggested reading
sequences. [Errata](http://127.0.0.1:4173/errata.html) compares the original and
corrected claims for Alberti’s formula and conjugation on Pauli generators.
The [dictionary](http://127.0.0.1:4173/dictionary.html) contains 129 terms.
Choose a topic or a path to filter the list or use **View in dictionary** from a pinnacle.
The preview preserves the selection in the URL, e.g.
[terms for Suzuki formulas](http://127.0.0.1:4173/dictionary.html?guide=suzuki).
Use the letter index or narrow the list by subject, term, Chinese alias or Lean name.
Opening a definition from this list and following its Dictionary link restores
the filters and jumps to that entry. A shared filtered view can include both
`guide` and `q`, e.g. `dictionary.html?guide=qdrift&q=norm`.

Press `/` to search the library and use the arrow keys to select a result.
Choosing a Lean declaration opens its evidence and focuses the matching link.
In the source reader, use the up and down arrow keys to move between lines,
Tab to leave the code, and **Wrap lines** to toggle wrapping. Open an evidence
status label to see how the result relates to its source.

[The catalog](catalog.mjs) combines the original prototypes with the first
[guides](guides.mjs) and [definitions](definitions.mjs). The second batch adds
[12 pinnacles](pinnacles.mjs) and [58 concepts](concepts.mjs).
Use stable, unique page IDs. List term IDs on each guide to generate the
dictionary filter and backlinks. Add the corresponding illustration in [art.mjs](art.mjs).
Each guide needs at least one source of evidence. Use `claims` for existing IDs
in [quantum.json](../audit/quantum.json) and [claims.json](../audit/claims.json).
Use `libraryResults` for an array of direct Lean results, each with a title,
scope, qualified name and source file. Both kinds can appear together. For
example, the general Suzuki order result has a **Library theorem** label above
the fourth-order paper comparisons.

Edit [paths.mjs](paths.mjs) to change a reading sequence. Each step pairs a guide
or term ID with a short reading prompt. The build generates links to the previous
and next steps, plus a dictionary filter combining the terms from all steps.
Step links carry the selected path in the URL, e.g. `qdrift.html?path=path-energy`.
The active path supplies the reading prompt, progress and next step. Opening the
same page outside a path lists the available paths without assuming a reading order.
The energy path ends with a definition and sampling guarantees for a fixed VQE
preparation. This entry does not count towards the 24 pinnacles.

Each group in `connections` links all its terms in both directions. Keep groups
small and add each new term to at least one group. For a case study, set
`caseStudy`, list its audit ID in `claims` and provide the two comparison labels
in `comparison`. The audit entry must have a separate `correction`. An optional
`relatedGuide` creates reciprocal links between a case study and a guide.

The qDRIFT comparison shows numerical evaluations at λt = 1 rounded to five decimal places.
The two bars share a fixed scale with the largest displayed bound at four draws.
The [oscillator demo](http://127.0.0.1:4173/thermal-oscillator.html) plots
exp(−ΔN/T) with k_B = 1 for 1 to 20 retained levels. The readout shows five
significant figures. These demos evaluate formulas numerically in the browser.

Headings use [Newsreader](https://github.com/productiontype/Newsreader) from Google Fonts.
The build embeds the local WOFF2 subsets and [SIL Open Font License](fonts/OFL.txt)
in the stylesheet so that offline previews do not contact a font service.

The build copies the selected Lean files into local HTML source views with line anchors.
It tracks named namespaces and matches qualified declaration names in the selected
files. Add any extra modules for proof links to `files` in [build.mjs](build.mjs).
The build fails for missing or ambiguous matches. The line-based indexer handles
the syntax used in these files and cannot verify elaboration or mathematical meaning.
Status and evidence come from the working tree. Follow the [audit guide](../audit/README.md)
to check them independently. Review prose, conventions and source references when
updating the catalog. No TrotterZoo checkout is required.

Run `node --test portal/portal.test.mjs` to rebuild and check both batches,
reading sequences, internal links, search coverage, dictionary filters, reciprocal
links, source disambiguation and selected audit evidence. These tests do not run Lean.
