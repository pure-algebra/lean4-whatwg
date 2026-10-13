# Kit declaration placement

Status: design and receipt.
Scope: D137 and D143 of `COORDINATION.md`.
Base: `9bc11e532de6df9bea395622b5558d828f6f71f7`.

The declaration names, statements and proof bodies stay. Each declaration moves to the module that owns its subject.

| Declaration | Former module | Owner module | Consumer | Assurance |
| --- | --- | --- | --- | --- |
| The instance deciding `Whatwg.Svg.Scene.Distinct` | `Whatwg/Svg/Scene/Step.lean` | `Whatwg/Svg/Scene/Join.lean` | Join and step laws | `SVG-LF-SCENE`, strict ceiling |
| `Whatwg.Css.Syntax.Bracket.opening`, `closing` | `Whatwg/Css/Syntax/Write.lean` | `Whatwg/Css/Syntax/Tree.lean` | Parser and writer | `CSS-PG-SYNTAX`, syntax data |
| `Whatwg.Css.Syntax.Follows` and its fifteen token/value laws | `Whatwg/Html/Content/Structure/Selector/Laws.lean` | `Whatwg/Css/Syntax/Build/Laws.lean` | Selector laws | `CSS-PG-SYNTAX`, existing token judgments |

The parser imports tokenization directly. The readable-tree module imports the writer explicitly because its tests read written tokens.

The fifteen laws are `quiet_append_calm`, `calm_colon`, `calm_openSquare`, `calm_fullStop`, `follows_nil`, `follows_cons_token`,
`follows_cons_brackets`, `follows_append`, `Value.quiet_append_of_follows`, `Value.quiet_colon_cons`, `Value.quiet_append_space`,
`Value.quiet_append_comma`, `Value.quiet_pseudo_call`, `Value.writable_pseudo_call` and `Value.writable_append_comma`.
The move contains fifteen theorems and the helper predicate `Follows`, sixteen declarations in total.

These moves establish no new judgment or geometric law. The existing hypotheses and host boundaries stay.
The remaining geometric helpers, token round trips and spring laws stay open under D137 and D143.

Run the narrow modules, the full build, the executable trust gate, the declaration snapshot, the graph ledger and kernel replay.
Regenerate declarations with `lake exe whatwg_declsnapshot --write`.
Record actual commands and results in the landing ruling.

## Commands and results

Each Lake command runs with `LEAN_NUM_THREADS=3` and `LAKE_CACHE_DIR` empty.

- `lake build Whatwg.Svg.Scene.Join Whatwg.Svg.Scene.Step Whatwg.Css.Syntax.Tree Whatwg.Css.Syntax.Parse Whatwg.Css.Syntax.Readable Whatwg.Css.Syntax.Build.Laws Whatwg.Html.Content.Structure.Selector.Laws WhatwgTest.Html.SheetFacts WhatwgTest.Svg.UseJoin WhatwgTest.Html.SvgStep`: exit 0, 110 jobs.
- `lake build`: exit 0, 1079 jobs.
- `lake env leanchecker Whatwg.Svg.Scene.Join Whatwg.Svg.Scene.Step Whatwg.Css.Syntax.Tree Whatwg.Css.Syntax.Write Whatwg.Css.Syntax.Parse Whatwg.Css.Syntax.Readable Whatwg.Css.Syntax.Build.Laws Whatwg.Html.Content.Structure.Selector.Laws`: exit 0, no stdout; shell session `16557`.
- `lake exe whatwg_declsnapshot --write`, then without `--write`: PASS, 30074 declarations in eleven libraries.
- `lake exe whatwg_ledger`: PASS, 345 production modules with one owner each.
- `lake exe whatwg_citations`, `whatwg_vendorseal`, `whatwg_cssblocks` and `whatwg_trustgate`: PASS.

The two trust hosts report 661 sources and 61148 declarations.
`Classical.choice` reaches 7509 of 43999 production declarations, 1188 of 10427 test declarations and 733 of 6722 gate declarations.
Eleven strict prefixes admit no exception. No source-token exemption exists.

Logs live under `C:/Users/kokok/Dev/`, with prefix `svg-placement-`.
The coordinator independently reviews the source moves and reports no blocker.
No browser or real-curve evidence is added. No graph edge closes.
The unchanged coordination lines keep their bytes from the merge commit.
