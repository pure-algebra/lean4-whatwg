# 2026-10-13 ribbon edges design and receipt

**The one thing to know before merging:** Effect4 production imports the strict integer `Scene.Ribbon`, not rational `Value.Ribbon.Span.ofEdges`.
The rational constructor inherits Geometry's existing R-11 ceiling and reaches `Classical.choice` through core arithmetic.

## Base and head

Branch: `codex/ribbon-edges`.
Base: `1ecaf5c1d422a1c98b9d61717ba777b7507d7bf6`.
Source head: `e77e9d0ed68d120ecce5477d16c086cc40cc3561`.
The following completion commit holds projections, the graph link repair and this receipt.
Worktree: `C:/Users/kokok/Dev/lean4-whatwg-svg-reconcile`.

## Placement before proofs

Owner: `Ribbon.Span` in `Whatwg/Svg/Geometry/Ribbon.lean`.
Disposition: derived algebraic constructor over the existing carrier, under ruling SV-141.
No new type, SVG algorithm, or specification span is introduced.
The relation is to `Span.right` and `Span.left`, not to rendered bytes or real curves.
The assurance route inherits `SVG-LF-GRAMMAR`, contributing to `SVG-PG-SEAM`'s representation edge.

| Declaration | Role | Reach | Consumer |
| --- | --- | --- | --- |
| `Whatwg.Svg.Value.Ribbon.Span.ofEdges` | derived constructor in `Ribbon.lean` | every pair of rational cubic controls | paired-edge readers in `WhatwgTest/Html/SvgRibbon.lean` |
| `Whatwg.Svg.Value.Ribbon.Span.ofEdges_right` | recovery law in `Ribbon/Laws.lean` | complete right cubic equality, without hypotheses | rational paired-edge reconstruction |
| `Whatwg.Svg.Value.Ribbon.Span.ofEdges_left` | recovery law in `Ribbon/Laws.lean` | complete left cubic equality, without hypotheses | rational paired-edge reconstruction |

Private scalar arithmetic helpers serve only these two recovery laws.
The constructor takes corresponding controls from two cubics.
Each centre control is their midpoint.
Each half control is half their difference, from left to right.
The laws recover the supplied cubics through the existing sum and difference definitions.
This serves R14's authoring consumer, without introducing another outline representation.

The obligations do not establish chain joins, tangent continuity, simplicity, offsets, docking, or a rounding bound.
The Effect4 consumer owns sampling, endpoint selection, and flare control construction.
No checked list constructor or refusal is added.

The initial plan gives the rational constructor to the production adapter.
The exact strict audit refuses that dependency through core `Rat` arithmetic.
The coordinator then selects an integer owner, before its implementation starts.
`docs/SVG-RIBBON-DAG.md` records every integer declaration's placement, signature and disposition before its proofs.
`Scene.Ribbon` stores paired `ICubic` edges, right first and left second, both in travel order.
It projects the open sides and assembles the perimeter with direct control reversal and repeated-control caps.
The new carrier belongs to `SVG-PG-RIBBON`, with every edge left open.
Its endpoint laws serve the assigned Effect4 connected organic body adapter.
They establish no joins inside supplied sides, tangent agreement, or geometric simplicity.
The integer code imports `Scene.Moves` alone and never imports rational geometry.

## Changed files

- `Whatwg/Svg/Geometry/Ribbon.lean` adds the rational paired-edge constructor.
- `Whatwg/Svg/Geometry/Ribbon/Laws.lean` adds two recovery laws and two private scalar helpers.
- `Whatwg/Svg/Scene/Ribbon.lean` adds the integer carrier, perimeter constructor and endpoint observations.
- `Whatwg/Svg.lean` exports the integer owner.
- `WhatwgTest/Html/SvgRibbon.lean` adds asymmetric rational readers and a premature-rounding control.
- `WhatwgTest/Svg/Ribbon.lean` adds integer readers and a broken-chain control.
- `WhatwgTest.lean` reaches the integer battery.
- `WhatwgTest/Ledger.lean` records the rational laws and the new integer graph.
- `WhatwgTest/Ledger/SvgRibbon.lean` holds that graph's open edges.
- `docs/SVG-RIBBON-DAG.md` and `docs/receipts/SVG-PG-RIBBON.md` record placement and history.
- `COORDINATION.md` holds claims and ruling R-S58.
- `generated/declarations/WhatwgSvg.tsv` and `generated/graphs/` change through their generators.
- This receipt records commands, evidence and limits.

## Commands and results

Every Lake command runs from the named worktree with `LEAN_NUM_THREADS=3` and `LAKE_CACHE_DIR` empty.
Logs live under `C:/Users/kokok/Dev/`.

| Command | Result | Log |
| --- | --- | --- |
| `lake build Whatwg.Svg.Geometry.Ribbon.Laws WhatwgTest.Html.SvgRibbon WhatwgTest.Ledger` | exit zero, 68 jobs | `svg-ribbon-edges-narrow.log` |
| `lake build Whatwg.Svg.Scene.Ribbon WhatwgTest.Svg.Ribbon WhatwgTest.Ledger` | exit zero, 23 jobs | `svg-ribbon-integer-narrow.log` |
| `lake build` after the integer owner | exit zero, 1089 jobs | `svg-ribbon-integer-build.log` |
| `lake exe whatwg_declsnapshot --write`, then without `--write` | PASS, 30327 declarations in eleven libraries | `svg-ribbon-declarations-write.log`, `svg-ribbon-declarations.log` |
| `lake exe whatwg_ledger --write`, then without `--write` | PASS, seventeen graphs and 349 uniquely owned production modules | `svg-ribbon-ledger-write.log`, `svg-ribbon-ledger.log` |
| `lake exe whatwg_trustgate` | PASS | `svg-ribbon-whatwg_trustgate.log` |
| `lake exe whatwg_citations` | PASS, 1041 files scanned | `svg-ribbon-whatwg_citations.log` |
| `lake exe whatwg_vendorseal` | PASS | `svg-ribbon-whatwg_vendorseal.log` |
| `lake exe whatwg_cssblocks` | PASS, eleven sealed modules and 22 controls | `svg-ribbon-whatwg_cssblocks.log` |
| `lake exe whatwg_trustselftest` | PASS, 33 compiled plants, 76 seconds | `svg-ribbon-trustselftest.log` |
| `lake env leanchecker Whatwg.Svg.Geometry.Ribbon Whatwg.Svg.Scene.Ribbon WhatwgTest.Html.SvgRibbon WhatwgTest.Svg.Ribbon WhatwgTest.Ledger.SvgRibbon` | exit zero, no stdout | `svg-ribbon-kernel-narrow.log` |
| `lake env leanchecker WhatwgTest.Ledger` | exit zero, no stdout | `svg-ribbon-kernel-ledger.log` |

The first ledger run refuses the missing exact generated-file link in `docs/SVG-RIBBON-DAG.md`.
The repaired document names `generated/graphs/SVG-PG-RIBBON.md`, and both subsequent runs pass.
The first rational proof build refuses closed numeral reduction under ordinary `decide`.
Kernel reduction of that numeral repairs it without a new axiom or exception.
An initial replay names the umbrella SVG and Test roots and runs beyond the narrow cycle scope.
The landing evidence uses the changed declaration-owner prefixes above instead.
The umbrella source edits add imports and declare no new constant.

## Axiom output

The exact audits use Effect4's cycle-aware dependency walk, compiled under the same Lean toolchain.
The scratch files live outside the audited kit tree.

```powershell
$env:LEAN_NUM_THREADS='3'
$env:LAKE_CACHE_DIR=''
$env:LEAN_PATH='C:/Users/kokok/.codex/worktrees/pegs-port/lean4-effect4/.lake/build/lib/lean'
lake env lean C:/Users/kokok/Dev/svg-ribbon-integer-audit.lean
```

That file imports `ProofGraph.AxiomAudit` and `Whatwg.Svg.Scene.Ribbon`.
It runs `#axiom_audit checked Whatwg.Svg.Scene.Ribbon`.
Result: 36 declarations stay within `[propext, Quot.sound]`, with no planned goals.
The checked walk agrees at 936 captured constants, over the labels `[propext]`.
The log is `svg-ribbon-integer-audit.log`.

The initial rational probe runs `ProofGraph.reachedAxiomsMany` over the constructor and both recovery laws.
`lake env lean C:/Users/kokok/Dev/svg-ribbon-edges-audit.lean` refuses the strict ceiling at `Span.ofEdges`.
Its reached axioms are `[propext, Quot.sound, Classical.choice]`.
`lake env lean C:/Users/kokok/Dev/svg-ribbon-edges-why.lean` reports checked dependency paths.
The constructor reaches choice through `Vec.mid` and core `Rat` addition.
The right recovery law reaches it through `Rat.add_mul` and core `Int.natCast_eq_zero`.
The logs are `svg-ribbon-edges-audit.log` and `svg-ribbon-edges-why.log`.
The coordinator retains these rational declarations under Geometry's existing R-11 ceiling.
No strict exception, wider scene ceiling, or token exemption is added.

The full build and executable trust host both report 669 sources and 61514 declarations.
Choice reaches 7516 of 44351 production declarations, 1190 of 10441 test declarations and 733 of 6722 gate declarations.
Eleven strict prefixes admit no exact exception, and no source-token exemption exists.

## Evidence

The rational recovery laws have exact algebraic scope.
Finite readers use asymmetric cubic controls.
The integer laws observe the first edge, last cap and equal perimeter endpoints.
The broken-chain control retains unequal neighbouring side endpoints while the endpoint law still holds.
No host-only observation is claimed by this slice.

## Open obligations

The assigned Effect4 adapter and its consumer checks remain outside this kit slice.
No theorem yet relates the integer paired stage to the rational centre-and-half stage.
General C0 chaining, regular tangent continuity and contour simplicity stay open in the new graph.
Existing Ribbon geometry gaps and D137/D143 declaration placement remain open.

## Proposed decisions rows

None.
