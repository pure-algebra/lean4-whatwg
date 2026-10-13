# Peg ownership transfer

Base: `098ead545bef134638ffdc3e5cb561233717257f`.
Source: lean4-effect4 commit `36d5b01401ce451a00b39c008679cc6d8388bb4d`.
The coordinator asks for one geometric owner and thin consumer adapters.

The kit owns the integer belt, the rooted contour fold, and passive peg figures.
Effect4 owns authored glyphs, the meanings of unit markings, colours, and the final SVG boundary.

| Carrier | Syntax | Arrows | Existing owner | Disposition |
| --- | --- | --- | --- | --- |
| `Peg` | centre and signed radius | `at`, `arc`, `inset`, `move` | Effect4 `Tube/Belt.lean` | Transfer to `Scene/Belt.lean`; reuse `IVec` and `ICubic` |
| `GridPeg` | integer point and signed pixel radius | `move`, `toPeg` | Effect4 `Tube/Skeleton.lean` | Transfer to `Scene/Skeleton.lean`; reuse `IVec` |
| `Skeleton` | `cap`, `run`, `bend`, `fork` | recursive `tour`, `walk`, `move` | Effect4 `Tube/Skeleton.lean` | Transfer with stored contour order |
| `PegBody` | skeleton, depth, solid marking | `move` | Effect4 `Tube/PegFigure.lean` | Transfer passive record |
| `PegUnit` | grid peg, hollow marking, depth | `move` | Effect4 `Tube/PegFigure.lean` | Transfer passive record; consumer supplies meaning |
| `PegFigure` | bodies and units | `move` | Effect4 `Tube/PegFigure.lean` | Transfer passive record |

No SVG algorithm owns these types. They implement the coordinator's peg language, an extension of the kit's integer scene layer.
The graph is `SVG-PG-PEG`, because the contour fold is recursive and tangent admission can refuse a pair.
Each module belongs to that graph's fence. No existing scene leaf owns it.

The kit uses `IVec` for every point and normal, and `ICubic` for every resulting segment.
The consumer adapter converts old pairs and cubics at the rendering boundary.
The scale `Belt.ONE` is 1000000000. Grid step is a caller argument; radii use the twelve-pixel slot convention.

`pegOutlines` moves from the consumer renderer into `Skeleton.lean`.
It removes adjacent repeated scaled pegs with `eraseReps`.
It keeps nonadjacent revisits of a peg, which can represent distinct contour excursions.
The empty tour gives empty paths. A single scaled peg gives two semicircles, each four cubics.
The general belt shares normals between its outer and inset paths.

## Law placement

The observation of `normal_inset` and `normal_move` is the exact computed optional integer normal.
The observation of `Skeleton.tour_move` is the ordered list of grid pegs.
`walk_head`, `walk_last`, and `walk_closed` observe the first and last tree-walk vertices.
These source laws transfer with their proofs, adjusted for the canonical vector fields.
The graph's laws edge records their reach and leaves the remaining geometry properties open.

The battery reads those laws at concrete peg pairs and trees.
Finite controls cover contained pegs, empty and single tours, adjacent repeats, and nonadjacent revisits.
Rounded chaining, tangent alignment, casing distance, and translation are finite evaluations.
They establish no exact real-curve smoothness, global simplicity, or tangent totality.
No browser agreement is claimed.

Independent review finds the first draft used 1000000 for the normal scale.
The frozen source uses 1000000000, which the repaired transfer keeps.
The final checks run after this correction.
The repaired battery pins one normal to literal coordinates independent of `Belt.ONE`.
The reviewer compares the transferred arithmetic and contour syntax against the frozen source and finds no further blocker.
The normalization comment now states rounding at the scale.

## Commands and results

Each Lake command runs with `LEAN_NUM_THREADS=3` and `LAKE_CACHE_DIR` empty.

| Command | Result | Log under `C:/Users/kokok/Dev/` |
| --- | --- | --- |
| `lake build WhatwgTest.Svg.Pegs WhatwgTest.Ledger` | exit 0, 24 jobs | `svg-pegs-narrow.log` |
| `lake build` | exit 0, 1085 jobs | `svg-pegs-build.log` |
| `lake exe whatwg_declsnapshot --write`, then without `--write` | PASS, 30292 declarations in eleven libraries | `svg-pegs-whatwg_declsnapshot.log` |
| `lake exe whatwg_ledger --write`, then without `--write` | PASS, sixteen graphs and 348 uniquely owned production modules | `svg-pegs-whatwg_ledger.log` |
| `lake exe whatwg_trustgate` | PASS | `svg-pegs-whatwg_trustgate.log` |
| `lake exe whatwg_citations` | PASS | `svg-pegs-whatwg_citations.log` |
| `lake exe whatwg_vendorseal` | PASS | `svg-pegs-whatwg_vendorseal.log` |
| `lake exe whatwg_cssblocks` | PASS | `svg-pegs-whatwg_cssblocks.log` |
| `lake exe whatwg_trustselftest` | PASS, 90 planted rows, 33 compiles, 60 seconds | `svg-pegs-whatwg_trustselftest.log` |

Both trust hosts report 666 sources and 61466 declarations.
`Classical.choice` reaches 7509 of 44308 production declarations, 1188 of 10436 test declarations and 733 of 6722 gate declarations.
Eleven strict prefixes admit no exception. No source-token exemption exists.

The independent review checks arithmetic against the frozen source and executable contour syntax after namespace and carrier conversion.
The source's scale and the rounding comment are repaired before these final runs.
No further blocker remains.

The Effect4 adapter seat reports commit `a079215704a0d88c7abd9ac61afa1746f7cbf9bf`.
Its finite comparison against the frozen source covers all 37 authored shapes' body and unit contours.
That report is bounded consumer evidence, not a general conversion theorem.
The graph leaves conversion agreements and the remaining geometric properties open.

The original kit checkout still has sixteen changed files.
Its binary patch has SHA-256 `ecd889dde8b443d65c507fdc3acd1e3aa1908e82761fb036a8d1aa093e68d6f0`, matching the captured patch.
Nothing is pushed.

`lake env leanchecker Whatwg.Svg.Scene.Belt Whatwg.Svg.Scene.Skeleton Whatwg.Svg.Scene.PegFigure WhatwgTest.Svg.Pegs WhatwgTest.Ledger.SvgPeg Whatwg.Svg WhatwgTest.Ledger` exits 0 with no stdout.
The completed shell session is `95533`.
