# Integer ribbon graph (`SVG-PG-RIBBON`)

This graph owns paired integer edges and their perimeter assembly.
The fence is `Whatwg/Svg/Scene/Ribbon.lean`.
The carrier uses existing `ICubic` controls and stores no rational number.
Its fields give both edges of each stretch in travel order, right first and left second.

The native carrier has the signature `List (ICubic × ICubic)`.
The arrows are projections to open cubic chains and assembly to a perimeter list.
It is a separate integer stage beside `Value.Ribbon.Span`, whose centre and half use rational controls.
It owns no SVG standard algorithm, specification span, or codec.
The first contract is the coordinator's continuous-body request recorded in ruling R-S58 of `COORDINATION.md`.

Before implementation, the planned declarations and laws have these placements.

| Declaration | Role | Observation | Consumer |
| --- | --- | --- | --- |
| `Scene.Ribbon` | canonical integer paired-edge carrier | stored controls | Effect4's connected organic body |
| `Ribbon.rights`, `lefts` | projections | complete open edges in travel order | perimeter assembly and consumer checks |
| `Ribbon.reverseEdge` | derived control reversal | all four integer controls | the returning side of the perimeter |
| `Ribbon.cap` | derived straight closure | endpoints and repeated controls | perimeter assembly |
| `Ribbon.outline` | constructor of perimeter data | right edge, end cap, returning left edge, start cap | Effect4's SVG adapter |
| `Ribbon.outline_nil` | empty observation | no edges give no perimeter | empty-body handling |
| `Ribbon.outline_head` | first-point observation | the first right edge starts the perimeter | connected-body observations |
| `Ribbon.outline_last` | last-segment observation | the last cap returns to the first right point | connected-body observations |
| `Ribbon.outline_endpoints` | endpoint observation | the perimeter's first and last points agree | connected-body observations |

These laws serve R14's authoring consumer.
They do not establish chaining between supplied edges, regular tangents, simplicity, or real-curve approximation.
The carrier stores unverified chains, and endpoint agreement alone does not establish C0 continuity.
The graph leaves those obligations open rather than adding an admission API.

```mermaid
flowchart LR
  Edges[Paired integer cubic edges] -->|project| Sides[Open sides]
  Sides -->|assemble| Perimeter[Integer perimeter]
  Perimeter -->|convert| Consumer[Consumer SVG boundary]
```

`WhatwgTest/Ledger/SvgRibbon.lean` owns every edge's status.
`lake exe whatwg_ledger --write` renders the graph under `generated/graphs/`.
`docs/receipts/SVG-PG-RIBBON.md` holds the landing history.
No graph edge closes in this first constructor slice.
