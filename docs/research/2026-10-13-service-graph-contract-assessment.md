# 2026-10-13 service graph contract assessment

Status: research note (history, not authority).
Kit base: `e51195721f47fa767fb84f918dc439e76d83071f`.
Effect4 source: `d6285ddf8ab54ef7d5fc3bb32a23831173e45afe`.
Branch: `codex/service-graph-assessment`.

**The one thing to know:** deepen identity, projection and motion contracts before treating the drawing as a general graph service.
The accepted production connector remains unchanged.

## Question

What must a checked graph snapshot retain across queries, layout and motion?
Which current laws establish those observations, and which boundaries remain open?

An occurrence is one entry in a supplied edge snapshot, including an entry parallel to another.
A persistent identity identifies the same intended node or edge across snapshots.
Incidence associates an operation with its typed input and output ports.
A structural constraint orders positions in a layout; it is not a scheduler event.

## What was read or run

Evidence: **source inspection** at the commits above.
No Lean declaration, production file or generated projection changes.
No Lean build, browser experiment or performance benchmark runs in this lane.
The proposed controls below have not run; they are source-derived witnesses for the next slice.

The Effect4 files are under `C:/Users/kokok/.codex/worktrees/pegs-port/lean4-effect4/`.
The kit files are under `C:/Users/kokok/Dev/lean4-whatwg-svg-reconcile/`.

| Surface | Exact files inspected | Current observation |
| --- | --- | --- |
| Ordered graph and rendering admission | `tools/Tools/View/Graph.lean`, `GraphCheck.lean`, `Place.lean` | Node arrays, positional endpoints, ranks, allocated rectangles and route lookup |
| Program projection | `tools/Tools/View/Flow.lean`, `FlowOrder.lean`, `FlowLaws.lean`, `AlgGraph.lean` | A program fold, structural precedence and positional layout laws |
| Directed queries | `tools/Tools/Graph/Path.lean`, `Index.lean`, `Summary.lean`; `tools/Tools/View/FlowPath.lean`, `FlowReach.lean` | Occurrence paths, sparse buckets and checked reachability |
| Motion and driver | `tools/Tools/View/Motion.lean`, `Look.lean`; `tools/Drivers/View.lean` | Key matching, sampled layouts and still-frame checks |
| Cached rendering | `tools/Tools/View/ConnectorMemo.lean`, `KeyMap.lean` | Exact answers under cache validity |
| Kit graph and layout | `Whatwg/Svg/Scene/Order.lean`, `Layers.lean`, `Layers/Sorted.lean`, `Layered.lean`, `Network.lean` | Generic structural algebra, checked orders, layering and quantity bands |
| Kit motion | `Whatwg/Svg/Scene/Join.lean`, `Join/Whole.lean`, `Plan.lean`, `Resume.lean`, `Reel.lean` | Distinct-key joins, planned changes, interruption and sampled runs |
| Placement authority | Effect4 `docs/core/semantics.md`, `docs/core/system-map.md`; kit `COORDINATION.md` | Concept 7, R14's scope, and existing ownership debts |

## Findings: ranked next slices

### 1. Make identity and incidence the graph checker's boundary

Evidence: **source inspection**.

`GraphCheck.input` checks nonempty, distinct node keys and bounded edge endpoints.
It does not check `GEdge.key` for emptiness or duplication.
`GraphCheck.input_iff` precisely characterizes `InputOK`; it establishes no stronger identity contract.

`Graph.pointKey k r` concatenates the edge key, `@`, and the rank.
A caller node can already hold that text.
`Graph.layout` then uses text-key lookup to associate items and routes.
Its input check does not exclude the collision.

`Flow.layout` names a downward route by `u ++ "→" ++ v`.
Parallel edge occurrences with those endpoints receive the same route key.
`FlowPath.EdgeOccurrence` distinguishes them by `Fin es.length` within its snapshot.
That occurrence identity never reaches the route key.

`GEdge.src` and `GEdge.dst` refer to array positions.
Reordering the node array without reindexing edges changes their incidence.
Stable text keys alone do not prevent that change.

Proposed controls:

- Admit two edges with key `k`, and separately an edge with an empty key.
- Use nodes `a`, `x@1`, `b`, with edges `0→1`, `1→2`, and edge `x:0→2`.
  The long edge requests the same `x@1` key as the middle node.
- Give two edges different occurrence identities and identical endpoints.
  Assert distinct route identities after layout and through a frame join.
- Permute two nodes while retaining the edge positions.
  Show the changed endpoint observation before adding the required reindexing adapter.

Recommendation: check one graph snapshot for unique node and edge identities and total incidence lookup.
Keep the caller's order as separate data.
Compile stable endpoints to bounded positions once.
Use tagged generated-point identities instead of delimiter concatenation.
Keep an operation identity with its typed ports when projecting a fork, race or choice.
Two pairwise links alone do not retain that operation's identity.

Future placement, before any proof work:

- Concept: `initial-algebras-folds`; property: a checked graph view retains its supplied identities and incidence.
- Question: proposed graph-checker and reindexing observation; no new claim identifier or theorem is declared here.
  Consumers: `GraphCheck.input`, `Graph.layout`, `Flow.layout`, and keyed frame updates.
- Reach: finite first-order graph snapshots, bounded endpoints, explicit order and distinct identities.
- Does not establish: program typing, scheduler order, geometric clearance or persistent identity inferred from text.
- Unlocks: R14 navigation and stable authoring explanations; no R14 status changes from this note.

### 2. Keep the program projection distinct from execution meaning

Evidence: **source inspection**.

`Flow.ofProgram` is a `cata_eff` over `flowLayer`.
`Flow.flowOf` names selected constructors and uses a generic serial fallback for others.
This is a visual projection of `NativeEff`, not a second program representation.
Its contract must describe which source observations the projection retains and which it omits.

`Flow.order` maps every `Branching` kind to an overlay.
It removes region and loop structure from that observation.
Therefore a choice, race and all-branches fork can have the same structural order.
`AGraph.denote` uses predicates, so overlay also forgets repeated identical vertices and edges.
That model is suitable for precedence; it is unsuitable for counting multiedges or retaining operation incidence.

`Flow.Realizes` is one-way: order vertices appear, and order edges have layout paths.
`lay_realizes` and `place_keeps_order` establish structural precedence and vertical separation.
They do not establish a relation with the machine's decisions, failures or observed run events.
The `FlowOrder.lean` header states these limits correctly.

The `Flow.lean` header calls the flow what “must happen before” another operation.
Its layout prose calls a cycle-closing static wait a deadlock.
Those phrases exceed the current structural observation.
`Flow.Targets.unresolved` already records that some fiber origins remain unknown.
A static constraint cycle is evidence about the chosen constraint graph, not a proof of runtime deadlock.

Proposed controls:

- Compare `.par .choice k [a,b]` and `.par .fork k [a,b]` under `Flow.order`.
  Retain the distinct operation kinds in the richer projection observation.
- Compare a body with `.loop k body` under `Flow.order`.
  Show that precedence alone cannot identify repetition.
- Include an unresolved await and an await inside an untaken alternative.
  Do not report either as a proved runtime dependency or deadlock.

Recommendation: expose a structural projection with source address, constructor kind, port roles and unresolved observations.
Keep runtime overlays sourced from explicit recorded run data.
Name the observation before proposing any equal-observation theorem.
The graph service consumes the projected data; the machine remains the semantic owner.

Future placement:

- Concept: `initial-algebras-folds`; property: agreement of the source projection's fold with its named visual observation.
- Question: proposed projection agreement; consumers: `Flow.ofProgram`, `Flow.ofPage`, source selection and explanations.
- Reach: the explicitly listed constructor fragment, source addresses and unresolved-target treatment.
- Does not establish: an execution relation, liveness, deadlock detection or conditional branch execution.
- Unlocks: R14 explanations through source addresses.
  A later runtime comparison requires its own `translation-simulation` placement and recorded-run consumer.

### 3. Name each edge relation before offering graph queries

Evidence: **source inspection**.

`Flow.Reach` reads the supplied `List Edge`, including edges with `drawn=false`.
`Flow.layWith` stores loop returns separately in `Box.backs`.
`Box.waitEdges` and `acceptWaits` produce additional constraints and lanes.
`Flow.layout` projects those collections into downward, back and loop routes.
These collections answer different questions.

`ReachTable.reaches_iff` is exact for its supplied edge list after endpoint admission.
It does not identify that list with every visible route or every possible runtime dependency.
The existing registry claim `view-reachability-summary-exact` states this boundary explicitly.

`Tools.Graph.Walk` retains edge occurrences and composes through `Walk.append`.
`Walk.read?` admits a supplied path and retains its occurrence list.
`explainReaches_isSome` agrees with the bounded legacy query.
Failure of that query is not an unbounded absence result.
`Summary.Checked` provides a separate complete directed-reachability observation for an admitted finite snapshot.

Proposed controls:

- Query the body of a two-node loop backward using only `Box.edges`.
  Then query the same body with its return occurrence included.
- Query a hidden placement edge, an accepted wait, and a cycle-closing lane separately.
  Label which relation contains each occurrence.
- Retain parallel occurrences and self-loops in explanation paths.
  Do not use reflexive reachability alone to decide whether a nonempty cycle exists.

Recommendation: prepare adjacency and occurrence tables once for each named relation.
Return checked snapshots to consumers instead of naked independently assembled edge lists.
Keep `Walk` and `Summary` as shared query machinery over the existing edge alphabet.
Do not add a second program IR or a competing graph syntax to implement navigation.

Future placement:

- Concept: `initial-algebras-folds`; property: extraction agreement for each query snapshot and its named relation.
- Question: extend the consumers of `view-reachability-summary-exact`; no replacement theorem is proposed.
  Consumers: directed navigation, `explainWait`, impact reports and cycle explanations.
- Reach: bounded finite endpoints and the selected occurrence collection; loops and parallel occurrences remain data.
- Does not establish: scheduler causality, semantic dependency extraction or success of an arbitrary unbounded search.
- Unlocks: R14 query explanations with an explicit snapshot boundary.

### 4. Treat intermediate layouts and painted bounds as separate contracts

Evidence: **source inspection and arithmetic derivation**.

`sampleLaid_end` returns the target layout at the end when the target is at rest.
It is an endpoint equation, not an invariant of the intermediate frames.
`sampleLaid` interpolates kept item positions but assigns `b.marks` and `b.regions` immediately.
`Laid.onBar` recognizes a bar by exact equality of its height with the port's height.
A moving port can therefore lose its docking classification while its mark is already at the target position.

`routeAt` treats an existing route key as a kept route even when its endpoints change.
Distinct, stable occurrence identities must precede any retargeting policy.
Two kept boxes swapping positions collide at the midpoint under direct interpolation.
Both still layouts can satisfy `Laid.boxesApart`.

`Drivers.View.writeFrames` checks `GraphCheck.laid` and `boxesApart` on still frames before writing the sampled pages.
It does not apply those checks to each emitted intermediate page.
The reported still-frame observations do not cover the film's intermediate geometry.

`GraphCheck.LaidOK` explicitly excludes curve, stroke, text and mark ink bounds.
`Laid.boxesApart` reads allocated boxes, not spring-expanded painted bounds.
The default expansion spring overshoots its rest size.
Those exclusions need an additional painted-bound observation when clipping or clearance matters.

`Graph.layout` reserves extra canvas width for back edges, not self-loops.
`Laid.segments` draws a loop with both inner controls at `x+2*LOOP_REACH`.
At local parameter `1/2`, its horizontal coordinate is `x+3*LOOP_REACH/2`.
A loop on the rightmost node can leave the canvas while `GraphCheck.LaidOK` still holds.
This follows from the displayed cubic's controls; no browser measurement is claimed here.

Proposed controls:

- Move a marked port from `y0` to `y1` and inspect its docking classification at the midpoint.
- Swap two kept boxes at one height and check an intermediate frame.
- Retarget a kept route key and require the chosen enter, exit or morph policy explicitly.
- Draw one rightmost self-loop and compare its curve bounds with the canvas.
- Inspect overshooting box growth separately from allocated-box separation.

Recommendation: sample marks and regions from the same keyed placement observation as their ports.
Check every emitted frame under a declared finite profile.
Use staged movement or a compatible row-order condition before promising separation during interpolation.
Use a separate conservative painted-bound calculation for the viewport.
None of these recommendations changes the accepted connector method.

Future placement:

- Concept: `initial-algebras-folds`; property: keyed sampling agrees with one scene observation.
- Question: proposed port/mark sampling agreement; consumers: `sampleLaid`, `Ix.onBar` and `Drivers.View.writeFrames`.
- Reach: distinct keys, endpoint layouts passing `GraphCheck.laid`, explicit retargeting policy and the selected timing profile.
- Does not establish: all-time clearance from finite samples, smooth real curves or scheduler timing.
- Unlocks: R14 previews that keep source identities and contacts across edit frames.
  Any all-time separation law first needs the compatible-order or staged-motion premise named above.

### 5. Reuse existing owners before expanding APIs or claiming speed

Evidence: **source inspection**.

| Existing owner | Effect4 surface | Narrow consolidation or reuse |
| --- | --- | --- |
| `Whatwg.Svg.Scene.AGraph` and `AGraph.denote`, `Whatwg/Svg/Scene/Order.lean` | `Tools.View.AGraph`, `Rel`, `AGraph.denote`, `tools/Tools/View/AlgGraph.lean` | Replace the duplicated precedence algebra with aliases and a namespace adapter |
| `Layers.Reading`, `Serves`, `heights`, `read_table`, `Whatwg/Svg/Scene/Layers.lean` | `Flow.relax`, `assign`, `orders`, `heightsOf` | Share the structural constraint interface; retain the checked fast table consumer |
| `Layers.sorted_serves`, `sorted_of_serves`, `Whatwg/Svg/Scene/Layers/Sorted.lean` | `Flow.orderFor` | A proved reference order, not a blind replacement for the faster checked Kahn table |
| `Join`, `Distinct`, `join_self`, `join_map`, `Whatwg/Svg/Scene/Join*.lean` | `Tools.View.join`, `sampleLaid` | Join is already aliased; use distinct-key and restyle observations where needed |
| `Plan`, `Step`, `Resume`, `Reel` | `sample`, `writeFrames`, local frame loops | Connect the current frame observation before replacing sampling or interruption code |
| `Scene.Network.pile`, `Channel`, `channels` | `Flow.shares`, `Laid.organicCalls` | Reuse quantity-band tiling only when the application chooses additive quantity semantics |
| `Scene.Ribbon` | `Connector.Body` | Ownership already lands in the kit; retain its one-perimeter adapter |

`Place.centres` contains Brandes–Köpf alignment and compaction.
`Layout.layered` provides compositional row placement but does not implement that optimization.
Replacing the former with the latter would change behavior rather than remove a duplicate.

`Flow.shares` uses da Vinci's width rule, not additive quantity bands.
`Scene.Network` cannot certify conservation of those displayed widths without changing their interpretation.
Its `Conserved` premise concerns quantities supplied by the caller, not program behavior.

`Graph.ranks`, `orders` and `layout` repeatedly scan edges or items.
`GraphCheck` compares each key against the preceding keys.
The rendering index and connector cache already reduce repeated work in drawing.
`Connector.cached_eq` requires `Cache.Valid` and establishes exact integer output.
It states no bound on cache growth or lookup cost.
The service should retain prepared incidence and analysis tables and give cache lifetime an explicit owner.
Benchmark sparse, dense, parallel-edge, cyclic and edit-local workloads before selecting another algorithm.

Future placement:

- Concept: `initial-algebras-folds`; property: the adapter and prepared implementation answer the existing named observation.
- Question: proposed ownership adapters; consumers: `Flow.order`, placement preparation and repeated service queries.
- Reach: each existing algorithm's hypotheses and exact integer or relational observation.
- Does not establish: speed, allocation bounds, quantity conservation or a new geometry ceiling.
- Unlocks: R14 reusable analysis while retaining existing laws and strict-stage boundaries.

## Proposals, not rulings

The proposed service pipeline retains one supplied graph snapshot and names every projection boundary.
It states no new theorem.

```mermaid
flowchart LR
  P["Eff program or caller graph data"] -->|projects| S["identified snapshot with typed incidence"]
  S -->|admits and prepares| I["checked incidence and occurrence tables"]
  I -->|selects a named relation| Q["Walk and checked Summary queries"]
  I -->|lays out| L["placed snapshot"]
  L -->|joins by persistent identity| M["sampled scene"]
  M -->|checks finite allocations and ink bounds| R["rendered preview"]
```

Start with the identity controls and the moving-mark control.
Then bind query results to named snapshots and reuse the kit precedence owner.
Place each proof with its consumer before stating it.
Add a registry claim only when the service exposes the judgment or observation that claim names.

Kit debts D137 and D143 remain open in part.
R-S56 moves the `Distinct` instance, brackets, and selected CSS declarations to their owners.
The geometric helpers and remaining token round-trip placement still remain owed.
This assessment adds no declaration and pays none of those debts.

## What this does not establish

The cited laws concern their named finite data or structural relations.
Finite rendered controls establish neither program semantics nor universal real-curve properties.
The proposed source-derived controls are unexecuted, not passing tests or registered counterexamples.
No proof graph edge, runtime coverage row or requirement status changes.
The production connector remains accepted under its current observations.
The coordinator owns every proposed service boundary and subsequent proof placement.
