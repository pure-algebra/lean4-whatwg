# 2026-10-13 ribbon edges design and receipt

The constructor is an algebraic view of two cubic edges through the existing `Ribbon.Span` carrier.
It establishes no geometric contact or tangent claim.

## Base and head

Branch: `codex/ribbon-edges`.
Base: `1ecaf5c1d422a1c98b9d61717ba777b7507d7bf6`.
Head: pending the source and gate commands below.
Worktree: `C:/Users/kokok/Dev/lean4-whatwg-svg-reconcile`.

## Placement before proofs

Owner: `Ribbon.Span` in `Whatwg/Svg/Geometry/Ribbon.lean`.
Disposition: derived algebraic constructor over the existing carrier, under ruling SV-141.
No new type, SVG algorithm, or specification span is introduced.
The relation is to `Span.right` and `Span.left`, not to rendered bytes or real curves.
The assurance route inherits `SVG-LF-GRAMMAR`, contributing to `SVG-PG-SEAM`'s representation edge.

| Declaration | Role | Reach | Consumer |
| --- | --- | --- | --- |
| `Whatwg.Svg.Value.Ribbon.Span.ofEdges` | derived constructor in `Ribbon.lean` | every pair of rational cubic controls | Effect4's assigned connected organic stroke adapter |
| `Whatwg.Svg.Value.Ribbon.Span.ofEdges_right` | recovery law in `Ribbon/Laws.lean` | complete right cubic equality, without hypotheses | the adapter's reconstruction of paired open edges |
| `Whatwg.Svg.Value.Ribbon.Span.ofEdges_left` | recovery law in `Ribbon/Laws.lean` | complete left cubic equality, without hypotheses | the adapter's reconstruction of paired open edges |

Private scalar arithmetic helpers serve only these two recovery laws.
The constructor takes corresponding controls from two cubics.
Each centre control is their midpoint.
Each half control is half their difference, from left to right.
The laws recover the supplied cubics through the existing sum and difference definitions.
This serves R14's authoring consumer, without introducing another outline representation.

The obligations do not establish chain joins, tangent continuity, simplicity, offsets, docking, or a rounding bound.
The Effect4 consumer owns the sampling, endpoint selection, and assembly of connected routes.
No checked list constructor or refusal is added.

## Changed files

Pending.

## Commands and results

Pending.

## Axiom output

Pending a strict audit of every new declaration.

## Evidence

The laws have exact algebraic scope.
Finite readers use asymmetric cubic controls.
No host-only observation is claimed by this slice.

## Open obligations

The assigned Effect4 adapter and its consumer checks remain outside this kit slice.
Existing Ribbon geometry gaps and D137/D143 declaration placement remain open.

## Proposed decisions rows

None.
