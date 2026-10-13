# Peg geometry assurance graph (`SVG-PG-PEG`)

This graph owns integer belts, rooted contour folds, and passive peg figures.
The design and carrier dispositions are `docs/research/2026-10-13-codex-kit-pegs.md`.
The coordinator's peg language supplies their meaning; no SVG standard algorithm defines these carriers.

The fence is `Whatwg/Svg/Scene/Belt.lean`, `Skeleton.lean` and `PegFigure.lean`.
Points and normals use `IVec`; segments use `ICubic`.
The scene layer has the strict axiom ceiling.

The observations are optional integer normals, ordered contour tours, tree-walk endpoints, and rounded cubic lists.
The inset and translation laws hold exactly for the computed normal.
The contour translation law holds exactly for the stored order.
The tree walk starts and ends at its root.
Rounded geometric checks are finite evaluations of particular contours.

```mermaid
flowchart LR
  Skeleton --> Tour[Ordered signed pegs]
  Tour --> Normals[Optional tangent normals]
  Normals --> Belt[Rounded cubic belt]
  Belt --> Casing[Shared inset outline]
  Belt --> Consumer[Consumer SVG boundary]
```

Every edge's status lives in `WhatwgTest/Ledger/SvgPeg.lean`.
`lake exe whatwg_ledger --write` renders `generated/graphs/SVG-PG-PEG.md`.
History lives in `docs/receipts/SVG-PG-PEG.md`.

No edge closes at transfer.
Open properties include contour simplicity, general rounded chaining and translation, and exact real-curve tangent and casing laws.
The consumer adapter and browser boundary need their own agreement evidence.
