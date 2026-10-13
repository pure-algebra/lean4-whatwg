import WhatwgGates.Ledger.Model

/-! # Ledger entry of `SVG-PG-PEG`

The graph owns the integer belt and recursive contour syntax.
The design is `docs/SVG-PEG-DAG.md`. Ruling R-S57 opens the graph with no closed edge.
-/

namespace WhatwgTest.Ledger
open Gates.Ledger

/-- The integer signed-peg geometry and its contour observations. -/
def svgPeg : Graph where
  id := "SVG-PG-PEG"
  document := "docs/SVG-PEG-DAG.md"
  fence := [`Whatwg.Svg.Scene.Belt, `Whatwg.Svg.Scene.Skeleton, `Whatwg.Svg.Scene.PegFigure]
  acknowledged := ["R-S57"]
  edges := {
    identity := {
      status := .requiredOpen
      remaining := [.named "freeze per-declaration signatures after the consumer adapter lands"]
      grounds := [.declarations [`Whatwg.Svg.Scene.Peg, `Whatwg.Svg.Scene.GridPeg,
        `Whatwg.Svg.Scene.Skeleton, `Whatwg.Svg.Scene.PegBody, `Whatwg.Svg.Scene.PegUnit,
        `Whatwg.Svg.Scene.PegFigure]]
      note := "The transfer design records all six native carrier dispositions; IVec and ICubic remain the point and segment owners." }
    construction := {
      status := .requiredOpen
      remaining := [.named "a caller-built skeleton has no certificate of tangent admission or contour simplicity"]
      grounds := [.declarations [`Whatwg.Svg.Scene.Skeleton.tour, `Whatwg.Svg.Scene.Belt.normal,
        `Whatwg.Svg.Scene.belt, `Whatwg.Svg.Scene.pegOutlines]] }
    semantics := {
      status := .requiredOpen
      remaining := [.named "connect rounded integer tangent normals and arcs to exact real curves with explicit error bounds"]
      grounds := [.declarations [`Whatwg.Svg.Scene.Peg.arc, `Whatwg.Svg.Scene.Belt.withNormals]]
      note := "The implemented observation is rounded cubic data; no real-curve meaning is proved." }
    laws := {
      status := .requiredOpen
      remaining := [.named "general belt chaining, rounded translation and shared casing relations; real-curve smoothness and contour simplicity"]
      grounds := [.theorems [`Whatwg.Svg.Scene.normal_inset, `Whatwg.Svg.Scene.normal_move,
        `Whatwg.Svg.Scene.Skeleton.tour_move, `Whatwg.Svg.Scene.Skeleton.walk_head,
        `Whatwg.Svg.Scene.Skeleton.walk_last, `Whatwg.Svg.Scene.Skeleton.walk_closed]]
      note := "The normal laws observe optional integer normals. The contour law observes ordered grid pegs. The walk laws observe its endpoints." }
    representation := {
      status := .requiredOpen
      remaining := [.named "the consumer's pair and Cubic adapters need exact conversion and agreement receipts"]
      grounds := [.declarations [`Whatwg.Svg.Scene.IVec, `Whatwg.Svg.Scene.ICubic,
        `Whatwg.Svg.Scene.GridPeg.toPeg]] }
    counterexamples := {
      status := .requiredOpen
      remaining := [.named "central register rows for failed tangents and retained nonadjacent revisits"]
      grounds := [.modules [`WhatwgTest.Svg.Pegs]] }
    bridges := {
      status := .requiredOpen
      remaining := [.named "consumer adapter agreement and browser observation of the rounded outline"] }
    targets := {
      status := .notApplicable
      note := "These modules return scene data; the consumer owns SVG serialization." }
    trust := {
      status := .requiredOpen
      remaining := [.named "retain strict trust and kernel receipts at each landing"]
      grounds := [.modules [`Whatwg.Svg.Scene.Belt, `Whatwg.Svg.Scene.Skeleton,
        `Whatwg.Svg.Scene.PegFigure], .gate .build, .gate .leanchecker] }
    coverage := {
      status := .notApplicable
      note := "No SVG standard algorithm defines this native peg calculus; no specification coverage is claimed." }
  }

end WhatwgTest.Ledger
