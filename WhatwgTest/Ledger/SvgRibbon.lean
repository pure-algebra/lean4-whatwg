import WhatwgGates.Ledger.Model

/-! # Ledger entry of `SVG-PG-RIBBON`

The integer stage owns paired edges and perimeter assembly.
Endpoint observations leave chain joins and geometric properties open.
-/

namespace WhatwgTest.Ledger
open Gates.Ledger

/-- The strict integer paired-edge construction and its perimeter observations. -/
def svgRibbon : Graph where
  id := "SVG-PG-RIBBON"
  document := "docs/SVG-RIBBON-DAG.md"
  fence := [`Whatwg.Svg.Scene.Ribbon]
  acknowledged := ["R-S58"]
  edges := {
    identity := {
      status := .requiredOpen
      remaining := [.named "freeze the consumer adapter's signature and integer-unit disposition"]
      grounds := [.declarations [`Whatwg.Svg.Scene.Ribbon]]
      note := "The native paired-edge carrier reuses IVec and ICubic, and stores no Rat." }
    construction := {
      status := .requiredOpen
      remaining := [.named "a supplied pair list has no certificate of matching adjacent endpoints"]
      grounds := [.declarations [`Whatwg.Svg.Scene.Ribbon.rights,
        `Whatwg.Svg.Scene.Ribbon.lefts, `Whatwg.Svg.Scene.Ribbon.outline]] }
    semantics := {
      status := .requiredOpen
      remaining := [.named "state real-curve meaning and bounds separately from integer control observations"]
      note := "The current observation is a cubic list, not geometric continuity or simplicity." }
    laws := {
      status := .requiredOpen
      remaining := [.named "general C0 chaining under shared-endpoint hypotheses and tangent continuity under shared nonzero handles"]
      grounds := [.theorems [`Whatwg.Svg.Scene.Ribbon.outline_nil,
        `Whatwg.Svg.Scene.Ribbon.outline_head, `Whatwg.Svg.Scene.Ribbon.outline_last,
        `Whatwg.Svg.Scene.Ribbon.outline_endpoints]] }
    representation := {
      status := .requiredOpen
      remaining := [.named "exact consumer pair and Cubic conversion agreement"]
      grounds := [.declarations [`Whatwg.Svg.Scene.IVec, `Whatwg.Svg.Scene.ICubic,
        `Whatwg.Svg.Scene.Ribbon.reverseEdge, `Whatwg.Svg.Scene.Ribbon.cap]] }
    counterexamples := {
      status := .requiredOpen
      remaining := [.named "retain registered consumer join failures and degenerate tangent controls"]
      grounds := [.modules [`WhatwgTest.Svg.Ribbon]] }
    bridges := {
      status := .requiredOpen
      remaining := [.named "consumer adapter agreement and browser contact observations"] }
    targets := {
      status := .notApplicable
      note := "The constructor returns scene data; the consumer owns SVG serialization." }
    trust := {
      status := .requiredOpen
      remaining := [.named "retain exact strict axiom and kernel receipts at each landing"]
      grounds := [.modules [`Whatwg.Svg.Scene.Ribbon], .gate .build, .gate .leanchecker] }
    coverage := {
      status := .notApplicable
      note := "No SVG standard algorithm defines this native constructor; no specification coverage is claimed." }
  }

end WhatwgTest.Ledger
