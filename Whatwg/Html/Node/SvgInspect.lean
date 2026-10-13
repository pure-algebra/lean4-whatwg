import Whatwg.Html.Node.SvgDraw
import Whatwg.Html.Node.SvgCasing
import Whatwg.Svg.Geometry.Comb

/-!
# Whatwg.Html.Node.SvgInspect

Owner: an overlay that shows how smooth an outline is (slice S24 of `docs/SVG-PACKAGE-PLAN.md`;
ruling SV-132). The owner's words of 2026-10-13: "i think making large versions so you can see overall
shape close up is important". lean4-effect4's research note
(`docs/research/2026-10-13-tube-language/algorithms.md` at `d826610a9`, section F) asks for the
curvature comb at five to eight times the size, with the class of every joint beside it.

`Svg.inspect` draws, over any list of cubics, the teeth of its comb (`Cubic.comb` of
`Whatwg/Svg/Geometry/Comb.lean`) as thin lines, the envelope through their tips, and a mark at every
joint below one curvature: a large one in the colour `kink` where two cubics meet with no common
tangent (a gap or a corner), a small one in the colour `jump` where the curvature jumps (G1). A joint
with one curvature has none. Drawn after a picture, at a viewBox eight times smaller than its width,
it is the instrument both the kit and lean4-effect4 look with.

What this module does not claim: anything about the picture under the overlay.
-/

namespace Whatwg.Html

open Whatwg.Svg.Value

namespace Svg

/-- **How an inspection is drawn**: the colours of the comb, of a kink and of a jump of curvature; the
width of a tooth and the radius of a mark, in user units; the teeth on each cubic; and the scale of a
tooth, its length the curvature times it. -/
structure Inspect where
  comb : Paint
  kink : Paint
  jump : Paint
  width : Rat := 1 / 10
  mark : Rat := 1 / 2
  samples : Nat := 8
  scale : Rat := 20

/-- **An inspection of a list of cubics**: the comb's teeth, its envelope, and the marks of the joints
below one curvature, the joint where it closes included for a closed outline. -/
def inspect (look : Inspect) (cs : List Cubic) (closed : Bool := true) (places : Nat := 4) : List SvgNode :=
  let teeth := (Cubic.combs cs look.samples look.scale).flatten
  let tips := teeth.map (·.2)
  let marks := if closed then Cubic.loopMarks cs else Cubic.marks cs
  [Svg.cubics (teeth.map fun (b, t) => Cubic.line b t)
      [.fill .none, .stroke look.comb, .strokeWidth (.ofRat look.width places)] places,
    Svg.cubics ((tips.zip tips.tail).map fun (a, b) => Cubic.line a b)
      [.fill .none, .stroke look.comb, .strokeWidth (.ofRat (2 * look.width) places)] places] ++
    marks.filterMap fun (p, j) =>
      match j with
      | .gap | .corner => some (Svg.dot p look.mark [.fill look.kink] places)
      | .tangent => some (Svg.dot p (look.mark / 2) [.fill look.jump] places)
      | .curvature => none

end Svg

end Whatwg.Html
