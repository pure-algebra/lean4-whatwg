import Whatwg.Html.Node.SvgInspect
import Whatwg.Svg.Geometry.Corner

/-!
# WhatwgTest.Html.SvgInspect

The battery of the inspection instruments of slice S24 (`Whatwg/Svg/Geometry/Comb.lean` and
`Whatwg/Html/Node/SvgInspect.lean`). Each line is a reader (a law at a real carrier), a control (a red
case that shows why a premise stands or where a law stops) or a finite evaluation that no theorem
covers.
-/

namespace WhatwgTest.Html.SvgInspect

open Whatwg.Html
open Whatwg.Svg.Value

/-- Reader: the comb of a frame's side, a straight segment of 120, at a third of it and the scale of the
probe, lies on the side. -/
example : ((Cubic.line ⟨0, 120⟩ ⟨120, 120⟩).tooth 40 (1 / 3)).1 = ((Cubic.line ⟨0, 120⟩ ⟨120, 120⟩).tooth 40 (1 / 3)).2 :=
  Cubic.tooth_line _ _ _ _

-- the quarter circle of radius 6 round `(6, 6)`, from `(0, 6)` to `(6, 0)`, drawn by `Cubic.corner`: its
-- teeth at scale 6 stand about one long, the scale times its curvature
#guard ((Cubic.corner ⟨0, 6⟩ ⟨0, 0⟩ ⟨6, 0⟩).comb 4 6).all fun (b, t) =>
  let l := (t - b).normSq
  decide (81 / 100 < l ∧ l < 121 / 100)

def look : Svg.Inspect := ⟨.rgb (.ofNat 0x2060c0), .rgb (.ofNat 0xd02020), .rgb (.ofNat 0xd08020), 1 / 10, 1 / 2, 8, 20⟩

/-- A corner between two lines, and the smooth minimum's two cubics between the same lines. -/
def kinked : List Cubic := [Cubic.line ⟨0, 20⟩ ⟨0, 0⟩, Cubic.line ⟨0, 0⟩ ⟨20, 0⟩]
def smooth : List Cubic :=
  let c := Corner.smin ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ 6
  [Cubic.line ⟨0, 20⟩ c.2.p3, c.2.reverse, c.1.reverse, Cubic.line c.1.p0 ⟨20, 0⟩]

-- the overlay of the corner marks it: two paths and one mark; of the smooth minimum, two paths and none
#guard (Svg.inspect look kinked (closed := false)).length = 3
#guard (Svg.inspect look smooth (closed := false)).length = 2
-- control: the quarter circle between the same lines is marked twice, small, at its jumps of curvature
#guard (Svg.inspect look [Cubic.line ⟨0, 20⟩ ⟨0, 6⟩, Cubic.corner ⟨0, 6⟩ ⟨0, 0⟩ ⟨6, 0⟩, Cubic.line ⟨6, 0⟩ ⟨20, 0⟩]
  (closed := false)).length = 4

end WhatwgTest.Html.SvgInspect
