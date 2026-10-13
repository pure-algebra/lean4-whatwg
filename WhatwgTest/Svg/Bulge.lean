import Whatwg.Svg.Geometry.Tube.Bulge
import Whatwg.Svg.Geometry.Joint

/-!
# WhatwgTest.Svg.Bulge

The battery of the smooth bulges of slice S24 (`Whatwg/Svg/Geometry/Tube/Bulge.lean`). Each line is a
reader (a law at a real carrier), a control (a red case that shows why a premise stands or where a law
stops) or a finite evaluation that no theorem covers.

**Source of the finite evaluations.** lean4-effect4's research note
`docs/research/2026-10-13-tube-language/algorithms.md` at `d826610a9`, section B3: the trapezoid
spline's knots at the eighths take the values `1/72`, `19/72`, `53/72` and `71/72`, and the triangle
spline's at the quarters `1/12` and `11/12`; and its section F, whose red control is the smoothstep.
-/

namespace WhatwgTest.Svg.Bulge

open Whatwg.Svg.Value
open Whatwg.Svg.Value.Tube

-- the trapezoid spline at its knots, from its five cubics, and the triangle spline at its two
#guard [1 / 8, 3 / 8, 1 / 2, 5 / 8, 7 / 8].map Profile.trapezoid.at_ = [1 / 72, 19 / 72, 1 / 2, 53 / 72, 71 / 72]
#guard [1 / 4, 3 / 4].map Profile.triangle.at_ = [1 / 12, 11 / 12]
-- the trapezoid spline's pieces meet with one curvature, and so do the triangle spline's
#guard (Profile.trapezoid.cubics.map Cubic.joints) = some [.curvature, .curvature, .curvature, .curvature]
#guard (Profile.triangle.cubics.map Cubic.joints) = some [.curvature, .curvature]

/-- A vessel of 28 on a pipe of 20, its ramps by the rule: three times the change of 8. -/
def pipe : Tube := straight ⟨0, 0⟩ 0 20 200
def vessel : Stretch := ⟨80, 20, 28, 20, Stretch.rampFor 20 28⟩

#guard Stretch.rampFor 20 28 = 24 ∧ Stretch.rampFor 28 20 = 24
-- its outline on a straight pipe: every joint of its sides has one curvature; the four cuts across its
-- ends, inside the pipe, are corners
#guard Cubic.loopJoints (pipe.bulge 60 vessel) =
  [.curvature, .curvature, .curvature, .curvature, .curvature, .curvature, .curvature, .curvature,
    .curvature, .curvature, .corner, .corner,
    .curvature, .curvature, .curvature, .curvature, .curvature, .curvature, .curvature, .curvature,
    .curvature, .curvature, .corner, .corner]
-- the side leaves the pipe's edge along it: its first three control points lie on the edge, `y = -10`
#guard (pipe.bulge 60 vessel).head?.map (fun c => c.p0.y == -10 && c.p1.y == -10 && c.p2.y == -10) = some true
-- control: the smoothstep's vessel keeps the tangent at every joint and jumps in curvature
#guard (Cubic.loopJoints (pipe.bulge 60 vessel .smoothstep)).all (fun j => j == .tangent || j == .corner) ∧
  !((Cubic.loopJoints (pipe.bulge 60 vessel .smoothstep)).contains .curvature)

/-- Reader: a vessel on a bent pipe, sampled, is closed. -/
example : Cubic.Closed ((⟨⟨0, 0⟩, 0, 20, [⟨40, 0⟩, ⟨60, 1⟩]⟩ : Tube).bulge 20 vessel) = true :=
  closed_bulge _ _ _ _ _ _

-- a bulb round a unit at 100 along the pipe: a disc of 14, and its four notches blended, each by the
-- ball, since the disc is convex towards the notch, which the Hermite cubic refuses
#guard ((Join.bulb pipe 100 14).2.map fun n => (n.blend n.band n.radius).map (·.kind)) =
  [some .ball, some .ball, some .ball, some .ball]

end WhatwgTest.Svg.Bulge
