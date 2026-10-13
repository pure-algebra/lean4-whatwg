import Whatwg.Svg.Geometry.Tube.Blend
import Whatwg.Svg.Geometry.Joint
import Whatwg.Svg.Geometry.Stroke
import Whatwg.Svg.Geometry.Tube.Coalesce
import Whatwg.Svg.Geometry.Comb

/-!
# WhatwgTest.Svg.Blend

The battery of the joins of slice S24: the G2 corners (`Whatwg/Svg/Geometry/Corner.lean`), the
exact joint check (`Whatwg/Svg/Geometry/Joint.lean`) and the blend of a notch
(`Whatwg/Svg/Geometry/Tube/Blend.lean`). Each line is a reader (a law at a real carrier), a control
(a red case that shows why a premise stands or where a law stops) or a finite evaluation that no
theorem covers.

**Sources of the finite evaluations.** lean4-effect4's prototype
`tools/view/out/proto/physics.html` (its `crotchWeb` ball for the wye, run under Node v22.23.2: the
centre `(137.35505953867184, 60.640388)`, the prototype's track integrated in steps of half a pixel);
its research note `docs/research/2026-10-13-tube-language/algorithms.md` at `d826610a9` (the smooth
minimum touches each edge `k / sin φ` from the corner and passes `(k/6) / sin(φ/2)` from it; the
red controls of its section F); its glyph `parallel` of `tools/Tools/View/Tube/Glyphs.lean` (a trunk
of 20, arms of 14 that leave 41.569 px of S at the radius 24, turning ±π/3).
-/

namespace WhatwgTest.Svg.Blend

open Whatwg.Svg.Value
open Whatwg.Svg.Value.Tube

def pi : Rat := Angle.pi

/-! ## The smooth minimum, at a right angle -/

/-- Edge `A` is the line `y = 10` with its body below; edge `B` the line `x = 10` with its body to
the right; the notch is above and to the left of `X = (10, 10)`. -/
def nA : Vec := ⟨0, -1⟩
def nB : Vec := ⟨-1, 0⟩
def corner : Cubic × Cubic := Corner.smin ⟨10, 10⟩ nA nB 6

-- it touches each edge `k / sin φ = 6` from the corner and passes `(k/6) / sin 45°`, `√2`, from it
#guard corner.1.p0 = ⟨10, 4⟩ ∧ corner.2.p3 = ⟨4, 10⟩ ∧ corner.1.p3 = ⟨9, 9⟩

/-- Reader: the two halves meet with one velocity and one second difference. -/
example : corner.1.velocity 1 = corner.2.velocity 0 ∧ corner.1.bend1 = corner.2.bend0 :=
  ⟨Corner.smin_velocity _ _ _ _, Corner.smin_bend _ _ _ _⟩

-- with the two edges drawn as lines into and out of it, every joint has one curvature
#guard Cubic.joints [Cubic.line ⟨10, -20⟩ ⟨10, 4⟩, corner.1, corner.2, Cubic.line ⟨4, 10⟩ ⟨-20, 10⟩] =
  [.curvature, .curvature, .curvature]
-- the one-cubic corner between two lines, likewise
#guard Cubic.joints [Cubic.line ⟨0, 20⟩ ⟨0, 6⟩, Corner.one ⟨0, 6⟩ ⟨0, 0⟩ ⟨6, 0⟩, Cubic.line ⟨6, 0⟩ ⟨20, 0⟩] =
  [.curvature, .curvature]
-- control: the quarter circle round `(6, 6)` from `(0, 6)` to `(6, 0)`, between the same lines, keeps the
-- tangent and jumps in curvature
#guard Cubic.joints [Cubic.line ⟨0, 20⟩ ⟨0, 6⟩, Cubic.corner ⟨0, 6⟩ ⟨0, 0⟩ ⟨6, 0⟩, Cubic.line ⟨6, 0⟩ ⟨20, 0⟩] =
  [.tangent, .tangent]
-- control: so does slice S23's stretch eased by the smoothstep: no joint of its outline is G2, and
-- its cut ends are corners
#guard Cubic.least (Cubic.loopJoints ((straight ⟨0, 0⟩ 0 14 100).stretch 20 ⟨60, 14, 26, 14, 20⟩)) = .corner ∧
  !((Cubic.loopJoints ((straight ⟨0, 0⟩ 0 14 100).stretch 20 ⟨60, 14, 26, 14, 20⟩)).contains .curvature)

/-! ## From a straight edge into an arc -/

/-- From the point `(x, 0)` of the line `y = 0`, heading along `x`, into the circle of radius 12 round
`(8, 12)`, which touches the line at `(8, 0)`: where it meets the circle `θ` round from there. -/
def into (x θ : Rat) : Option Cubic :=
  let u := Angle.dir (θ - pi / 2)
  let T₂ := (⟨8, 12⟩ : Vec) + Vec.scale 12 u
  if Corner.hermiteFits ⟨x, 0⟩ ⟨1, 0⟩ T₂ u.perp (1 / 12) then some (Corner.hermite ⟨x, 0⟩ ⟨1, 0⟩ T₂ u.perp (1 / 12))
  else none

-- it fits a turn of 30° and one of 90° from the origin
#guard (into 0 (pi / 6)).isSome ∧ (into 0 (pi / 2)).isSome
-- control: from `(6, 0)` the straight leg is too short for a quarter turn, and the handle at the start
-- would point backwards: no cubic
#guard (into 6 (pi / 2)).isNone

/-! ## The blend of a notch -/

def trunk : Tube := ⟨⟨84, 48⟩, pi, 20, [⟨33, 0⟩]⟩
def armB : Tube := ⟨⟨62569 / 1000, 48⟩, pi, 14, [⟨24 * pi / 3, pi / 3⟩, ⟨24 * pi / 3, -(pi / 3)⟩, ⟨9, 0⟩]⟩
def armC : Tube := ⟨⟨62569 / 1000, 48⟩, pi, 14, [⟨24 * pi / 3, -(pi / 3)⟩, ⟨24 * pi / 3, pi / 3⟩, ⟨9, 0⟩]⟩

-- lean4-effect4's `parallel`: the ball between the arms, which leave on arcs, and the Hermite cubic
-- from the trunk's straight wall into each arm's outer arc; the trunk's cap pokes between the arms, and
-- its corners with them have small balls, which the ball between the arms covers: three webs are drawn
#guard (Join.fork trunk armB armC).map (fun n => (n.blend n.band n.radius).map (·.kind)) =
  [some .ball, some .hermite, some .hermite, some .ball, some .ball]
#guard (Join.webs (Join.fork trunk armB armC)).length = 3

/-- The angled wye of the note: arms that leave the trunk's end on straight runs at half of Murray's
75°. -/
def m : Rat := 75 * pi / 360
def trunk2 : Tube := ⟨⟨94, 48⟩, pi, 20, [⟨34, 0⟩]⟩
def stubB : Tube := ⟨⟨60, 48⟩, pi + m, 14, [⟨28, 0⟩, ⟨24 * m, -m⟩, ⟨6, 0⟩]⟩
def stubC : Tube := ⟨⟨60, 48⟩, pi - m, 14, [⟨28, 0⟩, ⟨24 * m, m⟩, ⟨6, 0⟩]⟩

-- every notch of it is the smooth minimum: its three crotches are G2
#guard (Join.fork trunk2 stubB stubC).map (fun n => (n.blend n.band n.radius).map (·.kind)) =
  [some .smin, some .smin, some .smin, none, none]
#guard (Join.webs (Join.fork trunk2 stubB stubC)).length = 3
-- and the crotch between the arms stands on the trunk's axis
#guard ((Join.fork trunk2 stubB stubC).head?.bind fun n => n.blend n.band n.radius).map (·.corner.y) = some 48

/-- The notch between the arms of Murray's fork. -/
def crotch : Notch := (Join.fork trunk2 stubB stubC).head?.getD default

/-- Reader: Murray's fork moved by `(5, -3)` and scaled by two has the moved and scaled crotch. -/
example : (crotch.similar 2 ⟨5, -3⟩).blend (2 * crotch.band) (2 * crotch.radius) (2 * 2) (2 * 2) 9 true =
    (crotch.blend crotch.band crotch.radius 2 2 9 true).map (Blend.map 2 ⟨5, -3⟩) :=
  Notch.blend_similar crotch 2 ⟨5, -3⟩ (by decide) _ _ _ _ 9 true

/-- Reader: the web of that crotch's blend is closed. -/
example : Cubic.Closed ((crotch.blend crotch.band crotch.radius).getD default).web = true :=
  Blend.closed_web _

/-- The prototype's wye: inlet `A` falls onto `B`'s centre line by an S of 1.1 radians. -/
def protoA : Tube := ⟨⟨20, 30⟩, 0, 20, [⟨100, 0⟩, ⟨55, 11 / 10⟩, ⟨55, -(11 / 10)⟩]⟩
def protoB : Tube := ⟨⟨20, 84640388 / 1000000⟩, 0, 20, [⟨609120736 / 1000000, 0⟩]⟩

-- with the ball of radius 14, the prototype's crotch: its centre to a thousandth of a pixel
#guard match (Join.wye protoB protoA (-1)).head?.bind (fun n => n.blend 20 14 (g2 := false)) with
  | some b => (b.corner.x - 137355 / 1000) * 1000 < 1 ∧ (137355 / 1000 - b.corner.x) * 1000 < 1 ∧
      (b.corner.y - 60640388 / 1000000) * 1000000 < 1 ∧ (60640388 / 1000000 - b.corner.y) * 1000000 < 1
  | none => false
-- the wye's other wall merges into the trunk's: no notch
#guard ((Join.wye protoB protoA (-1)).getLast?.bind fun n => n.blend 20 14).isNone

/-- The ball of the prototype's crotch, and the arc of inlet `A` whose wall it touches. -/
def protoBall : Vec := (((Join.wye protoB protoA (-1)).head?.bind fun n => n.blend 20 14 (g2 := false)).map (·.corner)).getD default
def protoArc : Medial := (protoA.medials 9).getD 2 default

/-- Reader: where that ball touches the arc's wall, the wall's normal points at its centre. -/
example : ((protoArc.touch protoBall 1 10 24).1 - protoBall).cross (protoArc.touch protoBall 1 10 24).2 = 0 :=
  touch_normal _ _ _ _ _

-- control: a ball that may touch the round caps finds one at the wye's junction, where the branch's
-- end is flush with the trunk's wall, and touches both bodies at one place: a notch of no size
#guard match ({ (Join.wye protoB protoA (-1)).head?.getD default with caps := true } : Notch).blend 20 14 (g2 := false) with
  | some b => (b.touch₁ - b.touch₂).normSq * 100 < 1
  | none => false

/-- A dock at 45°: a branch of 14 leaves a body of 20. -/
def body : Tube := straight ⟨20, 60⟩ 0 20 110
def branch : Tube := ⟨⟨70, 60⟩, -(pi / 4), 14, [⟨50, 0⟩]⟩

-- its corner of 135° is the smooth minimum, touching each edge `k / sin 135°` from its corner: the
-- square of that distance is `2 k²`, to within the rounding of the direction at 45° and of the corner;
-- its corner of 45° is more acute than `acute` allows, and is the ball's
#guard (Join.dock body branch (-1)).map (fun n => (n.blend n.band n.radius).map (·.kind)) = [some .ball, some .smin]
#guard ((Join.dock body branch (-1)).getLast?.bind fun n => n.blend n.band n.radius).map
  (fun b => decide (((b.touch₂ - b.corner).normSq - 392) * 1000000 < 1 ∧ (392 - (b.touch₂ - b.corner).normSq) * 1000000 < 1 ∧
    ((b.touch₁ - b.corner).normSq - 392) * 1000000 < 1 ∧ (392 - (b.touch₁ - b.corner).normSq) * 1000000 < 1)) = some true

/-! ## Coalescence -/

-- two discs of radius 5 merge in six steps of the neck, at the moments `(k/6)²`: the centres close
-- from 10, touching, to `5π/2`, the pill, and the closed form's area, the exact circles', stays two
-- discs' area to `10⁻⁹` at every moment
#guard (Coalesce.film 5 6).all fun (_, n, d) =>
  let e := Coalesce.area 5 d n / (2 * Angle.pi * 25) - 1
  decide (e * 1000000000 < 1 ∧ -e * 1000000000 < 1)
#guard (Coalesce.film 5 6).head?.map (·.2.2) = some 10 ∧ (Coalesce.film 5 6).getLast?.map (·.2.2) = some (Angle.pi * 5 / 2)
-- the closed form is the area meant; the outline as drawn, its arcs as cubics, holds it to within
-- `3·10⁻⁴` of itself at every moment (the quarter arcs' handle `κ` bulges by `2.7·10⁻⁴` of the radius)
#guard (Coalesce.film 5 6).all fun (_, n, d) =>
  let e := Cubic.loopArea (Coalesce.outline ⟨0, 0⟩ ⟨1, 0⟩ 5 d n) / Coalesce.area 5 d n
  let f := max e (-e) - 1
  decide (f * 10000 < 3 ∧ -f * 10000 < 3)
-- at every moment of the film the outline is twelve cubics, so a browser carries its path
#guard (Coalesce.film 5 6).all fun (_, n, d) => (Coalesce.outline ⟨0, 0⟩ ⟨1, 0⟩ 5 d n).length == 12
-- where the disc meets the ball the curvature jumps, as a circle meeting a circle must, and so it does,
-- a little, where a quarter arc of a disc meets the next arc of the same disc, the cubics of the two
-- sweeps bending differently at their ends; at the neck and at each disc's far point it does not
#guard Cubic.loopJoints (Coalesce.outline ⟨0, 0⟩ ⟨1, 0⟩ 5 (Coalesce.distance 5 2) 2) =
  [.tangent, .tangent, .curvature, .tangent, .tangent, .curvature,
    .tangent, .tangent, .curvature, .tangent, .tangent, .curvature]

/-- Reader: a pair with a neck of 2 between discs of 5 whose centres stand 9.6 apart has no kink. -/
example : Cubic.KinklessLoop (Coalesce.outline ⟨0, 0⟩ ⟨1, 0⟩ 5 (48 / 5) 2 9) :=
  Coalesce.kinklessLoop_outline _ _ _ _ _ _ (by decide) (by grind) (by grind) (by grind)
    (by simp only [Coalesce.ball]; grind)

-- control: where the discs only touch, the ball has no radius and the neck is a corner
#guard (Cubic.loopJoints (Coalesce.outline ⟨0, 0⟩ ⟨1, 0⟩ 5 10 0)).contains .corner

end WhatwgTest.Svg.Blend
