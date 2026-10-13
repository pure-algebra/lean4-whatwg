import Whatwg.Svg.Geometry.Tube.Blend
import Whatwg.Svg.Geometry.Tube.Stretch

/-!
# Whatwg.Svg.Geometry.Tube.Bulge

Owner: a body whose width changes along it with no crease, and a swell drawn as a bulb (slice S24 of
`docs/SVG-PACKAGE-PLAN.md`; ruling SV-131). The owner's words of 2026-10-13: "it looks like a straight
edge on the bulge with the pipes". lean4-effect4's research note
(`docs/research/2026-10-13-tube-language/algorithms.md` at `d826610a9`, sections B1 to B4) measured
why: the smoothstep's second derivative is `±6` at its ends, so a side eased by it meets the pipe with
its curvature jumping (G1), and its middle bends little over a long run, which reads as a chamfer; and
slice S23's stretch draws its sides through sampled stations, which adds a step of curvature at every
one.

**A profile as data** (`Tube.Profile`): a rise `f` on `[0, 1]` from nothing to one with no slope at its
ends. The smoothstep `3u² - 2u³` (C1), the smootherstep `6u⁵ - 15u⁴ + 10u³` (C2), and the note's
trapezoid spline (its B3), whose second derivative rises linearly to `16/3`, holds, falls to `-16/3`,
holds and returns, with knots at the eighths `1, 3, 5, 7` (C2), and the triangle spline, whose second
derivative is a triangle to `8` and back with knots at the quarters (C2). A cubic graph is exactly a
cubic Bézier with its control points at thirds of its piece, so the smoothstep is one cubic, the
triangle spline three and the trapezoid spline five (`Profile.cubics`, the note's table in `1/24` and
`1/72`); the smootherstep is a quintic and is sampled.

**On a straight tube** (`Tube.bulge`): each side is the profile's cubics mapped onto the side by the
affine map of the ramp, `(x, y) ↦ (s₀ + x L, h₀ + y (h₁ - h₀))` along and across the tube, so the side
is the profile exactly. The first three control points of the trapezoid spline lie on the pipe's edge,
so the side meets it with no curvature (G2), and its pieces meet each other with one curvature; the
battery reads every joint of a vessel so (`Whatwg/Svg/Geometry/Joint.lean`). The ends are cut straight
across inside the body, as slice S23's stretch has them. **On a bent tube** the side is a variable
parallel of an arc and has no exact cubic form: there it is sampled as slice S23's stretch samples it,
with the profile's width.

**The ramp, a rule of the widths** (`Stretch.rampFor`): three times the change of width. The side then
rises at most at a slope of a third, since the trapezoid's slope is at most two, and its least radius of
curvature is `27/8` of the change, above the bend law's 24 for a change of 8 (from 20 to 28).

**A swell as a bulb** (`Join.bulb`, the note's B4): a disc round the carried unit, `R` its radius, and
the four notches where its circle crosses the pipe's walls, each blended by
`Whatwg/Svg/Geometry/Tube/Blend.lean`: by the ball, G1, since the disc is convex towards the notch and
one Hermite cubic would change the sign of its curvature there (the note's own construction, its
"line-and-circle fillet (G1), or later an A8 transition"). The outline then follows the unit and has no
flat flank.

What this module does not claim: a C2 side on a bent tube; that a side does not cross the other; that a
bulb's notches fit.
-/

namespace Whatwg.Svg.Value

namespace Tube

/-! ## Profiles -/

/-- **A rise from nothing to one** with no slope at its ends. -/
inductive Profile where
  /-- `3u² - 2u³`: C1, its curvature jumping at both ends. -/
  | smoothstep
  /-- `6u⁵ - 15u⁴ + 10u³`: C2, a quintic. -/
  | smootherstep
  /-- The C2 spline whose second derivative is a trapezoid, knots at `1/8, 3/8, 5/8, 7/8`. -/
  | trapezoid
  /-- The C2 spline whose second derivative is a triangle, knots at `1/4` and `3/4`. -/
  | triangle
  deriving DecidableEq, Repr, Inhabited

namespace Profile

/-- **The cubics of a profile's graph**, in units of the ramp's length and rise, where it is a cubic
spline: the smoothstep one, the triangle spline three, the trapezoid spline five (the research note's
table, B3); none for the smootherstep. -/
def cubics : Profile → Option (List Cubic)
  | .smoothstep => some [⟨⟨0, 0⟩, ⟨1 / 3, 0⟩, ⟨2 / 3, 1⟩, ⟨1, 1⟩⟩]
  | .smootherstep => none
  | .triangle => some [⟨⟨0, 0⟩, ⟨1 / 12, 0⟩, ⟨1 / 6, 0⟩, ⟨1 / 4, 1 / 12⟩⟩,
      ⟨⟨1 / 4, 1 / 12⟩, ⟨5 / 12, 1 / 4⟩, ⟨7 / 12, 3 / 4⟩, ⟨3 / 4, 11 / 12⟩⟩,
      ⟨⟨3 / 4, 11 / 12⟩, ⟨5 / 6, 1⟩, ⟨11 / 12, 1⟩, ⟨1, 1⟩⟩]
  | .trapezoid => some [⟨⟨0, 0⟩, ⟨1 / 24, 0⟩, ⟨1 / 12, 0⟩, ⟨1 / 8, 1 / 72⟩⟩,
      ⟨⟨1 / 8, 1 / 72⟩, ⟨5 / 24, 1 / 24⟩, ⟨7 / 24, 1 / 8⟩, ⟨3 / 8, 19 / 72⟩⟩,
      ⟨⟨3 / 8, 19 / 72⟩, ⟨11 / 24, 29 / 72⟩, ⟨13 / 24, 43 / 72⟩, ⟨5 / 8, 53 / 72⟩⟩,
      ⟨⟨5 / 8, 53 / 72⟩, ⟨17 / 24, 7 / 8⟩, ⟨19 / 24, 23 / 24⟩, ⟨7 / 8, 71 / 72⟩⟩,
      ⟨⟨7 / 8, 71 / 72⟩, ⟨11 / 12, 1⟩, ⟨23 / 24, 1⟩, ⟨1, 1⟩⟩]

/-- The value of a graph of cubics at `u`: on the piece whose span holds it, where `x` runs linearly. -/
def valueOn (cs : List Cubic) (u : Rat) : Rat :=
  match cs.find? (fun c => decide (u ≤ c.p3.x)) with
  | some c => (c.pointAt ((u - c.p0.x) / (c.p3.x - c.p0.x))).y
  | none => 1

/-- **The value of a profile** at `u`, held to `[0, 1]`: a spline's from its cubics. -/
def at_ (p : Profile) (u : Rat) : Rat :=
  let v := max 0 (min 1 u)
  match p, p.cubics with
  | .smootherstep, _ => v * v * v * (v * (6 * v - 15) + 10)
  | _, some cs => valueOn cs v
  | _, none => v

end Profile

/-- **The ramp of a stretch, a rule of the widths**: three times the change of width. -/
def Stretch.rampFor (w₀ w₁ : Rat) : Rat := 3 * max (w₁ - w₀) (w₀ - w₁)

/-- **The anchors of a ring of cubics**: one at the start of each, arriving along the one before it, the
first along the last; the closed loop through them is the ring. -/
def ring (cs : List Cubic) : List Anchor :=
  match cs.getLast? with
  | none => []
  | some last =>
    (List.zip (last :: cs) cs).map fun (prev, c) => ⟨c.p0, prev.p3 - prev.p2, c.p1 - c.p0⟩

/-- **A ramp's cubics on a side**: the profile's cubics carried from the unit square onto the side,
`x` along the tube from `s₀` over `len` and `y` across from `h₀` to `h₁`, the tube straight from `o`
along `d`, the side `σ`. -/
def rampCubics (o d : Vec) (σ s₀ len h₀ h₁ : Rat) (cs : List Cubic) : List Cubic :=
  cs.map (Cubic.map fun q => o + Vec.scale (s₀ + q.x * len) d + Vec.scale (σ * (h₀ + q.y * (h₁ - h₀))) d.perp)

/-- A point of a straight tube's side: `s` along from `o`, `h` off on the side `σ`. -/
def sidePoint (o d : Vec) (σ s h : Rat) : Vec := o + Vec.scale s d + Vec.scale (σ * h) d.perp

/-- **One side of a stretch on a straight tube**, from its start to its end: the ramp up from `start`
to `top`, the run at `top`, the ramp down to `finish`, each ramp the profile's cubics. -/
def side (o d : Vec) (σ : Rat) (s : Stretch) (cs : List Cubic) : List Cubic :=
  let rise := min s.rise (s.len / 2)
  rampCubics o d σ 0 rise (s.start / 2) (s.top / 2) cs ++
    (if rise < s.len - rise then
      [Cubic.line (sidePoint o d σ rise (s.top / 2)) (sidePoint o d σ (s.len - rise) (s.top / 2))]
     else []) ++
    rampCubics o d σ (s.len - rise) rise (s.top / 2) (s.finish / 2) cs

/-- **The outline of a stretch on a straight tube**, from `o` along `d`: its left side, cut across at
its end, its right side back, and cut across at its start, as one closed ring of cubics. -/
def straightBulge (o d : Vec) (s : Stretch) (cs : List Cubic) : List Cubic :=
  let left := side o d (-1) s cs
  let right := side o d 1 s cs
  Anchor.loop (ring (left ++ [Cubic.line (sidePoint o d (-1) s.len (s.finish / 2)) (sidePoint o d 1 s.len (s.finish / 2))] ++
    Cubic.reverseAll right ++ [Cubic.line (sidePoint o d 1 0 (s.start / 2)) (sidePoint o d (-1) 0 (s.start / 2))]))

/-- The frames of a stretch with a profile's width, `at` along the tube: as slice S23's
`stretchFrame`, the width eased by the profile over `rise` at each end. -/
def profileFrame (t : Tube) (at_ : Rat) (s : Stretch) (p : Profile) (places : Nat) (u : Rat) : Vec × Vec × Rat :=
  let f := t.frameAt (max 0 (min t.length (at_ + u))) places
  let rise := min s.rise (s.len / 2)
  let w := if u < rise then s.start + (s.top - s.start) * p.at_ (u / rise)
    else if s.len - rise < u then s.top + (s.finish - s.top) * p.at_ ((u - (s.len - rise)) / rise)
    else s.top
  (f.1, Angle.dir f.2 places, w)

/-- **The run of a tube that holds a stretch whole**: the start and direction of its straight piece
where the stretch from `at` to `at + len` lies on one, or none. -/
def straightAt (t : Tube) (at_ len : Rat) (places : Nat) : Option (Vec × Vec) :=
  let rec go : Vec → Rat → Rat → List Piece → Option (Vec × Vec)
    | _, _, _, [] => none
    | p, h, c, q :: rest =>
      if q.turn = 0 ∧ c ≤ at_ ∧ at_ + len ≤ c + q.len then
        some (p + Vec.scale (at_ - c) (Angle.dir h places), Angle.dir h places)
      else go (q.finish p h places) (h + q.turn) (c + q.len) rest
  go t.start t.heading 0 t.pieces

/-- **A stretch with a profile**, `at` along the tube: where the tube is straight over it and the
profile is a spline, its sides are the profile exactly; elsewhere it is sampled as slice S23's
stretch is. -/
def bulge (t : Tube) (at_ : Rat) (s : Stretch) (p : Profile := .trapezoid) (places : Nat := 12)
    (rootPlaces : Nat := 9) : List Cubic :=
  match straightAt t at_ s.len places, p.cubics with
  | some (o, d), some cs => straightBulge o d s cs
  | _, _ => stretchOf ((s.stations).map (profileFrame t at_ s p places)) rootPlaces

/-! ## A bulb -/

/-- **A swell drawn as a bulb**: a disc of radius `R` round the point `at` along the pipe, and the four
notches where its circle crosses the pipe's walls, two on each side, their junctions a half radius
before and after the disc's centre along the pipe, each a band of twice the bulb's rise over the pipe:
the note's small fillets. -/
def Join.bulb (pipe : Tube) (at_ R : Rat) (places : Nat := 12) : Tube × List Notch :=
  let f := pipe.frameAt at_ places
  let d := Angle.dir f.2 places
  let disc : Tube := ⟨f.1, f.2, 2 * R, []⟩
  (disc, [-1, 1].flatMap fun (σ : Rat) => [-1, 1].map fun (e : Rat) =>
    { a := pipe, sideA := σ, b := disc, sideB := 1, junction := f.1 + Vec.scale (e * R / 2) d, caps := true
      size := some (2 * (R - pipe.width / 2)) })

/-! ## Laws -/

/-- **The outline of a stretch on a straight tube is closed.** -/
theorem closed_straightBulge (o d : Vec) (s : Stretch) (cs : List Cubic) :
    Cubic.Closed (straightBulge o d s cs) = true := by
  unfold straightBulge
  exact Anchor.closed_loop _

/-- **The outline of a stretch is closed**, straight or sampled. -/
theorem closed_bulge (t : Tube) (at_ : Rat) (s : Stretch) (p : Profile) (places rootPlaces : Nat) :
    Cubic.Closed (t.bulge at_ s p places rootPlaces) = true := by
  unfold bulge
  split
  · exact closed_straightBulge _ _ _ _
  · unfold stretchOf
    split
    · exact Anchor.closed_loop _
    · rfl

end Tube

end Whatwg.Svg.Value
