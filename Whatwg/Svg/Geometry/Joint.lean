import Whatwg.Svg.Geometry.Smooth

/-!
# Whatwg.Svg.Geometry.Joint

Owner: the class of every joint of an outline, read from its control points exactly (slice S24 of
`docs/SVG-PACKAGE-PLAN.md`; ruling SV-129). lean4-effect4's research note
(`docs/research/2026-10-13-tube-language/algorithms.md`, section F) asks for "an exact joint check":
a curvature comb shows a jump of curvature to the eye, and this check names it in rationals, so that
a battery can hold a red control beside the combs.

Two segments `P` and `Q`, the second starting where the first ends, meet:

- with **one tangent** (G1) where the last leg of `P` and the first leg of `Q` point one way:
  `(P₃ - P₂) × (Q₁ - Q₀) = 0` and `(P₃ - P₂) · (Q₁ - Q₀) > 0`;
- with **one curvature** (G2) where also the curvatures agree. The curvature at the end of `P` is
  `(2/3) x / |P₃ - P₂|³` with `x = (P₃ - P₂) × (P₃ - 2 P₂ + P₁)`, and at the start of `Q` it is
  `(2/3) y / |Q₁ - Q₀|³` with `y = (Q₁ - Q₀) × (Q₂ - 2 Q₁ + Q₀)`, so they agree exactly where
  `x² |Q₁ - Q₀|⁶ = y² |P₃ - P₂|⁶` and `x` and `y` have one sign. Every term is rational.

A leg of no length has no direction: there the next leg is read for the tangent (`Cubic.lastLeg`,
`Cubic.firstLeg`), and the joint is classed by its tangent alone, at most `tangent`, since the
curvature formula needs the leg. A segment of no length at all (`Cubic.isPoint`), which a film keeps
so that every moment has as many commands, is passed over: the joint is read across it.

`Cubic.joint` is the class of one joint; `Cubic.joints` of the joints of a path, and
`Cubic.loopJoints` of a closed outline, the joint where it closes included. `Joint.atLeast` orders
the classes, and `Cubic.least` is the least class of a list. The battery reads it on the
constructions of `Whatwg/Svg/Geometry/Corner.lean`, which pass, and on a circular fillet and the
smoothstep ramp of slice S23, which fail at their ends: the red controls the note asks for.

What this module does not claim: the class of a joint where a leg has no length beyond its tangent;
that the curvature inside a segment is continuous, which it is for every cubic and is not stated.
-/

namespace Whatwg.Svg.Value

/-- **The class of a joint**: a gap, where the second segment does not start where the first ends;
a corner, where they meet at an angle (G0); one tangent (G1); one tangent and one curvature (G2). -/
inductive Joint where
  | gap
  | corner
  | tangent
  | curvature
  deriving DecidableEq, Repr, Inhabited

namespace Joint

/-- The rank of a class: a gap `0`, a corner `1`, a tangent `2`, a curvature `3`. -/
def rank : Joint → Nat
  | .gap => 0
  | .corner => 1
  | .tangent => 2
  | .curvature => 3

/-- A joint is at least as smooth as a class. -/
def atLeast (j k : Joint) : Bool := decide (k.rank ≤ j.rank)

end Joint

namespace Cubic

/-- **The leg a segment arrives along**: its last control leg, or where that has no length the one
before it, or the chord. -/
def lastLeg (c : Cubic) : Vec :=
  if c.p3 - c.p2 ≠ Vec.zero then c.p3 - c.p2 else if c.p3 - c.p1 ≠ Vec.zero then c.p3 - c.p1 else c.p3 - c.p0

/-- **The leg a segment leaves along**: its first control leg, or where that has no length the one
after it, or the chord. -/
def firstLeg (c : Cubic) : Vec :=
  if c.p1 - c.p0 ≠ Vec.zero then c.p1 - c.p0 else if c.p2 - c.p0 ≠ Vec.zero then c.p2 - c.p0 else c.p3 - c.p0

/-- The numerator of the curvature at the end of a segment: `(P₃ - P₂) × (P₃ - 2 P₂ + P₁)`. -/
def bendEnd (c : Cubic) : Rat := (c.p3 - c.p2).cross c.bend1

/-- The numerator of the curvature at the start of a segment: `(Q₁ - Q₀) × (Q₂ - 2 Q₁ + Q₀)`. -/
def bendStart (c : Cubic) : Rat := (c.p1 - c.p0).cross c.bend0

/-- **The class of the joint** where `q` follows `p`. -/
def joint (p q : Cubic) : Joint :=
  if p.p3 ≠ q.p0 then .gap
  else if ¬ (p.lastLeg.cross q.firstLeg = 0 ∧ 0 < p.lastLeg.dot q.firstLeg) then .corner
  else if p.p3 - p.p2 = Vec.zero ∨ q.p1 - q.p0 = Vec.zero then .tangent
  else
    let x := p.bendEnd
    let y := q.bendStart
    let lp := (p.p3 - p.p2).normSq
    let lq := (q.p1 - q.p0).normSq
    if x * x * (lq * lq * lq) = y * y * (lp * lp * lp) ∧ 0 ≤ x * y then .curvature else .tangent

/-- A segment of no length: its four points are one. -/
def isPoint (c : Cubic) : Bool := c.p0 == c.p1 && c.p1 == c.p2 && c.p2 == c.p3

/-- The joints of a path, its segments of no length already left out. -/
def jointsOf : List Cubic → List Joint
  | p :: q :: rest => joint p q :: jointsOf (q :: rest)
  | _ => []

/-- **The classes of the joints of a path**, in order, across its segments of no length: a film keeps
such segments so that every moment has as many commands, and they have no tangent to read. -/
def joints (cs : List Cubic) : List Joint := jointsOf (cs.filter fun c => !c.isPoint)

/-- **The classes of the joints of a closed outline**, the joint where it closes last, across its
segments of no length. -/
def loopJoints (cs : List Cubic) : List Joint :=
  let ds := cs.filter fun c => !c.isPoint
  match ds.head?, ds.getLast? with
  | some first, some last => jointsOf ds ++ [joint last first]
  | _, _ => []

/-- **The least class** of a list of joints: a curvature where there is none. -/
def least (js : List Joint) : Joint :=
  js.foldl (fun a b => if b.rank < a.rank then b else a) .curvature

end Cubic

end Whatwg.Svg.Value
