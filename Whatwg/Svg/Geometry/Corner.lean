import Whatwg.Svg.Geometry.Smooth
import Whatwg.Svg.Geometry.Anchor

/-!
# Whatwg.Svg.Geometry.Corner

Owner: corners rounded with no jump of curvature, exactly (slice S24 of `docs/SVG-PACKAGE-PLAN.md`;
ruling SV-128). The constructions are those of lean4-effect4's research note
`docs/research/2026-10-13-tube-language/algorithms.md` (its commit `d826610a9`), sections A3, A6
and A8, which the coordinator adopted in place of the circular fillet: a circle that rounds a corner
meets each edge with the tangent kept and the curvature jumping from nothing to `1/R` (G1), and the
eye sees the jump as a crease. Each corner here meets a straight edge with no curvature at all (G2).
Every control point is rational where the edges' normals and the corner are, so nothing is
rounded.

**The cubic smooth minimum** (`Corner.smin`, the note's A3). Quilez's smooth minimum of two
distance fields, `min(a, b) - k h³ / 6` with `h = max(k - |a - b|, 0) / k`, draws the union of two
half planes with the concave corner filled. Its edge is exactly two cubics: in the edges' distance
coordinates `(a, b)` the half that meets edge `A` has the control points `(k/6, k/6)`, `(0, k/3)`,
`(0, 2k/3)` and `(0, k)`, and the other half is its mirror. The plane is reached by the affine map
`p = X + a eA + b eB`, whose vectors are the dual basis of the two normals (`dualA`, `dualB`), so
the control points stay rational. Its laws: each half's three outer control points lie on its edge,
so it leaves the edge with no curvature (`smin_start_flat`, `smin_end_flat`); the two halves meet
with one velocity and one second difference (`smin_velocity`, `smin_bend`), so they meet with one
curvature. For normals of length one it touches each edge `k / sin φ` from the corner and passes
`(k/6) / sin(φ/2)` from it, `φ` the angle of the notch (the note's figures, which the battery evaluates
at a right angle and does not prove): one `k` gives an acute crotch a deep fill and an obtuse corner a
long, shallow one.

**The one-cubic corner** (`Corner.one`, the note's A6): `(T₁, X, X, T₂)`, both handles at the
corner. Each end has its two neighbours on its edge, so it starts and ends with no curvature
(`one_flat`). Unequal legs flare a branch gradually into what it leaves.

**A cubic from a straight edge into an arc** (`Corner.hermite`, the note's A8, after de Boor, Höllig
and Sabin's geometric Hermite interpolation): from `T₁` along the direction `t₀` with no curvature,
to `T₂` along `t₁` with the curvature `κ`. Its handles in closed form,
`δ₁ = (t₀ × a) / (t₀ × t₁)` and `δ₀ = (a × t₁ - (3/2) κ δ₁²) / (t₀ × t₁)` for `a = T₂ - T₁`. It
starts with no curvature (`hermite_flat`) and ends with the bend of the arc
(`hermite_bend`: `2 ((P₂ - P₁) × (P₃ - P₂)) = 3 κ δ₁³`, the curvature `κ` where `t₁` has length one and
`δ₁` is above nothing). It is a curve with those ends only where both handles are positive
(`hermiteFits`). The note's scan asked more, that the curvature rise monotonically, and found it so
for 12 of 15 offsets at turns up to 45° and seldom past 60°; `hermiteFits` does not test it.

What this module does not claim: that a curve's curvature rises and falls once; that the smooth
minimum stays in the notch, which it does by its formula and is not stated here; its distances from the
corner, `k / sin φ` and `(k/6) / sin(φ/2)`, which hold for normals of length one; a G2 corner between
two arcs.
-/

namespace Whatwg.Svg.Value

namespace Corner

/-! ## The cubic smooth minimum -/

/-- **The first vector of the dual basis** of two normals: `nA · eA = 1` and `nB · eA = 0`, so it
runs along edge `B`. -/
def dualA (nA nB : Vec) : Vec := Vec.scale (1 / nA.dot nB.perp) nB.perp

/-- **The second vector of the dual basis** of two normals: `nA · eB = 0` and `nB · eB = 1`, so it
runs along edge `A`. -/
def dualB (nA nB : Vec) : Vec := Vec.scale (1 / nB.dot nA.perp) nA.perp

/-- **The cubic smooth minimum of two straight edges** that meet at `X`, their normals `nA` and `nB`
pointing out of their bodies into the notch, `k` the width of its band: two cubics, from where it
touches edge `B` to where it touches edge `A`, each `k / sin φ` from the corner for normals of length
one. -/
def smin (X nA nB : Vec) (k : Rat) : Cubic × Cubic :=
  let eA := dualA nA nB
  let eB := dualB nA nB
  let M := X + Vec.scale (k / 6) (eA + eB)
  (⟨X + Vec.scale k eA, X + Vec.scale (2 * k / 3) eA, X + Vec.scale (k / 3) eA, M⟩,
    ⟨M, X + Vec.scale (k / 3) eB, X + Vec.scale (2 * k / 3) eB, X + Vec.scale k eB⟩)

/-- **The first vector runs along edge `B`.** -/
theorem dot_dualA (nA nB : Vec) : nB.dot (dualA nA nB) = 0 := by
  simp only [dualA, Vec.dot, Vec.scale, Vec.perp]
  grind

/-- **The second vector runs along edge `A`.** -/
theorem dot_dualB (nA nB : Vec) : nA.dot (dualB nA nB) = 0 := by
  simp only [dualB, Vec.dot, Vec.scale, Vec.perp]
  grind

/-- The halves of the smooth minimum meet. -/
theorem smin_chain (X nA nB : Vec) (k : Rat) : (smin X nA nB k).1.p3 = (smin X nA nB k).2.p0 := rfl

/-- **The halves meet with one velocity.** -/
theorem smin_velocity (X nA nB : Vec) (k : Rat) :
    (smin X nA nB k).1.velocity 1 = (smin X nA nB k).2.velocity 0 := by
  rw [Cubic.velocity_one, Cubic.velocity_zero]
  apply Vec.ext <;> simp only [smin, Vec.scale, Vec.add_def, Vec.sub_def] <;> grind

/-- **The halves meet with one second difference**, so with one curvature. -/
theorem smin_bend (X nA nB : Vec) (k : Rat) :
    (smin X nA nB k).1.bend1 = (smin X nA nB k).2.bend0 := by
  apply Vec.ext <;>
    simp only [smin, Cubic.bend0, Cubic.bend1, Vec.scale, Vec.add_def, Vec.sub_def] <;> grind

/-- **The smooth minimum leaves edge `B` with no curvature**: its first three control points lie
on edge `B`, and so the first two legs are along one line. -/
theorem smin_start_flat (X nA nB : Vec) (k : Rat) :
    nB.dot ((smin X nA nB k).1.p0 - X) = 0 ∧ nB.dot ((smin X nA nB k).1.p1 - X) = 0 ∧
      nB.dot ((smin X nA nB k).1.p2 - X) = 0 ∧
      ((smin X nA nB k).1.p1 - (smin X nA nB k).1.p0).cross
        ((smin X nA nB k).1.p2 - (smin X nA nB k).1.p1) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [smin, dualA, Vec.dot, Vec.cross, Vec.scale, Vec.perp, Vec.add_def, Vec.sub_def] <;> grind

/-- **The smooth minimum reaches edge `A` with no curvature**: its last three control points lie on
edge `A`. -/
theorem smin_end_flat (X nA nB : Vec) (k : Rat) :
    nA.dot ((smin X nA nB k).2.p1 - X) = 0 ∧ nA.dot ((smin X nA nB k).2.p2 - X) = 0 ∧
      nA.dot ((smin X nA nB k).2.p3 - X) = 0 ∧
      ((smin X nA nB k).2.p2 - (smin X nA nB k).2.p1).cross
        ((smin X nA nB k).2.p3 - (smin X nA nB k).2.p2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [smin, dualB, Vec.dot, Vec.cross, Vec.scale, Vec.perp, Vec.add_def, Vec.sub_def] <;> grind

/-! ## The one-cubic corner -/

/-- **The G2 corner of one cubic**: from `T₁` to `T₂`, both handles at the corner `X`. -/
def one (T₁ X T₂ : Vec) : Cubic := ⟨T₁, X, X, T₂⟩

/-- **The one-cubic corner starts and ends with no curvature.** -/
theorem one_flat (T₁ X T₂ : Vec) :
    ((one T₁ X T₂).p1 - (one T₁ X T₂).p0).cross ((one T₁ X T₂).p2 - (one T₁ X T₂).p1) = 0 ∧
      ((one T₁ X T₂).p2 - (one T₁ X T₂).p1).cross ((one T₁ X T₂).p3 - (one T₁ X T₂).p2) = 0 := by
  constructor <;> simp only [one, Vec.cross, Vec.sub_def] <;> grind

/-! ## From a straight edge into an arc -/

/-- The handle at the end of the Hermite cubic: `(t₀ × a) / (t₀ × t₁)`. -/
def hermiteEnd (T₁ t₀ T₂ t₁ : Vec) : Rat := t₀.cross (T₂ - T₁) / t₀.cross t₁

/-- The handle at the start of the Hermite cubic: `(a × t₁ - (3/2) κ δ₁²) / (t₀ × t₁)`. -/
def hermiteStart (T₁ t₀ T₂ t₁ : Vec) (κ : Rat) : Rat :=
  ((T₂ - T₁).cross t₁ - 3 / 2 * κ * hermiteEnd T₁ t₀ T₂ t₁ * hermiteEnd T₁ t₀ T₂ t₁) / t₀.cross t₁

/-- **A cubic from a straight edge into an arc**: from `T₁` along `t₀` with no curvature, to `T₂`
along `t₁` with the curvature `κ`. -/
def hermite (T₁ t₀ T₂ t₁ : Vec) (κ : Rat) : Cubic :=
  ⟨T₁, T₁ + Vec.scale (hermiteStart T₁ t₀ T₂ t₁ κ) t₀, T₂ - Vec.scale (hermiteEnd T₁ t₀ T₂ t₁) t₁, T₂⟩

/-- **The Hermite cubic fits**: both of its handles are longer than nothing. -/
def hermiteFits (T₁ t₀ T₂ t₁ : Vec) (κ : Rat) : Bool :=
  decide (0 < hermiteStart T₁ t₀ T₂ t₁ κ) && decide (0 < hermiteEnd T₁ t₀ T₂ t₁)

/-- **The Hermite cubic starts with no curvature**, where the two directions are not in line. -/
theorem hermite_flat (T₁ t₀ T₂ t₁ : Vec) (κ : Rat) (h : t₀.cross t₁ ≠ 0) :
    ((hermite T₁ t₀ T₂ t₁ κ).p1 - (hermite T₁ t₀ T₂ t₁ κ).p0).cross
      ((hermite T₁ t₀ T₂ t₁ κ).p2 - (hermite T₁ t₀ T₂ t₁ κ).p1) = 0 := by
  have h' : t₀.x * t₁.y - t₀.y * t₁.x ≠ 0 := h
  simp only [hermite, hermiteStart, hermiteEnd, Vec.cross, Vec.scale, Vec.add_def, Vec.sub_def]
  grind

/-- **The Hermite cubic ends with the bend of the arc**: twice the cross product of its last two
legs is `3 κ δ₁³`, so where `t₁` has length one and `δ₁` is above nothing its curvature at the end is
`κ`. -/
theorem hermite_bend (T₁ t₀ T₂ t₁ : Vec) (κ : Rat) (h : t₀.cross t₁ ≠ 0) :
    2 * ((hermite T₁ t₀ T₂ t₁ κ).p2 - (hermite T₁ t₀ T₂ t₁ κ).p1).cross
      ((hermite T₁ t₀ T₂ t₁ κ).p3 - (hermite T₁ t₀ T₂ t₁ κ).p2) =
      3 * κ * (hermiteEnd T₁ t₀ T₂ t₁ * hermiteEnd T₁ t₀ T₂ t₁ * hermiteEnd T₁ t₀ T₂ t₁) := by
  have h' : t₀.x * t₁.y - t₀.y * t₁.x ≠ 0 := h
  simp only [hermite, hermiteStart, hermiteEnd, Vec.cross, Vec.scale, Vec.add_def, Vec.sub_def]
  grind

end Corner

end Whatwg.Svg.Value
