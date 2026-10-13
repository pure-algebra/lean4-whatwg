import Whatwg.Svg.Geometry.Joint

/-!
# Whatwg.Svg.Geometry.Comb

Owner: the curvature comb of a list of cubics, and the marks of its joints (slice S24 of
`docs/SVG-PACKAGE-PLAN.md`; ruling SV-132). The owner's words of 2026-10-13: "i think making large
versions so you can see overall shape close up is important.. it should be clean and smooth". The
instrument is the porcupine of type design (Speed Punk for Glyphs and RoboFont; Rhino's
`CurvatureGraph`), as lean4-effect4's research note describes it
(`docs/research/2026-10-13-tube-language/algorithms.md` at `d826610a9`, section F).

**A tooth** (`Cubic.comb`) stands on the curve at each of `m + 1` parameters of each cubic, along its
normal, as long as the curvature times a scale `s`, on the side away from the centre of curvature. With
`v` and `a` the velocity and acceleration there, the curvature is `(v × a) / |v|³` and the unit normal
`v⊥ / |v|`, so the tooth's tip is `p - s (v × a) v⊥ / |v|⁴`: rational, with no root. Where the velocity is
nothing the tooth has no length. The line through the tips is the comb's envelope: a curve with no jump
of curvature has an envelope with no step, and a jump of curvature shows as a step (G1), a gap of the
tangent as a gap.

**The marks** (`Cubic.marks`): every joint of a path or a loop with its class from
`Whatwg/Svg/Geometry/Joint.lean`, at the point where it is: a gap or a corner is a place where two
cubics meet with no common tangent; a tangent, one where the curvature jumps. A list with no kink
(`Cubic.Kinkless`) has none of the first two classes at a joint whose legs have length, since its
neighbours meet with one direction; that law is not stated here, and the battery reads it.

**The area as drawn** (`Cubic.loopArea`): the sum of each cubic's sweep from the origin, exactly, by
Green's theorem over the Bernstein form; a straight segment sweeps the triangle of its ends
(`sweep_line`). Beside a closed form it measures what the cubics' approximation of an arc adds.

What this module does not claim: that the envelope through the tips is the curvature's graph between
them; that the parameters are evenly spaced along the curve; that `loopArea` is the area of an outline
that crosses itself.
-/

namespace Whatwg.Svg.Value

namespace Cubic

/-- The acceleration at the parameter `t`: six times the step between the second differences. -/
def accel (c : Cubic) (t : Rat) : Vec :=
  Vec.scale 6 ((c.p0 - Vec.scale 2 c.p1 + c.p2).lerp (c.p1 - Vec.scale 2 c.p2 + c.p3) t)

/-- **The tooth of the comb** at the parameter `t`, scaled by `s`: from the point of the curve to the
point `s (v × a) / |v|⁴` along the normal, away from the centre of curvature. -/
def tooth (c : Cubic) (s t : Rat) : Vec × Vec :=
  let v := c.velocity t
  let q := v.normSq
  let p := c.pointAt t
  if q = 0 then (p, p) else (p, p - Vec.scale (s * v.cross (c.accel t) / (q * q)) v.perp)

/-- **The comb of a cubic**: its teeth at `m + 1` parameters, evenly from `0` to `1`. -/
def comb (c : Cubic) (m : Nat) (s : Rat) : List (Vec × Vec) :=
  (List.range (m + 1)).map fun (i : Nat) => c.tooth s ((i : Rat) / (m : Rat))

/-- **The combs of a list of cubics**, one for each. -/
def combs (cs : List Cubic) (m : Nat) (s : Rat) : List (List (Vec × Vec)) := cs.map (·.comb m s)

/-- **The marks of a path's joints**: where each joint is, and its class. -/
def marks (cs : List Cubic) : List (Vec × Joint) :=
  (cs.zip (joints cs)).map fun (c, j) => (c.p3, j)

/-- **The marks of a closed outline's joints**, the joint where it closes last. -/
def loopMarks (cs : List Cubic) : List (Vec × Joint) :=
  (cs.zip (loopJoints cs)).map fun (c, j) => (c.p3, j)

/-- **The signed area a cubic sweeps from the origin**, exactly: half of `∫ B × B'`, by Green's theorem
over the Bernstein form, `3/10 (P₀ × P₁) + 3/20 (P₀ × P₂) + 1/20 (P₀ × P₃) + 3/20 (P₁ × P₂) +
3/20 (P₁ × P₃) + 3/10 (P₂ × P₃)`. -/
def sweep (c : Cubic) : Rat :=
  3 / 10 * c.p0.cross c.p1 + 3 / 20 * c.p0.cross c.p2 + 1 / 20 * c.p0.cross c.p3 +
    3 / 20 * c.p1.cross c.p2 + 3 / 20 * c.p1.cross c.p3 + 3 / 10 * c.p2.cross c.p3

/-- **The area of a closed outline as drawn**, exactly: the sum of its cubics' sweeps, signed by the way
it runs. An instrument beside a closed form: what is drawn, not what is meant. -/
def loopArea (cs : List Cubic) : Rat := (cs.map sweep).sum

/-- **A straight segment sweeps the triangle of its ends** with the origin: half of their cross
product. -/
theorem sweep_line (a b : Vec) : (line a b).sweep = a.cross b / 2 := by
  simp only [sweep, line, Vec.cross, Vec.lerp]
  grind

/-- The tooth at a parameter where the velocity is nothing has no length. -/
theorem tooth_still (c : Cubic) (s t : Rat) (h : c.velocity t = Vec.zero) : (c.tooth s t).1 = (c.tooth s t).2 := by
  have hq : (c.velocity t).normSq = 0 := by
    rw [h]
    simp only [Vec.normSq, Vec.dot, Vec.zero]
    grind
  simp only [tooth, hq, if_pos]

/-- **A straight segment's comb lies on it**: its acceleration is along its velocity, so the curvature,
and every tooth, is nothing. -/
theorem tooth_line (a b : Vec) (s t : Rat) : ((line a b).tooth s t).1 = ((line a b).tooth s t).2 := by
  simp only [tooth]
  split
  · rfl
  · have hx : ((line a b).velocity t).cross ((line a b).accel t) = 0 := by
      simp only [velocity, accel, line, Vec.cross, Vec.scale, Vec.lerp, Vec.sub_def, Vec.add_def]
      grind
    rw [hx]
    apply Vec.ext <;> simp only [Vec.sub_def, Vec.scale] <;> grind

end Cubic

end Whatwg.Svg.Value
