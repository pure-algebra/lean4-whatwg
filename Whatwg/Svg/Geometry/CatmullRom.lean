import Whatwg.Svg.Geometry.Through
import Whatwg.Svg.Geometry.Anchor

/-!
# Whatwg.Svg.Geometry.CatmullRom

Owner: d3's Catmull-Rom spline with knots spaced by a power of the distance (slice S23 of
`docs/SVG-PACKAGE-PLAN.md`; ruling SV-123), as a `Curve.Through` of
`Whatwg/Svg/Geometry/Through.lean`.

`Whatwg/Svg/Geometry/Shape.lean` has the uniform spline, `Curve.cardinal 0`, which is d3's
`curveCatmullRom.alpha(0)`. d3's default is `alpha` a half: the **centripetal** spline, whose knots
are spaced by the square root of the distance between points, and which has no cusp and does not
cross itself within a segment (Yuksel, Schaefer and Keyser, "Parameterization and applications of
Catmull-Rom curves", 2011). Where points are spaced unevenly it does not overshoot as the uniform
spline does. The algorithm is d3-shape 3.2.0's `src/curve/catmullRom.js` (`point`, ISC licence,
Copyright 2010-2022 Mike Bostock), read on this machine:

- the segment from `p1` to `p2`, between `p0` and `p3`, has the control points
  `p1 + (l01² (p2 - p1) + l12² (p1 - p0)) / (3 l01 (l01 + l12))` and
  `p2 - (l12² (p3 - p2) + l23² (p2 - p1)) / (3 l23 (l23 + l12))`, where `lij` is the weight of the
  chord from `pi` to `pj`, its length to the power `alpha`; a control point stands on its end where
  the weight before or after is nothing (`catmullRomSegment`). This is d3's own expression,
  `(x1 a - x0 l12_2a + x2 l01_2a) / n`, written about `p1`, which it equals where `l_2a` is the
  square of `l_a`;
- each end is the point twice, so the first and the last segment leave and reach their end at
  no speed, as d3's do; two points are a straight segment, which d3 draws with a lineto.

**Exact where d3 rounds.** The weight is a root, rounded down at `places` places
(`Curve.centripetal`, `Curve.chordal`). d3 squares the weight as a second power of the distance;
here the square is the weight times itself. So the two control points are always the point plus a
sum of differences with weights that add to one, whatever the rounding of the roots: a curve
through moved points is the curve, moved, exactly (`catmullRom_move`), and at every inner point
whose two chords have a weight, and where the curve does not turn straight back (its common handle
`V` is not nothing), the segment before arrives along the direction the next leaves
(`catmullRomSegment_meets`). Where the curve turns straight back it has a cusp there.

The four laws of a `Curve.Through` (a chain; it starts at the first point and ends at the last; a
curve through moved points is the curve, moved) make `Curve.Through.catmullRom` a generator: a
line, a link, an area and a pen take it.

What this module does not claim: d3's open and closed forms (`catmullRomOpen.js`,
`catmullRomClosed.js`); an `alpha` other than a half and one, which takes a power that no root
gives; that the curve has no cusp, which is a law of real numbers.
-/

namespace Whatwg.Svg.Value

namespace Curve

/-- **The centripetal weight** of a chord: the square root of its length, the length and the root
each rounded down at `places` places. d3's `alpha` a half. -/
def centripetal (places : Nat := 9) (d : Vec) : Rat := sqrtDown (sqrtDown d.normSq places) places

/-- **The chordal weight** of a chord: its length, rounded down at `places` places. d3's `alpha`
one. -/
def chordal (places : Nat := 9) (d : Vec) : Rat := sqrtDown d.normSq places

/-- **The segment of a Catmull-Rom spline** from `p1` to `p2`, between `p0` and `p3`, its knots
spaced by the weight `w` of each chord. -/
def catmullRomSegment (w : Vec → Rat) (p0 p1 p2 p3 : Vec) : Cubic :=
  let l01 := w (p1 - p0)
  let l12 := w (p2 - p1)
  let l23 := w (p3 - p2)
  ⟨p1,
    if 0 < l01 then
      p1 + Vec.scale (1 / (3 * l01 * (l01 + l12))) (Vec.scale (l01 * l01) (p2 - p1) + Vec.scale (l12 * l12) (p1 - p0))
    else p1,
    if 0 < l23 then
      p2 - Vec.scale (1 / (3 * l23 * (l23 + l12))) (Vec.scale (l12 * l12) (p3 - p2) + Vec.scale (l23 * l23) (p2 - p1))
    else p2,
    p2⟩

/-- **The Catmull-Rom spline through a list of points**, d3's `curveCatmullRom.alpha`: each end
twice, a segment for every four points in a row. -/
def catmullRomCubics (w : Vec → Rat) (points : List Vec) : List Cubic :=
  windows (catmullRomSegment w) (doubled points)

/-! ## Laws -/

/-- A segment of the spline ends where the next starts. -/
theorem catmullRomSegment_join (w : Vec → Rat) (p0 p1 p2 p3 p4 : Vec) :
    (catmullRomSegment w p0 p1 p2 p3).p3 = (catmullRomSegment w p1 p2 p3 p4).p0 := rfl

/-- **The spline is a chain.** -/
theorem chained_catmullRom (w : Vec → Rat) (points : List Vec) :
    Cubic.Chained (catmullRomCubics w points) = true :=
  chained_windows _ (catmullRomSegment_join w) _

/-- Two moved points differ as the points do. -/
theorem sub_move (a b d : Vec) : (a + d) - (b + d) = a - b := by
  apply Vec.ext <;> simp only [Vec.add_def, Vec.sub_def] <;> grind

/-- **A segment through moved points is the segment, moved.** -/
theorem catmullRomSegment_move (w : Vec → Rat) (d p0 p1 p2 p3 : Vec) :
    catmullRomSegment w (p0 + d) (p1 + d) (p2 + d) (p3 + d) = (catmullRomSegment w p0 p1 p2 p3).move d := by
  simp only [catmullRomSegment, sub_move, Cubic.move, Cubic.map]
  congr 1
  · split <;> apply Vec.ext <;> simp only [Vec.add_def] <;> grind
  · split <;> apply Vec.ext <;> simp only [Vec.add_def, Vec.sub_def] <;> grind

/-- **The spline through moved points is the spline, moved.** -/
theorem catmullRom_move (w : Vec → Rat) (d : Vec) (points : List Vec) :
    catmullRomCubics w (points.map fun p => p + d) = (catmullRomCubics w points).map (Cubic.move d) := by
  unfold catmullRomCubics
  rw [doubled_map]
  exact windows_map _ _ _ (fun p0 p1 p2 p3 => catmullRomSegment_move w d p0 p1 p2 p3) _

/-- The segments of a rule that starts each at the second of its four points start at the points
of a list but its first and its last two. -/
theorem windows_starts {segment : Vec → Vec → Vec → Vec → Cubic}
    (h : ∀ p0 p1 p2 p3, (segment p0 p1 p2 p3).p0 = p1) : ∀ (points : List Vec),
      (windows segment points).map (fun s => s.p0) = points.tail.dropLast.dropLast
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | p0 :: p1 :: p2 :: p3 :: rest => by
    show (segment p0 p1 p2 p3).p0 :: (windows segment (p1 :: p2 :: p3 :: rest)).map (fun s => s.p0) = _
    rw [h, windows_starts h (p1 :: p2 :: p3 :: rest)]
    rfl

/-- The segments of a rule that ends each at the third of its four points end at the points of a
list but its first two and its last. -/
theorem windows_ends {segment : Vec → Vec → Vec → Vec → Cubic}
    (h : ∀ p0 p1 p2 p3, (segment p0 p1 p2 p3).p3 = p2) : ∀ (points : List Vec),
      (windows segment points).map (fun s => s.p3) = points.tail.tail.dropLast
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | p0 :: p1 :: p2 :: p3 :: rest => by
    show (segment p0 p1 p2 p3).p3 :: (windows segment (p1 :: p2 :: p3 :: rest)).map (fun s => s.p3) = _
    rw [h, windows_ends h (p1 :: p2 :: p3 :: rest)]
    rfl

/-- The spline's segments start at every point but the last. -/
theorem catmullRom_starts (w : Vec → Rat) (points : List Vec) :
    (catmullRomCubics w points).map (fun s => s.p0) = points.dropLast := by
  unfold catmullRomCubics
  rw [windows_starts (fun _ _ _ _ => rfl)]
  match points with
  | [] => rfl
  | a :: rest =>
    obtain ⟨l, hl⟩ : ∃ l, doubled (a :: rest) = a :: a :: rest ++ [l] := by
      match rest with
      | [] => exact ⟨a, rfl⟩
      | _ :: _ => exact ⟨_, rfl⟩
    rw [hl]
    show (a :: (rest ++ [l])).dropLast.dropLast = (a :: rest).dropLast
    rw [← List.cons_append, List.dropLast_concat]

/-- The spline's segments end at every point but the first. -/
theorem catmullRom_ends (w : Vec → Rat) (points : List Vec) :
    (catmullRomCubics w points).map (fun s => s.p3) = points.tail := by
  unfold catmullRomCubics
  rw [windows_ends (fun _ _ _ _ => rfl)]
  match points with
  | [] => rfl
  | a :: rest =>
    obtain ⟨l, hl⟩ : ∃ l, doubled (a :: rest) = a :: a :: rest ++ [l] := by
      match rest with
      | [] => exact ⟨a, rfl⟩
      | _ :: _ => exact ⟨_, rfl⟩
    rw [hl]
    show (rest ++ [l]).dropLast = rest
    exact List.dropLast_concat

/-- **The first segment of the spline starts at the first point.** -/
theorem catmullRom_head_of (w : Vec → Rat) (points : List Vec) (c : Cubic)
    (h : (catmullRomCubics w points).head? = some c) : points.head? = some c.p0 := by
  have e := congrArg List.head? (catmullRom_starts w points)
  rw [List.head?_map, h] at e
  exact head?_of_dropLast e.symm

/-- **The last segment of the spline ends at the last point.** -/
theorem catmullRom_getLast (w : Vec → Rat) (points : List Vec) (c : Cubic)
    (h : (catmullRomCubics w points).getLast? = some c) : points.getLast? = some c.p3 := by
  have e := congrArg List.getLast? (catmullRom_ends w points)
  rw [List.getLast?_map, h] at e
  exact getLast?_of_tail e.symm

/-- **d3's Catmull-Rom spline as a generator**, its knots spaced by the weight `w`: `centripetal`
for d3's default, `chordal` for `alpha` one. -/
def Through.catmullRom (w : Vec → Rat) : Through where
  cubics := Curve.catmullRomCubics w
  chained := chained_catmullRom w
  starts := catmullRom_head_of w
  ends := catmullRom_getLast w
  moved d points := catmullRom_move w d points

/-- **No kink at an inner point** whose two chords have a weight: the segment that arrives at `p2`
and the one that leaves it meet with no kink, where their common handle `V` is not nothing. -/
theorem catmullRomSegment_meets (w : Vec → Rat) (p0 p1 p2 p3 p4 : Vec) (h12 : 0 < w (p2 - p1))
    (h23 : 0 < w (p3 - p2))
    (hv : Vec.scale (w (p2 - p1) * w (p2 - p1)) (p3 - p2) + Vec.scale (w (p3 - p2) * w (p3 - p2)) (p2 - p1) ≠
      Vec.zero) :
    Cubic.Meets (catmullRomSegment w p0 p1 p2 p3) (catmullRomSegment w p1 p2 p3 p4) := by
  generalize ha : w (p2 - p1) = a at h12 hv
  generalize hb : w (p3 - p2) = b at h23 hv
  have hm : 0 < 3 * b * (b + a) := by
    have := Rat.mul_pos (Rat.mul_pos (show (0 : Rat) < 3 by decide) h23) (show 0 < b + a by grind)
    exact this
  have hn : 0 < 3 * a * (a + b) := by
    have := Rat.mul_pos (Rat.mul_pos (show (0 : Rat) < 3 by decide) h12) (show 0 < a + b by grind)
    exact this
  generalize hV : Vec.scale (a * a) (p3 - p2) + Vec.scale (b * b) (p2 - p1) = V at hv
  have v1 : (catmullRomSegment w p0 p1 p2 p3).velocity 1 = Vec.scale (3 * (1 / (3 * b * (b + a)))) V := by
    rw [Cubic.velocity_one]
    simp only [catmullRomSegment, ha, hb, ite_eq_left h23]
    rw [← hV]
    apply Vec.ext <;> simp only [Vec.scale, Vec.sub_def, Vec.add_def] <;> grind
  have v0 : (catmullRomSegment w p1 p2 p3 p4).velocity 0 = Vec.scale (3 * (1 / (3 * a * (a + b)))) V := by
    rw [Cubic.velocity_zero]
    simp only [catmullRomSegment, ha, hb, ite_eq_left h12]
    rw [← hV]
    apply Vec.ext <;> simp only [Vec.scale, Vec.sub_def, Vec.add_def] <;> grind
  refine ⟨rfl, ?_, 3 * a * (a + b), 3 * b * (b + a), hn, hm, ?_⟩
  · rw [v1]
    intro e
    apply hv
    have ex := congrArg Vec.x e
    have ey := congrArg Vec.y e
    simp only [Vec.scale, Vec.zero] at ex ey
    have hk : 3 * (1 / (3 * b * (b + a))) ≠ 0 := by
      have : 0 < 1 / (3 * b * (b + a)) := by
        rw [Rat.div_def, Rat.one_mul]
        exact Rat.inv_pos.mpr hm
      grind
    apply Vec.ext
    · show V.x = 0
      rcases Rat.mul_eq_zero.mp ex with h | h
      · exact absurd h hk
      · exact h
    · show V.y = 0
      rcases Rat.mul_eq_zero.mp ey with h | h
      · exact absurd h hk
      · exact h
  · rw [v0, v1]
    have cancel : ∀ n : Rat, 0 < n → n * (3 * (1 / n)) = 3 := fun n h => by
      have h1 : n ≠ 0 := by grind
      rw [Rat.div_def, Rat.one_mul, ← Rat.mul_assoc, Rat.mul_comm n 3, Rat.mul_assoc,
        Rat.mul_inv_cancel _ h1, Rat.mul_one]
    have e1 := cancel _ hn
    have e2 := cancel _ hm
    apply Vec.ext <;> simp only [Vec.scale] <;>
      rw [← Rat.mul_assoc (3 * a * (a + b)), e1, ← Rat.mul_assoc (3 * b * (b + a)), e2]

end Curve

end Whatwg.Svg.Value
