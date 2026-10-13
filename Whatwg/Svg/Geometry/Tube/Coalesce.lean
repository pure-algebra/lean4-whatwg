import Whatwg.Svg.Geometry.Anchor
import Whatwg.Svg.Geometry.Root.Laws

/-!
# Whatwg.Svg.Geometry.Tube.Coalesce

Owner: two discs that merge into one (slice S24 of `docs/SVG-PACKAGE-PLAN.md`; ruling SV-130). The
owner's words of 2026-10-13: "needs much cleaner merging of circles". The construction is
lean4-effect4's prototype `closedPair` and `coalesce` (`tools/view/out/proto/physics.html`), with the
timing of its research note's section E5 (`docs/research/2026-10-13-tube-language/algorithms.md` at
`d826610a9`).

**Two discs closed by a ball.** Two discs of radius `r`, their centres `d` apart, are joined on each
side of the line of centres by a ball that touches both, its arc the neck between them: the closing of
the pair by a disc, which fills nothing but the waist. It is parametrised here by the neck's half width
`n`: the ball's radius is `ρ = (n² + d²/4 - r²) / (2 (r - n))` (`Coalesce.ball`) and its centre stands
`n + ρ` off the line of centres, so it is `r + ρ` from each disc's centre exactly, and every point of the
construction is rational. Where `n` reaches `r` the balls are lines and the pair is its convex hull, a
pill, whose centres stand `π r / 2` apart.

**The outline** (`Coalesce.outline`): twelve anchors, the same at every moment, so a film keeps its
commands. Each disc's far arc is four pieces: from where the ball touches it, across, beyond and
below, back to the other ball; each ball's arc is two, at the neck. Every anchor's handles lie along
the circle's tangent there, which the two circles share where they touch, so the outline has no kink
(`kinklessLoop_outline`, for a neck between nothing and the radius and a ball above nothing). A quarter
arc's handle is `κ r` (`Cubic.kappa`), and the others are `(4/3) R tan(ψ/4)` for the angle
`ψ = π/2 - β` they sweep, `β` the angle at a disc between the line of centres and the ball; its tangent
`tan(ψ/2) = (d/2) / (r + ρ + n + ρ)` is rational, and one root, rounded down at `places` places, gives
`tan(ψ/4)`.

**The area** (`Coalesce.area`), in closed form from the rhombus of the four centres, the sectors of the
discs outside it, and the sectors of the balls inside it: `d (n + ρ) - ρ² (π - 2β) + 2 r² (π - β)`, the
pill's `π r² + 2 r d`. `β = 2 atan((n + ρ) / (r + ρ + d/2))`, by Euler's series of the arctangent to
forty terms, its argument below one, and `π` is `Angle.pi`.

**The merge** (`Coalesce.film`). The neck grows as the square root of time (the inertial regime of
Eggers, Lister and Stone, "Coalescence of liquid drops", J. Fluid Mech., 1999): at the moment `t` the
neck is `r √t`. As the note's E5 asks, the neck is taken at equal steps `r k / m`, at the moments
`(k / m)²`, so SMIL's `keyTimes` carry the square root and no root is taken. At each moment the centres
close so that the closed form's area, that of the exact circles, stays the two discs' area: the
distance `d` is found by bisection on it (`Coalesce.distance`), between the least distance at which the ball has a radius and `2 r`. The
bisection keeps the area at its two ends on either side of the target (`bisect_bracket`, proved); how
near the area at its middle is to the target is a finite evaluation of the battery, since the area's
continuity in `d` is a law of real numbers.

What this module does not claim: unequal discs; that the area is conserved as a theorem; that the cubic
of an arc is within a stated distance of the arc; that the bisection's bracket holds where its first
ends do not, where `Coalesce.distance` returns an end.
-/

namespace Whatwg.Svg.Value

namespace Coalesce

/-- **The radius of the ball** that closes two discs of radius `r`, their centres `d` apart, with a neck
of half width `n`. -/
def ball (r d n : Rat) : Rat := (n * n + d * d / 4 - r * r) / (2 * (r - n))

/-- **The arctangent** of an `x` from nothing to one, by Euler's series `Σ 2^{2k} (k!)² / (2k+1)! ·
x^{2k+1} / (1 + x²)^{k+1}` to `terms` terms, each ratio `2 (k+1) / (2k+3) · x² / (1 + x²)`, at most a half;
the argument rounded at `places + 4` places and the sum at `places`. -/
def atan (x : Rat) (places : Nat := 12) (terms : Nat := 40) : Rat :=
  let y := Angle.toPlaces x (places + 4)
  Angle.toPlaces (Angle.series (y / (1 + y * y))
    (fun k => ((2 * k + 2 : Nat) : Rat) / ((2 * k + 3 : Nat) : Rat) * (y * y / (1 + y * y))) terms) places

/-- **The tangent of a quarter of the angle a quarter arc lacks**, `tan(ψ/4)` for
`tan(ψ/2) = (d/2) / (r + 2ρ + n)`, its root rounded down at `places` places. -/
def quarterTan (r d n : Rat) (places : Nat) : Rat :=
  let τ := (d / 2) / (r + 2 * ball r d n + n)
  τ / (1 + sqrtDown (1 + τ * τ) places)

/-- A point of the pair's frame: `x` along `u` and `y` along its quarter turn. -/
def at_ (u : Vec) (x y : Rat) : Vec := Vec.scale x u + Vec.scale y u.perp

/-- **The anchors of a pair**, round its middle, the line of centres along `u`: the far side of the
first disc, the upper ball, the second disc, the lower ball; the pill where the neck is the radius. -/
def anchors (u : Vec) (r d n : Rat) (places : Nat := 9) : List Anchor :=
  let K := Cubic.kappa * r
  let c := d / 2
  let A (x y tx ty back ahead : Rat) : Anchor := Anchor.along (at_ u x y) (at_ u tx ty) back ahead
  if r ≤ n then
    [A (c + r) 0 0 1 K K, A c r (-1) 0 K 0, A c r (-1) 0 0 (d / 6), A 0 r (-1) 0 (d / 6) (d / 6),
      A (-c) r (-1) 0 (d / 6) 0, A (-c) r (-1) 0 0 K, A (-c - r) 0 0 (-1) K K, A (-c) (-r) 1 0 K 0,
      A (-c) (-r) 1 0 0 (d / 6), A 0 (-r) 1 0 (d / 6) (d / 6), A c (-r) 1 0 (d / 6) 0, A c (-r) 1 0 0 K]
  else
    let ρ := ball r d n
    let R := r + ρ
    let h := n + ρ
    let q := quarterTan r d n places
    let a := 4 / 3 * r * q
    let b := 4 / 3 * ρ * q
    let tx := c * ρ / R
    let ty := r * h / R
    [A (c + r) 0 0 1 K K, A c r (-1) 0 K a, A tx ty (-h / R) (-c / R) a b, A 0 n (-1) 0 b b,
      A (-tx) ty (-h / R) (c / R) b a, A (-c) r (-1) 0 a K, A (-c - r) 0 0 (-1) K K, A (-c) (-r) 1 0 K a,
      A (-tx) (-ty) (h / R) (c / R) a b, A 0 (-n) 1 0 b b, A tx (-ty) (h / R) (-c / R) b a, A c (-r) 1 0 a K]

/-- **The outline of a pair** round the middle `o`, its line of centres along `u`: twelve cubics. -/
def outline (o u : Vec) (r d n : Rat) (places : Nat := 9) : List Cubic :=
  Anchor.loop ((anchors u r d n places).map (Anchor.move o))

/-- **The area of a pair**, in closed form: the rhombus of the four centres, the discs' sectors outside
it and the balls' sectors inside it; the pill's where the neck is the radius. -/
def area (r d n : Rat) (places : Nat := 12) : Rat :=
  if r ≤ n then Angle.pi * r * r + 2 * r * d
  else
    let ρ := ball r d n
    let h := n + ρ
    let β := 2 * atan (h / (r + ρ + d / 2)) places
    d * h - ρ * ρ * (Angle.pi - 2 * β) + 2 * r * r * (Angle.pi - β)

/-- **Halving a bracket**: `steps` times, the middle replaces the end on its side of nothing. -/
def bisect (f : Rat → Rat) : Nat → Rat → Rat → Rat × Rat
  | 0, lo, hi => (lo, hi)
  | k + 1, lo, hi => if f ((lo + hi) / 2) ≤ 0 then bisect f k ((lo + hi) / 2) hi else bisect f k lo ((lo + hi) / 2)

/-- **The distance of the centres** at which a pair of discs of radius `r` with a neck of half width `n`
keeps the area of two discs: the middle of the bracket after `steps` halvings, between the least
distance at which the ball has a radius (or the pill's) and `2 r`; an end where the area there is
already past the target. -/
def distance (r n : Rat) (steps : Nat := 40) (places : Nat := 12) : Rat :=
  if r ≤ n then Angle.pi * r / 2
  else
    let hi := 2 * r
    let lo := min hi (max (Angle.pi * r / 2) (2 * (sqrtDown (r * r - n * n) places + 1 / (10 : Rat) ^ places)))
    let f := fun d => area r d n places - 2 * Angle.pi * r * r
    if 0 < f lo then lo
    else if f hi ≤ 0 then hi
    else
      let b := bisect f steps lo hi
      (b.1 + b.2) / 2

/-- **The film of a merge** of two discs of radius `r` in `m` steps: at each moment `(k/m)²`, the neck
`r k / m` and the distance of the centres that keeps the area. -/
def film (r : Rat) (m : Nat) (steps : Nat := 40) (places : Nat := 12) : List (Rat × Rat × Rat) :=
  (List.range (m + 1)).map fun (k : Nat) =>
    ((k : Rat) * k / (m * m), r * k / m, distance r (r * k / m) steps places)

/-! ## Laws -/

/-- **The outline of a pair is closed.** -/
theorem closed_outline (o u : Vec) (r d n : Rat) (places : Nat) :
    Cubic.Closed (outline o u r d n places) = true := by
  unfold outline
  exact Anchor.closed_loop _

/-- **A pair round a moved middle has the moved outline.** -/
theorem outline_move (o u v : Vec) (r d n : Rat) (places : Nat) :
    outline (o + v) u r d n places = (outline o u r d n places).map (Cubic.move v) := by
  unfold outline
  rw [← Anchor.loop_move, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [Function.comp, Anchor.move, Anchor.mk.injEq, and_true]
  exact (Vec.add_assoc _ _ _).symm

/-- **The bisection keeps its bracket**: where the function is at most nothing at the lower end and
above nothing at the upper, it is so at the ends it returns. -/
theorem bisect_bracket (f : Rat → Rat) : ∀ (steps : Nat) (lo hi : Rat), f lo ≤ 0 → 0 < f hi →
    f (bisect f steps lo hi).1 ≤ 0 ∧ 0 < f (bisect f steps lo hi).2
  | 0, _, _, h1, h2 => ⟨h1, h2⟩
  | k + 1, lo, hi, h1, h2 => by
    simp only [bisect]
    split
    · next h => exact bisect_bracket f k _ _ h h2
    · next h => exact bisect_bracket f k _ _ h1 (Rat.not_le.mp h)

/-- **The bisection halves its bracket** at every step. -/
theorem bisect_width (f : Rat → Rat) : ∀ (steps : Nat) (lo hi : Rat),
    (bisect f steps lo hi).2 - (bisect f steps lo hi).1 = (hi - lo) / 2 ^ steps
  | 0, lo, hi => by
    simp only [bisect]
    grind
  | k + 1, lo, hi => by
    simp only [bisect]
    split
    · rw [bisect_width f k]
      grind
    · rw [bisect_width f k]
      grind

/-- The square of a number that is not nothing is above nothing. -/
theorem mul_self_pos {x : Rat} (h : x ≠ 0) : 0 < x * x := by
  rcases Rat.le_total (a := 0) (b := x) with h' | h'
  · have hx := Rat.lt_of_le_of_ne h' (Ne.symm h)
    exact Rat.mul_pos hx hx
  · have hx : 0 < -x := by
      have := Rat.lt_of_le_of_ne h' h
      grind
    have := Rat.mul_pos hx hx
    grind

/-- A quotient of two numbers above nothing is above nothing. -/
theorem div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  (Rat.lt_div_iff hb).mpr (by grind)

/-- A point of the frame of a direction that is not nothing is nothing only at the middle. -/
theorem at_ne {u : Vec} {x y : Rat} (hu : u ≠ Vec.zero) (h : x ≠ 0 ∨ y ≠ 0) : at_ u x y ≠ Vec.zero := by
  intro e
  have ex := congrArg Vec.x e
  have ey := congrArg Vec.y e
  simp only [at_, Vec.scale, Vec.perp, Vec.add_def, Vec.zero] at ex ey
  apply hu
  have hq : (x * x + y * y) * (u.x * u.x + u.y * u.y) = 0 := by grind
  have hxy : 0 < x * x + y * y := by
    rcases h with h | h
    · have := rat_mul_self_nonneg y
      have := mul_self_pos h
      grind
    · have := rat_mul_self_nonneg x
      have := mul_self_pos h
      grind
  have hu2 : u.x * u.x + u.y * u.y = 0 := by
    rcases Rat.mul_eq_zero.mp hq with h0 | h0
    · grind
    · exact h0
  have h1 := rat_mul_self_nonneg u.x
  have h2 := rat_mul_self_nonneg u.y
  apply Vec.ext
  · show u.x = 0
    have : u.x * u.x = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with h3 | h3 <;> exact h3
  · show u.y = 0
    have : u.y * u.y = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with h3 | h3 <;> exact h3

/-- The tangent of a quarter of the lacking angle is above nothing where the centres stand apart and
the ball has a radius. -/
theorem quarterTan_pos {r d n : Rat} (places : Nat) (hd : 0 < d) (h : 0 < r + 2 * ball r d n + n) :
    0 < quarterTan r d n places := by
  have hs := sqrtDown_nonneg (1 + (d / 2 / (r + 2 * ball r d n + n)) * (d / 2 / (r + 2 * ball r d n + n))) places
  have hτ : 0 < d / 2 / (r + 2 * ball r d n + n) := div_pos (by grind) h
  unfold quarterTan
  exact div_pos hτ (by grind)

/-- **A pair has no kink**: for a neck above nothing and below the radius, centres apart and a ball
with a radius, every anchor's handles lie along one direction, so the closed outline has no kink at
any joint. -/
theorem kinklessLoop_outline (o u : Vec) (r d n : Rat) (places : Nat) (hu : u ≠ Vec.zero) (hn : 0 < n)
    (hnr : n < r) (hd : 0 < d) (hρ : 0 < ball r d n) :
    Cubic.KinklessLoop (outline o u r d n places) := by
  have hq := quarterTan_pos places hd (show 0 < r + 2 * ball r d n + n by grind)
  have hK : 0 < Cubic.kappa * r := by
    simp only [Cubic.kappa]
    grind
  have ha : 0 < 4 / 3 * r * quarterTan r d n places := by
    have := Rat.mul_pos (show (0 : Rat) < 4 / 3 * r by grind) hq
    exact this
  have hb : 0 < 4 / 3 * ball r d n * quarterTan r d n places := by
    have := Rat.mul_pos (show (0 : Rat) < 4 / 3 * ball r d n by grind) hq
    exact this
  have hR : 0 < r + ball r d n := by grind
  have hh : 0 < (n + ball r d n) / (r + ball r d n) := div_pos (by grind) hR
  have one : (1 : Rat) ≠ 0 := by decide
  have mone : (-1 : Rat) ≠ 0 := by decide
  unfold outline
  apply Anchor.kinklessLoop_loop
  intro a ha'
  obtain ⟨a', ha'', rfl⟩ := List.mem_map.mp ha'
  have hm : ∀ b : Anchor, b.Smooth → (b.move o).Smooth := fun b h => h
  apply hm
  simp only [anchors, if_neg (Rat.not_le.mpr hnr), List.mem_cons, List.not_mem_nil, or_false] at ha''
  rcases ha'' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Anchor.smooth_along (at_ne hu (Or.inr one)) hK hK
  · exact Anchor.smooth_along (at_ne hu (Or.inl mone)) hK ha
  · exact Anchor.smooth_along (at_ne hu (Or.inl (by grind))) ha hb
  · exact Anchor.smooth_along (at_ne hu (Or.inl mone)) hb hb
  · exact Anchor.smooth_along (at_ne hu (Or.inl (by grind))) hb ha
  · exact Anchor.smooth_along (at_ne hu (Or.inl mone)) ha hK
  · exact Anchor.smooth_along (at_ne hu (Or.inr mone)) hK hK
  · exact Anchor.smooth_along (at_ne hu (Or.inl one)) hK ha
  · exact Anchor.smooth_along (at_ne hu (Or.inl (by grind))) ha hb
  · exact Anchor.smooth_along (at_ne hu (Or.inl one)) hb hb
  · exact Anchor.smooth_along (at_ne hu (Or.inl (by grind))) hb ha
  · exact Anchor.smooth_along (at_ne hu (Or.inl one)) ha hK

end Coalesce

end Whatwg.Svg.Value
