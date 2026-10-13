import Whatwg.Svg.Geometry.Affine.Map

/-!
# Whatwg.Svg.Geometry.Angle

Owner: an angle and its direction, in exact numbers (slice S23 of `docs/SVG-PACKAGE-PLAN.md`;
ruling SV-116). A tube turns by angles (`Whatwg/Svg/Geometry/Tube.lean`), so drawing one needs the
direction at an angle, and two ratios that stay finite where the angle vanishes: `sin x / x` and
`tan x / x`. The kit had none of these: the sine of a rational angle is seldom rational.

- An angle is in radians, a `Rat`, positive clockwise on a screen, where `y` grows downwards: the
  angle `0` points along `x` and the angle `π / 2` down the screen. `Angle.pi` is π to twenty
  places, rounded down, and it stands for half a turn: an angle is brought into the half turns
  about `0` by whole turns of `2 * Angle.pi` (`reduce`).
- **A direction of length one, exactly** (`dir`): the point of the unit circle whose half angle
  has the tangent `u`, `((1 - u²) / (1 + u²), 2 u / (1 + u²))`, as `Affine.turn u` of
  `Whatwg/Svg/Geometry/Affine/Map.lean` turns the unit along `x`. The tangent `u` is the series of
  the sine over the series of the cosine, at half the angle, rounded to `places` places. So the
  angle of a direction is near the one asked for, and its length is one with no rounding at all
  (`dir_normSq`). A program that steps along a direction, or stands beside a point along a
  normal, then steps exactly the distance it means, and a normal needs no square root.
- `sinc x` is `sin x / x` and `tanc x` is `tan x / x`, each its series with no division by `x`,
  so a straight piece of a tube, an angle of `0`, needs no case of its own: both are `1` there.
  `tanc` is held at `1` and above, where the true ratio is for every angle below a quarter turn.

How near a direction is to the true one is not claimed: that is a law of real numbers, for
`analysis/`. The series are summed to twelve terms at an argument of at most a quarter turn, where
the first term left out is below `10⁻¹⁶`; the half-angle tangent is rounded to `places` places,
twelve by default.

What this module does not claim: an arctangent or an angle between two directions; that
`dir` turns by exactly the angle asked for.
-/

namespace Whatwg.Svg.Value

/-- A quarter turn of a vector keeps its square length. A step of the laws of the tube's edges;
its place is beside `Vec.perp_perp` of `Whatwg/Svg/Geometry/Vec.lean`. -/
theorem Vec.normSq_perp (v : Vec) : v.perp.normSq = v.normSq := by
  simp only [Vec.normSq, Vec.dot, Vec.perp]
  grind

/-- The opposite of a vector has its square length. -/
theorem Vec.normSq_neg (v : Vec) : (-v).normSq = v.normSq := by
  simp only [Vec.normSq, Vec.dot, Vec.neg_def]
  grind

/-- A vector of square length one is not the origin. -/
theorem Vec.ne_zero_of_normSq {v : Vec} (h : v.normSq = 1) : v ≠ Vec.zero := by
  intro e
  rw [e] at h
  simp only [Vec.normSq, Vec.dot, Vec.zero] at h
  grind

namespace Angle

/-- **π to twenty places**, rounded down: below π by less than `10⁻²⁰`. It stands for half a
turn. -/
def pi : Rat := 314159265358979323846 / 100000000000000000000

/-- The number nearest to `x` with at most `places` places, a half going up. -/
def toPlaces (x : Rat) (places : Nat) : Rat :=
  ((x * (10 : Rat) ^ places + 1 / 2).floor : Rat) / (10 : Rat) ^ places

/-- **The angle less whole turns**: in `[-π, π)`, with `π` as `Angle.pi`. -/
def reduce (θ : Rat) : Rat := θ - 2 * pi * ((θ / (2 * pi) + 1 / 2).floor : Rat)

/-- The sum of `n` terms of a series: the first term is `first`, and each next is the one before
times `ratio k`, where `k` counts the terms before it. -/
def series (first : Rat) (ratio : Nat → Rat) (n : Nat) : Rat :=
  ((List.range n).foldl (fun (acc : Rat × Rat) k => (acc.1 * ratio k, acc.2 + acc.1)) (first, 0)).2

/-- The sine by its series, `x - x³/3! + x⁵/5! - …`, to `n` terms. -/
def sinSeries (x : Rat) (n : Nat := 12) : Rat :=
  series x (fun k => -(x * x) / (((2 * k + 2) * (2 * k + 3) : Nat) : Rat)) n

/-- The cosine by its series, `1 - x²/2! + x⁴/4! - …`, to `n` terms. -/
def cosSeries (x : Rat) (n : Nat := 12) : Rat :=
  series 1 (fun k => -(x * x) / (((2 * k + 1) * (2 * k + 2) : Nat) : Rat)) n

/-- `sin x / x` by its series, `1 - x²/3! + x⁴/5! - …`, to `n` terms: `1` at `x = 0`. -/
def sincSeries (x : Rat) (n : Nat := 12) : Rat :=
  series 1 (fun k => -(x * x) / (((2 * k + 2) * (2 * k + 3) : Nat) : Rat)) n

/-- **`sin x / x`**, rounded to `places` places, for an `x` of at most a quarter turn: `1` at
`0`. -/
def sinc (x : Rat) (places : Nat := 12) : Rat := toPlaces (sincSeries (toPlaces x (places + 4))) places

/-- **`tan x / x`**, rounded to `places` places and held at `1` and above, for an `x` of at most
an eighth of a turn: `sin x / x` over `cos x`, and `1` at `0`. -/
def tanc (x : Rat) (places : Nat := 12) : Rat :=
  let y := toPlaces x (places + 4)
  max 1 (toPlaces (sincSeries y / cosSeries y) places)

/-- The tangent of half the angle `θ`, rounded to `places` places, for a `θ` of at most a quarter
turn either way. -/
def halfTan (θ : Rat) (places : Nat := 12) : Rat :=
  let x := toPlaces (θ / 2) (places + 4)
  toPlaces (sinSeries x / cosSeries x) places

/-- **The point of the unit circle whose half angle has the tangent `u`**: the unit along `x`,
turned by `Affine.turn u`. -/
def unitOf (u : Rat) : Vec := ⟨(1 - u * u) / (1 + u * u), 2 * u / (1 + u * u)⟩

/-- **The direction at the angle `θ`**: of length one exactly (`dir_normSq`), at the angle `θ`
to within the rounding of its half-angle tangent at `places` places. The angle is brought into
`[-π, π)` first, and an angle more than a quarter turn either way is the opposite of the one half a
turn nearer, so the tangent is taken of at most an eighth of a turn. -/
def dir (θ : Rat) (places : Nat := 12) : Vec :=
  if pi / 2 < reduce θ then -(unitOf (halfTan (reduce θ - pi) places))
  else if reduce θ < -(pi / 2) then -(unitOf (halfTan (reduce θ + pi) places))
  else unitOf (halfTan (reduce θ) places)

/-! ## Laws -/

/-- `unitOf u` is the unit along `x` under `Affine.turn u`. -/
theorem unitOf_eq_turn (u : Rat) : unitOf u = (Affine.turn u).apply ⟨1, 0⟩ := by
  apply Vec.ext <;> simp only [unitOf, Affine.apply, Affine.turn] <;> grind

/-- **A point of the unit circle has length one**, exactly. -/
theorem unitOf_normSq (u : Rat) : (unitOf u).normSq = 1 := by
  rw [unitOf_eq_turn, Affine.normSq_turn]
  simp only [Vec.normSq, Vec.dot]
  grind

/-- **A direction has length one**, exactly, at every angle and every count of places. -/
theorem dir_normSq (θ : Rat) (places : Nat) : (dir θ places).normSq = 1 := by
  unfold dir
  split
  · rw [Vec.normSq_neg, unitOf_normSq]
  · split
    · rw [Vec.normSq_neg, unitOf_normSq]
    · exact unitOf_normSq _

/-- A direction is not the origin. -/
theorem dir_ne_zero (θ : Rat) (places : Nat) : dir θ places ≠ Vec.zero :=
  Vec.ne_zero_of_normSq (dir_normSq θ places)

/-- The normal of a direction, a quarter turn on, has length one too. -/
theorem perp_dir_normSq (θ : Rat) (places : Nat) : (dir θ places).perp.normSq = 1 := by
  rw [Vec.normSq_perp, dir_normSq]

/-- `tan x / x` is held at `1` and above. -/
theorem one_le_tanc (x : Rat) (places : Nat) : 1 ≤ tanc x places := by
  simp only [tanc]
  grind

/-- `tan x / x` is above nothing. -/
theorem tanc_pos (x : Rat) (places : Nat) : 0 < tanc x places := by
  have h := one_le_tanc x places
  grind

-- the angle `0` points along `x`, and a quarter turn points down the screen, to `10⁻¹¹`
#guard dir 0 = ⟨1, 0⟩
#guard (dir (pi / 2)).x * 10 ^ 11 < 1 ∧ -(dir (pi / 2)).x * 10 ^ 11 < 1 ∧
  (1 - (dir (pi / 2)).y) * 10 ^ 11 < 1
-- every direction has length one, exactly
#guard (dir (pi / 2)).normSq = 1 ∧ (dir 1).normSq = 1 ∧ (dir 100).normSq = 1
-- half a turn points back, and a whole turn more is the same direction
#guard dir pi = ⟨-1, 0⟩ ∧ dir (2 * pi + 1 / 3) = dir (1 / 3)
-- the direction at a sixth of a half turn stands a half down, to `10⁻¹¹`
#guard ((dir (pi / 6)).y - 1 / 2) * 10 ^ 11 < 1 ∧ (1 / 2 - (dir (pi / 6)).y) * 10 ^ 11 < 1
-- `sin x / x` at a quarter turn is `2 / π`, and `tan x / x` at an eighth of a turn is `4 / π`
#guard (sinc (pi / 2) - 2 / pi) * 10 ^ 11 < 1 ∧ (2 / pi - sinc (pi / 2)) * 10 ^ 11 < 1
#guard (tanc (pi / 4) - 4 / pi) * 10 ^ 11 < 1 ∧ (4 / pi - tanc (pi / 4)) * 10 ^ 11 < 1
#guard sinc 0 = 1 ∧ tanc 0 = 1

end Angle

end Whatwg.Svg.Value
