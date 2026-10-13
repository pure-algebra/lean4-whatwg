import Whatwg.Svg.Geometry.Tube.Share

/-!
# Whatwg.Svg.Geometry.Tube.Rows

Owner: a film's sampled values as rows of a stream (slice S25 of `docs/SVG-PACKAGE-PLAN.md`; ruling
SV-138; lean4-effect4's ask W37). lean4-effect4's motion plan (`docs/research/2026-10-13-motion-everywhere/
README.md` of that repository, its slice M8) asks its C player to replay a film's sampled values, reading a
straight line between two samples as SMIL's linear mode does, and to check the player by a differential.

**SMIL's linear reading** (`linearAt`): values at key times, shares of a duration that begins at a
moment; after the end the last (`fill="freeze"`), and between two key times the straight line between their
values, at the share of the way from the one to the other (from memory: SVG Animations is not sealed).
Before the beginning a browser shows what is under the animation; `linearAt` holds the first value there,
which is what is under it in a film whose every step starts where the one before ended. **A stream** (`rowsOf`) is the same values, each at its
moment, the beginning and the key time's share of the duration; its straight reading (`Rows.at`) is the
line between the two rows round a moment. **The law** (`rows_at`): for a duration longer than nothing,
the straight reading of the rows at every moment is SMIL's linear reading of the values. Both are the
one reading of points along a line (`lerpAt`), and the rows are the key times carried by the map
`k ↦ begin + k · duration`, which keeps their order and the share between them (`lerpAt_affine`).

A value is a list of numbers: a scalar is one, a path's control points are each two. The rows of a
stroke's film are its reading at the moments that the writer samples (`Film.rows`), so the C player and
the SMIL writer read the same samples. The rows of two steps are joined: between the last row of one step
and the first of the next the straight reading holds one value where the film is continuous, as a frozen
animation does; a track that runs past its step's end breaks that (`Film.base` reads it at the end).

What this module does not claim: that a browser computes in exact numbers; that the samples are the
change between them, which is the question of `Whatwg/Svg/Geometry/Tube/Moments.lean`.
-/

namespace Whatwg.Svg.Value

namespace Tube

/-- Two lists of numbers mixed, number by number: `w` of the way from `u` to `v`. -/
def mixValues (u v : List Rat) (w : Rat) : List Rat := List.zipWith (fun x y => lerp x y w) u v

/-- **The straight reading of values at increasing places**, at the place `x`: the first value at and
before the first place, the last after the last, and between two places the straight line between their
values. -/
def lerpAt : List (Rat × List Rat) → Rat → List Rat
  | [], _ => []
  | [(_, v)], _ => v
  | (k₀, v₀) :: (k₁, v₁) :: rest, x =>
    if x ≤ k₀ then v₀
    else if x ≤ k₁ then mixValues v₀ v₁ ((x - k₀) / (k₁ - k₀))
    else lerpAt ((k₁, v₁) :: rest) x

/-- **SMIL's linear reading** of values at key times, of an animation that begins at `begin` and lasts
`dur`, at the moment `T`. -/
def linearAt (begin dur : Rat) (keys : List Rat) (vals : List (List Rat)) (T : Rat) : List Rat :=
  lerpAt (keys.zip vals) ((T - begin) / dur)

/-- **The rows of an animation**: each value at its moment, the beginning and its key time's share of the
duration. -/
def rowsOf (begin dur : Rat) (keys : List Rat) (vals : List (List Rat)) : List (Rat × List Rat) :=
  (keys.map fun k => begin + k * dur).zip vals

/-- **The straight reading of rows** at the moment `T`. -/
def Rows.at (rows : List (Rat × List Rat)) (T : Rat) : List Rat := lerpAt rows T

/-- Places carried by an increasing affine map `k ↦ a + k d` read the same at the carried place. -/
theorem lerpAt_affine (a d : Rat) (hd : 0 < d) : ∀ (ps : List (Rat × List Rat)) (x : Rat),
    lerpAt (ps.map fun kv => (a + kv.1 * d, kv.2)) (a + x * d) = lerpAt ps x
  | [], _ => rfl
  | [(_, _)], _ => rfl
  | (k₀, v₀) :: (k₁, v₁) :: rest, x => by
    have hle : ∀ k : Rat, (a + x * d ≤ a + k * d) ↔ (x ≤ k) := by
      intro k
      constructor
      · intro h
        have h' : x * d ≤ k * d := by grind
        exact Rat.le_of_mul_le_mul_right h' hd
      · intro h
        have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hd)
        grind
    simp only [List.map_cons, lerpAt]
    by_cases h0 : x ≤ k₀
    · rw [if_pos ((hle k₀).mpr h0), if_pos h0]
    · rw [if_neg (fun h => h0 ((hle k₀).mp h)), if_neg h0]
      by_cases h1 : x ≤ k₁
      · rw [if_pos ((hle k₁).mpr h1), if_pos h1]
        have hd0 : d ≠ 0 := Rat.ne_of_gt hd
        have e : (a + x * d - (a + k₀ * d)) / (a + k₁ * d - (a + k₀ * d)) = (x - k₀) / (k₁ - k₀) := by
          have e1 : a + x * d - (a + k₀ * d) = (x - k₀) * d := by grind
          have e2 : a + k₁ * d - (a + k₀ * d) = (k₁ - k₀) * d := by grind
          rw [e1, e2]
          by_cases hk : k₁ - k₀ = 0
          · rw [hk, Rat.zero_mul, Rat.div_def, Rat.div_def, Rat.inv_zero, Rat.mul_zero, Rat.mul_zero]
          · rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
            grind
        rw [e]
      · rw [if_neg (fun h => h1 ((hle k₁).mp h)), if_neg h1]
        have ih := lerpAt_affine a d hd ((k₁, v₁) :: rest) x
        simp only [List.map_cons] at ih
        exact ih

/-- **The law of the stream**: for a duration longer than nothing, the straight reading of an animation's
rows at every moment is SMIL's linear reading of its values. -/
theorem rows_at (begin dur : Rat) (hd : 0 < dur) (keys : List Rat) (vals : List (List Rat)) (T : Rat) :
    Rows.at (rowsOf begin dur keys vals) T = linearAt begin dur keys vals T := by
  have e : T = begin + (T - begin) / dur * dur := by
    have : dur ≠ 0 := Rat.ne_of_gt hd
    grind
  have hmap : rowsOf begin dur keys vals = (keys.zip vals).map fun kv => (begin + kv.1 * dur, kv.2) := by
    simp only [rowsOf]
    rw [List.zip_map_left]
    apply List.map_congr_left
    intro kv _
    rfl
  simp only [Rows.at, linearAt]
  rw [hmap]
  conv => lhs; rw [e]
  exact lerpAt_affine begin dur hd _ _

/-! ## A film's rows -/

section
variable {κ : Type} [BEq κ]

/-- The numbers of a stroke's reading: its width; a one and its window's start and length where it is a
dash, three noughts where it has none, so no dash reads as an empty one; and its centreline's control
points. -/
def Mark.numbers (m : Mark κ) : List Rat :=
  let w := match m.window with | some (s, l) => [1, s, l] | none => [0, 0, 0]
  m.width :: w ++ m.tube.cubics.flatMap fun c => [c.p0.x, c.p0.y, c.p1.x, c.p1.y, c.p2.x, c.p2.y, c.p3.x, c.p3.y]

/-- **The rows of a stroke in a film**, a beat of `beat` milliseconds: in each step where its key has
tracks, its reading at the moments `at_` gives for them, each at its moment in milliseconds from the
film's start. -/
def Film.rows (f : Film κ) (s : Mark κ) (beat : Nat) (at_ : List (Track κ) → List Nat) :
    List (Rat × List Rat) :=
  (List.range f.steps.length).flatMap fun i =>
    let mine := (f.steps.getD i []).filter (·.key == s.key)
    if mine.isEmpty then [] else
    (at_ mine).map fun t => (((i * 1000 + t) * beat : Nat) / 1000, (f.reading s i t).numbers)

end

end Tube

end Whatwg.Svg.Value
