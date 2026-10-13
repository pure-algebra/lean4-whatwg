import Whatwg.Svg.Geometry.Tube.Motion
import Whatwg.Svg.Geometry.Easing

/-!
# Whatwg.Svg.Geometry.Tube.Moments

Owner: the moments at which a film samples a bend (slice S25 of `docs/SVG-PACKAGE-PLAN.md`;
ruling SV-136; lean4-effect4's ask W38). Between two samples a browser moves each number of a path on a
straight line, so a point that moves on a curve cuts a chord off it. lean4-effect4's research note
(`docs/research/2026-10-13-tube-language/algorithms.md` of that repository, G6) gives the rule for a point
that turns through `θ` at the radius `r` in `n` steps: its chords stand off the arc by the sagitta
`r (1 - cos (θ / 2n))`, which stays within `ε` where `n ≥ θ / (2 arccos (1 - ε / r))`, with `ε` a tenth of
a pixel.

**In rationals, with no root** (`fewest`). Since `1 - cos x ≤ x² / 2`, the sagitta is at most
`r θ² / 8 n²`, so `θ² r ≤ 8 ε n²` keeps it within `ε`; and since `arccos (1 - δ) ≥ √(2δ)`, that `n` is
G6's or more, by at most one step for an `ε` well below `r`. `fewest need ε` is the least `n ≥ 1` with
`need ≤ 8 ε n²`: it holds (`fewest_holds`), and one step fewer does not (`fewest_least`). The two facts of
real numbers above are standard and are not proved in the kit.

**The need of a bend** (`Bend.need`, `Bend.velocity`). A point of a centre line is its start and the integral
of its direction along the pieces before it. A mix moves the start on a straight line, and moves every
piece's length and the heading at every place of it linearly in the share, at a rate no more than the
greatest change of heading at an end of a piece, `θ` (`Bend.turn`), since the heading inside a piece is a
mean of its ends'. So a point's speed in the share is at most `θ L + ΔL + |Δstart|`, and its second
derivative at most `θ² L + 2 θ ΔL`: `L` the longer length, `ΔL` the change of length summed over the
pieces (`Bend.stretch`), `|Δstart|` the start's move (`Bend.shift`). An outline's edge stands a half width
`h` off the centre line along its normal: it adds `θ h` and the change of `h` (`widen`) to the speed, and
`θ² h` and `2 θ widen` to the second derivative.

**The moments** (`Bend.momentsOf`). A browser reads a film's samples on a straight line in time, and the
mix moves through its share at the eased progress, which is not straight in time: a stops easing has a
corner at each stop, and a bend through a pose turns back at the pose. Between two samples `t₀ < t₁` the
straight reading of exact samples stands off the exact mix by at most `need (s₁ - s₀)² / 8` (the chord of
the path in the share) and `velocity` times the share's greatest distance from the straight line between
its ends at the whole moments between (the lag in time): `Bend.bound`, with the share read at the exact
eased progress (`Bend.shareAt`, `transitionExact`). From each sample the next is the farthest whole moment
that keeps the bound within `ε` (`Bend.greedy`), and a pose's two mixes are sampled apart, the last whole
moment before the turn and the first after it both samples. The writer places the moments by `keyTimes`.
These are greedy moments, not the fewest: the bound is an upper bound.

**What a written film keeps.** The written samples are the kit's reading, which rounds the eased progress
down to a thousandth, so each sample stands off the exact mix by up to `velocity / 1000` (twice that inside
a pose, whose halves read twice the progress). The straight reading of the written samples therefore stands
within `ε` and that rounding of the exact mix.

**The check** (`chordGap`): the greatest squared distance between the straight reading of samples and
the truth, at every whole moment between two samples. The batteries evaluate it on real bends, the
samples the kit's reading at the moments and the truth the exact mix (`Bend.exactAt`): within `ε²` at the
moments `Bend.momentsOf` gives, and beyond it at evenly spaced moments, the red control. A cubic's points
stand no farther from another cubic's than its control points do, so control points suffice.

What this module does not claim: the laws of real numbers behind the two bounds; that the handles of the
drawn cubics, which follow the turn of a piece, keep them; that the greedy's moments are the fewest that
keep the chords within `ε`; that the share between two whole moments keeps the bound checked at them.
-/

namespace Whatwg.Svg.Value

namespace Tube

open Whatwg.Svg.Scene (Easing Transition)

/-! ## The fewest steps -/

/-- **The fewest steps** `n ≥ 1` with `need ≤ 8 ε n²`. -/
def fewest (need ε : Rat) : Nat :=
  let m := (need / (8 * ε)).ceil.toNat
  let s := Nat.sqrt m
  max 1 (if m ≤ s * s then s else s + 1)

/-- The square of the fewest steps is at least the whole number above the quotient. -/
theorem fewest_sq (need ε : Rat) :
    (need / (8 * ε)).ceil.toNat ≤ fewest need ε * fewest need ε := by
  unfold fewest
  dsimp only
  generalize (need / (8 * ε)).ceil.toNat = m
  have h1 := Nat.lt_succ_sqrt m
  split
  · rename_i h
    have hs : Nat.sqrt m ≤ max 1 (Nat.sqrt m) := Nat.le_max_right _ _
    exact Nat.le_trans h (Nat.mul_le_mul hs hs)
  · have hs : Nat.sqrt m + 1 ≤ max 1 (Nat.sqrt m + 1) := Nat.le_max_right _ _
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul hs hs))

/-- **The fewest steps keep the bound**: `need ≤ 8 ε n²`. -/
theorem fewest_holds (need ε : Rat) (hε : 0 < ε) :
    need ≤ 8 * ε * ((fewest need ε : Nat) : Rat) * ((fewest need ε : Nat) : Rat) := by
  have h8 : 0 < 8 * ε := by grind
  have hq : need / (8 * ε) ≤ (((need / (8 * ε)).ceil.toNat : Nat) : Rat) := by
    have h1 := Rat.le_ceil (x := need / (8 * ε))
    have h2 : ((need / (8 * ε)).ceil : Rat) ≤ (((need / (8 * ε)).ceil.toNat : Int) : Rat) :=
      Rat.intCast_le_intCast.mpr (Int.self_le_toNat _)
    rw [Rat.intCast_natCast] at h2
    exact Rat.le_trans h1 h2
  have hm : (((need / (8 * ε)).ceil.toNat : Nat) : Rat) ≤
      ((fewest need ε : Nat) : Rat) * ((fewest need ε : Nat) : Rat) := by
    rw [← Rat.natCast_mul]
    exact Rat.natCast_le_natCast.mpr (fewest_sq need ε)
  have hle : need / (8 * ε) ≤ ((fewest need ε : Nat) : Rat) * ((fewest need ε : Nat) : Rat) :=
    Rat.le_trans hq hm
  have h2 := Rat.mul_le_mul_of_nonneg_left hle (Rat.le_of_lt h8)
  have e : 8 * ε * (need / (8 * ε)) = need := by grind
  rw [e, ← Rat.mul_assoc] at h2
  exact h2

/-- **One step fewer does not keep the bound**: where the fewest steps are more than one, the need is
more than `8 ε (n - 1)²`. -/
theorem fewest_least (need ε : Rat) (hε : 0 < ε) (h : 1 < fewest need ε) :
    8 * ε * (((fewest need ε - 1 : Nat) : Rat) * ((fewest need ε - 1 : Nat) : Rat)) < need := by
  have h8 : 0 < 8 * ε := by grind
  -- the square of one step fewer is below the whole number above the quotient
  have hsq : (fewest need ε - 1) * (fewest need ε - 1) < (need / (8 * ε)).ceil.toNat := by
    unfold fewest at h ⊢
    dsimp only at h ⊢
    generalize (need / (8 * ε)).ceil.toNat = m at h ⊢
    have h0 := Nat.sqrt_le m
    have h1 := Nat.lt_succ_sqrt m
    by_cases hm : m ≤ Nat.sqrt m * Nat.sqrt m
    · rw [if_pos hm] at h ⊢
      have e : m = Nat.sqrt m * Nat.sqrt m := Nat.le_antisymm hm h0
      have hs : max 1 (Nat.sqrt m) = Nat.sqrt m := by omega
      rw [hs]
      rw [hs] at h
      have hlt : Nat.sqrt m - 1 < Nat.sqrt m := by omega
      have := Nat.mul_lt_mul_of_lt_of_le hlt (Nat.le_of_lt hlt) (by omega)
      omega
    · rw [if_neg hm] at h ⊢
      have hs : max 1 (Nat.sqrt m + 1) = Nat.sqrt m + 1 := by omega
      rw [hs, Nat.add_sub_cancel]
      omega
  -- the whole number above the quotient is below the quotient and one
  have hc : 0 < (need / (8 * ε)).ceil := by
    have : (((fewest need ε - 1) * (fewest need ε - 1) : Nat) : Int) <
        (((need / (8 * ε)).ceil.toNat : Nat) : Int) := Int.ofNat_lt.mpr hsq
    have h0 : (0 : Int) ≤ (((fewest need ε - 1) * (fewest need ε - 1) : Nat) : Int) := Int.natCast_nonneg _
    rw [Int.toNat_of_nonneg (by omega)] at this
    omega
  have hcast : ((((need / (8 * ε)).ceil.toNat : Nat) : Int) : Rat) = ((need / (8 * ε)).ceil : Rat) := by
    rw [Int.toNat_of_nonneg (Int.le_of_lt hc)]
  -- so the square of one step fewer is below the quotient
  have hq : (((fewest need ε - 1) * (fewest need ε - 1) : Nat) : Rat) < need / (8 * ε) := by
    have hlt : (((fewest need ε - 1) * (fewest need ε - 1) : Nat) : Int) <
        (need / (8 * ε)).ceil := by
      have := Int.ofNat_lt.mpr hsq
      rw [Int.toNat_of_nonneg (Int.le_of_lt hc)] at this
      exact this
    have hlt' : (((fewest need ε - 1) * (fewest need ε - 1) : Nat) : Int) + 1 ≤ (need / (8 * ε)).ceil := hlt
    have hceil := Rat.ceil_lt (x := need / (8 * ε))
    have hi : ((((fewest need ε - 1) * (fewest need ε - 1) : Nat) : Int) : Rat) + 1 ≤
        ((need / (8 * ε)).ceil : Rat) := by
      have := Rat.intCast_le_intCast.mpr hlt'
      rw [Rat.intCast_add] at this
      exact this
    rw [Rat.intCast_natCast] at hi
    grind
  rw [← Rat.natCast_mul]
  have h2 := Rat.mul_lt_mul_of_pos_left hq h8
  have e : 8 * ε * (need / (8 * ε)) = need := by grind
  rw [e] at h2
  exact h2

/-! ## The need of a bend -/

/-- The headings at the ends of pieces drawn from the heading `h`: at the start and after each piece. -/
def headings (h : Rat) : List Piece → List Rat
  | [] => [h]
  | q :: rest => h :: headings (h + q.turn) rest

/-- The size of a number. -/
def size (x : Rat) : Rat := max x (-x)

/-- **The turn of a bend**: the greatest change of heading at an end of a piece, from one tube to the
other, their pieces padded to one count. -/
def Bend.turn (a b : Tube) : Rat :=
  let n := max a.pieces.length b.pieces.length
  ((headings a.heading (pad n a.pieces)).zip (headings b.heading (pad n b.pieces))).foldl
    (fun m hh => max m (size (hh.2 - hh.1))) 0

/-- **The change of length of a bend**, summed over its pieces. -/
def Bend.stretch (a b : Tube) : Rat :=
  let n := max a.pieces.length b.pieces.length
  ((pad n a.pieces).zip (pad n b.pieces)).foldl (fun s pq => s + size (pq.2.len - pq.1.len)) 0

/-- **How far a bend moves its start**, at most: the start moves on a straight line, by no more than the
sum of the sizes of its two steps. -/
def Bend.shift (a b : Tube) : Rat := size (b.start.x - a.start.x) + size (b.start.y - a.start.y)

/-- **What a moving point of a bend needs**: `θ² (L + extra) + 2 θ (ΔL + widen)`, with `extra` the half
width of an outline's edge and `widen` how much that half width changes over the bend. -/
def Bend.need (a b : Tube) (extra : Rat := 0) (widen : Rat := 0) : Rat :=
  let θ := Bend.turn a b
  θ * θ * (max a.length b.length + extra) + 2 * θ * (Bend.stretch a b + widen)

/-- **How fast a moving point of a bend goes**, at most, per unit of share: `θ (L + extra) + ΔL + widen`
and the start's own move (`Bend.shift`). -/
def Bend.velocity (a b : Tube) (extra : Rat := 0) (widen : Rat := 0) : Rat :=
  Bend.turn a b * (max a.length b.length + extra) + Bend.stretch a b + widen + Bend.shift a b

/-- **An easing at the exact share `p` of its progress**, as a share of its change, with no rounding: a
cubic's polynomial (`Easing.cubicExact`), and the straight line between two stops. -/
def easingExact : Easing → Rat → Rat
  | .cubic y1 y2, p => Easing.cubicExact y1 y2 p
  | .stops vs, p =>
    let k := vs.length - 1
    let last : Rat := ((vs.getLast?.getD 0 : Int) : Rat) / 1000
    if k = 0 then last
    else
      let x := max 0 (min 1 p) * (k : Rat)
      let i := x.floor.toNat
      let a : Rat := ((vs.getD i (vs.getLast?.getD 0) : Int) : Rat) / 1000
      let b : Rat := ((vs.getD (i + 1) (vs.getLast?.getD 0) : Int) : Rat) / 1000
      a + (b - a) * (x - (i : Rat))

/-- **A transition's eased progress at the moment `t`, exactly**: as `Transition.at` reads it, its share of
the duration not rounded and the easing not rounded down to a thousandth. -/
def transitionExact (tr : Transition) (t : Nat) : Rat :=
  if tr.delay + tr.duration ≤ t then easingExact tr.ease 1
  else if t ≤ tr.delay then easingExact tr.ease 0
  else easingExact tr.ease (((t - tr.delay : Nat) : Rat) / (tr.duration : Rat))

/-- **The share of a bend at the moment `t`**, exactly, and which half of a pose it is in: the mix's share
at the transition's exact eased progress, held between nothing and the whole; through a pose, the first
half's share up to the middle of the easing and the second's after. `Change.at` reads the same share with
the eased progress rounded down to a thousandth. -/
def Bend.shareAt (via : Bool) (timing : Transition) (t : Nat) : Nat × Rat :=
  let e := transitionExact timing t
  if !via then (0, Piece.clampShare e)
  else if e ≤ 1 / 2 then (0, Piece.clampShare (2 * e))
  else (1, Piece.clampShare (2 * e - 1))

/-- **A bend at the moment `t`, exactly**: its mix at the exact share. -/
def Bend.exactAt (a b : Tube) (via : Option Tube) (timing : Transition) (t : Nat) : Tube :=
  match via with
  | none => a.mix b (Bend.shareAt false timing t).2
  | some v =>
    let hs := Bend.shareAt true timing t
    if hs.1 = 0 then a.mix v hs.2 else v.mix b hs.2

/-- **A bound of the straight reading between the moments `t₀ < t₁` of one mix**: the chord of the path,
`need (s₁ - s₀)² / 8`, and the lag of the share behind a straight line, `velocity` times its greatest
distance from the line between its two ends at the moments between. -/
def Bend.bound (need vel : Rat) (sh : Nat → Rat) (t₀ t₁ : Nat) : Rat :=
  let s₀ := sh t₀
  let s₁ := sh t₁
  let dev := (List.range (t₁ - t₀ - 1)).foldl (fun m i =>
    let t := t₀ + i + 1
    max m (size (sh t - lerp s₀ s₁ (((t - t₀ : Nat) : Rat) / ((t₁ - t₀ : Nat) : Rat))))) 0
  need * (s₁ - s₀) * (s₁ - s₀) / 8 + vel * dev

/-- A number rounded up to a thousandth, so a bound stays a bound and its arithmetic stays short. -/
def upThousandth (x : Rat) : Rat := ((1000 * x).ceil : Rat) / 1000

/-- The farthest moment after `t₀`, up to `tE`, whose interval from `t₀` keeps the bound within `ε`,
looked for moment by moment until the bound first fails, and at least the next moment. -/
def Bend.reachFrom (need vel ε : Rat) (sh : Nat → Rat) (t₀ tE : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | fuel + 1, t₁, best =>
    if tE < t₁ then best
    else if Bend.bound need vel sh t₀ t₁ ≤ ε then Bend.reachFrom need vel ε sh t₀ tE fuel (t₁ + 1) t₁
    else best

/-- The farthest moment after `t₀` that keeps the bound, and at least the next. -/
def Bend.reach (need vel ε : Rat) (sh : Nat → Rat) (t₀ tE : Nat) : Nat :=
  Bend.reachFrom need vel ε sh t₀ tE (tE - t₀) (t₀ + 1) (t₀ + 1)

/-- **The moments of one mix from `t₀` to `tE`**, each the farthest that keeps the bound from the one
before it: `fuel` steps at most, one moment each at least. -/
def Bend.greedy (need vel ε : Rat) (sh : Nat → Rat) (tE : Nat) : Nat → Nat → List Nat
  | 0, t₀ => [t₀]
  | fuel + 1, t₀ =>
    if tE ≤ t₀ then [t₀]
    else t₀ :: Bend.greedy need vel ε sh tE fuel (min tE (Bend.reach (upThousandth need) (upThousandth vel) ε sh t₀ tE))

/-- **The moments at which a film samples a change**, within the span of its transition: for a bend, the
greedy's, whose bound keeps the straight reading of exact samples within `ε` of the mix, a pose's two mixes
apart, so the whole moments on each side of its turn are samples; for any other change, the two ends.
`extra` is the half width of an outline and `widen` its change over the bend. -/
def Bend.momentsOf (c : Change) (timing : Transition) (ε : Rat) (extra : Rat := 0) (widen : Rat := 0) :
    List Nat :=
  let t₀ := timing.delay
  let tE := timing.delay + timing.duration
  match c with
  | .bend a b none =>
    Bend.greedy (Bend.need a b extra widen) (Bend.velocity a b extra widen) ε (fun t => (Bend.shareAt false timing t).2)
      tE (tE - t₀ + 1) t₀
  | .bend a b (some v) =>
    let sh := fun t => (Bend.shareAt true timing t).2
    let first := ((List.range (tE - t₀ + 1)).map (· + t₀)).find? fun t => (Bend.shareAt true timing t).1 == 1
    match first with
    | none =>
      Bend.greedy (Bend.need a v extra widen) (Bend.velocity a v extra widen) ε sh tE (tE - t₀ + 1) t₀
    | some tm =>
      (if t₀ + 1 ≤ tm then
        Bend.greedy (Bend.need a v extra widen) (Bend.velocity a v extra widen) ε sh (tm - 1) (tm - t₀) t₀
       else []) ++
      Bend.greedy (Bend.need v b extra widen) (Bend.velocity v b extra widen) ε sh tE (tE - tm + 1) tm
  | _ => [t₀, tE]

/-! ## The check -/

/-- The squared distance between two lists of points, point by point: the greatest. -/
def gapOf (ps qs : List Vec) : Rat :=
  (ps.zip qs).foldl (fun m pq => max m (pq.2 - pq.1).normSq) 0

/-- **The greatest squared distance between the straight reading of samples and the truth**, at every
whole moment between two samples: `written` gives the points a writer samples at a moment, `truth` the
points the reading should show there. -/
def chordGap (written truth : Nat → List Vec) (ts : List Nat) : Rat :=
  (ts.zip ts.tail).foldl (fun m ab =>
    let p₀ := written ab.1
    let p₁ := written ab.2
    (List.range (ab.2 - ab.1 + 1)).foldl (fun m' i =>
      let t := ab.1 + i
      let r : Rat := ((t - ab.1 : Nat) : Rat) / ((ab.2 - ab.1 : Nat) : Rat)
      max m' (gapOf ((p₀.zip p₁).map fun pq => pq.1.lerp pq.2 r) (truth t))) m) 0

/-- The control points of a list of cubics, in order. -/
def controls (cs : List Cubic) : List Vec := cs.flatMap fun c => [c.p0, c.p1, c.p2, c.p3]

end Tube

end Whatwg.Svg.Value
