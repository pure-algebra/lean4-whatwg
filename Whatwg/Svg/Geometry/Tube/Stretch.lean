import Whatwg.Svg.Geometry.Tube.Body

/-!
# Whatwg.Svg.Geometry.Tube.Stretch

Owner: a stretch of a body whose width changes along it (slice S23 of `docs/SVG-PACKAGE-PLAN.md`;
ruling SV-120): a swell round a unit carried, a sleeve, a vessel between two pipes. The kit follows
lean4-effect4's `stretchWidth`, `stations` and `patchCubics` of `tools/Tools/View/Tube/Outline.lean`
at its commit `fb74420d0`, in exact numbers.

**The width** (`Stretch.width`): `top` along the middle, eased by the smoothstep `u² (3 - 2 u)`
over `rise` at each end, from `start` at the start and to `finish` at the end. The smoothstep has
no slope at either end of its easing, so the width changes with no corner. A swell is a top whose
rise is half the stretch; a sleeve, a top with a short rise; a vessel between pipes, a long top
whose ends ease to the pipes' widths.

**Where it is sampled** (`Stretch.stations`): `ramp + 1` points over each easing, and one at most
every `gap` along the middle; a stretch that is all easing, `2 ramp + 1` points evenly; one with no
easing, `even + 1` points evenly. The places depend on the stretch's length and rise alone, so its
outline has the same count of segments at every moment of a change that keeps them
(`length_stretch`), and a browser carries its path from one moment to the next.

**The outline** (`Tube.stretch`): each side is the curve through its points of
`Whatwg/Svg/Geometry/Anchor.lean` (`Anchor.through`), whose first and last handles lie along the
tube's direction there, so a side leaves the body's edge on its tangent; the two ends are cut
straight across, inside the body. A place before the tube's start or past its end stands at that
end, as wide as the stretch's end there, so a swell that runs off a tube is cut on the tube's edge.
This is the `Stroke.side` of `Whatwg/Svg/Geometry/Stroke.lean` at points of the tube, with ends
that keep the tangent, which `Stroke.outline` does not.

The laws: the outline is closed (`closed_stretch`), a tube that starts at a moved point has the
moved stretch (`stretch_move`), and its count of segments reads the stretch's length and rise
alone. `Stretch.inset` is the interior for the look of lean4-effect4's docs, every width less two
lines.

What this module does not claim: that a side has no kink where two of its points stand at one
place, as they do past a tube's end; that the outline does not cross itself.
-/

namespace Whatwg.Svg.Value

namespace Tube

/-- **The smoothstep** `u² (3 - 2 u)`, with `u` held between nothing and one: from nothing to one,
with no slope at either end. -/
def smoothstep (u : Rat) : Rat :=
  let v := max 0 (min 1 u)
  v * v * (3 - 2 * v)

/-- **A stretch**: how long it is along its tube, its width at its start, along its middle and at
its end, and the length of each easing. -/
structure Stretch where
  len : Rat
  start : Rat
  top : Rat
  finish : Rat
  rise : Rat
  deriving DecidableEq, Repr, Inhabited

namespace Stretch

/-- **The width `u` along a stretch**: `top` along its middle, eased by the smoothstep over `rise`
from `start` at its start and to `finish` at its end. With no easing it is `top` throughout. -/
def width (s : Stretch) (u : Rat) : Rat :=
  if s.rise ≤ 0 then s.top
  else if u < s.rise ∧ 2 * u ≤ s.len then s.top - (s.top - s.start) * (1 - smoothstep (u / s.rise))
  else if s.len - u < s.rise then s.top - (s.top - s.finish) * (1 - smoothstep ((s.len - u) / s.rise))
  else s.top

/-- **Where a stretch is sampled**, as lengths along it: `ramp + 1` points over each easing and
one at most every `gap` along the middle; a stretch that is all easing, `2 ramp + 1` points evenly;
one with no easing, `even + 1` points evenly. -/
def stations (s : Stretch) (ramp : Nat := 8) (gap : Rat := 8) (even : Nat := 12) : List Rat :=
  if s.rise ≤ 0 then (List.range (even + 1)).map fun (i : Nat) => (i : Rat) * s.len / even
  else if s.len ≤ 2 * s.rise then
    (List.range (2 * ramp + 1)).map fun (i : Nat) => (i : Rat) * s.len / ((2 * ramp : Nat) : Rat)
  else
    let mid := s.len - 2 * s.rise
    let n := (mid / gap).floor.toNat
    (List.range (ramp + 1)).map (fun (i : Nat) => (i : Rat) * s.rise / ramp) ++
      (List.range n).map (fun (j : Nat) => s.rise + ((j + 1 : Nat) : Rat) * mid / ((n + 1 : Nat) : Rat)) ++
      (List.range (ramp + 1)).map (fun (i : Nat) => s.len - s.rise + (i : Rat) * s.rise / ramp)

/-- **The stretch inset by a line** on each side: the interior that a casing of `line` draws. -/
def inset (s : Stretch) (line : Rat) : Stretch :=
  { s with start := s.start - 2 * line, top := s.top - 2 * line, finish := s.finish - 2 * line }

end Stretch

/-- **The frame of a stretch `u` along it**, the stretch starting `at` along the tube: the point and
the direction of the tube there and the width; a place past either end of the tube stands at that
end, as wide as the stretch's end there. -/
def stretchFrame (t : Tube) (at_ : Rat) (s : Stretch) (places : Nat) (u : Rat) : Vec × Vec × Rat :=
  let f := t.frameAt (max 0 (min t.length (at_ + u))) places
  (f.1, Angle.dir f.2 places,
    if at_ + u < 0 then s.start else if t.length < at_ + u then s.finish else s.width u)

/-- The left side's points of the frames: each point moved half its width against the normal. -/
def leftsOf (fs : List (Vec × Vec × Rat)) : List Vec :=
  fs.map fun f => f.1 - Vec.scale (f.2.2 / 2) f.2.1.perp

/-- The right side's points of the frames: each point moved half its width along the normal. -/
def rightsOf (fs : List (Vec × Vec × Rat)) : List Vec :=
  fs.map fun f => f.1 + Vec.scale (f.2.2 / 2) f.2.1.perp

/-- The outline of a stretch from its frames: the left side through its points, cut across at the
end, the right side back, and cut across at the start, as one loop of anchors. -/
def stretchOf (fs : List (Vec × Vec × Rat)) (rootPlaces : Nat) : List Cubic :=
  match fs.head?, fs.getLast? with
  | some f0, some fn =>
    let l0 := f0.1 - Vec.scale (f0.2.2 / 2) f0.2.1.perp
    let r0 := f0.1 + Vec.scale (f0.2.2 / 2) f0.2.1.perp
    let ln := fn.1 - Vec.scale (fn.2.2 / 2) fn.2.1.perp
    let rn := fn.1 + Vec.scale (fn.2.2 / 2) fn.2.1.perp
    let left := setBack (Vec.scale (1 / 3) (l0 - r0))
      (setAhead (Vec.scale (1 / 3) (rn - ln)) (Anchor.through (leftsOf fs) f0.2.1 fn.2.1 rootPlaces))
    let right := setBack (Vec.scale (1 / 3) (r0 - l0))
      (setAhead (Vec.scale (1 / 3) (ln - rn)) (Anchor.through (rightsOf fs) f0.2.1 fn.2.1 rootPlaces))
    Anchor.loop (left ++ right.reverse.map Anchor.flip)
  | _, _ => []

/-- **The outline of a stretch** of the tube from `at` along it: its width `s.width` and its sides
through the places of `s.stations`, cut straight across at both ends, as one closed loop. Each side
leaves its first point and reaches its last along the tube. -/
def stretch (t : Tube) (at_ : Rat) (s : Stretch) (places : Nat := 12) (rootPlaces : Nat := 9)
    (ramp : Nat := 8) (gap : Rat := 8) (even : Nat := 12) : List Cubic :=
  stretchOf ((s.stations ramp gap even).map (stretchFrame t at_ s places)) rootPlaces

/-! ## Laws -/

/-- **The outline of a stretch is closed.** -/
theorem closed_stretch (t : Tube) (at_ : Rat) (s : Stretch) (places rootPlaces ramp : Nat)
    (gap : Rat) (even : Nat) : Cubic.Closed (t.stretch at_ s places rootPlaces ramp gap even) = true := by
  unfold stretch stretchOf
  split
  · exact Anchor.closed_loop _
  · rfl

/-- The frame of pieces drawn from a moved point is the frame, moved. -/
theorem frameFrom_move (places : Nat) (v : Vec) : ∀ (at_ : Vec) (h s : Rat) (ps : List Piece),
    frameFrom places (at_ + v) h s ps = ((frameFrom places at_ h s ps).1 + v, (frameFrom places at_ h s ps).2)
  | _, _, _, [] => rfl
  | at_, h, s, q :: rest => by
    simp only [frameFrom]
    split
    · rfl
    · split
      · rw [Piece.finish_move]
      · rw [Piece.finish_move, frameFrom_move places v _ _ _ rest]

/-- **The frame at a length of a tube that starts at a moved point is the frame, moved.** -/
theorem frameAt_move (t : Tube) (v : Vec) (s : Rat) (places : Nat) :
    ({ t with start := t.start + v } : Tube).frameAt s places =
      ((t.frameAt s places).1 + v, (t.frameAt s places).2) :=
  frameFrom_move places v _ _ _ _

/-- The left side's points of moved frames are the points, moved. -/
theorem leftsOf_move (v : Vec) (fs : List (Vec × Vec × Rat)) :
    leftsOf (fs.map fun f => (f.1 + v, f.2)) = (leftsOf fs).map (· + v) := by
  simp only [leftsOf, List.map_map]
  apply List.map_congr_left
  intro f _
  apply Vec.ext <;> simp only [Function.comp, Vec.sub_def, Vec.add_def] <;> grind

/-- The right side's points of moved frames are the points, moved. -/
theorem rightsOf_move (v : Vec) (fs : List (Vec × Vec × Rat)) :
    rightsOf (fs.map fun f => (f.1 + v, f.2)) = (rightsOf fs).map (· + v) := by
  simp only [rightsOf, List.map_map]
  apply List.map_congr_left
  intro f _
  apply Vec.ext <;> simp only [Function.comp, Vec.add_def] <;> grind

/-- The outline of moved frames is the outline, moved. -/
theorem stretchOf_move (v : Vec) (fs : List (Vec × Vec × Rat)) (rootPlaces : Nat) :
    stretchOf (fs.map fun f => (f.1 + v, f.2)) rootPlaces = (stretchOf fs rootPlaces).map (Cubic.move v) := by
  unfold stretchOf
  rw [List.head?_map, List.getLast?_map]
  cases h0 : fs.head? with
  | none => rfl
  | some f0 =>
    cases hn : fs.getLast? with
    | none => rfl
    | some fn =>
      simp only [Option.map_some]
      rw [leftsOf_move, rightsOf_move, Anchor.through_move, Anchor.through_move,
        setAhead_move, setAhead_move, setBack_move, setBack_move, ← Anchor.loop_move]
      congr 1
      have e1 : ∀ (a b : Vec), (a + v) - (b + v) = a - b := fun a b => by
        apply Vec.ext <;> simp only [Vec.add_def, Vec.sub_def] <;> grind
      have e2 : ∀ (p : Vec) (k : Rat) (n : Vec), p + v - Vec.scale k n = p - Vec.scale k n + v := fun p k n => by
        apply Vec.ext <;> simp only [Vec.add_def, Vec.sub_def, Vec.scale] <;> grind
      have e3 : ∀ (p : Vec) (k : Rat) (n : Vec), p + v + Vec.scale k n = p + Vec.scale k n + v := fun p k n =>
        Vec.add_right_comm _ _ _
      simp only [e2, e3, e1, List.map_append, List.map_reverse, List.map_map]
      congr 2

/-- **A tube that starts at a moved point has the moved stretch.** -/
theorem stretch_move (t : Tube) (v : Vec) (at_ : Rat) (s : Stretch) (places rootPlaces ramp : Nat)
    (gap : Rat) (even : Nat) :
    ({ t with start := t.start + v } : Tube).stretch at_ s places rootPlaces ramp gap even =
      (t.stretch at_ s places rootPlaces ramp gap even).map (Cubic.move v) := by
  unfold stretch
  have hf : (s.stations ramp gap even).map (stretchFrame { t with start := t.start + v } at_ s places) =
      ((s.stations ramp gap even).map (stretchFrame t at_ s places)).map fun f => (f.1 + v, f.2) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro u _
    simp only [stretchFrame, Function.comp, frameAt_move]
    rfl
  rw [hf, stretchOf_move]

/-- **The outline of a stretch is two segments for each of its places**, whatever its tube and its
widths: its count reads its length and its rise alone. -/
theorem length_stretch (t : Tube) (at_ : Rat) (s : Stretch) (places rootPlaces ramp : Nat)
    (gap : Rat) (even : Nat) (h : s.stations ramp gap even ≠ []) :
    (t.stretch at_ s places rootPlaces ramp gap even).length = 2 * (s.stations ramp gap even).length := by
  unfold stretch stretchOf
  obtain ⟨u, us, hu⟩ := List.exists_cons_of_ne_nil h
  rw [hu, List.head?_map, List.getLast?_map]
  simp only [List.head?_cons, Option.map_some]
  rw [List.getLast?_cons]
  simp only [Option.map_some, length_loop, List.length_append, List.length_map, List.length_reverse]
  have hb : ∀ (v : Vec) (l : List Anchor), (setBack v l).length = l.length := by
    intro v l
    cases l <;> rfl
  have ha : ∀ (v : Vec) (l : List Anchor), (setAhead v l).length = l.length := by
    intro v l
    induction l with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b rest => exact congrArg Nat.succ ih
  simp only [hb, ha, Anchor.length_through, leftsOf, rightsOf, List.length_map, List.length_cons]
  omega

end Tube

end Whatwg.Svg.Value
