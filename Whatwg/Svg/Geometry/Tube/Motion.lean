import Whatwg.Svg.Geometry.Tube.Dock
import Whatwg.Svg.Scene.Motion.Laws

/-!
# Whatwg.Svg.Geometry.Tube.Motion

Owner: the changes of a stroke, in the shape of `Whatwg/Svg/Scene/Motion.lean` (slice S23 of
`docs/SVG-PACKAGE-PLAN.md`; ruling SV-124; lean4-effect4's ask W33). The scene's changes are a
shift, a size, a part revealed, an opacity and a change of shape point by point. A stroke along a
tube needs four more, which lean4-effect4 wrote for itself (`Stroke`, `Pose` and `Track` of
`tools/Tools/View/Tube/Motion.lean` at its commit `fb74420d0`):

- **`bend`**: the tube, by the intrinsic mix of `Whatwg/Svg/Geometry/Tube.lean`, through a pose at the
  middle of the easing where one is given: a span loaded suddenly passes its rest and comes back.
  The share of a bend is held between nothing and the whole, so every moment of a bend between
  tubes that keep the bend law keeps it (`Change.at_bends`), whatever the easing, one that passes its
  end included.
- **`width`**: the stroke's width, by a straight line; **`swell`**: a width that rises from `base`
  by `peak` at the middle of the change and falls back, `base + 4 peak l (1 - l)` at the progress
  `l` that the track's transition gives, which is eased. lean4-effect4's `Event.at` reads its bump at
  the linear progress of the event's timing while the swell moves at the eased one: a caller that
  wants that gives the swell's track a linear easing.
- **`window`**: one dash, its start and its length along the stroke, through a pose where one is
  given: a unit carried along a pipe, a valve that opens to let it in and closes behind it.

A `Track` is a key, a change and the scene's `Transition`, which counts in per mille of a step and
which the strict layer reads; its reading `Track.at` is the change at the transition's eased
progress, as `Whatwg.Svg.Scene.Track.at` is. The end law is the scene's (`Track.at_done`): once
its transition is over, a track stands at its change's end, and with a proper easing at the end
itself (`Track.at_end`). A tube holds rational numbers, so this module stands in the geometry
layer, under the ordinary ceiling, and reads its timing from the strict one.

**A mark under all its tracks at once** (`under`): every track of its key applied at one moment, in
order, a later track of one kind standing over an earlier one, as in CSS. It is generic in the
thing a consumer draws, through the key it reads and the way a pose is applied, so a consumer's
own mark, with its layer, its tone and its fill, is carried as it is. `Tube.Mark` is the plain
stroke: a key, a tube, a width and a window. A mark with no track of its key is itself (`under_none`).

The writer of a mark's moments as SVG animation, for a browser that animates no CSS `d`, is
`Whatwg/Html/Node/SvgSmil.lean`.

What this module does not claim: that a mix keeps where two tubes meet; that a window stays on its
tube.
-/

namespace Whatwg.Svg.Value

namespace Tube

open Whatwg.Svg.Scene (Transition)

/-- **What a stroke's track sets at a moment**: its tube, its width, or its window. -/
inductive Pose where
  | bend (t : Tube)
  | width (w : Rat)
  | window (start len : Rat)
  deriving DecidableEq, Repr, Inhabited

/-- **A change of a stroke.** -/
inductive Change where
  /-- The tube from `a` to `b` by the intrinsic mix, through `via` at the middle of the easing. -/
  | bend (a b : Tube) (via : Option Tube)
  /-- The width from `a` to `b`. -/
  | width (a b : Rat)
  /-- A width that rises from `base` by `peak` at the middle and falls back. -/
  | swell (base peak : Rat)
  /-- One dash, its start and its length, from `a` to `b`, through `via` at the middle. -/
  | window (a b : Rat × Rat) (via : Option (Rat × Rat))
  deriving DecidableEq, Repr, Inhabited

/-- An eased progress in per mille as a share. -/
def share (e : Int) : Rat := (e : Rat) / 1000

/-- A value `s` of the way from `a` to `b`. -/
def lerp (a b s : Rat) : Rat := a + s * (b - a)

/-- **The pose of a change** at the eased progress `e` per mille. A bend's share is held between
nothing and the whole; a width and a window go past their ends where the easing does. -/
def Change.at : Change → Int → Pose
  | .bend a b none, e => .bend (a.mix b (Piece.clampShare (share e)))
  | .bend a b (some v), e =>
    if e ≤ 500 then .bend (a.mix v (Piece.clampShare (share (2 * e))))
    else .bend (v.mix b (Piece.clampShare (share (2 * e - 1000))))
  | .width a b, e => .width (lerp a b (share e))
  | .swell base peak, e =>
    .width (base + 4 * peak * Piece.clampShare (share e) * (1 - Piece.clampShare (share e)))
  | .window a b none, e => .window (lerp a.1 b.1 (share e)) (lerp a.2 b.2 (share e))
  | .window a b (some v), e =>
    if e ≤ 500 then .window (lerp a.1 v.1 (share (2 * e))) (lerp a.2 v.2 (share (2 * e)))
    else .window (lerp v.1 b.1 (share (2 * e - 1000))) (lerp v.2 b.2 (share (2 * e - 1000)))

/-- **The end of a change**: its pose at the whole progress. -/
def Change.stop (c : Change) : Pose := c.at 1000

/-- **A track**: the key of the thing it changes, the change, and its transition, in per mille of
a step. -/
structure Track (κ : Type) where
  key : κ
  change : Change
  timing : Transition := {}

/-- **A track at the moment `t`** of its step: its change at the transition's eased progress. -/
def Track.at {κ : Type} (tr : Track κ) (t : Nat) : Pose := tr.change.at (tr.timing.at t)

/-- **A thing under all its tracks at the moment `t`**: each track of its key applied in order,
through `apply`, the key read once by `keyOf`. -/
def under {α κ : Type} [BEq κ] (keyOf : α → κ) (apply : α → Pose → α) (m : α) (trs : List (Track κ))
    (t : Nat) : α :=
  trs.foldl (fun x tr => if tr.key == keyOf m then apply x (tr.at t) else x) m

/-- **The plain stroke along a tube**: a key, a tube, a width, and a window where it is a dash. -/
structure Mark (κ : Type) where
  key : κ
  tube : Tube
  width : Rat
  window : Option (Rat × Rat) := none
  deriving Repr

/-- A pose applied to a plain stroke. -/
def Mark.apply {κ : Type} (m : Mark κ) : Pose → Mark κ
  | .bend t => { m with tube := t }
  | .width w => { m with width := w }
  | .window s l => { m with window := some (s, l) }

/-- **A plain stroke under all its tracks** at the moment `t`. -/
def Mark.under {κ : Type} [BEq κ] (m : Mark κ) (trs : List (Track κ)) (t : Nat) : Mark κ :=
  Tube.under Mark.key Mark.apply m trs t

/-! ## Laws -/

/-- **The end law**: once its transition is over, a track stands at its change's end of its
easing. -/
theorem Track.at_done {κ : Type} (tr : Track κ) (t : Nat) (h : tr.timing.delay + tr.timing.duration ≤ t) :
    tr.at t = tr.change.at (tr.timing.ease.at 1000) := by
  unfold Track.at
  rw [Whatwg.Svg.Scene.Transition.at_done tr.timing t h]

/-- **With a proper easing, a track that is over stands at its change's end.** -/
theorem Track.at_end {κ : Type} (tr : Track κ) (t : Nat) (h : tr.timing.delay + tr.timing.duration ≤ t)
    (hp : tr.timing.ease.Proper) : tr.at t = tr.change.stop := by
  rw [Track.at_done tr t h, hp.2]
  rfl

/-- A share of the eased progress, held, is between nothing and the whole. -/
theorem clampShare_bounds (s : Rat) : 0 ≤ Piece.clampShare s ∧ Piece.clampShare s ≤ 1 :=
  ⟨Piece.clampShare_nonneg s, Piece.clampShare_le_one s⟩

/-- **Every moment of a bend keeps the bend law**, whatever the easing: its tubes, and the pose
it passes through, keep it. -/
theorem Change.at_bends {r : Rat} {a b : Tube} {via : Option Tube} (ha : a.Bends r) (hb : b.Bends r)
    (hv : ∀ v, via = some v → v.Bends r) (e : Int) :
    ∀ t, (Change.bend a b via).at e = .bend t → t.Bends r := by
  intro t h
  cases via with
  | none =>
    simp only [Change.at, Pose.bend.injEq] at h
    rw [← h]
    exact mix_bends (clampShare_bounds _).1 (clampShare_bounds _).2 ha hb
  | some v =>
    have hv' := hv v rfl
    simp only [Change.at] at h
    split at h
    · simp only [Pose.bend.injEq] at h
      rw [← h]
      exact mix_bends (clampShare_bounds _).1 (clampShare_bounds _).2 ha hv'
    · simp only [Pose.bend.injEq] at h
      rw [← h]
      exact mix_bends (clampShare_bounds _).1 (clampShare_bounds _).2 hv' hb

/-- **A bend ends at its second tube**, its pieces padded. -/
theorem Change.bend_stop (a b : Tube) :
    (Change.bend a b none).stop = .bend { b with pieces := pad (max a.pieces.length b.pieces.length) b.pieces } := by
  have h : Piece.clampShare (share 1000) = 1 := by
    simp only [Piece.clampShare, share]
    grind
  simp only [Change.stop, Change.at, h, mix_one]

/-- **A width ends at its second width.** -/
theorem Change.width_stop (a b : Rat) : (Change.width a b).stop = .width b := by
  simp only [Change.stop, Change.at, lerp, share, Pose.width.injEq]
  grind

/-- **A swell falls back to its base** at the end of its change. -/
theorem Change.swell_stop (base peak : Rat) : (Change.swell base peak).stop = .width base := by
  have h : Piece.clampShare (share 1000) = 1 := by
    simp only [Piece.clampShare, share]
    grind
  simp only [Change.stop, Change.at, h, Pose.width.injEq]
  grind

/-- A thing under no track is itself. -/
theorem under_nil {α κ : Type} [BEq κ] (keyOf : α → κ) (apply : α → Pose → α) (m : α) (t : Nat) :
    under keyOf apply m [] t = m := rfl

/-- The fold of tracks that each leave a thing as it is leaves it. -/
theorem foldl_keep {α κ : Type} (f : α → Track κ → α) :
    ∀ (trs : List (Track κ)) (x : α), (∀ tr ∈ trs, ∀ y, f y tr = y) → trs.foldl f x = x
  | [], _, _ => rfl
  | tr :: rest, x, h => by
    rw [List.foldl_cons, h tr List.mem_cons_self x]
    exact foldl_keep f rest x (fun tr' htr' => h tr' (List.mem_cons_of_mem _ htr'))

/-- **A thing with no track of its key is itself**, at every moment. -/
theorem under_none {α κ : Type} [BEq κ] (keyOf : α → κ) (apply : α → Pose → α) (m : α)
    (trs : List (Track κ)) (t : Nat) (h : ∀ tr ∈ trs, (tr.key == keyOf m) = false) :
    under keyOf apply m trs t = m := by
  unfold under
  apply foldl_keep
  intro tr htr y
  rw [if_neg (by rw [h tr htr]; decide)]

/-- **A plain stroke under its tracks keeps its key.** -/
theorem Mark.under_key {κ : Type} [BEq κ] (m : Mark κ) (trs : List (Track κ)) (t : Nat) :
    (m.under trs t).key = m.key := by
  have h : ∀ (l : List (Track κ)) (x : Mark κ), x.key = m.key →
      (l.foldl (fun x tr => if tr.key == m.key then x.apply (tr.at t) else x) x).key = m.key := by
    intro l
    induction l with
    | nil => intro x hx; exact hx
    | cons tr rest ih =>
      intro x hx
      rw [List.foldl_cons]
      apply ih
      split
      · cases tr.at t <;> exact hx
      · exact hx
  exact h trs m rfl

end Tube

end Whatwg.Svg.Value
