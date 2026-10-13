import Whatwg.Svg.Geometry.Tube.Share
import Whatwg.Svg.Scene.Stage
import Whatwg.Svg.Scene.Reel

/-!
# Whatwg.Svg.Geometry.Tube.Stage

Owner: the order in time of a film of tubes, its plan, its stages and its run (slice S25 of
`docs/SVG-PACKAGE-PLAN.md`; ruling SV-139; lean4-effect4's ask W34). lean4-effect4's motion plan
(`docs/research/2026-10-13-motion-everywhere/README.md` of that repository, its slices M4 and M5) times
each change of a run after the changes of its causes, and plays a run of tube pictures as a film whose
last picture is the still of the run's last state.

**The timing shadow.** The scene's order in time (`Whatwg/Svg/Scene/Score.lean`, `Stage.lean`) reads a
track's key and its timing alone, and a tube's track has the scene's `Transition`. So a tube track has a
shadow (`Track.shadow`), a scene track with its key and its timing that changes nothing, and a tube motion
respects an order exactly where its shadow does (`respects_iff`). A tube motion placed in the windows of
its keys' ranks (`slotted`) is the shadow's placement (`shadow_slotted`), so it respects every order that
the ranks follow (`slotted_respects`, from the scene's `Motion.slotted_respects`).

**Less motion** (`reduced`). A change with no travel: a bend that stands at its second tube from the first
moment, a width at its second width, a swell with no bump, a window at its second window. Every moment of a
reduced change is its end (`Change.reduced_at`), a reduced motion has the keys and the timings of the motion
(`reduced_keys`, `reduced_timings`), and so it keeps every order the motion keeps (`reduced_respects`).

**A plan and a run** (`Plan`, `Reel`). A plan says what a kept stroke, a new stroke and an old stroke do,
as the scene's `Plan` does for its things; the tracks of a step are the plan's at the scene's join of two
pictures by key (`Plan.tracks`). `Plan.follow` is the plan that carries each kept stroke to its new pose on
one transition, grows each new one from its root and shrinks each old one to its root. A run is a first
picture and the pictures after it under one plan. Its moment `T` is the step it falls in, read at its
moment, and at every joint it is the step's end: every stroke of the picture there under the step's
tracks at their last moment, and none that left (`Reel.at_joint`). Under `Plan.follow`, with its transition
over by the step's end and a proper easing, a kept stroke's own tracks leave it as the new picture has it,
where its old tube has no more pieces than its new one (`Plan.follow_kept_end`, by `mix_one_of_le`), and a
new stroke's leave it as the picture has it (`Plan.follow_enter_end`).

What this module does not claim: an order between changes that a plan does not rank; that a stroke that
leaves ends as nothing, which the plan's `leave` decides; that the tracks of a stroke's key in a step are
its own pair's alone, which needs the keys of each picture distinct, as the scene's `Motion.posesOf_kept`
does: so that a run under `Plan.follow` is each picture at its joint is evaluated in the battery, not
proved; that a bend from a tube of more pieces ends on the new tube itself, since the mix pads it with
pieces of no length.
-/

namespace Whatwg.Svg.Value

namespace Tube

open Whatwg.Svg.Scene (Transition Easing join)

variable {κ : Type}

/-! ## The timing shadow -/

/-- **The timing shadow of a tube track**: a scene track with its key and its timing, at rest. -/
def Track.shadow (tr : Track κ) : Whatwg.Svg.Scene.Track κ := ⟨tr.key, .fade 1000 1000, tr.timing⟩

/-- **A tube motion respects an order** where its shadow does. -/
def Respects (before : κ → κ → Prop) (m : List (Track κ)) : Prop :=
  Whatwg.Svg.Scene.Motion.Respects before (m.map Track.shadow)

/-- **The order, said of the tube tracks**: a track of a key ends before a track of each key that the
order puts after it starts. -/
theorem respects_iff (before : κ → κ → Prop) (m : List (Track κ)) :
    Respects before m ↔
      ∀ a ∈ m, ∀ b ∈ m, before a.key b.key → a.timing.delay + a.timing.duration ≤ b.timing.delay := by
  constructor
  · intro h a ha b hb hab
    exact h a.shadow (List.mem_map_of_mem ha) b.shadow (List.mem_map_of_mem hb) hab
  · intro h a ha b hb hab
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
    exact h a0 ha0 b0 hb0 hab

/-- Where the order is decided, whether a tube motion respects it is decided. -/
instance (before : κ → κ → Prop) [∀ a b, Decidable (before a b)] (m : List (Track κ)) :
    Decidable (Respects before m) :=
  inferInstanceAs (Decidable (Whatwg.Svg.Scene.Motion.Respects before (m.map Track.shadow)))

/-- **A tube motion with each track in the window of its key's rank**, as the scene's
`Motion.slotted` places its tracks. -/
def slotted (m : List (Track κ)) (start slot : Nat) (rank : κ → Nat) : List (Track κ) :=
  m.map fun tr => { tr with timing := tr.timing.inWindow (start + rank tr.key * slot) slot }

/-- **A slotted tube motion's shadow is the slotted shadow.** -/
theorem shadow_slotted (m : List (Track κ)) (start slot : Nat) (rank : κ → Nat) :
    (slotted m start slot rank).map Track.shadow =
      Whatwg.Svg.Scene.Motion.slotted (m.map Track.shadow) start slot rank := by
  simp only [slotted, Whatwg.Svg.Scene.Motion.slotted, List.map_map]
  rfl

/-- **Tube tracks placed by rank keep every order that the rank follows**, where each fits in a
thousand. -/
theorem slotted_respects (before : κ → κ → Prop) (m : List (Track κ)) (start slot : Nat)
    (rank : κ → Nat) (hr : ∀ a b, before a b → rank a < rank b)
    (hm : ∀ tr ∈ m, tr.timing.delay + tr.timing.duration ≤ 1000) :
    Respects before (slotted m start slot rank) := by
  unfold Respects
  rw [shadow_slotted]
  apply Whatwg.Svg.Scene.Motion.slotted_respects before _ start slot rank hr
  intro tr h
  obtain ⟨tr0, h0, rfl⟩ := List.mem_map.mp h
  exact hm tr0 h0

/-! ## Less motion -/

/-- **A change with no travel**: it stands at its end from the first moment. -/
def Change.reduced : Change → Change
  | .bend _ b _ => .bend b b none
  | .width _ b => .width b b
  | .swell base _ => .swell base 0
  | .window _ b _ => .window b b none

/-- A tube mixed with itself is itself, at every share. -/
theorem mix_self (b : Tube) (s : Rat) : b.mix b s = b := by
  simp only [mix, Nat.max_self, pad, Nat.sub_self, List.replicate_zero, List.append_nil, List.zipWith_self]
  have hp : ∀ p : Piece, p.mix p s = p := by
    intro p
    cases p
    simp only [Piece.mix, Piece.mk.injEq]
    constructor <;> grind
  have hl : b.start.lerp b.start s = b.start := by
    apply Vec.ext <;> simp only [Vec.lerp] <;> grind
  rw [List.map_congr_left (fun p _ => hp p), List.map_id', hl]
  cases b
  simp only [Tube.mk.injEq, and_true, true_and]
  constructor <;> grind

/-- **Every moment of a reduced change is its end.** -/
theorem Change.reduced_at (c : Change) (e : Int) : c.reduced.at e = c.reduced.stop := by
  cases c with
  | bend a b via => simp only [Change.reduced, Change.stop, Change.at, mix_self]
  | width a b => simp only [Change.reduced, Change.stop, Change.at, lerp, Pose.width.injEq]; grind
  | swell base peak => simp only [Change.reduced, Change.stop, Change.at, Pose.width.injEq]; grind
  | window a b via =>
    simp only [Change.reduced, Change.stop, Change.at, lerp, Pose.window.injEq]
    constructor <;> grind

/-- **A reduced bend stands at its second tube.** -/
theorem Change.reduced_bend (a b : Tube) (via : Option Tube) (e : Int) :
    (Change.bend a b via).reduced.at e = .bend b := by
  simp only [Change.reduced, Change.at, mix_self]

/-- A tube track with no travel: the same key and the same timing. -/
def Track.reduced (tr : Track κ) : Track κ := { tr with change := tr.change.reduced }

/-- **A tube motion with no travel.** -/
def reduced (m : List (Track κ)) : List (Track κ) := m.map Track.reduced

/-- **A reduced motion has the same keys.** -/
theorem reduced_keys (m : List (Track κ)) : (reduced m).map (·.key) = m.map (·.key) := List.map_map

/-- **A reduced motion has the same timings.** -/
theorem reduced_timings (m : List (Track κ)) : (reduced m).map (·.timing) = m.map (·.timing) :=
  List.map_map

/-- **A reduced motion keeps the order.** -/
theorem reduced_respects (before : κ → κ → Prop) (m : List (Track κ)) (h : Respects before m) :
    Respects before (reduced m) := by
  unfold Respects reduced
  rw [List.map_map]
  exact h

/-! ## A plan and a run -/

/-- **A plan of tube changes**: what a kept stroke does, from its old pose to its new one, how a new one
enters and how an old one leaves, each a list of changes with their transitions. -/
structure Plan (κ : Type) where
  kept : Mark κ → Mark κ → List (Change × Transition)
  enter : Mark κ → List (Change × Transition)
  leave : Mark κ → List (Change × Transition)

/-- The tracks of one stroke's changes. -/
def tracksOf (k : κ) (cs : List (Change × Transition)) : List (Track κ) := cs.map fun ct => ⟨k, ct.1, ct.2⟩

/-- **The tracks of a step from `old` to `new` under a plan**: at the scene's join of the two pictures by
key, the kept strokes', the new ones' and the old ones'. -/
def Plan.tracks [BEq κ] (p : Plan κ) (old new : List (Mark κ)) : List (Track κ) :=
  let j := join Mark.key old new
  j.update.flatMap (fun ab => tracksOf ab.2.key (p.kept ab.1 ab.2)) ++
    j.enter.flatMap (fun b => tracksOf b.key (p.enter b)) ++
    j.exit.flatMap (fun a => tracksOf a.key (p.leave a))

/-- **The plan that follows each stroke** on one transition: a kept stroke bends to its new tube, changes
its width and moves its window, each from its old pose; a new one grows from its root; an old one shrinks
to its root. -/
def Plan.follow (tm : Transition) : Plan κ where
  kept a b := [(.bend a.tube b.tube none, tm), (.width a.width b.width, tm)] ++
    (match a.window, b.window with
     | some u, some v => [(.window u v none, tm)]
     | _, _ => [])
  enter b := [(.bend b.tube.root b.tube none, tm), (.width 0 b.width, tm)]
  leave a := [(.bend a.tube a.tube.root none, tm), (.width a.width 0, tm)]

/-- **A tube mixed with another at the whole share is the other**, where it has no more pieces. -/
theorem mix_one_of_le (a b : Tube) (h : a.pieces.length ≤ b.pieces.length) : a.mix b 1 = b := by
  rw [mix_one, Nat.max_eq_right h]
  simp only [pad, Nat.sub_self, List.replicate_zero, List.append_nil]

/-- A track over by the step's end, under a proper easing, stands at its change's pose at the whole
progress there. -/
theorem Track.at_thousand (tr : Track κ) (hend : tr.timing.delay + tr.timing.duration ≤ 1000)
    (hp : tr.timing.ease.Proper) : tr.at 1000 = tr.change.at 1000 := by
  rw [Track.at_done tr 1000 hend, hp.2]

/-- **A kept stroke under the plan that follows it stands at the step's end as the new picture has
it**: where the plan's transition is over by the end under a proper easing, the old tube has no more
pieces than the new, and both strokes or neither have a window. -/
theorem Plan.follow_kept_end [BEq κ] [LawfulBEq κ] (tm : Transition) (a b : Mark κ)
    (hend : tm.delay + tm.duration ≤ 1000) (hp : tm.ease.Proper)
    (hn : a.tube.pieces.length ≤ b.tube.pieces.length) (hw : a.window.isSome = b.window.isSome) :
    b.under (tracksOf b.key ((Plan.follow tm).kept a b)) 1000 = b := by
  have hs : Piece.clampShare (share 1000) = 1 := by
    simp only [Piece.clampShare, share]
    grind
  have hbend : (Track.at (⟨b.key, .bend a.tube b.tube none, tm⟩ : Track κ) 1000) = .bend b.tube := by
    rw [Track.at_thousand _ hend hp]
    simp only [Change.at, hs, mix_one_of_le a.tube b.tube hn]
  have hwidth : (Track.at (⟨b.key, .width a.width b.width, tm⟩ : Track κ) 1000) = .width b.width := by
    rw [Track.at_thousand _ hend hp]
    simp only [Change.at, lerp, share, Pose.width.injEq]
    grind
  cases ha : a.window with
  | none =>
    cases hb : b.window with
    | none =>
      simp only [Plan.follow, ha, hb, List.append_nil, tracksOf, List.map_cons, List.map_nil]
      simp only [Mark.under, Tube.under, List.foldl_cons, List.foldl_nil, beq_self_eq_true, if_true, hbend,
        hwidth, Mark.apply]
    | some v => rw [ha, hb] at hw; cases hw
  | some u =>
    cases hb : b.window with
    | none => rw [ha, hb] at hw; cases hw
    | some v =>
      have hwin : (Track.at (⟨b.key, .window u v none, tm⟩ : Track κ) 1000) = .window v.1 v.2 := by
        rw [Track.at_thousand _ hend hp]
        simp only [Change.at, lerp, share, Pose.window.injEq]
        constructor <;> grind
      simp only [Plan.follow, ha, hb, tracksOf, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      simp only [Mark.under, Tube.under, List.foldl_cons, List.foldl_nil, beq_self_eq_true, if_true, hbend,
        hwidth, hwin, Mark.apply]
      cases b
      simp only at hb
      rw [hb]

/-- **A new stroke under the plan that follows it stands at the step's end as the new picture has it**,
grown from its root. -/
theorem Plan.follow_enter_end [BEq κ] [LawfulBEq κ] (tm : Transition) (b : Mark κ)
    (hend : tm.delay + tm.duration ≤ 1000) (hp : tm.ease.Proper) :
    b.under (tracksOf b.key ((Plan.follow tm).enter b)) 1000 = b := by
  have hs : Piece.clampShare (share 1000) = 1 := by
    simp only [Piece.clampShare, share]
    grind
  have hroot : b.tube.root.pieces.length ≤ b.tube.pieces.length := by
    simp only [root, List.length_map, Nat.le_refl]
  have hbend : (Track.at (⟨b.key, .bend b.tube.root b.tube none, tm⟩ : Track κ) 1000) = .bend b.tube := by
    rw [Track.at_thousand _ hend hp]
    simp only [Change.at, hs, mix_one_of_le b.tube.root b.tube hroot]
  have hwidth : (Track.at (⟨b.key, .width 0 b.width, tm⟩ : Track κ) 1000) = .width b.width := by
    rw [Track.at_thousand _ hend hp]
    simp only [Change.at, lerp, share, Pose.width.injEq]
    grind
  simp only [Plan.follow, tracksOf, List.map_cons, List.map_nil]
  simp only [Mark.under, Tube.under, List.foldl_cons, List.foldl_nil, beq_self_eq_true, if_true, hbend,
    hwidth, Mark.apply]

/-- **A run of tube pictures**: a plan, a first picture and the pictures after it. -/
structure Reel (κ : Type) where
  plan : Plan κ
  first : List (Mark κ)
  rest : List (List (Mark κ)) := []

/-- The picture `k` of a run, the last from the end on. -/
def Reel.picture (r : Reel κ) (k : Nat) : List (Mark κ) := Whatwg.Svg.Scene.Reel.pictureOf k r.first r.rest

/-- The tracks of the step `k` of a run, from the picture `k` to the next. -/
def Reel.step [BEq κ] (r : Reel κ) (k : Nat) : List (Track κ) := r.plan.tracks (r.picture k) (r.picture (k + 1))

/-- **The run at the moment `T`**: the first picture at the start; in the step `k`, at the moment `t` of it,
`0 < t ≤ 1000`, every stroke of the picture after it under the step's tracks, and the strokes that leave,
before the step's end. -/
def Reel.at [BEq κ] (r : Reel κ) (T : Nat) : List (Mark κ) :=
  if T = 0 then r.first
  else
    let k := (T - 1) / 1000
    let t := T - 1000 * k
    let j := join Mark.key (r.picture k) (r.picture (k + 1))
    (r.picture (k + 1)).map (fun m => m.under (r.step k) t) ++
      (if t < 1000 then j.exit.map (fun m => m.under (r.step k) t) else [])

/-- **At every joint the run is the step's end**: every stroke of the picture there, under the step's
tracks at its last moment, and none that left. -/
theorem Reel.at_joint [BEq κ] (r : Reel κ) (k : Nat) :
    r.at (1000 * (k + 1)) = (r.picture (k + 1)).map (fun m => m.under (r.step k) 1000) := by
  have hT : ¬ (1000 * (k + 1) = 0) := by omega
  have hk : (1000 * (k + 1) - 1) / 1000 = k := by omega
  have ht : 1000 * (k + 1) - 1000 * k = 1000 := by omega
  simp only [Reel.at, if_neg hT, hk, ht, Nat.lt_irrefl, if_false, List.append_nil]

end Tube

end Whatwg.Svg.Value
