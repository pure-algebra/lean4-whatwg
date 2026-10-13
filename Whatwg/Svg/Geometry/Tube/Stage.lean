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
new stroke's leave it as the picture has it (`Plan.follow_enter_end`). A stroke under tracks reads only
the tracks of its key (`Mark.under_own`), and with every picture's keys distinct the tracks of a stroke's key
in a step are its own pair's (`filter_flatMap_keyed`, with the scene's join laws), so **a run under
`Plan.follow` is each picture at its joint** (`Reel.at_joint_follow`).

What this module does not claim: an order between changes that a plan does not rank; that a stroke that
leaves ends as nothing, which the plan's `leave` decides; that a bend from a tube of more pieces ends on
the new tube itself, since the mix pads it with pieces of no length; a run whose pictures repeat a key.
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
before the step's end. Past the run's end it reads the step from the last picture to itself, which under
`Plan.follow` stands still. -/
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

/-! ## A run under the plan that follows each stroke -/

/-- A guarded fold reads only the items that pass its guard. -/
theorem foldl_filter_guard {α β : Type} (p : α → Bool) (f : β → α → β) : ∀ (l : List α) (b : β),
    (l.filter p).foldl (fun acc x => if p x then f acc x else acc) b =
      l.foldl (fun acc x => if p x then f acc x else acc) b
  | [], _ => rfl
  | x :: rest, b => by
    by_cases h : p x = true
    · simp only [List.filter_cons, h, if_true, List.foldl_cons]
      exact foldl_filter_guard p f rest _
    · simp only [List.filter_cons, h, if_false, Bool.false_eq_true, List.foldl_cons]
      exact foldl_filter_guard p f rest _

/-- **A stroke under tracks reads only the tracks of its key.** -/
theorem Mark.under_own [BEq κ] (m : Mark κ) (trs : List (Track κ)) (t : Nat) :
    m.under (trs.filter (·.key == m.key)) t = m.under trs t := by
  unfold Mark.under Tube.under
  exact foldl_filter_guard (fun tr : Track κ => tr.key == m.key) (fun x tr => x.apply (tr.at t)) trs m

/-- The tracks of one stroke's changes all have its key. -/
theorem key_mem_tracksOf {k : κ} {cs : List (Change × Transition)} {tr : Track κ} (h : tr ∈ tracksOf k cs) :
    tr.key = k := by
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
  rfl

/-- **The tracks of one key among the tracks of several strokes, each keyed by its own stroke**: the
tracks of the one stroke with the key, where the strokes' keys are distinct. -/
theorem filter_flatMap_keyed [BEq κ] [LawfulBEq κ] {β : Type} (k : β → κ) (g : β → List (Track κ))
    (hg : ∀ b tr, tr ∈ g b → tr.key = k b) : ∀ (l : List β), (l.map k).Nodup → ∀ m ∈ l,
    (l.flatMap g).filter (·.key == k m) = g m
  | [], _, _, hm => nomatch hm
  | x :: rest, hd, m, hm => by
    have hd' := List.nodup_cons.mp hd
    rw [List.flatMap_cons, List.filter_append]
    rcases List.mem_cons.mp hm with rfl | hr
    · have h1 : (g m).filter (·.key == k m) = g m :=
        List.filter_eq_self.mpr fun tr htr => by rw [hg m tr htr]; exact beq_self_eq_true _
      have h2 : (rest.flatMap g).filter (·.key == k m) = [] := by
        rw [List.filter_eq_nil_iff]
        intro tr htr
        obtain ⟨b, hb, htb⟩ := List.mem_flatMap.mp htr
        rw [hg b tr htb]
        intro he
        exact hd'.1 (List.mem_map.mpr ⟨b, hb, beq_iff_eq.mp he⟩)
      rw [h1, h2, List.append_nil]
    · have hne : k x ≠ k m := fun he => hd'.1 (List.mem_map.mpr ⟨m, hr, he.symm⟩)
      have h1 : (g x).filter (·.key == k m) = [] := by
        rw [List.filter_eq_nil_iff]
        intro tr htr
        rw [hg x tr htr]
        intro he
        exact hne (beq_iff_eq.mp he)
      rw [h1, List.nil_append]
      exact filter_flatMap_keyed k g hg rest hd'.2 m hr

/-- The tracks of several strokes with none of the key `k'`: none. -/
theorem filter_flatMap_none [BEq κ] [LawfulBEq κ] {β : Type} (k : β → κ) (g : β → List (Track κ))
    (hg : ∀ b tr, tr ∈ g b → tr.key = k b) (l : List β) (k' : κ) (h : ∀ b ∈ l, k b ≠ k') :
    (l.flatMap g).filter (·.key == k') = [] := by
  rw [List.filter_eq_nil_iff]
  intro tr htr
  obtain ⟨b, hb, htb⟩ := List.mem_flatMap.mp htr
  rw [hg b tr htb]
  intro he
  exact h b hb (beq_iff_eq.mp he)

/-- The kept pairs of a join keep the new list's distinct keys. -/
theorem update_keys_nodup [BEq κ] (old new : List (Mark κ)) (hd : (new.map Mark.key).Nodup) :
    ((join Mark.key old new).update.map fun ab => ab.2.key).Nodup := by
  have hs : ((join Mark.key old new).update.map fun ab => ab.2) = new.filter fun n =>
      (old.find? fun o => o.key == n.key).isSome := by
    simp only [join]
    induction new with
    | nil => rfl
    | cons n rest ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      cases old.find? (fun o => o.key == n.key) with
      | none => simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, if_false]; exact ih (List.nodup_cons.mp hd).2
      | some o => simp only [Option.map_some, Option.isSome_some, if_true, List.map_cons]; rw [ih (List.nodup_cons.mp hd).2]
  have e : ((join Mark.key old new).update.map fun ab => ab.2.key) =
      ((join Mark.key old new).update.map fun ab => ab.2).map Mark.key := by
    rw [List.map_map]
    rfl
  rw [e, hs]
  exact List.Nodup.sublist (List.Sublist.map Mark.key List.filter_sublist) hd

/-- **A run under the plan that follows each stroke is each picture at its joint**: where every picture's
keys are distinct, the plan's transition is over by the step's end under a proper easing, and each kept
stroke's old tube has no more pieces than its new one and both or neither have a window. -/
theorem Reel.at_joint_follow [BEq κ] [LawfulBEq κ] (tm : Transition) (first : List (Mark κ))
    (rest : List (List (Mark κ))) (k : Nat) (hend : tm.delay + tm.duration ≤ 1000) (hp : tm.ease.Proper)
    (hd : ∀ j, ((Whatwg.Svg.Scene.Reel.pictureOf j first rest).map Mark.key).Nodup)
    (hkept : ∀ o m, o ∈ Whatwg.Svg.Scene.Reel.pictureOf k first rest →
      m ∈ Whatwg.Svg.Scene.Reel.pictureOf (k + 1) first rest → o.key = m.key →
      o.tube.pieces.length ≤ m.tube.pieces.length ∧ o.window.isSome = m.window.isSome) :
    ({ plan := Plan.follow tm, first, rest } : Reel κ).at (1000 * (k + 1)) =
      Whatwg.Svg.Scene.Reel.pictureOf (k + 1) first rest := by
  rw [Reel.at_joint]
  conv => rhs; rw [← List.map_id (Whatwg.Svg.Scene.Reel.pictureOf (k + 1) first rest)]
  apply List.map_congr_left
  intro m hm
  simp only [Reel.picture] at hm ⊢
  generalize hold : Whatwg.Svg.Scene.Reel.pictureOf k first rest = old at hkept
  generalize hnew : Whatwg.Svg.Scene.Reel.pictureOf (k + 1) first rest = new at hm hkept
  have hdo : (old.map Mark.key).Nodup := hold ▸ hd k
  have hdn : (new.map Mark.key).Nodup := hnew ▸ hd (k + 1)
  have hstep : ({ plan := Plan.follow tm, first, rest } : Reel κ).step k = (Plan.follow tm).tracks old new := by
    simp only [Reel.step, Reel.picture, hold, hnew]
  rw [hstep, ← Mark.under_own]
  have hU : ∀ (ab : Mark κ × Mark κ) tr, tr ∈ tracksOf ab.2.key ((Plan.follow tm).kept ab.1 ab.2) →
      tr.key = ab.2.key := fun _ _ h => key_mem_tracksOf h
  have hE : ∀ (b : Mark κ) tr, tr ∈ tracksOf b.key ((Plan.follow tm).enter b) → tr.key = b.key :=
    fun _ _ h => key_mem_tracksOf h
  have hX : ∀ (a : Mark κ) tr, tr ∈ tracksOf a.key ((Plan.follow tm).leave a) → tr.key = a.key :=
    fun _ _ h => key_mem_tracksOf h
  have hXn : ((join Mark.key old new).exit.flatMap fun a => tracksOf a.key ((Plan.follow tm).leave a)).filter
      (·.key == m.key) = [] :=
    filter_flatMap_none _ _ hX _ m.key fun a ha he =>
      ((Whatwg.Svg.Scene.mem_exit Mark.key old new).mp ha).2 m hm he.symm
  simp only [Plan.tracks, List.filter_append, hXn, List.append_nil]
  rcases Whatwg.Svg.Scene.join_new Mark.key old new m hm with he | ⟨o, hu⟩
  · -- a new stroke
    have hUn : ((join Mark.key old new).update.flatMap fun ab => tracksOf ab.2.key ((Plan.follow tm).kept ab.1 ab.2)).filter
        (·.key == m.key) = [] :=
      filter_flatMap_none _ _ hU _ m.key fun ab hab hk => by
        obtain ⟨ho, _, hko⟩ := Whatwg.Svg.Scene.mem_update Mark.key old new hab
        exact ((Whatwg.Svg.Scene.mem_enter Mark.key old new).mp he).2 ab.1 ho (hko.trans hk)
    have hEn := filter_flatMap_keyed Mark.key (fun b => tracksOf b.key ((Plan.follow tm).enter b)) hE
      (join Mark.key old new).enter (Whatwg.Svg.Scene.distinct_enter Mark.key old new hdn) m he
    rw [hUn, List.nil_append, hEn]
    exact Plan.follow_enter_end tm m hend hp
  · -- a kept stroke
    obtain ⟨ho, _, hko⟩ := Whatwg.Svg.Scene.mem_update Mark.key old new hu
    have hEn : ((join Mark.key old new).enter.flatMap fun b => tracksOf b.key ((Plan.follow tm).enter b)).filter
        (·.key == m.key) = [] :=
      filter_flatMap_none _ _ hE _ m.key fun b hb hk => by
        have hb' := (Whatwg.Svg.Scene.mem_enter Mark.key old new).mp hb
        have hbm : b = m := Whatwg.Svg.Scene.eq_of_distinct Mark.key new hdn b m hb'.1 hm hk
        subst hbm
        exact hb'.2 o ho hko
    have hUn := filter_flatMap_keyed (fun ab : Mark κ × Mark κ => ab.2.key)
      (fun ab => tracksOf ab.2.key ((Plan.follow tm).kept ab.1 ab.2)) hU (join Mark.key old new).update
      (update_keys_nodup old new hdn) (o, m) hu
    rw [hEn, List.append_nil, hUn]
    have hk := hkept o m ho hm hko
    exact Plan.follow_kept_end tm o m hend hp hk.1 hk.2

end Tube

end Whatwg.Svg.Value
