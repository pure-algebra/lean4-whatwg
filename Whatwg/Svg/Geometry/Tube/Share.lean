import Whatwg.Svg.Geometry.Tube.Motion

/-!
# Whatwg.Svg.Geometry.Tube.Share

Owner: what a film of strokes can write once (slice S25 of `docs/SVG-PACKAGE-PLAN.md`; ruling SV-134;
lean4-effect4's ask W35). lean4-effect4's motion plan measured its capacity-13 Queue film
(`docs/research/2026-10-13-motion-everywhere/README.md` of that repository, §6.1 and §6.2): every
stroke on a tube writes the tube's centreline again at every moment of every step it moves in, and a
path value costs 25 to 70 times a scalar.

**A stroke is its tube and its scalars.** A stroke's tracks set three things, and each pose sets one:
a bend sets the tube, a width and a swell the width, a window the window (`Change.moves`,
`Pose.isBend_at`). So a stroke under all its tracks at a moment is its tube under its bends and its
width and window under its other tracks (`Mark.under_split`), whatever the order of the tracks. Each of
the three is the last pose of its kind among the tracks of the stroke's key (`Mark.under_eq`, with
`tubeAfter`, `widthAfter` and `windowAfter`).

**A stroke shares a line** (`Shares`): a line is a mark whose tube is a centreline that strokes follow;
a stroke shares it in a step where its tube is the line's and its bends in the step are the line's, the
same changes with the same timings in the same order, keys aside (`bendsOf`). Then at every moment of
the step the stroke's tube is the line's (`Shares.tube`), and the stroke is the line's tube with its own
scalars (`Shares.reading`). A writer therefore writes the line's centreline once, with the animation of
its bends, and the stroke as a reference to it with the animations of its scalars, and every moment's
values are the unshared stroke's.

**A film** (`Film`): the strokes and lines as they stand when it starts, the tracks of each step, and
which line each stroke follows. A mark stands at the start of a step as the step before left it, at its
end (`Film.base`). A stroke shares its line in a film (`Film.Shares`, decided by `Film.shares`) where it
shares it in every step from the film's start, and then at every moment of every step it is the line's
tube with its own scalars (`Film.shared_reading`). A stroke that does not share keeps its own path: that
is the red control of the motion plan, a stroke whose bend has another timing than its line's.

What this module does not claim: that a browser draws a reference to a path with the referenced path's
animated value, which is the probe page's question; how a writer samples a reading between moments.
-/

namespace Whatwg.Svg.Value

namespace Tube

open Whatwg.Svg.Scene (Transition)

/-! ## What a change sets -/

/-- **A change that moves the tube itself**: a bend. A width, a swell and a window change the stroke's
scalars. -/
def Change.moves : Change → Bool
  | .bend .. => true
  | _ => false

/-- **A change of a stroke's width**: a width or a swell. -/
def Change.isWidth : Change → Bool
  | .width .. | .swell .. => true
  | _ => false

/-- A pose that sets the tube. -/
def Pose.isBend : Pose → Bool
  | .bend _ => true
  | _ => false

/-- **A change's pose sets the tube exactly where the change moves it**, at every progress. -/
theorem Pose.isBend_at (c : Change) (e : Int) : (c.at e).isBend = c.moves := by
  cases c with
  | bend a b via =>
    cases via with
    | none => rfl
    | some v =>
      simp only [Change.at]
      split <;> rfl
  | width a b => rfl
  | swell base peak => rfl
  | window a b via =>
    cases via with
    | none => rfl
    | some v =>
      simp only [Change.at]
      split <;> rfl

/-- The tube a pose sets, or `acc` where it sets none. -/
def Pose.tubeOr (acc : Tube) : Pose → Tube
  | .bend x => x
  | _ => acc

/-- The width a pose sets, or `acc` where it sets none. -/
def Pose.widthOr (acc : Rat) : Pose → Rat
  | .width x => x
  | _ => acc

/-- The window a pose sets, or `acc` where it sets none. -/
def Pose.windowOr (acc : Option (Rat × Rat)) : Pose → Option (Rat × Rat)
  | .window s l => some (s, l)
  | _ => acc

theorem Pose.tubeOr_of_not (acc : Tube) {p : Pose} (h : p.isBend = false) : p.tubeOr acc = acc := by
  cases p with
  | bend x => cases h
  | width w => rfl
  | window s l => rfl

theorem Pose.widthOr_of_bend (acc : Rat) {p : Pose} (h : p.isBend = true) : p.widthOr acc = acc := by
  cases p with
  | bend x => rfl
  | width w => cases h
  | window s l => cases h

theorem Pose.windowOr_of_bend (acc : Option (Rat × Rat)) {p : Pose} (h : p.isBend = true) :
    p.windowOr acc = acc := by
  cases p with
  | bend x => rfl
  | width w => cases h
  | window s l => cases h

/-! ## The last pose of each kind -/

section
variable {κ : Type} [BEq κ]

/-- **The tube that the tracks of the key `k` leave at the moment `t`**, from `tb`: the last bend's. -/
def tubeAfter (k : κ) (t : Nat) (tb : Tube) (trs : List (Track κ)) : Tube :=
  trs.foldl (fun acc tr => if tr.key == k then (tr.at t).tubeOr acc else acc) tb

/-- **The width that the tracks of the key `k` leave at the moment `t`**, from `w`. -/
def widthAfter (k : κ) (t : Nat) (w : Rat) (trs : List (Track κ)) : Rat :=
  trs.foldl (fun acc tr => if tr.key == k then (tr.at t).widthOr acc else acc) w

/-- **The window that the tracks of the key `k` leave at the moment `t`**, from `wd`. -/
def windowAfter (k : κ) (t : Nat) (wd : Option (Rat × Rat)) (trs : List (Track κ)) :
    Option (Rat × Rat) :=
  trs.foldl (fun acc tr => if tr.key == k then (tr.at t).windowOr acc else acc) wd

/-- The fold of `Mark.under` from any mark, field by field. -/
theorem foldl_apply_eq (k : κ) (t : Nat) : ∀ (trs : List (Track κ)) (x : Mark κ),
    trs.foldl (fun x tr => if tr.key == k then x.apply (tr.at t) else x) x =
      { key := x.key, tube := tubeAfter k t x.tube trs, width := widthAfter k t x.width trs,
        window := windowAfter k t x.window trs }
  | [], _ => rfl
  | tr :: rest, x => by
    simp only [List.foldl_cons, tubeAfter, widthAfter, windowAfter]
    by_cases hk : (tr.key == k) = true
    · simp only [hk, if_true]
      rw [foldl_apply_eq k t rest]
      cases tr.at t with
      | bend y => rfl
      | width y => rfl
      | window s l => rfl
    · simp only [hk, if_false, Bool.false_eq_true]
      exact foldl_apply_eq k t rest x

/-- **A stroke under its tracks, field by field**: its key, and the last tube, width and window that
the tracks of its key leave. -/
theorem Mark.under_eq (m : Mark κ) (trs : List (Track κ)) (t : Nat) :
    m.under trs t =
      { key := m.key, tube := tubeAfter m.key t m.tube trs, width := widthAfter m.key t m.width trs,
        window := windowAfter m.key t m.window trs } :=
  foldl_apply_eq m.key t trs m

/-- Tracks that do not move a tube leave it as it is. -/
theorem tubeAfter_filter (k : κ) (t : Nat) : ∀ (tb : Tube) (trs : List (Track κ)),
    tubeAfter k t tb (trs.filter (·.change.moves)) = tubeAfter k t tb trs
  | _, [] => rfl
  | tb, tr :: rest => by
    by_cases hm : tr.change.moves = true
    · simp only [List.filter_cons, hm, if_true, tubeAfter, List.foldl_cons]
      exact tubeAfter_filter k t _ rest
    · simp only [List.filter_cons, hm, if_false, Bool.false_eq_true, tubeAfter, List.foldl_cons]
      have hn : (tr.at t).isBend = false := by
        simp only [Track.at, Pose.isBend_at]
        exact Bool.eq_false_iff.mpr hm
      have e : (if tr.key == k then (tr.at t).tubeOr tb else tb) = tb := by
        split
        · exact Pose.tubeOr_of_not tb hn
        · rfl
      rw [e]
      exact tubeAfter_filter k t tb rest

/-- Tracks that move a tube leave the width as it is. -/
theorem widthAfter_filter (k : κ) (t : Nat) : ∀ (w : Rat) (trs : List (Track κ)),
    widthAfter k t w (trs.filter (!·.change.moves)) = widthAfter k t w trs
  | _, [] => rfl
  | w, tr :: rest => by
    by_cases hm : tr.change.moves = true
    · simp only [List.filter_cons, hm, Bool.not_true, Bool.false_eq_true, if_false, widthAfter,
        List.foldl_cons]
      have hb : (tr.at t).isBend = true := by
        simp only [Track.at, Pose.isBend_at]
        exact hm
      have e : (if tr.key == k then (tr.at t).widthOr w else w) = w := by
        split
        · exact Pose.widthOr_of_bend w hb
        · rfl
      rw [e]
      exact widthAfter_filter k t w rest
    · have hm' : tr.change.moves = false := Bool.eq_false_iff.mpr hm
      simp only [List.filter_cons, hm', Bool.not_false, if_true, widthAfter, List.foldl_cons]
      exact widthAfter_filter k t _ rest

/-- Tracks that move a tube leave the window as it is. -/
theorem windowAfter_filter (k : κ) (t : Nat) : ∀ (wd : Option (Rat × Rat)) (trs : List (Track κ)),
    windowAfter k t wd (trs.filter (!·.change.moves)) = windowAfter k t wd trs
  | _, [] => rfl
  | wd, tr :: rest => by
    by_cases hm : tr.change.moves = true
    · simp only [List.filter_cons, hm, Bool.not_true, Bool.false_eq_true, if_false, windowAfter,
        List.foldl_cons]
      have hb : (tr.at t).isBend = true := by
        simp only [Track.at, Pose.isBend_at]
        exact hm
      have e : (if tr.key == k then (tr.at t).windowOr wd else wd) = wd := by
        split
        · exact Pose.windowOr_of_bend wd hb
        · rfl
      rw [e]
      exact windowAfter_filter k t wd rest
    · have hm' : tr.change.moves = false := Bool.eq_false_iff.mpr hm
      simp only [List.filter_cons, hm', Bool.not_false, if_true, windowAfter, List.foldl_cons]
      exact windowAfter_filter k t _ rest

/-- **A stroke is its tube under its bends and its scalars under its other tracks**, at every moment,
whatever the order of its tracks. -/
theorem Mark.under_split (m : Mark κ) (trs : List (Track κ)) (t : Nat) :
    m.under trs t =
      { m.under (trs.filter (!·.change.moves)) t with
        tube := (m.under (trs.filter (·.change.moves)) t).tube } := by
  rw [Mark.under_eq m trs t, Mark.under_eq m (trs.filter (!·.change.moves)) t,
    Mark.under_eq m (trs.filter (·.change.moves)) t, tubeAfter_filter, widthAfter_filter,
    windowAfter_filter]

/-! ## Sharing a line -/

/-- **The bends of a key**: the change and the timing of each track of the key that moves its tube,
in order. -/
def bendsOf (k : κ) (trs : List (Track κ)) : List (Change × Transition) :=
  (trs.filter fun tr => tr.key == k && tr.change.moves).map fun tr => (tr.change, tr.timing)

/-- A tube that bends run in order from `tb`, at the moment `t`. -/
def runBends (t : Nat) (tb : Tube) (l : List (Change × Transition)) : Tube :=
  l.foldl (fun acc ct => (ct.1.at (ct.2.at t)).tubeOr acc) tb

/-- The bends of a key over one more track. -/
theorem bendsOf_cons (k : κ) (tr : Track κ) (rest : List (Track κ)) :
    bendsOf k (tr :: rest) =
      if (tr.key == k && tr.change.moves) = true then (tr.change, tr.timing) :: bendsOf k rest
      else bendsOf k rest := by
  unfold bendsOf
  rw [List.filter_cons]
  split <;> rfl

/-- **The tube that a key's tracks leave is its bends run in order.** -/
theorem tubeAfter_eq_runBends (k : κ) (t : Nat) : ∀ (tb : Tube) (trs : List (Track κ)),
    tubeAfter k t tb trs = runBends t tb (bendsOf k trs)
  | _, [] => rfl
  | tb, tr :: rest => by
    rw [bendsOf_cons]
    simp only [tubeAfter, List.foldl_cons]
    by_cases hk : (tr.key == k) = true
    · by_cases hm : tr.change.moves = true
      · have hc : (tr.key == k && tr.change.moves) = true := by rw [hk, hm]; rfl
        rw [if_pos hc, if_pos hk]
        exact tubeAfter_eq_runBends k t _ rest
      · have hn : (tr.at t).isBend = false := by
          simp only [Track.at, Pose.isBend_at]
          exact Bool.eq_false_iff.mpr hm
        have hc : ¬ (tr.key == k && tr.change.moves) = true := by
          rw [hk, Bool.eq_false_iff.mpr hm]
          decide
        rw [if_neg hc, if_pos hk, Pose.tubeOr_of_not tb hn]
        exact tubeAfter_eq_runBends k t tb rest
    · have hk' : (tr.key == k) = false := Bool.eq_false_iff.mpr hk
      have hc : ¬ (tr.key == k && tr.change.moves) = true := by
        rw [hk', Bool.false_and]
        exact Bool.false_ne_true
      rw [if_neg hc, if_neg hk]
      exact tubeAfter_eq_runBends k t tb rest

/-- **A stroke shares a line in a step**: its tube is the line's, and its bends in the step are the
line's, the same changes with the same timings in the same order. -/
def Shares (line s : Mark κ) (trs : List (Track κ)) : Prop :=
  s.tube = line.tube ∧ bendsOf s.key trs = bendsOf line.key trs

instance (line s : Mark κ) (trs : List (Track κ)) : Decidable (Shares line s trs) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **A stroke that shares a line has the line's tube** at every moment of the step. -/
theorem Shares.tube {line s : Mark κ} {trs : List (Track κ)} (h : Shares line s trs) (t : Nat) :
    (s.under trs t).tube = (line.under trs t).tube := by
  rw [Mark.under_eq s trs t, Mark.under_eq line trs t]
  simp only
  rw [tubeAfter_eq_runBends, tubeAfter_eq_runBends, h.1, h.2]

/-- **A stroke that shares a line is the line's tube with its own scalars**, at every moment of the
step: what a writer that refers to the line's centreline shows is the stroke under all its tracks. -/
theorem Shares.reading {line s : Mark κ} {trs : List (Track κ)} (h : Shares line s trs) (t : Nat) :
    { s.under (trs.filter (!·.change.moves)) t with tube := (line.under trs t).tube } = s.under trs t := by
  rw [← h.tube t, Mark.under_split s trs t]

/-! ## A film -/

/-- **A film of strokes on lines**: the lines (centrelines that strokes follow) and the strokes as they
stand when it starts, the tracks of each step, and the line each stroke follows, by keys. -/
structure Film (κ : Type) where
  lines : List (Mark κ) := []
  strokes : List (Mark κ)
  steps : List (List (Track κ))
  follows : List (κ × κ) := []

/-- **The line a stroke follows** in a film, where the film names one. -/
def Film.lineOf (f : Film κ) (s : Mark κ) : Option (Mark κ) :=
  (f.follows.find? (·.1 == s.key)).bind fun (_, k) => f.lines.find? (·.key == k)

/-- **A mark at the start of the step `i`**: as the steps before it left it, each at its end, the
moment `1000`. -/
def Film.base (f : Film κ) (m : Mark κ) (i : Nat) : Mark κ :=
  (f.steps.take i).foldl (fun x trs => x.under trs 1000) m

/-- **The unshared film's reading** of a stroke at the moment `t` of the step `i`: the stroke under all
its tracks. -/
def Film.reading (f : Film κ) (s : Mark κ) (i t : Nat) : Mark κ :=
  (f.base s i).under (f.steps.getD i []) t

/-- **The shared film's reading** of a stroke on a line at the moment `t` of the step `i`: the line's
tube, and the stroke's scalars under its other tracks. -/
def Film.sharedReading (f : Film κ) (line s : Mark κ) (i t : Nat) : Mark κ :=
  { (f.base s i).under ((f.steps.getD i []).filter (!·.change.moves)) t with
    tube := ((f.base line i).under (f.steps.getD i []) t).tube }

/-- **A stroke shares a line in a film**: their tubes agree when the film starts, and in every step
the stroke's bends are the line's. -/
def Film.Shares (f : Film κ) (line s : Mark κ) : Prop :=
  s.tube = line.tube ∧ ∀ trs ∈ f.steps, bendsOf s.key trs = bendsOf line.key trs

/-- **Whether a stroke shares a line in a film**, decided. -/
def Film.shares [DecidableEq κ] (f : Film κ) (line s : Mark κ) : Bool :=
  decide (s.tube = line.tube) && f.steps.all fun trs => decide (bendsOf s.key trs = bendsOf line.key trs)

/-- A stroke under its tracks keeps its key. -/
theorem Mark.under_key' (m : Mark κ) (trs : List (Track κ)) (t : Nat) : (m.under trs t).key = m.key := by
  rw [Mark.under_eq]

/-- The marks at a step's start keep their keys, and a stroke that shares a line through the steps
before it stands on the line's tube there. -/
theorem Film.base_shares (line s : Mark κ) : ∀ (steps : List (List (Track κ))),
    s.tube = line.tube → (∀ trs ∈ steps, bendsOf s.key trs = bendsOf line.key trs) →
    (steps.foldl (fun x trs => x.under trs 1000) s).key = s.key ∧
    (steps.foldl (fun x trs => x.under trs 1000) line).key = line.key ∧
    (steps.foldl (fun x trs => x.under trs 1000) s).tube =
      (steps.foldl (fun x trs => x.under trs 1000) line).tube
  | [], h0, _ => ⟨rfl, rfl, h0⟩
  | trs :: rest, h0, h => by
    simp only [List.foldl_cons]
    have hs : Tube.Shares line s trs := ⟨h0, h trs List.mem_cons_self⟩
    have ih := Film.base_shares (line.under trs 1000) (s.under trs 1000) rest (hs.tube 1000)
      (fun trs' h' => by
        rw [Mark.under_key', Mark.under_key']
        exact h trs' (List.mem_cons_of_mem _ h'))
    refine ⟨?_, ?_, ih.2.2⟩
    · rw [ih.1, Mark.under_key']
    · rw [ih.2.1, Mark.under_key']

/-- **The law of sharing**: where a stroke shares its line in a film, at every moment of every step the
shared film's reading is the unshared film's. -/
theorem Film.shared_reading (f : Film κ) {line s : Mark κ} (h : f.Shares line s) (i t : Nat) :
    f.sharedReading line s i t = f.reading s i t := by
  have hb := Film.base_shares line s (f.steps.take i) h.1
    (fun trs htrs => h.2 trs (List.mem_of_mem_take htrs))
  have hstep : Tube.Shares (f.base line i) (f.base s i) (f.steps.getD i []) := by
    refine ⟨hb.2.2, ?_⟩
    simp only [Film.base]
    rw [hb.1, hb.2.1]
    by_cases hi : i < f.steps.length
    · apply h.2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      rfl
  exact hstep.reading t

/-- **The decision is the judgment.** -/
theorem Film.shares_iff [DecidableEq κ] (f : Film κ) (line s : Mark κ) :
    f.shares line s = true ↔ f.Shares line s := by
  simp only [Film.shares, Film.Shares, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]

end

end Tube

end Whatwg.Svg.Value
