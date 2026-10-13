import Whatwg.Html.Node.SvgFilm

/-!
# Whatwg.Html.Node.SvgBoard

Owner: motion as a light board, written with no sample of a path (slice S25 of
`docs/SVG-PACKAGE-PLAN.md`; ruling SV-140). The lean4-effect4 coordinator's message of 2026-10-13, on its
decisions row 374 and its note `docs/research/2026-10-13-tube-language/pegs.md` (§5 and §6): a figure is
pegs on a grid joined by taut strings, and motion is a marking of the pegs on the machine's ticks, "a
peg's fill or opacity switching on ticks". Two forms, both discrete in time and cheap in bytes.

**A marking written as its changes** (`changesOf`, `discrete`). An element's value at each tick is written
as one `animate` with `calcMode="discrete"`: only the ticks where the value changes, each a key time, its
value held until the next (from memory: SVG Animations is not sealed). The law (`replay_changesOf`): read
back tick by tick as SMIL's discrete mode reads it (`replay`), the changes are the marking, so writing only
the changes loses nothing.

**One cadence shared by many elements, each with its own phase** (`phased`). A cadence is one pattern of
values over a period of ticks. Every element takes the same key times and values, and its phase as the
delay of its beginning; repeated, the pattern runs along the elements as a chaser does along a lane. Each
element's animation reads the pattern within each period (`phased_period`, by the law above); its
repetition and its delay are SMIL's.

**A stepped dash chaser along one path** (`chaser`). A lane's pattern of lit and unlit slots, each `slot`
long, is one dash pattern on the lane's string (`dashRuns`), and the dash offset steps back by one slot at
each tick, so the lit slots move forward one slot a tick. The dash pattern is the pattern's runs, lit as
dashes and unlit as gaps, an even count so that no browser doubles the list; the runs read back as the
pattern (`dashRuns_expand`). The offset at the tick `j` of a period is `j` slots back (`chaser_offsets`).

What this module does not claim: what a browser draws between ticks (a discrete animation draws no
moment between); that a browser repeats an animation exactly at its period; the cadence of the ticks,
which the caller gives.
-/

namespace Whatwg.Html

namespace Smil

open Whatwg.Svg.Value

/-! ## A marking written as its changes -/

/-- The changes of a marking from the tick `i`, the value before it being `prev`: each tick whose value
differs from the one before. -/
def changesFrom {α : Type} [BEq α] : Nat → Option α → List α → List (Nat × α)
  | _, _, [] => []
  | i, prev, x :: rest =>
    if prev == some x then changesFrom (i + 1) (some x) rest else (i, x) :: changesFrom (i + 1) (some x) rest

/-- **The changes of a marking**: from a value at each tick, the ticks where the value changes, the first
tick always. -/
def changesOf {α : Type} [BEq α] (marks : List α) : List (Nat × α) := changesFrom 0 none marks

/-- **SMIL's discrete reading of changes, tick by tick**, from the tick `i` for `n` ticks: each change's
value from its tick until the next change, the value before the first being `cur`. -/
def replayFrom {α : Type} (cur : α) (i : Nat) (changes : List (Nat × α)) : Nat → List α
  | 0 => []
  | k + 1 =>
    match changes with
    | (t, v) :: rest => if t = i then v :: replayFrom v (i + 1) rest k else cur :: replayFrom cur (i + 1) changes k
    | [] => cur :: replayFrom cur (i + 1) [] k

/-- The discrete reading of changes for `n` ticks from the tick `0`. -/
def replay {α : Type} (base : α) (changes : List (Nat × α)) (n : Nat) : List α := replayFrom base 0 changes n

/-- Every change from the tick `i` is at the tick `i` or later. -/
theorem changesFrom_ticks {α : Type} [BEq α] : ∀ (i : Nat) (prev : Option α) (marks : List α),
    ∀ c ∈ changesFrom i prev marks, i ≤ c.1
  | _, _, [], c, h => nomatch h
  | i, prev, x :: rest, c, h => by
    simp only [changesFrom] at h
    split at h
    · exact Nat.le_of_succ_le (changesFrom_ticks (i + 1) (some x) rest c h)
    · rcases List.mem_cons.mp h with rfl | hr
      · exact Nat.le_refl _
      · exact Nat.le_of_succ_le (changesFrom_ticks (i + 1) (some x) rest c hr)

/-- A reading whose next change is later than the tick `i` holds its value there. -/
theorem replayFrom_hold {α : Type} (cur : α) (i : Nat) (changes : List (Nat × α)) (k : Nat)
    (h : ∀ c ∈ changes, i + 1 ≤ c.1) :
    replayFrom cur i changes (k + 1) = cur :: replayFrom cur (i + 1) changes k := by
  cases changes with
  | nil => rfl
  | cons c rest =>
    have hc := h c List.mem_cons_self
    simp only [replayFrom]
    rw [if_neg (by omega)]

/-- The reading of the changes of a marking from the tick `i`, its value before being `cur`, is the
marking. -/
theorem replayFrom_changesFrom {α : Type} [BEq α] [LawfulBEq α] : ∀ (cur : α) (i : Nat) (marks : List α),
    replayFrom cur i (changesFrom i (some cur) marks) marks.length = marks
  | _, _, [] => rfl
  | cur, i, x :: rest => by
    simp only [List.length_cons, changesFrom]
    by_cases hx : (some cur == some x) = true
    · rw [if_pos hx, replayFrom_hold cur i _ rest.length (changesFrom_ticks (i + 1) (some x) rest)]
      have e : cur = x := Option.some.inj (beq_iff_eq.mp hx)
      subst e
      rw [replayFrom_changesFrom cur (i + 1) rest]
    · rw [if_neg hx]
      simp only [replayFrom, if_true]
      rw [replayFrom_changesFrom x (i + 1) rest]

/-- **Writing only the changes loses nothing**: SMIL's discrete reading of a marking's changes, tick by
tick, is the marking. -/
theorem replay_changesOf {α : Type} [BEq α] [LawfulBEq α] (base : α) (marks : List α) :
    replay base (changesOf marks) marks.length = marks := by
  cases marks with
  | nil => rfl
  | cons x rest =>
    simp only [replay, changesOf, changesFrom, List.length_cons]
    rw [if_neg (by simp only [beq_iff_eq, reduceCtorEq, not_false_eq_true])]
    simp only [replayFrom, if_true]
    rw [replayFrom_changesFrom x 1 rest]

/-! ## The writers -/

/-- A tick's share of `ticks` as a key time, rounded down at six places, so that a browser switches at the
tick or a microsecond before it, never after: at the tick itself it shows the new value. -/
def keyTimeText (tick ticks : Nat) : String :=
  Svg.num (((1000000 * tick / max 1 ticks : Nat) : Rat) / 1000000) 6

/-- **One attribute through its changes**, discrete, over `ticks` ticks of `tick` milliseconds, begun `at`
milliseconds into the film (and again on a click on the replay picture), repeated `repeats` times where
given, held at its end; nothing where the marking never changes. -/
def discrete (play : Play) (at_ : Nat) (tick ticks : Nat) (attr : String) (changes : List (Nat × String))
    (repeats : Option Nat := none) : List SvgNode :=
  if changes.length ≤ 1 && repeats.isNone then []
  else
    let b := play.lead + at_
    let begins := s!"{b}ms" :: (play.replay.map fun ident => s!"{ident}.click+{b - min b play.lead}ms").toList
    [.element .animate
      ([.attr .attributeName attr, .attr .values (";".intercalate (changes.map (·.2))),
        .attr .keyTimes (";".intercalate (changes.map fun c => keyTimeText c.1 ticks)),
        .attr .begin (";".intercalate begins), .attr .dur s!"{max 1 (tick * ticks)}ms", .attr .fill "freeze",
        .attr .calcMode "discrete"] ++
        (match repeats with
         | some r => [.attr .repeatCount (toString r)]
         | none => [])) []]

/-- **An element's marking written as its changes**: the values of its marking at each tick, as text. -/
def marking (play : Play) (at_ : Nat) (tick : Nat) (attr : String) (marks : List String) : List SvgNode :=
  discrete play at_ tick marks.length attr (changesOf marks)

/-- **One cadence shared by many elements, each with its own phase**: for each element its key, and the
animation of the pattern, its beginning delayed by its phase in ticks, repeated `repeats` times. -/
def phased {κ : Type} (play : Play) (at_ : Nat) (tick : Nat) (attr : String) (pattern : List String)
    (phases : List (κ × Nat)) (repeats : Nat) : List (κ × List SvgNode) :=
  let changes := changesOf pattern
  phases.map fun (k, φ) => (k, discrete play (at_ + φ * tick) tick pattern.length attr changes (some repeats))

/-! ## A stepped dash chaser -/

/-- The runs of a pattern of lit and unlit slots from the slot `i`: each run's lighting and its count. -/
def runsOf : List Bool → List (Bool × Nat)
  | [] => []
  | b :: rest =>
    match runsOf rest with
    | (c, n) :: more => if b == c then (b, n + 1) :: more else (b, 1) :: (c, n) :: more
    | [] => [(b, 1)]

/-- The slots of runs, back as a pattern. -/
def expand : List (Bool × Nat) → List Bool
  | [] => []
  | (b, n) :: rest => List.replicate n b ++ expand rest

/-- **A pattern's runs read back as the pattern.** -/
theorem expand_runsOf : ∀ (p : List Bool), expand (runsOf p) = p
  | [] => rfl
  | b :: rest => by
    have ih := expand_runsOf rest
    simp only [runsOf]
    split
    · rename_i c n more hr
      rw [hr] at ih
      by_cases hb : (b == c) = true
      · have e : b = c := beq_iff_eq.mp hb
        subst e
        simp only [hb, if_true, expand, List.replicate_succ, List.cons_append]
        simp only [expand] at ih
        rw [ih]
      · simp only [hb, Bool.false_eq_true, if_false, expand, List.replicate_one, List.singleton_append]
        simp only [expand] at ih
        rw [ih]
    · rename_i hr
      rw [hr] at ih
      simp only [expand] at ih
      simp only [expand, List.replicate_one, List.append_nil]
      rw [← ih]

/-- **The dash pattern of a lane's slots**, each `slot` long: the lengths of its runs, lit as dashes and unlit
as gaps, beginning with a dash (of no length where the first slot is unlit) and of an even count (a gap of
no length at its end where it ends lit), so no browser doubles it. -/
def dashRuns (slot : Rat) (p : List Bool) : List Rat :=
  let runs := runsOf p
  let lengths := runs.map fun r => slot * (r.2 : Rat)
  let first : List Rat := match runs with
    | (false, _) :: _ => [0]
    | _ => []
  let body := first ++ lengths
  if body.length % 2 = 1 then body ++ [0] else body

/-- **A dash pattern read back as slots**: dashes lit and gaps unlit, alternately from a dash, each `slot`
long, a run of no length none. -/
def dashSlots (slot : Rat) (lengths : List Rat) : List Bool :=
  (lengths.zipIdx.flatMap fun (l, i) => List.replicate (l / slot).floor.toNat (i % 2 == 0))

/-- Values at the ticks from `i`, one a tick: every tick a change. -/
def ticked {α : Type} : Nat → List α → List (Nat × α)
  | _, [] => []
  | i, v :: rest => (i, v) :: ticked (i + 1) rest

/-- **Values at every tick read back as themselves**, whatever came before. -/
theorem replayFrom_ticked {α : Type} : ∀ (cur : α) (i : Nat) (vs : List α),
    replayFrom cur i (ticked i vs) vs.length = vs
  | _, _, [] => rfl
  | cur, i, v :: rest => by
    simp only [ticked, List.length_cons, replayFrom, if_true]
    rw [replayFrom_ticked v (i + 1) rest]

/-- The offsets of a chaser over a period of `n` ticks: `j` slots back at the tick `j`. -/
def chaserOffsets (slot : Rat) (n : Nat) (places : Nat := 3) : List String :=
  (List.range n).map fun (j : Nat) => Svg.num (-(slot * (j : Rat))) places

/-- **A stepped dash chaser** along one path: its dash pattern, and its dash offset back by one slot more
at each tick of its period, repeated `repeats` times. -/
def chaser (play : Play) (at_ : Nat) (tick : Nat) (slot : Rat) (p : List Bool) (repeats : Nat) (places : Nat := 3) :
    String × List SvgNode :=
  (" ".intercalate ((dashRuns slot p).map fun l => Svg.num l places),
   discrete play at_ tick p.length "stroke-dashoffset" (ticked 0 (chaserOffsets slot p.length places)) (some repeats))

/-- **The chaser's offsets, tick by tick**: SMIL's discrete reading of its offsets at the tick `j` of a
period is `j` slots back. -/
theorem chaser_offsets (slot : Rat) (n : Nat) (places : Nat) :
    replay "" (ticked 0 (chaserOffsets slot n places)) n = chaserOffsets slot n places := by
  have h := replayFrom_ticked "" 0 (chaserOffsets slot n places)
  simp only [chaserOffsets, List.length_map] at h
  rw [List.length_range] at h
  exact h

/-- **Each element of a cadence reads the pattern within a period**: the discrete reading of the shared
changes, tick by tick, is the pattern, for every phase. -/
theorem phased_period (pattern : List String) : replay "" (changesOf pattern) pattern.length = pattern :=
  replay_changesOf "" pattern

end Smil

end Whatwg.Html
