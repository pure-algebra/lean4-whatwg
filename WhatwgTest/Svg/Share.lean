import Whatwg.Svg.Geometry.Tube.Share
import Whatwg.Svg.Geometry.Tube.Moments
import Whatwg.Svg.Geometry.Tube.Carry

/-!
# WhatwgTest.Svg.Share

The battery of the geometry of slice S25 (`Whatwg/Svg/Geometry/Tube/Share.lean`, `Moments.lean`,
`Carry.lean`). Each line is a reader (a law at a real carrier), a control (a red case that shows why a
premise stands or where a law stops) or a finite evaluation that no theorem covers.

**The carriers.** S23's probe bend, a straight run of 240 that bends into an S at the least radius of
24 (`workshop/TubeProbe.lean`), and the sag of a pipe under a load, lean4-effect4's inlet of the Queue
(three arcs that turn `β`, `-2β`, `β`, its slope `8/1000 + 45/1000` per message waiting, as its
`tools/Tools/View/Tube/Queue.lean` has it), through a pose past its rest, under its `settle` easing.
-/

namespace WhatwgTest.Svg.Share

open Whatwg.Svg.Value
open Whatwg.Svg.Value.Tube
open Whatwg.Svg.Scene (Transition Easing)

def pi : Rat := Angle.pi
def straightRun : Tube := ⟨⟨40, 70⟩, 0, 0, [⟨240, 0⟩]⟩
def esse : Tube := ⟨⟨40, 70⟩, 0, 0, [⟨60, 0⟩, ⟨24 * pi / 2, -(pi / 2)⟩, ⟨40, 0⟩, ⟨24 * pi / 2, pi / 2⟩, ⟨60, 0⟩]⟩
def settle : Easing :=
  .stops [0, 54, 170, 305, 437, 554, 653, 734, 798, 849, 888, 918, 940, 957, 970, 979, 986, 992, 995, 998, 1000]
def sag (β : Rat) : Tube := ⟨⟨-40, 30⟩, 0, 20, [⟨64, β⟩, ⟨128, -2 * β⟩, ⟨64, β⟩]⟩

/-! ## Sharing -/

def bendTiming : Transition := { duration := 1000, ease := .cubic 0 1000 }
def moveTiming : Transition := { delay := 100, duration := 800, ease := .cubic 420 1000 }
def line : Mark String := { key := "L", tube := straightRun, width := 0 }
def stroke : Mark String := { key := "s", tube := straightRun, width := 6, window := some (0, 40) }
def tracks : List (Track String) :=
  [⟨"L", .bend straightRun esse none, bendTiming⟩, ⟨"s", .window (0, 40) (180, 60) none, moveTiming⟩,
   ⟨"s", .bend straightRun esse none, bendTiming⟩, ⟨"s", .width 6 14, { delay := 200, duration := 600 }⟩]

/-- Reader: the stroke under its tracks is its tube under its bend and its scalars under the rest. -/
example (t : Nat) : stroke.under tracks t =
    { stroke.under (tracks.filter (!·.change.moves)) t with tube := (stroke.under (tracks.filter (·.change.moves)) t).tube } :=
  Mark.under_split stroke tracks t

-- the stroke shares the line: one tube, and its one bend the line's, key aside
#guard decide (Tube.Shares line stroke tracks)

/-- Reader: the stroke that shares the line is the line's tube with its own scalars, at every moment. -/
example (t : Nat) :
    { stroke.under (tracks.filter (!·.change.moves)) t with tube := (line.under tracks t).tube } = stroke.under tracks t :=
  Shares.reading ⟨rfl, rfl⟩ t

/-- A film of two steps, the line and the stroke, the second step carrying the stroke back. -/
def film : Film String :=
  { lines := [line], strokes := [stroke], follows := [("s", "L")],
    steps := [tracks, [⟨"s", .window (180, 60) (20, 40) none, moveTiming⟩]] }

#guard film.shares line stroke

/-- Reader: in the film, at every moment of every step, the shared reading is the unshared one. -/
example (i t : Nat) : film.sharedReading line stroke i t = film.reading stroke i t :=
  Film.shared_reading film (line := line) (s := stroke) ⟨rfl, fun trs h => by
    simp only [film, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl <;> rfl⟩ i t

-- control: a stroke whose bend has its move's timing does not share the line, and keeps a path of its
-- own; lean4-effect4's motion plan asks for this refusal (its slice M2, the red control)
def late : List (Track String) :=
  [⟨"L", .bend straightRun esse none, bendTiming⟩, ⟨"s", .bend straightRun esse none, moveTiming⟩]
#guard !decide (Tube.Shares line stroke late)
#guard !({ film with steps := [late] } : Film String).shares line stroke
-- control: and its tube is then not the line's at every moment: half way, the two stand apart
#guard (stroke.under late 500).tube != (line.under late 500).tube
-- control: a stroke on another tube does not share, though its bends are the line's
#guard !decide (Tube.Shares line { stroke with tube := esse } tracks)

/-! ## The fewest moments -/

/-- Reader: the fewest steps keep the bound, at a tenth of a pixel. -/
example : (1000 : Rat) ≤ 8 * (1 / 10) * ((fewest 1000 (1 / 10) : Nat) : Rat) * ((fewest 1000 (1 / 10) : Nat) : Rat) :=
  fewest_holds 1000 (1 / 10) (by grind)

-- the least: 1000 ≤ 0.8 n² first at n = 36 (0.8 · 35² = 980)
#guard fewest 1000 (1 / 10) = 36
-- a bend that needs nothing is one step
#guard fewest 0 (1 / 10) = 1

/-- A bend's centre line at a moment as the kit reads it, as control points: what a writer samples. -/
def model (c : Change) (timing : Transition) (t : Nat) : List Vec :=
  match ((⟨0, c, timing⟩ : Track Nat).at t) with
  | .bend x => controls x.cubics
  | _ => []

/-- The same at the exact eased progress: the truth a browser's straight reading is held to. -/
def truth (a b : Tube) (via : Option Tube) (timing : Transition) (t : Nat) : List Vec :=
  controls (Bend.exactAt a b via timing t).cubics

/-- The moments of a span, `n` steps of it. -/
def evenly (span : Nat × Nat) (n : Nat) : List Nat :=
  (List.range (n + 1)).map fun k => span.1 + k * (span.2 - span.1) / max 1 n

-- the pipe's sag from an empty load to three waiting, through a pose past its rest, as the Queue loads
def sag₀ : Tube := sag (8 / 1000)
def sag₃ : Tube := sag (143 / 1000)
def sagVia : Tube := sag (143 / 1000 + 135 / 1000 * 35 / 100)
def loading : Transition := { delay := 520, duration := 480, ease := settle }
def loadBend : Change := .bend sag₀ sag₃ (some sagVia)

-- its moments at a tenth of a pixel: sixteen, the pose's turn between 628 and 629
#guard Bend.momentsOf loadBend loading (1 / 10) =
  [520, 544, 568, 593, 616, 628, 629, 650, 672, 696, 726, 764, 811, 881, 989, 1000]
-- finite evaluation: at every whole moment between them, every control point of the straight reading of
-- the kit's samples stands within a tenth of a pixel of the exact bend
#guard chordGap (model loadBend loading) (truth sag₀ sag₃ (some sagVia) loading)
  (Bend.momentsOf loadBend loading (1 / 10)) ≤ 1 / 100
-- control: lean4-effect4's 21 even moments miss the pose's turn and cut more than half a pixel off it
#guard chordGap (model loadBend loading) (truth sag₀ sag₃ (some sagVia) loading) (evenly (520, 1000) 20) > 1 / 4

-- the sag as the Queue unloads, from three waiting to two, through a pose short of its rest
def sag₂ : Tube := sag (98 / 1000)
def unloading : Transition := { delay := 120, duration := 760, ease := settle }
def unloadBend : Change := .bend sag₃ sag₂ (some (sag (98 / 1000 - 45 / 1000 * 35 / 100)))
#guard (Bend.momentsOf unloadBend unloading (1 / 10)).length = 10
#guard chordGap (model unloadBend unloading) (truth sag₃ sag₂ (some (sag (98 / 1000 - 45 / 1000 * 35 / 100))) unloading)
  (Bend.momentsOf unloadBend unloading (1 / 10)) ≤ 1 / 100

-- S23's bend into an S under an easing slow at both ends: the bound asks 77 moments
def sTiming : Transition := { duration := 1000, ease := .cubic 0 1000 }
#guard (Bend.momentsOf (.bend straightRun esse none) sTiming (1 / 10)).length = 77
-- control: there the kit's own reading, which rounds the eased progress down to a thousandth, stands more
-- than a tenth of a pixel off the exact bend, here at the moment 999; so the written film keeps `ε` only
-- with that rounding
#guard gapOf (model (.bend straightRun esse none) sTiming 999) (truth straightRun esse none sTiming 999) > 1 / 100

-- a tube moved 100 down with no bend: its start moves, and the velocity counts it
def lower : Tube := { straightRun with start := ⟨40, 170⟩ }
#guard (Bend.momentsOf (.bend straightRun lower none) sTiming (1 / 10)).length > 2
-- finite evaluation: at every whole moment between them within a tenth of a pixel of the exact move and
-- the kit's rounding, the velocity of 100 over a thousand: two tenths
#guard chordGap (model (.bend straightRun lower none) sTiming) (truth straightRun lower none sTiming)
  (Bend.momentsOf (.bend straightRun lower none) sTiming (1 / 10)) ≤ 4 / 100
-- control: its two ends alone, which a velocity blind to the start gave, stand far off it
#guard chordGap (model (.bend straightRun lower none) sTiming) (truth straightRun lower none sTiming) [0, 1000] > 1

/-! ## A swell moved along a straight run -/

def profile : List Cubic := (Profile.cubics .trapezoid).getD []
def swell : Stretch := ⟨34, 18, 22, 18, 9⟩

/-- Reader: a swell on a straight run that starts 100 farther is the swell, moved. -/
example : straightBulge (⟨20, 60⟩ + ⟨100, 0⟩) ⟨1, 0⟩ swell profile =
    (straightBulge ⟨20, 60⟩ ⟨1, 0⟩ swell profile).map (Cubic.move ⟨100, 0⟩) :=
  straightBulge_move _ _ _ _ _

-- finite evaluation: the outline's control points are affine in the top, so a browser that goes
-- straight from the outline of one top to another's draws the outline of each top between
def outlineTop (top : Rat) : List Vec := controls (straightBulge ⟨20, 60⟩ ⟨1, 0⟩ { swell with top := top } profile)
#guard [1 / 4, 1 / 2, 3 / 4].all fun l =>
  (List.zipWith (fun p q => p.lerp q l) (outlineTop 18) (outlineTop 26)) == outlineTop (18 + l * 8)

/-- A pipe of 20 along the axis, and S24's bulb round a unit 120 along it. -/
def pipe : Tube := straight ⟨0, 60⟩ 0 20 320

/-- Reader: a bulb on a straight run moved 40 along it is the bulb, its disc and notches moved. -/
example : Join.bulbOn (⟨120, 60⟩ + ⟨40, 0⟩) 0 20 60 14 =
    ((Join.bulbOn ⟨120, 60⟩ 0 20 60 14).1.similar 1 ⟨40, 0⟩, (Join.bulbOn ⟨120, 60⟩ 0 20 60 14).2.map (Notch.similar 1 ⟨40, 0⟩)) :=
  Join.bulbOn_move _ _ _ _ _ _ _

-- finite evaluation: against the part of the pipe that holds it, the bulb's webs are those of
-- `Join.bulb` on the whole pipe, at three places
#guard [80, 120, 200].all fun (x : Rat) =>
  Join.webs (Join.bulbOn ⟨x, 60⟩ 0 20 60 14).2 == Join.webs (Join.bulb pipe x 14).2
-- and they are not empty: each of the four notches is blended
#guard (Join.webs (Join.bulbOn ⟨120, 60⟩ 0 20 60 14).2).length = 4
-- finite evaluation: the webs and curves that `Join.pairs` draws for the bulb moved 40 along the run are
-- those of the bulb, moved
#guard Join.pairs (Join.bulbOn (⟨120, 60⟩ + ⟨40, 0⟩) 0 20 60 14).2 ==
  (Join.pairs (Join.bulbOn ⟨120, 60⟩ 0 20 60 14).2).map fun wc =>
    (wc.1.map (Cubic.move ⟨40, 0⟩), wc.2.map (Cubic.move ⟨40, 0⟩))

end WhatwgTest.Svg.Share
