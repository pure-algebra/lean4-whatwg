import Whatwg.Html.Node.SvgFilm
import Whatwg.Html.Node.SvgBoard
import Whatwg.Svg.Geometry.Tube.Stage
import Whatwg.Svg.Geometry.Tube.Rows

/-!
# WhatwgTest.Html.SvgFilm

The battery of the film writer of slice S25 (`Whatwg/Html/Node/SvgFilm.lean`), of the staged changes of
tubes (`Whatwg/Svg/Geometry/Tube/Stage.lean`) and of a film's stream rows
(`Whatwg/Svg/Geometry/Tube/Rows.lean`). Each line is a reader (a law at a real carrier), a control (a red
case that shows why a premise stands or where a law stops) or a finite evaluation that no theorem covers.
The fixture of the Queue's shape, whose two films' bytes the receipt reports, is `workshop/FilmProbe.lean`.
The light board of `Whatwg/Html/Node/SvgBoard.lean` is read at the end.
-/

namespace WhatwgTest.Html.SvgFilm

open Whatwg.Html
open Whatwg.Svg.Value
open Whatwg.Svg.Value.Tube
open Whatwg.Svg.Scene (Transition Easing)

def pi : Rat := Angle.pi
def straightRun : Tube := ⟨⟨40, 70⟩, 0, 0, [⟨240, 0⟩]⟩
def esse : Tube := ⟨⟨40, 70⟩, 0, 0, [⟨60, 0⟩, ⟨24 * pi / 2, -(pi / 2)⟩, ⟨40, 0⟩, ⟨24 * pi / 2, pi / 2⟩, ⟨60, 0⟩]⟩

/-! ## Two values and a spline -/

-- a cubic easing with both heights in `[0, 1000]` is written as a spline; control: the `back` easing,
-- whose first height is 1567, is not, since SMIL refuses a control point outside `[0, 1]`
#guard Smil.splineHeights (.cubic 420 1000) = some (420, 1000)
#guard Smil.splineHeights Easing.backOut = none
-- control: a stops easing keeps its samples
#guard Smil.splineHeights Easing.linear = none

def look : Smil.Look := {}
def eased : Transition := { delay := 100, duration := 800, ease := .cubic 420 1000 }

-- a width and a window with no pose between, under it, take two values; control: a window through a pose
-- and a swell keep their samples
#guard (Smil.splineOf look (⟨0, .width 6 14, eased⟩ : Track Nat)).map (·.1.length) = some 1
#guard (Smil.splineOf look (⟨0, .window (0, 40) (180, 60) none, eased⟩ : Track Nat)).map (·.1.length) = some 2
#guard (Smil.splineOf look (⟨0, .window (0, 40) (180, 60) (some (200, 60)), eased⟩ : Track Nat)).isNone
#guard (Smil.splineOf look (⟨0, .swell 6 4, eased⟩ : Track Nat)).isNone

/-- Reader: half way through the transition, the kit's width is the spline's at the eased progress, that
progress rounded down to a thousandth. -/
example : (⟨0, .width 6 14, eased⟩ : Track Nat).at 500 =
    .width (lerp 6 14 (((1000 * Easing.cubicExact 420 1000 (((500 - 100 : Nat) : Rat) / (800 : Rat))).floor : Rat) / 1000)) :=
  Smil.spline_reading 0 6 14 eased 420 1000 rfl 500 (by decide) (by decide)

/-- Reader: the rise of a swell, up as `2u - u²` and down as `1 - u²`, at a quarter of each half. -/
example : 3 * (2 / 3) * (1 / 4 : Rat) * (1 - 1 / 4) * (1 - 1 / 4) + 3 * 1 * (1 / 4) * (1 / 4) * (1 - 1 / 4) +
    (1 / 4) * (1 / 4) * (1 / 4) = 4 * ((1 / 4) / 2) * (1 - (1 / 4) / 2) :=
  Smil.rise_up (1 / 4)

-- the moments of a keyed animation are written as shares of its span
#guard (Smil.animateAt {} 0 (0, 1000) "d" [0, 250, 1000] ["a", "b", "c"]).map (fun n => match n.toRaw with
  | .element _ attrs _ => (attrs.lookup "values", attrs.lookup "keyTimes")
  | _ => (none, none)) == [(some "a;b;c", some "0;0.25;1")]

/-! ## The two writers -/

def line : Mark String := { key := "L", tube := straightRun, width := 0 }
def stroke : Mark String := { key := "s", tube := straightRun, width := 6, window := some (0, 40) }
def other : Mark String := { key := "t", tube := straightRun, width := 6, window := some (100, 40) }
def bendTiming : Transition := { duration := 1000, ease := .cubic 0 1000 }
def film : Film String :=
  { lines := [line], strokes := [stroke, other], follows := [("s", "L"), ("t", "L")],
    steps := [[⟨"L", .bend straightRun esse none, bendTiming⟩, ⟨"s", .bend straightRun esse none, bendTiming⟩,
               ⟨"s", .window (0, 40) (180, 60) none, eased⟩,
               -- the red control: the second stroke takes the bend on its own timing
               ⟨"t", .bend straightRun esse none, eased⟩]] }

/-- The tags of a forest's top elements. -/
def tags (ns : List SvgNode) : List String := ns.filterMap fun n => match n.toRaw with
  | .element t _ _ => some t
  | _ => none

-- the unshared film writes a path for each stroke; the shared film writes the line once, a `use` for the
-- stroke that shares it, and a path of its own for the one that does not (the red control)
#guard tags (Smil.filmAlone look {} film) = ["path", "path"]
#guard tags (Smil.filmShared look {} film "f") = ["defs", "use", "path"]
#guard film.shares line stroke ∧ !film.shares line other

/-- Reader: for the stroke that shares the line, the line's definition writes the stroke's own `d` text at
every moment, and its `use` the stroke's own width, dash and offset texts. -/
example (t : Nat) :
    Smil.lineText look ((film.base line 0).under (film.steps.getD 0 []) t).tube =
        Smil.lineText look (film.reading stroke 0 t).tube ∧
      Smil.scalarTexts look (film.sharedReading line stroke 0 t) = Smil.scalarTexts look (film.reading stroke 0 t) :=
  Smil.shared_values look film (line := line) (s := stroke) ⟨rfl, fun trs h => by
    simp only [film, List.mem_cons, List.mem_nil_iff, or_false] at h
    rw [h]
    rfl⟩ 0 t

/-! ## A swell moved by a translation -/

def swell : Smil.Swell :=
  { o := ⟨20, 60⟩, d := ⟨1, 0⟩, stretch := ⟨34, 18, 18, 18, 9⟩, from_ := 10, to := 270, peak := 8, step := 0,
    timing := eased, profile := (Profile.cubics .trapezoid).getD [] }

/-- Reader: the swell's outline at its first place, moved by the distance it has come, is its outline
where it stands. -/
example : (swell.outlineAt swell.from_ 22).map (Cubic.move (Vec.scale (140 - swell.from_) swell.d)) =
    swell.outlineAt 140 22 :=
  Smil.Swell.moved_reading swell 140 22

-- the moved swell writes its rise as one spline animation of three outlines and its place as one
-- translation of two values; the swell written at each moment writes eleven outlines
#guard (swell.moved look {}).children.length = 2
#guard (swell.alone look {}).children.length = 1

-- thinning: with `ε = 0` a run on one line keeps its ends alone, and the reading through the kept samples
-- is the reading through all of them; within a tenth, a slowing move keeps fewer samples
def evenRun : List (Rat × Rat) := (List.range 11).map fun (k : Nat) => ((k : Rat) / 10, 3 * k)
#guard Smil.thinWithin 0 evenRun = [(0, 0), (1, 30)]
def slowing : List (Rat × Rat) := (List.range 21).map fun (k : Nat) => ((k : Rat) / 20, 100 * (1 - (1 - (k : Rat) / 20) ^ 3))
#guard (Smil.thinWithin 0 slowing).length = 21
#guard (Smil.thinWithin (1 / 10) slowing).length < 21
-- finite evaluation: at every sample, the straight reading through the samples kept within a tenth stands
-- within a tenth of the sample
#guard slowing.all fun pr =>
  Tube.size (((Tube.lerpAt ((Smil.thinWithin (1 / 10) slowing).map fun kv => (kv.1, [kv.2])) pr.1).headD 0) - pr.2) ≤ 1 / 10

/-- A swell carried on a track: its place moving evenly, its top rising over four samples, held over
thirteen, and falling over four. -/
def carried : Smil.Swell :=
  { swell with track := (List.range 21).map fun (k : Nat) =>
      (10 + 13 * (k : Rat), 18 + (if k < 4 then 2 * k else if k > 16 then 2 * (20 - k) else 8)) }

-- its place on one line and its top on three: the moved swell keeps two places and four tops of 21
#guard (carried.moved look {}).children.length = 2
#guard (carried.moved look {}).children.map (fun n => match n.toRaw with
  | .element _ attrs _ => ((attrs.lookup "values").map fun v => (v.splitOn ";").length).getD 0
  | _ => 0) = [4, 2]

/-- S24's bulb round a unit carried along a straight pipe of 20, its radius rising from 13 by 3. -/
def bulb : Smil.Bulb :=
  { o := ⟨20, 60⟩, heading := 0, width := 20, reach := 60, radius := 13, peak := 3, from_ := 40, to := 280,
    step := 0, timing := eased }

/-- Reader: the bulb's interiors at its first place, moved by the distance it has come, are its interiors
where it stands. -/
example : (bulb.shapes bulb.from_ 15).map (Option.map (List.map (Cubic.move (Vec.scale (160 - bulb.from_) bulb.dir)))) =
    bulb.shapes 160 15 :=
  Smil.Bulb.moved_reading bulb 160 15

-- finite evaluation: at the radii of its rise, the bulb's disc and all four webs are drawn, so every
-- moment of its film writes five shapes with the same commands
#guard [13, 14, 15, 16].all fun (R : Rat) => (bulb.shapes bulb.from_ R).all Option.isSome
#guard (bulb.moved look {}).length = 5 ∧ (bulb.alone look {}).length = 5
-- the moved bulb's shapes each take one animation of their radius and one translation
#guard (bulb.moved look {}).all fun d => d.children.length = 2

/-! ## Staged changes of tubes -/

/-- Two strokes and an order: the stroke `a` before the stroke `b`. -/
def before (x y : String) : Prop := x = "a" ∧ y = "b"
instance (x y : String) : Decidable (before x y) := inferInstanceAs (Decidable (_ ∧ _))
def rank (k : String) : Nat := if k = "b" then 1 else 0
def motion : List (Track String) :=
  [⟨"b", .width 6 14, { duration := 600 }⟩, ⟨"a", .bend straightRun esse none, { duration := 800 }⟩]

-- control: as given, the two overlap, and the motion does not respect the order
#guard !decide (Tube.Respects before motion)
-- placed in the windows of their ranks, it does
#guard decide (Tube.Respects before (slotted motion 0 500 rank))

/-- Reader: tracks placed by rank keep the order, since the order follows the ranks. -/
example : Tube.Respects before (slotted motion 0 500 rank) :=
  slotted_respects before motion 0 500 rank (fun x y h => by
    simp only [before] at h
    simp only [rank, h.1, h.2]
    decide) (by decide)

/-- Reader: a reduced bend stands at its second tube at every moment. -/
example (e : Int) : (Change.bend straightRun esse none).reduced.at e = .bend esse :=
  Change.reduced_bend straightRun esse none e

/-- Reader: the reduced motion keeps the order the slotted motion keeps. -/
example : Tube.Respects before (reduced (slotted motion 0 500 rank)) :=
  reduced_respects before _ (by decide)

/-- A run of two pictures under the plan that follows each stroke. -/
def reel : Tube.Reel String :=
  { plan := Plan.follow { duration := 800 }, first := [stroke], rest := [[{ stroke with tube := esse, width := 10 }]] }

/-- Reader: at the joint, the run is the step's end. -/
example : reel.at 1000 = (reel.picture 1).map (fun m => m.under (reel.step 0) 1000) := Reel.at_joint reel 0

/-- Reader: under the plan that follows each stroke, the run at its joint is the picture there. -/
example : reel.at 1000 = reel.picture 1 :=
  Reel.at_joint_follow { duration := 800 } [stroke] [[{ stroke with tube := esse, width := 10 }]] 0 (by decide)
    ⟨rfl, rfl⟩ (fun j => by
      cases j with
      | zero => exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
      | succ j => cases j <;> exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
    (fun o m ho hm _ => by
      simp only [Whatwg.Svg.Scene.Reel.pictureOf, List.mem_cons, List.mem_nil_iff, or_false] at ho hm
      subst ho
      subst hm
      exact ⟨by decide, rfl⟩)
-- control: a stroke that leaves the run is not drawn at the joint
#guard (({ reel with rest := [[]] } : Tube.Reel String).at 1000).length = 0

/-! ## A film as stream rows -/

/-- Reader: the straight reading of an animation's rows at any moment is SMIL's linear reading. -/
example (T : Rat) :
    Rows.at (rowsOf 500 800 [0, 1 / 4, 1] [[0], [10], [30]]) T = linearAt 500 800 [0, 1 / 4, 1] [[0], [10], [30]] T :=
  rows_at 500 800 (by decide) _ _ T

/-- The rows of the battery film's sharing stroke at the moments the writer samples its tracks. -/
def strokeRows : List (Rat × List Rat) := film.rows stroke 1000 fun trs => Smil.moments (Smil.spanOf trs) 20

-- finite evaluation: a row at each of the 21 moments of the step, in increasing moments, each the
-- stroke's reading there: its width, its window's flag and two numbers, and the 80 of its centreline's
-- ten cubics, since the mix has five pieces
#guard strokeRows.length = 21
#guard (strokeRows.zip strokeRows.tail).all fun ab => ab.1.1 < ab.2.1
#guard strokeRows.all fun r => r.2.length = 84
-- finite evaluation against the writer: the rows' window starts are the dash offsets the stroke alone
-- writes, value by value, at the same moments
#guard (strokeRows.map fun r => Smil.numText look (-(r.2.getD 2 0))) ==
  (match (Smil.alone look {} film stroke).toRaw with
   | .element _ _ anims => (anims.filterMap fun a => match a with
       | .element _ attrs _ =>
         if attrs.lookup "attributeName" == some "stroke-dashoffset" then attrs.lookup "values" else none
       | _ => none).headD "" |>.splitOn ";"
   | _ => [])
#guard (strokeRows.head?.map (·.1)) = some 0 ∧ (strokeRows.getLast?.map (·.1)) = some 1000

-- finite evaluation: half way between the first two rows, the reading is half way between their values
#guard Rows.at (rowsOf 500 800 [0, 1 / 4, 1] [[0], [10], [30]]) 600 = [5]
-- before the first row the first value, after the last the last (the animation holds its end)
#guard Rows.at (rowsOf 500 800 [0, 1 / 4, 1] [[0], [10], [30]]) 0 = [0] ∧
  Rows.at (rowsOf 500 800 [0, 1 / 4, 1] [[0], [10], [30]]) 2000 = [30]

/-! ## A light board -/

/-- A peg's marking over eight ticks: unlit, lit for three, unlit, lit for two, unlit. -/
def peg : List String := ["0", "1", "1", "1", "0", "1", "1", "0"]

/-- Reader: written as its changes and read back tick by tick, the marking is itself. -/
example : Smil.replay "" (Smil.changesOf peg) peg.length = peg := Smil.replay_changesOf "" peg

-- only the five ticks where it changes are written, as one discrete animation over the eight
#guard Smil.changesOf peg = [(0, "0"), (1, "1"), (4, "0"), (5, "1"), (7, "0")]
#guard (Smil.marking {} 0 125 "opacity" peg).map (fun n => match n.toRaw with
  | .element _ attrs _ => (attrs.lookup "values", attrs.lookup "keyTimes", attrs.lookup "calcMode", attrs.lookup "dur")
  | _ => (none, none, none, none)) = [(some "0;1;0;1;0", some "0;0.125;0.5;0.625;0.875", some "discrete", some "1000ms")]
-- control: a peg that never changes writes nothing
#guard Smil.marking {} 0 125 "opacity" ["1", "1", "1"] = []

-- one cadence for a lane of four pegs, each a tick later than the one before: one animation each, its
-- beginning delayed by its phase
#guard (Smil.phased {} 0 125 "opacity" ["1", "0", "0", "0"] [(0, 0), (1, 1), (2, 2), (3, 3)] 6).map (fun kn =>
  kn.2.map fun n => match n.toRaw with
    | .element _ attrs _ => (attrs.lookup "begin", attrs.lookup "repeatCount")
    | _ => (none, none)) =
  [[(some "500ms", some "6")], [(some "625ms", some "6")], [(some "750ms", some "6")], [(some "875ms", some "6")]]

-- the dash pattern of a lane's slots: lit runs as dashes, unlit as gaps, from a dash and of an even count
#guard (Smil.dashRuns 10 [true, false, false, true, true, false]) = [10, 20, 20, 10]
#guard (Smil.dashRuns 10 [false, true]) = [0, 10, 10, 0]
#guard (Smil.dashRuns 10 [true, true, false, true]) = [20, 10, 10, 0]
-- finite evaluation: read back as slots, each dash pattern is its lane's pattern
#guard [[true, false, false, true, true, false], [false, true], [true, true, false, true], [false, false, true],
    [true]].all fun p => Smil.dashSlots 10 (Smil.dashRuns 10 p) == p

/-- Reader: the runs of a lane's pattern read back as the pattern. -/
example : Smil.expand (Smil.runsOf [true, false, false, true]) = [true, false, false, true] :=
  Smil.expand_runsOf _

/-- Reader: the chaser's offset at each tick of its period is one slot further back. -/
example : Smil.replay "" (Smil.ticked 0 (Smil.chaserOffsets 10 4)) 4 = Smil.chaserOffsets 10 4 :=
  Smil.chaser_offsets 10 4 3

#guard Smil.chaserOffsets 10 4 = ["0", "-10", "-20", "-30"]

end WhatwgTest.Html.SvgFilm
