import Whatwg.Html.Node.SvgFilm
import Whatwg.Html.Node.SvgBoard
import Whatwg.Html.Node.SvgCasing
import Whatwg.Svg.Geometry.Tube.Moments
import Whatwg.Html.Print.Picture

/-! A probe of cheap films (slice S25 of `docs/SVG-PACKAGE-PLAN.md`, section 5.18). Run it from the
repository root after `lake build`:

    lake env lean workshop/FilmProbe.lean

**The fixture of the Queue's shape.** lean4-effect4's capacity-13 Queue film
(`tools/view/out/docs/tubes.html` of that repository, measured by its slice M1 at `9cc3ae42d`): a pipe
that sags under what waits in it, a vessel of thirteen slots and an outlet, each message a stroke on each
of the three tubes, carried from slot to slot under the pen's `settle` easing with a stagger, a swell round
each moving message in each straight tube it passes, and the inlet's cased body bending when the load on it
changes; 27 pictures, 26 steps, the run of the pen's scene: sixteen offers (three wait), six takes, four
offers. In the vessel a swell is carried as the pen's law carries a unit: its place and its rise sampled at
21 moments, the rise read from the unit's speed (`carriedTrack`); in the outlet a swell bumps as the pen's
eased events do. Its geometry is simpler than the pen's (no physics, no valve, no takers), and its counts
are of the same order.

It writes two films of the fixture, `queue-alone.svg` (every stroke alone and every swell written at each
moment, as the pen writes them today) and `queue-shared.svg` (each line once, each stroke a `use`, each
swell on a straight piece moved by a translation, each bend at the greedy moments of its bound), and prints their bytes
and what they hold. It also writes `index.html`, the probe page for WebKit and Firefox: the three new SVG
features, each drawn twice over itself, the unshared writing in red and the shared in blue, so a browser
that plays both alike shows one purple stroke at every moment. No module imports this file, and no gate
reads its output. -/

open Whatwg.Html
open Whatwg.Svg.Value
open Whatwg.Svg.Value.Tube
open Whatwg.Svg.Scene (Transition Easing)

def dir : String := "docs/research/2026-10-13-s25-probe"
def ink : Rgb := .ofNat 0x1b1b1b
def ground : Rgb := .ofNat 0xf4efe6
def casing : Svg.Casing := ⟨.rgb ink, .rgb ground, 1⟩

/-- lean4-effect4's `settle` (`tools/Tools/View/Tube/Draw.lean`): a critical spring as 21 stops. -/
def settle : Easing :=
  .stops [0, 54, 170, 305, 437, 554, 653, 734, 798, 849, 888, 918, 940, 957, 970, 979, 986, 992, 995, 998, 1000]

/-! ## The fixture -/

def PIPE : Rat := 20
def VESSEL : Rat := 28
def UNIT : Rat := 10
def CAP : Nat := 13
def inLen : Rat := 256
def vLen : Rat := 170
def oLen : Rat := 200
/-- Where each tube starts along the line of tubes. -/
def starts : List Rat := [0, inLen, inLen + vLen]
def names : List String := ["in", "vessel", "out"]

/-- The inlet's slope at its inflections under a load of `n`. -/
def slope (n : Nat) : Rat := min (24 / 100) (8 / 1000 + 45 / 1000 * n)

/-- The inlet at a slope: three arcs that turn `β`, `-2β`, `β`, level at both ends. -/
def inletAt (β : Rat) : Tube := ⟨⟨-40, 30⟩, 0, PIPE, [⟨inLen / 4, β⟩, ⟨inLen / 2, -2 * β⟩, ⟨inLen / 4, β⟩]⟩
def vessel : Tube := straight ⟨216, 30⟩ 0 VESSEL vLen
def outlet : Tube := straight ⟨386, 30⟩ 0 PIPE oLen

/-- A marking: the messages held, front first, and those that wait. -/
structure Marking where
  held : List Nat
  waiting : List Nat
  deriving Inhabited

/-- The run of the pen's scene: sixteen offers, six takes, four offers. -/
def run : List Marking :=
  let offer (m : Marking) (x : Nat) : Marking :=
    if m.held.length < CAP then { m with held := m.held ++ [x] } else { m with waiting := m.waiting ++ [x] }
  let take (m : Marking) : Marking :=
    match m.waiting with
    | w :: ws => { held := m.held.drop 1 ++ [w], waiting := ws }
    | [] => { m with held := m.held.drop 1 }
  let ops : List (Option Nat) := (List.range 16).map (fun i => some (i + 1)) ++ List.replicate 6 none ++
    [some 17, some 18, some 19, some 20]
  (ops.foldl (fun (acc : List Marking) op =>
    let m := acc.getLast?.getD ⟨[], []⟩
    acc ++ [match op with | some x => offer m x | none => take m]) [⟨[], []⟩])

def messages : List Nat := (List.range 20).map (· + 1)

/-- Where a message's unit starts along the line of tubes, given the messages seen before. -/
def place (m : Marking) (seen : List Nat) (x : Nat) : Rat :=
  match m.held.idxOf? x, m.waiting.idxOf? x with
  | some i, _ => inLen + vLen - 20 - UNIT * (i + 1)
  | none, some k => inLen - 30 - UNIT * (k + 1)
  | none, none => if seen.contains x then inLen + vLen + oLen + 20 else -20

/-- The messages seen in the run up to the picture `i`. -/
def seenBy (i : Nat) : List Nat :=
  ((run.take i).flatMap fun m => m.held ++ m.waiting).eraseDups

def key (x : Nat) (j : Nat) : String := s!"m{x}@{names.getD j ""}"

/-- A message's timing in the step to `m`: the front first, each behind it a little later. -/
def timingOf (m : Marking) (x : Nat) : Transition :=
  let rank := ((m.held ++ m.waiting).idxOf? x).getD 0
  let d := 70 * rank
  { delay := d, duration := 1000 - min 700 d, ease := settle }

/-- The inlet's bend in the step from `a` to `b`, through a pose past its rest. -/
def sagTiming (n₀ n₁ : Nat) : Transition :=
  if n₁ > n₀ then { delay := 520, duration := 480, ease := settle } else { delay := 120, duration := 760, ease := settle }

def sagChange (n₀ n₁ : Nat) : Change :=
  .bend (inletAt (slope n₀)) (inletAt (slope n₁)) (some (inletAt (slope n₁ + (slope n₁ - slope n₀) * 35 / 100)))

/-- The tracks of the step from the picture `i` to the next. The stroke of message 1 on the inlet takes
the bend on its own move's timing: the red control, which the shared film refuses to share. -/
def stepTracks (i : Nat) : List (Track String) :=
  let a := run.getD i default
  let b := run.getD (i + 1) default
  let n₀ := a.waiting.length
  let n₁ := b.waiting.length
  let bends : List (Track String) := if n₀ == n₁ then [] else
    ⟨"in", sagChange n₀ n₁, sagTiming n₀ n₁⟩ :: messages.map fun x =>
      ⟨key x 0, sagChange n₀ n₁, if x == 1 then timingOf b x else sagTiming n₀ n₁⟩
  let moves : List (Track String) := messages.flatMap fun x =>
    let s₀ := place a (seenBy i) x
    let s₁ := place b (seenBy (i + 1)) x
    if s₀ == s₁ then [] else
    (List.range 3).map fun j =>
      let o := starts.getD j 0
      ⟨key x j, .window (s₀ - o, UNIT) (s₁ - o, UNIT) none, timingOf b x⟩
  bends ++ moves

/-- The strokes as they stand when the film starts, and the lines. -/
def strokes : List (Mark String) := messages.flatMap fun x =>
  (List.range 3).map fun j =>
    { key := key x j, tube := [inletAt (slope 0), vessel, outlet].getD j vessel, width := UNIT - 2,
      window := some (-20 - starts.getD j 0, UNIT) }

def lines : List (Mark String) :=
  [{ key := "in", tube := inletAt (slope 0), width := 0 }, { key := "vessel", tube := vessel, width := 0 },
   { key := "out", tube := outlet, width := 0 }]

def film : Film String :=
  { lines, strokes, steps := (List.range (run.length - 1)).map stepTracks
    follows := messages.flatMap fun x => (List.range 3).map fun j => (key x j, names.getD j "") }

/-- **A carried swell's track**: 21 samples of its place, the unit's move under `settle` clamped to the
tube, and of its top, the peak times the unit's speed there over its mean speed, at most the peak. -/
def carriedTrack (p₀ p₁ : Rat) (clamp : Rat → Rat) (top peak : Rat) : List (Rat × Rat) :=
  let at_ (k : Nat) : Rat := p₀ + (p₁ - p₀) * Tube.easingExact settle ((k : Rat) / 20)
  let mean : Rat := max (1 / 1000) (Tube.size (p₁ - p₀) / 20)
  (List.range 21).map fun k =>
    let speed := Tube.size (at_ (min 20 (k + 1)) - at_ (k - 1)) / (if k == 0 || k == 20 then 1 else 2)
    (clamp (at_ k), top + peak * min 1 (speed / mean))

/-- The swells of the step `i`: round each moving message, in each straight tube its move crosses. -/
def swells (i : Nat) : List Smil.Swell :=
  let a := run.getD i default
  let b := run.getD (i + 1) default
  messages.flatMap fun x =>
    let s₀ := place a (seenBy i) x
    let s₁ := place b (seenBy (i + 1)) x
    if s₀ == s₁ then [] else
    [(1, vessel, VESSEL, vLen), (2, outlet, PIPE, oLen)].filterMap fun (j, t, w, len) =>
      let o := starts.getD j 0
      let lo := min s₀ s₁ - o
      let hi := max s₀ s₁ - o
      let sl := UNIT + 24
      if hi + UNIT < 0 ∨ len < lo then none else
      let clamp (p : Rat) : Rat := max 0 (min (len - sl) (p - 12))
      let sw : Smil.Swell :=
        { o := t.start, d := ⟨1, 0⟩, stretch := ⟨sl, w - 2, w - 2, w - 2, 9⟩, from_ := clamp (s₀ - o),
          to := clamp (s₁ - o), peak := 4, step := i, timing := timingOf b x,
          profile := (Profile.cubics .trapezoid).getD [] }
      -- in the vessel a swell is carried, as the pen's law carries a unit: its place sampled on the
      -- unit's move at 21 moments, its rise the peak times its speed over the mean speed, at most the peak
      if j == 1 then some { sw with track := carriedTrack (s₀ - o) (s₁ - o) clamp (w - 2) 4 } else some sw

def allSwells : List Smil.Swell := (List.range (run.length - 1)).flatMap swells

/-- The inlet's cased body: its interior at each moment of a bend, at `moments` steps. -/
def inletBody (look : Smil.Look) (play : Smil.Play) (at_ : List (Track String) → List Nat) : Svg.Def :=
  let line : Mark String := { key := "in", tube := inletAt (slope 0), width := 0 }
  ⟨.path, [.attr .d (.path (Smil.curves ((inletAt (slope 0)).outline (PIPE / 2 - 1)) look.places))],
    (List.range film.steps.length).flatMap fun i =>
      let bends := (Smil.own "in" (film.steps.getD i [])).filter (·.change.moves)
      if bends.isEmpty then [] else
      let sp := Smil.spanOf bends
      let ts := at_ bends
      Smil.animateAt play (i * play.beat) sp "d" ts
        (ts.map fun t => Smil.curvesText (((film.base line i).under (film.steps.getD i []) t).tube.outline
          (PIPE / 2 - 1)) look.places)⟩

/-- The moments of the inlet's bend in the step `i`, for its centre line or for its outline. -/
def bendMoments (extra : Rat) (i : Nat) : List Nat :=
  Smil.bendMoments (1 / 10) extra 20 ((Smil.own "in" (film.steps.getD i [])).filter (·.change.moves))

def look : Smil.Look := {}
def play : Smil.Play := { replay := some "f" }

def frame (children : List SvgNode) : SvgNode :=
  Svg.svg [.attr .width (.user (.ofNat 640)), .attr .height (.user (.ofNat 80)), .attr .viewBox (ViewBox.ofSize 640 80),
    .ident "f"]
    (Svg.box (.ofSize ⟨0, 0⟩ 640 80) [.fill (.rgb ground)] :: children)

/-- **The unshared film**: as lean4-effect4's pen writes it. -/
def queueAlone : SvgNode :=
  frame (Svg.withDefs "qa" do
    let body ← Svg.Defs.add .shape (inletBody look play fun bends => Smil.moments (Smil.spanOf bends) 20)
    let sws ← allSwells.mapM fun sw => Svg.Defs.add .shape (sw.alone look play)
    let interiors := body :: sws
    pure (interiors.map (fun r => Svg.use r ⟨0, 0⟩ (casing.casingAttrs 3)) ++
      interiors.map (fun r => Svg.use r ⟨0, 0⟩ [.fill casing.ground, .stroke .none]) ++
      Smil.filmAlone look play film))

/-- **The shared film**. -/
def queueShared : SvgNode :=
  frame (Svg.withDefs "qs" do
    let body ← Svg.Defs.add .shape (inletBody look play (Smil.bendMoments (1 / 10) (PIPE / 2) 20))
    let sws ← allSwells.mapM fun sw => Svg.Defs.add .shape (sw.moved look play)
    let interiors := body :: sws
    pure (interiors.map (fun r => Svg.use r ⟨0, 0⟩ (casing.casingAttrs 3)) ++
      interiors.map (fun r => Svg.use r ⟨0, 0⟩ [.fill casing.ground, .stroke .none]) ++
      Smil.filmShared look play film "ql"))

/-! ## The films, written and measured -/

#eval do
  IO.FS.createDirAll dir
  let t0 ← IO.monoMsNow
  let a ← IO.lazyPure fun _ => queueAlone.renderXmlUnchecked
  IO.FS.writeFile s!"{dir}/queue-alone.svg" a
  let t1 ← IO.monoMsNow
  let b ← IO.lazyPure fun _ => queueShared.renderXmlUnchecked
  IO.FS.writeFile s!"{dir}/queue-shared.svg" b
  let t2 ← IO.monoMsNow
  IO.println s!"the unshared film: {a.utf8ByteSize} bytes, computed and written in {t1 - t0} ms"
  IO.println s!"the shared film: {b.utf8ByteSize} bytes, computed and written in {t2 - t1} ms"
  IO.println s!"pictures {run.length}, steps {film.steps.length}, strokes {strokes.length}, swells {allSwells.length}"
  IO.println s!"strokes that share their line: {(strokes.filter fun s => match film.lineOf s with | some l => film.shares l s | none => false).length}"
  let counts (extra : Rat) : List Nat := ((List.range film.steps.length).map fun i => (bendMoments extra i).length).filter (· != 21)
  IO.println s!"the inlet's bend moments per step (centre line): {counts 0}"
  IO.println s!"the inlet's bend moments per step (outline): {counts (PIPE / 2)}"

/-! ## The probe page: each new feature drawn twice over itself -/

def red : Smil.Look := { ink := .rgb (.ofNat 0xd02020) }
def blue : Smil.Look := { ink := .rgb (.ofNat 0x2f6fd0) }
def still : Smil.Play := { lead := 0 }
def pi : Rat := Angle.pi

/-- A stroke on a line that bends from a straight run into an S, its window carried along it under a
cubic easing and its width under another: the line's `d` animated, the stroke a `use` of it with its
own spline animations of its dash, offset and width. -/
def straightRun : Tube := ⟨⟨40, 124⟩, 0, 0, [⟨240, 0⟩]⟩
def esse : Tube := ⟨⟨40, 124⟩, 0, 0, [⟨60, 0⟩, ⟨24 * pi / 2, -(pi / 2)⟩, ⟨40, 0⟩, ⟨24 * pi / 2, pi / 2⟩, ⟨60, 0⟩]⟩
def demoA : Film String :=
  { lines := [{ key := "L", tube := straightRun, width := 0 }]
    strokes := [{ key := "s", tube := straightRun, width := 6, window := some (0, 40) }]
    steps := [[⟨"L", .bend straightRun esse none, { duration := 1000, ease := .cubic 0 1000 }⟩,
               ⟨"s", .bend straightRun esse none, { duration := 1000, ease := .cubic 0 1000 }⟩,
               ⟨"s", .window (0, 40) (180, 60) none, { delay := 100, duration := 800, ease := .cubic 420 1000 }⟩,
               ⟨"s", .width 6 14, { delay := 200, duration := 600, ease := .cubic 0 580 }⟩]]
    follows := [("s", "L")] }

/-- A swell carried along a straight pipe, rising and falling as it goes. -/
def demoPipe : Tube := straight ⟨20, 60⟩ 0 20 320
def demoSwell : Smil.Swell :=
  { o := demoPipe.start, d := ⟨1, 0⟩, stretch := ⟨34, 18, 18, 18, 9⟩, from_ := 10, to := 270, peak := 8, step := 0,
    timing := { duration := 1000, ease := .cubic 420 1000 }, profile := (Profile.cubics .trapezoid).getD [] }

def svgOf (ident : String) (w h : Nat) (children : List SvgNode) : SvgNode :=
  Svg.svg [.attr .width (.user (.ofNat (2 * w))), .attr .height (.user (.ofNat (2 * h))),
    .attr .viewBox (ViewBox.ofSize w h), .ident ident] children

def pageA : SvgNode :=
  svgOf "a" 320 140 (Smil.filmAlone red still demoA ++ Smil.filmShared blue still demoA "a-shared")

def pageB : SvgNode :=
  svgOf "b" 360 120 ([Svg.path (Smil.curves (demoPipe.outline 9) 3) [.fill (.rgb ground), .stroke (.rgb ink)]] ++
    Svg.withDefs "b-swell" do
      let alone ← Svg.Defs.add .shape (demoSwell.alone red still)
      let moved ← Svg.Defs.add .shape (demoSwell.moved blue still)
      pure [Svg.use alone ⟨0, 0⟩ [.fill (.rgb (.ofNat 0xd02020)), .attr .fill_opacity "0.5"],
            Svg.use moved ⟨0, 0⟩ [.fill (.rgb (.ofNat 0x2f6fd0)), .attr .fill_opacity "0.5"]])

/-- S24's bulb round a unit carried along a straight pipe, its radius rising and falling as it goes. -/
def demoBulb : Smil.Bulb :=
  { o := ⟨20, 60⟩, heading := 0, width := 20, reach := 60, radius := 13, peak := 3, from_ := 40, to := 280,
    step := 0, timing := { duration := 1000, ease := .cubic 420 1000 } }

def pageC : SvgNode :=
  svgOf "c" 360 120 ([Svg.path (Smil.curves (demoPipe.outline 9) 3) [.fill (.rgb ground), .stroke (.rgb ink)]] ++
    Svg.withDefs "c-bulb" do
      let alone ← (demoBulb.alone red still).mapM (Svg.Defs.add .shape)
      let moved ← (demoBulb.moved blue still).mapM (Svg.Defs.add .shape)
      pure (alone.map (fun r => Svg.use r ⟨0, 0⟩ [.fill (.rgb (.ofNat 0xd02020)), .attr .fill_opacity "0.5"]) ++
        moved.map (fun r => Svg.use r ⟨0, 0⟩ [.fill (.rgb (.ofNat 0x2f6fd0)), .attr .fill_opacity "0.5"])))

/-- A node with these children in place of its own. -/
def withChildren (n : SvgNode) (cs : List SvgNode) : SvgNode :=
  match n with
  | .element t attrs _ => .element t attrs cs
  | other => other

/-- **A light board**: a lane of twelve pegs that one cadence of four ticks lights in turn, each a tick after
the one before; and a string whose lit slots a stepped dash chaser carries forward one slot a tick. -/
def board : Smil.Play := { lead := 0, replay := some "d" }
def boardTick : Nat := 250
def lanePegs : List SvgNode :=
  (Smil.phased board 0 boardTick "opacity" ["1", "0.15", "0.15", "0.15"]
      ((List.range 12).map fun (i : Nat) => (i, i % 4)) 8).map fun (i, anims) =>
    withChildren (Svg.dot ⟨30 + 25 * (i : Rat), 30⟩ 7 [.fill (.rgb ink), .attr .opacity "0.15"]) anims
def laneString : List Bool := [true, false, false, true, true, false, false, false, true, false, false, false]
def stringChaser : SvgNode :=
  let (dashes, anims) := Smil.chaser board 0 boardTick 25 laneString 8
  withChildren (Svg.path (Smil.curves [Cubic.line ⟨18, 80⟩ ⟨318, 80⟩] 3 (closed := false))
    [.fill .none, .stroke (.rgb ink), .strokeWidth 12, .attr .stroke_linecap "butt",
      .attr .stroke_dasharray dashes, .attr .stroke_dashoffset "0"]) anims

def pageD : SvgNode :=
  svgOf "d" 340 110 ([Svg.path (Smil.curves [Cubic.line ⟨18, 80⟩ ⟨318, 80⟩] 3 (closed := false))
      [.fill .none, .stroke (.rgb (.ofNat 0xd8d0c4)), .strokeWidth 12]] ++ lanePegs ++ [stringChaser])

def page : String :=
  "<!doctype html>\n<html lang=\"en\"><head><meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width\">" ++
  "<title>S25 probe: cheap films</title><style>body{font:15px/1.45 system-ui,sans-serif;background:#f4efe6;color:#1b1b1b;" ++
  "max-width:760px;margin:2em auto;padding:0 16px}svg{display:block;background:#fff;border:1px solid #ccc;max-width:100%;height:auto}" ++
  "input{width:100%}code{font-size:13px}</style></head><body>" ++
  "<h1>Slice S25: cheap films, the probe page</h1>" ++
  "<p>Each figure draws one film twice, over itself: in <b style=\"color:#d02020\">red</b> as the kit wrote it before " ++
  "(every value sampled at 21 moments, a path of its own), in <b style=\"color:#2f6fd0\">blue</b> as slice S25 writes it. " ++
  "Where a browser plays both alike, the two strokes cover each other and read as one, at every moment. " ++
  "Drag a slider to stop a film at a moment (it calls <code>pauseAnimations</code> and <code>setCurrentTime</code>); " ++
  "press its button to play it again. Look in WebKit (Safari) and Firefox.</p>" ++
  "<h2>1. A stroke as a use of an animated centreline, with keySplines</h2>" ++
  "<p>Blue: the line's <code>path</code> is a definition whose <code>d</code> bends from a straight run into an S; the stroke is a " ++
  "<code>use</code> of it whose own animations (with <code>calcMode=\"spline\"</code>, two values each) move its dash, its offset " ++
  "and its width, which the clone inherits. Red: a path of its own, its <code>d</code>, width, dash and offset at 21 moments. " ++
  "The blue stroke should follow the bending line, its dash where the red dash is, as wide.</p>" ++
  pageA.renderXmlUnchecked ++
  "<input type=\"range\" min=\"0\" max=\"1000\" value=\"0\" oninput=\"stopAt('a', this.value)\"><button onclick=\"replay('a')\">play</button>" ++
  "<h2>2. A swell moved by a translation, its rise under two splines</h2>" ++
  "<p>Blue: the swell's outline is written once, where it starts; an <code>animateTransform type=\"translate\"</code> with " ++
  "<code>keySplines</code> carries it along the pipe, and its <code>d</code> rises and falls through three outlines under two splines. " ++
  "Red: its outline where it stands at eleven moments. The two fills should cover each other.</p>" ++
  pageB.renderXmlUnchecked ++
  "<input type=\"range\" min=\"0\" max=\"1000\" value=\"0\" oninput=\"stopAt('b', this.value)\"><button onclick=\"replay('b')\">play</button>" ++
  "<h2>3. S24's bulb moved by a translation, its radius sampled</h2>" ++
  "<p>Blue: the bulb's disc and the webs of its four notches are each written once, where it starts; one " ++
  "<code>animateTransform type=\"translate\"</code> with <code>keySplines</code> on each carries them along the pipe, " ++
  "and each <code>d</code> follows the radius at eleven moments (a blend is not affine in its radius). Red: the five " ++
  "shapes where they stand at eleven moments. The two fills should cover each other.</p>" ++
  pageC.renderXmlUnchecked ++
  "<input type=\"range\" min=\"0\" max=\"1000\" value=\"0\" oninput=\"stopAt('c', this.value)\"><button onclick=\"replay('c')\">play</button>" ++
  "<h2>4. A light board</h2><p>Discrete animations on ticks of 250 ms, eight periods: above, twelve pegs share one " ++
  "cadence of four ticks (lit, then dim three ticks), each peg's beginning delayed by its phase, so a light runs " ++
  "along the lane; below, a string's dash pattern marks its lit slots and its dash offset steps back one slot a tick, " ++
  "so the lit slots move forward one slot a tick. Nothing should glide between ticks.</p>" ++
  pageD.renderXmlUnchecked ++
  "<button onclick=\"replay('d')\">play</button>" ++
  "<h2>5. A fixture of the Queue's shape</h2><p>Two films of one run of a Queue of thirteen slots, 26 steps, its " ++
  "swells in the vessel carried on sampled tracks and those in the outlet eased: " ++
  "<a href=\"queue-alone.svg\">queue-alone.svg</a>, every stroke a path of its own and every swell written at each " ++
  "moment, as lean4-effect4's pen writes them today, and <a href=\"queue-shared.svg\">queue-shared.svg</a>, as slice " ++
  "S25 writes them. Each plays half a second after it opens, and again on a click. The two should play alike.</p>" ++
  "<h2>6. The two writings, measured</h2><p>The button stops the three figures at every 50 ms and reads what the " ++
  "browser shows: for figure 1 the greatest distance between the red path and the blue line at 21 points along them, " ++
  "and the dash offset, dash and width of each (<code>getComputedStyle</code>); for figures 2 and 3 each swell's and " ++
  "each disc's box, the blue one moved by its translation. Headless Chrome 155 read the two paths of figure 1 within 0.19 px of each other at " ++
  "every 50 ms (the blue line takes the bend at the 77 moments of its bound, within 0.1 px and the kit's rounding of the " ++
  "mix, the red at 21), " ++
  "the dashes and widths within 0.2 px, the swells' boxes within 0.13 px at the red film's eleven moments and " ++
  "within 1.1 px between them, where the red film's straight lines cut the eased move, and the bulbs' boxes within " ++
  "1.02 px in the same way.</p>" ++
  "<button onclick=\"measure()\">measure</button><pre id=\"out\"></pre>" ++
  "<script>function stopAt(id,v){const s=document.getElementById(id);s.pauseAnimations();s.setCurrentTime(v/1000);}" ++
  "function replay(id){const s=document.getElementById(id);s.setCurrentTime(0);s.unpauseAnimations();}" ++
  "async function measure(){const a=document.getElementById('a'),b=document.getElementById('b'),c=document.getElementById('c');" ++
  "const red=a.querySelector('path[stroke=\"#d02020\"]'),use=a.querySelector('use');" ++
  "const line=document.getElementById(use.getAttribute('href').slice(1));const sw=b.querySelectorAll('defs path');" ++
  "const rows=[];for(let t=0;t<=1000;t+=50){a.pauseAnimations();a.setCurrentTime(t/1000);b.pauseAnimations();" ++
  "b.setCurrentTime(t/1000);c.pauseAnimations();c.setCurrentTime(t/1000);await new Promise(r=>setTimeout(r,30));" ++
  "const L1=red.getTotalLength(),L2=line.getTotalLength();" ++
  "let g=0;for(let k=0;k<=20;k++){const p=red.getPointAtLength(L1*k/20),q=line.getPointAtLength(L2*k/20);" ++
  "g=Math.max(g,Math.hypot(p.x-q.x,p.y-q.y));}const cr=getComputedStyle(red),cu=getComputedStyle(use);" ++
  "const tl=sw[1].transform.animVal;let dx=0,dy=0;for(let i=0;i<tl.numberOfItems;i++){dx+=tl.getItem(i).matrix.e;" ++
  "dy+=tl.getItem(i).matrix.f;}const r=sw[0].getBBox(),q=sw[1].getBBox();" ++
  "const cd=c.querySelectorAll('defs path'),bt=cd[5].transform.animVal;let bx=0;for(let i=0;i<bt.numberOfItems;i++)" ++
  "{bx+=bt.getItem(i).matrix.e;}const br=cd[0].getBBox(),bb=cd[5].getBBox();" ++
  "rows.push(t+' ms  path gap '+g.toFixed(3)+'  offset '+cr.strokeDashoffset+' | '+cu.strokeDashoffset+'  dash '+" ++
  "cr.strokeDasharray+' | '+cu.strokeDasharray+'  width '+cr.strokeWidth+' | '+cu.strokeWidth+'  swell x '+" ++
  "r.x.toFixed(2)+' | '+(q.x+dx).toFixed(2)+'  height '+r.height.toFixed(2)+' | '+q.height.toFixed(2)+" ++
  "'  bulb x '+br.x.toFixed(2)+' | '+(bb.x+bx).toFixed(2)+'  width '+br.width.toFixed(2)+' | '+bb.width.toFixed(2));}" ++
  "document.getElementById('out').textContent=rows.join('\\n');}</script>" ++
  "</body></html>\n"

#eval IO.FS.writeFile s!"{dir}/index.html" page
#eval IO.println s!"demo A: the unshared stroke {(Smil.filmAlone red still demoA).foldl (fun n x => n + x.renderXmlUnchecked.utf8ByteSize) 0} bytes; the shared film {(Smil.filmShared blue still demoA "a-shared").foldl (fun n x => n + x.renderXmlUnchecked.utf8ByteSize) 0} bytes"
