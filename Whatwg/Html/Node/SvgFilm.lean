import Whatwg.Html.Node.SvgSmil
import Whatwg.Html.Node.SvgDefs
import Whatwg.Svg.Geometry.Tube.Share
import Whatwg.Svg.Geometry.Tube.Carry
import Whatwg.Svg.Geometry.Tube.Moments
import Whatwg.Svg.Geometry.Tube.Rows
import Whatwg.Svg.Geometry.Easing

/-!
# Whatwg.Html.Node.SvgFilm

Owner: a film of strokes on lines as SVG animation, written once where it can be (slice S25 of
`docs/SVG-PACKAGE-PLAN.md`; ruling SV-135; lean4-effect4's ask W35). lean4-effect4's motion plan
(`docs/research/2026-10-13-motion-everywhere/README.md` of that repository, §6.4, rules 1 and 2): every
stroke on a tube wrote the tube's centreline at every moment it moved, and every scalar change wrote 21
values.

**Two writers of one film** (`Whatwg/Svg/Geometry/Tube/Share.lean`):

- `filmAlone`, the unshared film, as lean4-effect4's `partAnims` writes it: each stroke a `path` of its
  own, and in each step where its key has tracks, its centreline, width, dash and offset at 21 moments of
  the span of those tracks.
- `filmShared`, the shared film: each line's centreline a definition with its own animation of `d`
  (`lineDef`), at the moments of its bend that keep a browser's straight reading within `ε` of the mix
  (`bendMoments`, `Bend.momentsOf` of `Whatwg/Svg/Geometry/Tube/Moments.lean`), each placed by `keyTimes`
  (`animateAt`); each stroke that shares its line (`Film.shares`) a `use` of that definition with
  animations of its width, dash and offset alone (`onLine`), which the clone inherits since the definition
  sets none of them; a stroke that does not share keeps its own path, as in the unshared film. The law
  that every moment's values are the unshared film's is `Film.shared_reading`, and, said of the texts the
  two writers write, `shared_values`.

**Two values and a spline** (`spline`, `splineOf`, `kindAnims`). A stroke's width, and its window, each
changed in a step by one track, linearly in its eased progress, under the cubic easing `cubic y1 y2` with
both heights in `[0, 1000]` (`splineHeights`): its two ends, `calcMode="spline"`, `keyTimes="0;1"` and
`keySplines="0.333333 y1 0.666667 y2"`, begun at the track's delay for its duration. The spline's abscissa
is its parameter where its controls' abscissae are a third and two thirds
(`Whatwg.Svg.Scene.Easing.segment_pointAt`), so a browser reads it at the progress `p` as
`cubicExact y1 y2 p` (`splineValue`); the written `0.333333` and `0.666667` stand within `4·10⁻⁷` of those,
and the abscissa within the same of the parameter. The kit's own reading is that value with the eased
progress rounded down to a thousandth (`spline_share`, `spline_reading`, `spline_reading_window`), so the
two stand less than a thousandth of the change apart (`spline_near`). Every other scalar keeps its samples: a swell, a window through a pose, a kind with two
tracks in one step (SMIL's priority is not the kit's order), a stops easing, and a height outside
`[0, 1000]`.

**A swell on a straight run** (`Swell`). `Swell.alone` writes its outline where it stands at eleven
moments, as lean4-effect4's film writes an event. `Swell.moved` writes its outline once at its first place,
its `d` through three outlines (its top, its peak, its top) under the two splines of a rise that goes up
and back as `4 l (1 - l)` in the linear progress (`rise_up`, `rise_down`), and its place by
`animateTransform type="translate"`, two values and a spline where its easing is a cubic SMIL can write,
its samples otherwise. Moved by the distance it has come, its first outline is its outline where it stands
(`Swell.moved_reading`, from `straightBulge_move`); that its outline's control points are affine in its top,
so that the three outlines read each top between, is a finite evaluation in the battery.

**A bulb on a straight run** (`Bulb`), lean4-effect4's ask W36 in the brief's words: S24's bulb, a disc round
the carried unit joined to the pipe by four blended notches (`Join.bulbOn`). `Bulb.alone` writes its five
interiors where they stand at eleven moments; `Bulb.moved` writes each once at its first place, its `d`
through the radius alone at eleven moments (a blend is not affine in its radius), and its place by one
translation. Moved by the distance it has come, each interior at its first place is the interior where it
stands (`Bulb.moved_reading`, from `Join.bulbOn_move`, `Notch.web_move` and `outline_move`).

The attributes `keyTimes`, `keySplines` and `calcMode` are in the sealed definitions
(`vendor/w3c-svgwg-47e645ef/specs/animations/master/definitions.xml`). What they mean, that a spline's
control points must lie in `[0, 1]`, and that a `use` shows the animated value of the path it refers to,
are from memory: SVG Animations is not sealed. The probe page of slice S25 shows each in a browser.

What this module does not claim: that a browser computes in exact numbers; that the moments of a line
and of its strokes line up, since each is sampled over its own span; that a track which runs past its
step's end is read as a browser plays it: the film reads the next step from the end of this one
(`Film.base`), while a browser plays the track on until a later animation of the attribute begins, so a
caller who wants the two to agree holds each track within its step (`Transition.within`).
-/

namespace Whatwg.Html

open Whatwg.Svg.Value
open Whatwg.Svg.Value.Tube
open Whatwg.Svg.Scene (Transition Easing)

namespace Smil

/-! ## A stroke's attributes -/

/-- **How a film's strokes are drawn**: their ink, the gap after a dash, longer than any tube, and the
places of every number. -/
structure Look where
  ink : Paint := .rgb (Rgb.ofNat 0x1b1b1b)
  gap : Rat := 100000
  places : Nat := 3

/-- A number as an attribute writes it. -/
def numText (look : Look) (q : Rat) : String := Svg.num q look.places

/-- A centreline as path data with every segment a `C`, open. -/
def linePath (look : Look) (t : Tube) : Path := curves t.cubics look.places (closed := false)

/-- A centreline's path data as text. -/
def lineText (look : Look) (t : Tube) : String := curvesText t.cubics look.places (closed := false)

/-- A stroke's dash: its length and the gap, or none. -/
def dashText (look : Look) : Option (Rat × Rat) → String
  | some (_, len) => numText look len ++ " " ++ numText look look.gap
  | none => "none"

/-- A stroke's dash offset: back by the window's start. -/
def offsetText (look : Look) : Option (Rat × Rat) → String
  | some (s, _) => numText look (-s)
  | none => "0"

/-- **The values of a stroke's scalars at a moment**: its width, its dash and its offset. -/
def scalarTexts {κ : Type} (look : Look) (m : Mark κ) : List String :=
  [numText look m.width, dashText look m.window, offsetText look m.window]

/-- The attributes whose values `scalarTexts` gives. -/
def scalarAttrs : List String := ["stroke-width", "stroke-dasharray", "stroke-dashoffset"]

/-- **The span of some tracks**: from the first start to the last end, in per mille of the step, a track
that runs past the step's end included; none for no track. -/
def spanOf {κ : Type} (trs : List (Track κ)) : Nat × Nat :=
  match trs with
  | [] => (0, 0)
  | first :: _ =>
    (trs.foldl (fun a tr => min a tr.timing.delay) first.timing.delay,
     trs.foldl (fun a tr => max a (tr.timing.delay + tr.timing.duration)) 0)

/-- The tracks of one key. -/
def own {κ : Type} [BEq κ] (k : κ) (trs : List (Track κ)) : List (Track κ) :=
  trs.filter (·.key == k)

/-- **One attribute animated through its values at given moments** of a span: as `animate`, with
`keyTimes` placing each value at its moment, a share of the span written at six places. The first moment
is the span's start and the last its end. -/
def animateAt (play : Play) (at_ : Nat) (span : Nat × Nat) (attr : String) (ts : List Nat) (vs : List String) :
    List SvgNode :=
  if vs.all (· == vs.headD "") then []
  else
    let len := max 1 (span.2 - span.1)
    let keys := ts.map fun t => Svg.num (((t - span.1 : Nat) : Rat) / (len : Rat)) 6
    let b := play.lead + at_ + play.ms span.1
    let begins := s!"{b}ms" :: (play.replay.map fun ident => s!"{ident}.click+{b - min b play.lead}ms").toList
    [.element .animate
      [.attr .attributeName attr, .attr .values (";".intercalate vs), .attr .begin (";".intercalate begins),
        .attr .dur s!"{max 1 (play.ms (span.2 - span.1))}ms", .attr .fill "freeze", .attr .calcMode "linear",
        .attr .keyTimes (";".intercalate keys)] []]

/-- **The moments of a line's bends in a step**: where the step has one bend of the line, the greedy's
(`Bend.momentsOf`), whose straight reading stands within `ε` and the kit's rounding of the mix, `extra` the
half width of an outline and `widen` its change; otherwise `n + 1` moments of their span. -/
def bendMoments {κ : Type} (ε : Rat) (extra : Rat) (n : Nat) (bends : List (Track κ)) (widen : Rat := 0) :
    List Nat :=
  match bends with
  | [tr] => Bend.momentsOf tr.change tr.timing ε extra widen
  | _ => moments (spanOf bends) n

/-! ## Two values and a spline -/

/-- **A cubic easing that SMIL can write as a spline**: both heights in `[0, 1000]`. -/
def splineHeights : Easing → Option (Int × Int)
  | .cubic y1 y2 => if 0 ≤ y1 ∧ y1 ≤ 1000 ∧ 0 ≤ y2 ∧ y2 ≤ 1000 then some (y1, y2) else none
  | .stops _ => none

/-- A height in per mille as a decimal of three places. -/
def heightText (y : Int) : String := Svg.num ((y : Rat) / 1000) 3

/-- **One attribute through two values under a spline**: begun at the track's delay in the step that
starts `at` milliseconds into the film, for its duration, held at its end. -/
def spline (play : Play) (at_ : Nat) (timing : Transition) (y : Int × Int) (attr : String)
    (a b : String) : List SvgNode :=
  if a == b then []
  else
    let b0 := play.lead + at_ + play.ms timing.delay
    let begins := s!"{b0}ms" :: (play.replay.map fun ident => s!"{ident}.click+{b0 - min b0 play.lead}ms").toList
    [.element .animate
      [.attr .attributeName attr, .attr .values (a ++ ";" ++ b), .attr .begin (";".intercalate begins),
        .attr .dur s!"{max 1 (play.ms timing.duration)}ms", .attr .fill "freeze", .attr .calcMode "spline",
        .attr .keyTimes "0;1",
        .attr .keySplines s!"0.333333 {heightText y.1} 0.666667 {heightText y.2}"] []]

/-- **The two ends of a stroke's scalars under one track**, where a spline writes them: a width, or a
window with no pose between, under a cubic easing whose heights are in `[0, 1000]`. The width, the dash
and the offset at the start and at the end, and the spline's heights. -/
def splineOf {κ : Type} (look : Look) (tr : Track κ) :
    Option (List (String × String × String) × (Int × Int)) :=
  match splineHeights tr.timing.ease, tr.change with
  | some y, .width a b => some ([("stroke-width", numText look a, numText look b)], y)
  | some y, .window a b none =>
    some ([("stroke-dasharray", dashText look (some a), dashText look (some b)),
           ("stroke-dashoffset", offsetText look (some a), offsetText look (some b))], y)
  | _, _ => none

/-! ## The film's two writers -/

/-- **The animations of one kind of a stroke's scalars in one step**, the attributes `attrs` with their
places among `scalarTexts`: where one track of the kind changes them and `splineOf` writes it, two values
and a spline for each; otherwise each at the moments of the span of those tracks, read from `read`. -/
def kindAnims {κ : Type} (look : Look) (play : Play) (at_ : Nat) (attrs : List (String × Nat))
    (trs : List (Track κ)) (read : Nat → Mark κ) (n : Nat) : List SvgNode :=
  let sampled : List SvgNode :=
    let sp := spanOf trs
    let states := values read sp n
    attrs.flatMap fun (attr, j) => animate play at_ sp attr (states.map fun m => (scalarTexts look m).getD j "")
  match trs with
  | [] => []
  | [tr] =>
    match splineOf look tr with
    | some (ends, y) => ends.flatMap fun (attr, a, b) => spline play at_ tr.timing y attr a b
    | none => sampled
  | _ => sampled

/-- **The animations of a stroke's scalars in one step**: its width under the tracks that set its width,
and its dash and offset under those that set its window, each kind by `kindAnims`. -/
def scalarAnims {κ : Type} (look : Look) (play : Play) (at_ : Nat) (scalars : List (Track κ))
    (read : Nat → Mark κ) (n : Nat) : List SvgNode :=
  kindAnims look play at_ [("stroke-width", 0)] (scalars.filter (·.change.isWidth)) read n ++
    kindAnims look play at_ [("stroke-dasharray", 1), ("stroke-dashoffset", 2)]
      (scalars.filter fun tr => !tr.change.isWidth) read n

/-- The attributes of a stroke drawn alone or by reference: no fill, its ink, a round cap, its width,
dash and offset. -/
def strokeAttrs {κ : Type} {t : Whatwg.Svg.Schema.Tag} (look : Look) (m : Mark κ) : List (SvgAttr t) :=
  [.fill .none, .stroke look.ink, .attr .stroke_linecap "round", .attr .stroke_width (numText look m.width),
    .attr .stroke_dasharray (dashText look m.window), .attr .stroke_dashoffset (offsetText look m.window)]

/-- **A stroke alone**: a path of its own, and in each step where its key has tracks its centreline,
width, dash and offset at the moments of their span, as lean4-effect4's `partAnims` writes them. -/
def alone {κ : Type} [BEq κ] (look : Look) (play : Play) (f : Film κ) (s : Mark κ) (n : Nat := 20) :
    SvgNode :=
  .element .path (.attr .d (.path (linePath look s.tube)) :: strokeAttrs look s)
    ((List.range f.steps.length).flatMap fun i =>
      let mine := own s.key (f.steps.getD i [])
      if mine.isEmpty then [] else
      let sp := spanOf mine
      let states := values (f.reading s i) sp n
      animate play (i * play.beat) sp "d" (states.map fun m => lineText look m.tube) ++
        (scalarAttrs.zipIdx).flatMap fun (attr, j) =>
          animate play (i * play.beat) sp attr (states.map fun m => (scalarTexts look m).getD j ""))

/-- **A line's definition**: its centreline, and in each step where its key has bends, the centreline
at the moments `at` gives for them (`bendMoments`, or `n + 1` evenly spaced). -/
def lineDef {κ : Type} [BEq κ] (look : Look) (play : Play) (f : Film κ) (line : Mark κ)
    (at_ : List (Track κ) → List Nat := fun bends => moments (spanOf bends) 20) : Svg.Def :=
  ⟨.path, [.attr .d (.path (linePath look line.tube))],
    (List.range f.steps.length).flatMap fun i =>
      let bends := (own line.key (f.steps.getD i [])).filter (·.change.moves)
      if bends.isEmpty then [] else
      let sp := spanOf bends
      let ts := at_ bends
      animateAt play (i * play.beat) sp "d"
        ts (ts.map fun t => lineText look ((f.base line i).under (f.steps.getD i []) t).tube)⟩

/-- **A stroke on its line**: a `use` of the line's definition with the stroke's attributes, and in each
step its scalars' animations, read from the shared reading. -/
def onLine {κ : Type} [BEq κ] (look : Look) (play : Play) (f : Film κ) (ref : Svg.Ref .shape) (line s : Mark κ)
    (n : Nat := 20) : SvgNode :=
  .element .use ([.attr .href ("#" ++ ref.id)] ++ strokeAttrs look s)
    ((List.range f.steps.length).flatMap fun i =>
      let scalars := (own s.key (f.steps.getD i [])).filter (!·.change.moves)
      scalarAnims look play (i * play.beat) scalars (f.sharedReading line s i) n)

/-- **The unshared film**: every stroke alone. -/
def filmAlone {κ : Type} [BEq κ] (look : Look) (play : Play) (f : Film κ) (n : Nat := 20) :
    List SvgNode :=
  f.strokes.map fun s => alone look play f s n

/-- **The shared film**: every line a definition, its bends at the greedy moments of `Bend.momentsOf`, and every
stroke a `use` of its line where it shares it, alone otherwise. -/
def filmShared {κ : Type} [BEq κ] [DecidableEq κ] (look : Look) (play : Play) (f : Film κ)
    (stem : String) (n : Nat := 20) (ε : Rat := 1 / 10) : List SvgNode :=
  Svg.withDefs stem do
    let refs ← f.lines.mapM fun line => Svg.Defs.add .shape (lineDef look play f line (bendMoments ε 0 n))
    let table := f.lines.zip refs
    pure (f.strokes.map fun s =>
      match f.lineOf s with
      | some line =>
        match table.find? (·.1.key == line.key) with
        | some (_, ref) => if f.shares line s then onLine look play f ref line s n else alone look play f s n
        | none => alone look play f s n
      | none => alone look play f s n)

/-! ## A swell carried along a straight run -/

/-- **A swell along a straight run** in the step `step`: a stretch on the run from `o` along the
direction `d`, its place moving from `from_` to `to` along the run at the eased progress of `timing`,
its top rising from the stretch's by `peak` at the middle of the linear progress and falling back, as
lean4-effect4's `Event.at` has it, its sides the cubics `profile`. -/
structure Swell where
  o : Vec
  d : Vec
  stretch : Stretch
  from_ : Rat
  to : Rat
  peak : Rat
  step : Nat
  timing : Transition := {}
  profile : List Cubic
  /-- Where given, the swell's place and top at moments spread evenly over its span, straight between
  them, in place of the eased move and the bump: a swell round a unit that a law carries, its rise read
  from the unit's speed, as lean4-effect4's `Event.track` has it. -/
  track : List (Rat × Rat) := []

/-- **The outline of a swell** at a place along its run and a top. -/
def Swell.outlineAt (sw : Swell) (place top : Rat) : List Cubic :=
  straightBulge (sw.o + Vec.scale place sw.d) sw.d { sw.stretch with top := top } sw.profile

/-- **The place and the top of a swell** at the moment `t` of its step. -/
def Swell.at (sw : Swell) (t : Nat) : Rat × Rat :=
  let l := Piece.clampShare (share (({ sw.timing with ease := Easing.linear } : Transition).at t))
  if sw.track.isEmpty then
    (lerp sw.from_ sw.to (share (sw.timing.at t)), sw.stretch.top + 4 * sw.peak * l * (1 - l))
  else
    let n : Rat := ((sw.track.length - 1 : Nat) : Rat)
    let ks : List Rat := (List.range sw.track.length).map fun (k : Nat) => (k : Rat) / max 1 n
    (lerpAt (ks.zip (sw.track.map fun pr => [pr.1])) l |>.headD 0,
     lerpAt (ks.zip (sw.track.map fun pr => [pr.2])) l |>.headD 0)

/-- The span of a swell's transition. -/
def Swell.span (sw : Swell) : Nat × Nat := (sw.timing.delay, sw.timing.delay + sw.timing.duration)

/-- **A swell written at each moment**: its outline where it stands, at `n + 1` moments of its span,
as lean4-effect4's film writes an event. -/
def Swell.alone (look : Look) (play : Play) (sw : Swell) (n : Nat := 10) : Svg.Def :=
  ⟨.path, [.attr .d (.path (curves (sw.outlineAt sw.from_ sw.stretch.top) look.places))],
    animate play (sw.step * play.beat) sw.span "d"
      (values (fun t => curvesText (sw.outlineAt (sw.at t).1 (sw.at t).2) look.places) sw.span n)⟩

/-- The two halves of a rise that goes up and back as `4 l (1 - l)` in the linear progress: up as
`2u - u²`, the spline `0 2/3 1 1`, and down as `u²` of the change, the spline `0 0 1/3 1`. -/
def riseSplines : String := "0.333333 0.666667 0.666667 1;0.333333 0 0.666667 0.333333"

/-- The begin of an animation of the step `step`, a span starting at `at`. -/
def beginsAt (play : Play) (at_ : Nat) : String :=
  ";".intercalate (s!"{at_}ms" :: (play.replay.map fun ident => s!"{ident}.click+{at_ - min at_ play.lead}ms").toList)

/-- **Samples thinned within `ε`**: the first and the last kept, and from each kept sample the next kept the
farthest whose straight line from it passes within `ε` of every sample between, so the straight reading
through the kept samples stands within `ε` of the straight reading through all of them at every sample;
with `ε = 0`, a sample is dropped only where it lies on that line, and the two readings are one. Each
sample is a share of a span and a value. -/
def thinWithin (ε : Rat) : List (Rat × Rat) → List (Rat × Rat)
  | [] => []
  | first :: rest =>
    let near (k q : Rat × Rat) (ps : List (Rat × Rat)) : Bool :=
      ps.all fun p => Tube.size (p.2 - (k.2 + (q.2 - k.2) * ((p.1 - k.1) / (q.1 - k.1)))) ≤ ε
    let step (st : (Rat × Rat) × List (Rat × Rat) × List (Rat × Rat)) (q : Rat × Rat) :
        (Rat × Rat) × List (Rat × Rat) × List (Rat × Rat) :=
      match st.2.1.getLast? with
      | none => (st.1, [q], st.2.2)
      | some last =>
        if near st.1 q st.2.1 then (st.1, st.2.1 ++ [q], st.2.2) else (last, [q], st.2.2 ++ [last])
    let st := rest.foldl step (first, [], [first])
    match st.2.1.getLast? with
    | some last => st.2.2 ++ [last]
    | none => st.2.2

/-- One animation of a sampled value: its samples thinned within `ε`, their values at their shares as
`keyTimes`, straight between them. -/
def sampledAnim (play : Play) (b0 : Nat) (dur : String) (tag : Whatwg.Svg.Schema.Tag) (attr : String)
    (extra : List (SvgAttr tag)) (ε : Rat) (samples : List (Rat × Rat)) (text : Rat → String) : List SvgNode :=
  let kept := thinWithin ε samples
  if kept.all (fun pr => pr.2 == (kept.headD (0, 0)).2) then [] else
  [.element tag
    ([.attr .attributeName attr] ++ extra ++
      [.attr .values (";".intercalate (kept.map fun pr => text pr.2)), .attr .begin (beginsAt play b0),
        .attr .dur dur, .attr .fill "freeze", .attr .calcMode "linear",
        .attr .keyTimes (";".intercalate (kept.map fun pr => Svg.num pr.1 6))]) []]

/-- **A swell carried by a translation**: its outline once at its first place; its `d` through three
outlines, at its top, its peak and its top again, under two splines; and its place by a translation
along the run, two values and a spline where its easing is a cubic SMIL can write, its samples
otherwise. A swell with a track writes its `d` through the outlines at its sampled tops and its place
through its sampled places, each thinned (`thinWithin`) and placed by `keyTimes`: its places within `ε`, and
its tops within `2 ε`, since a straight bulge's control points move at most half as far as its top. -/
def Swell.moved (look : Look) (play : Play) (sw : Swell) (n : Nat := 20) (ε : Rat := 1 / 10) : Svg.Def :=
  let at_ := sw.step * play.beat
  let b0 := play.lead + at_ + play.ms sw.timing.delay
  let dur := s!"{max 1 (play.ms sw.timing.duration)}ms"
  let rest := curvesText (sw.outlineAt sw.from_ sw.stretch.top) look.places
  let peak := curvesText (sw.outlineAt sw.from_ (sw.stretch.top + sw.peak)) look.places
  let shift (place : Rat) : String :=
    let v := Vec.scale (place - sw.from_) sw.d
    numText look v.x ++ "," ++ numText look v.y
  let rise : List SvgNode := if sw.peak == 0 then [] else
    [.element .animate
      [.attr .attributeName "d", .attr .values (rest ++ ";" ++ peak ++ ";" ++ rest),
        .attr .begin (beginsAt play b0), .attr .dur dur, .attr .fill "freeze", .attr .calcMode "spline",
        .attr .keyTimes "0;0.5;1", .attr .keySplines riseSplines] []]
  let move : List SvgNode := if sw.from_ == sw.to then [] else
    match splineHeights sw.timing.ease with
    | some y =>
      [.element .animateTransform
        [.attr .attributeName "transform", .attr .«type» "translate",
          .attr .values (shift sw.from_ ++ ";" ++ shift sw.to), .attr .begin (beginsAt play b0), .attr .dur dur,
          .attr .fill "freeze", .attr .calcMode "spline", .attr .keyTimes "0;1",
          .attr .keySplines s!"0.333333 {heightText y.1} 0.666667 {heightText y.2}"] []]
    | none =>
      let vs := values (fun t => shift (sw.at t).1) sw.span n
      [.element .animateTransform
        [.attr .attributeName "transform", .attr .«type» "translate", .attr .values (";".intercalate vs),
          .attr .begin (beginsAt play (play.lead + at_ + play.ms sw.span.1)), .attr .dur dur,
          .attr .fill "freeze", .attr .calcMode "linear"] []]
  let sampled : List SvgNode :=
    let k : Rat := ((sw.track.length - 1 : Nat) : Rat)
    let shares := (List.range sw.track.length).map fun (i : Nat) => (i : Rat) / max 1 k
    sampledAnim play b0 dur .animate "d" [] (2 * ε) (shares.zip (sw.track.map (·.2)))
        (fun top => curvesText (sw.outlineAt sw.from_ top) look.places) ++
      sampledAnim play b0 dur .animateTransform "transform" [.attr .«type» "translate"] ε
        (shares.zip (sw.track.map (·.1))) shift
  ⟨.path, [.attr .d (.path (curves (sw.outlineAt sw.from_ sw.stretch.top) look.places))],
    if sw.track.isEmpty then rise ++ move else sampled⟩

/-! ## A bulb carried along a straight run -/

/-- **A bulb along a straight run** in the step `step`: S24's bulb on a run from `o` that heads `heading`,
of width `width`, built against the part `reach` on each side of it (`Join.bulbOn`), its place moving from
`from_` to `to` along the run at the eased progress of `timing`, its radius rising from `radius` by `peak`
at the middle of the linear progress and falling back. Its interiors are inset by `line`, the casing's. -/
structure Bulb where
  o : Vec
  heading : Rat
  width : Rat
  reach : Rat
  radius : Rat
  peak : Rat
  from_ : Rat
  to : Rat
  step : Nat
  timing : Transition := {}
  line : Rat := 1
  places : Nat := 12

/-- The direction of a bulb's run. -/
def Bulb.dir (b : Bulb) : Vec := Angle.dir b.heading b.places

/-- **The interiors of a bulb** at a place along its run and a radius: its disc, and the web of each of
its four notches, where it has one, each inset by the casing's line. -/
def Bulb.shapes (b : Bulb) (place R : Rat) : List (Option (List Cubic)) :=
  let jb := Join.bulbOn (b.o + Vec.scale place b.dir) b.heading b.width b.reach R b.places
  some (jb.1.outline (R - b.line)) :: jb.2.map fun n => n.web n.band n.radius b.line

/-- **The place and the radius of a bulb** at the moment `t` of its step. -/
def Bulb.at (b : Bulb) (t : Nat) : Rat × Rat :=
  let l := Piece.clampShare (share (({ b.timing with ease := Easing.linear } : Transition).at t))
  (lerp b.from_ b.to (share (b.timing.at t)), b.radius + 4 * b.peak * l * (1 - l))

/-- The span of a bulb's transition. -/
def Bulb.span (b : Bulb) : Nat × Nat := (b.timing.delay, b.timing.delay + b.timing.duration)

/-- The text of a shape, or of nothing. -/
def shapeText (look : Look) : Option (List Cubic) → String
  | some cs => curvesText cs look.places
  | none => "M0,0"

/-- **A bulb written at each moment**: each of its interiors where it stands, at `n + 1` moments of its
span. -/
def Bulb.alone (look : Look) (play : Play) (b : Bulb) (n : Nat := 10) : List Svg.Def :=
  let states := values (fun t => b.shapes (b.at t).1 (b.at t).2) b.span n
  (b.shapes b.from_ b.radius).zipIdx.map fun (first, j) =>
    ⟨.path, [.attr .d (.path (match first with | some cs => curves cs look.places | none => .empty))],
      animate play (b.step * play.beat) b.span "d" (states.map fun st => shapeText look (st.getD j none))⟩

/-- **A bulb carried by a translation**: each of its interiors written at its first place, its `d` through
its radius at `n + 1` moments of its span (the blend is not affine in the radius), and its place by
`animateTransform type="translate"`, two values and a spline where its easing is a cubic SMIL can write,
its samples otherwise. -/
def Bulb.moved (look : Look) (play : Play) (b : Bulb) (n : Nat := 10) : List Svg.Def :=
  let at_ := b.step * play.beat
  let b0 := play.lead + at_ + play.ms b.timing.delay
  let dur := s!"{max 1 (play.ms b.timing.duration)}ms"
  let states := values (fun t => b.shapes b.from_ (b.at t).2) b.span n
  let shift (place : Rat) : String :=
    let v := Vec.scale (place - b.from_) b.dir
    numText look v.x ++ "," ++ numText look v.y
  let move : List SvgNode := if b.from_ == b.to then [] else
    match splineHeights b.timing.ease with
    | some y =>
      [.element .animateTransform
        [.attr .attributeName "transform", .attr .«type» "translate",
          .attr .values (shift b.from_ ++ ";" ++ shift b.to), .attr .begin (beginsAt play b0), .attr .dur dur,
          .attr .fill "freeze", .attr .calcMode "spline", .attr .keyTimes "0;1",
          .attr .keySplines s!"0.333333 {heightText y.1} 0.666667 {heightText y.2}"] []]
    | none =>
      let vs := values (fun t => shift (b.at t).1) b.span n
      [.element .animateTransform
        [.attr .attributeName "transform", .attr .«type» "translate", .attr .values (";".intercalate vs),
          .attr .begin (beginsAt play b0), .attr .dur dur, .attr .fill "freeze", .attr .calcMode "linear"] []]
  (b.shapes b.from_ b.radius).zipIdx.map fun (first, j) =>
    ⟨.path, [.attr .d (.path (match first with | some cs => curves cs look.places | none => .empty))],
      (if b.peak == 0 then [] else
        animate play at_ b.span "d" (states.map fun st => shapeText look (st.getD j none))) ++ move⟩

/-! ## Laws -/

/-- **The shared film writes the unshared film's values**: where a stroke shares its line, at every moment
of every step the text that the line's definition writes for its `d` (`lineDef`) is the text that the
stroke alone writes for its `d` (`alone`), and the texts of the stroke's width, dash and offset that its
`use` writes (`onLine`) are the stroke alone's. Each writer samples its own moments, so the two films agree
at every moment that both sample. -/
theorem shared_values {κ : Type} [BEq κ] (look : Look) (f : Film κ) {line s : Mark κ} (h : f.Shares line s)
    (i t : Nat) :
    lineText look ((f.base line i).under (f.steps.getD i []) t).tube = lineText look (f.reading s i t).tube ∧
      scalarTexts look (f.sharedReading line s i t) = scalarTexts look (f.reading s i t) := by
  rw [← Film.shared_reading f h i t]
  exact ⟨rfl, rfl⟩

/-- **What a browser reads of a spline** of two values at the progress `p`: the spline's abscissa is
its parameter (`Easing.segment_pointAt`), so its height at `p` is the easing's exact polynomial. -/
def splineValue (a b : Rat) (y1 y2 : Int) (p : Rat) : Rat := lerp a b (Easing.cubicExact y1 y2 p)

/-- **The share that a change linear in its eased progress reads under a cubic easing** is the spline's
height, rounded down to a thousandth, at every moment inside its transition: what a width and a window
with no pose between read (`spline_reading`, `spline_reading_window`). -/
theorem spline_share (tr : Transition) (y1 y2 : Int) (he : tr.ease = .cubic y1 y2) (t : Nat)
    (h1 : tr.delay < t) (h2 : t < tr.delay + tr.duration) :
    share (tr.at t) =
      ((1000 * Easing.cubicExact y1 y2 (((t - tr.delay : Nat) : Rat) / (tr.duration : Rat))).floor : Rat) / 1000 := by
  simp only [share]
  rw [Transition.at_cubic tr y1 y2 he t h1 h2]

/-- **The kit's reading of a width under a cubic easing is the spline's, its eased progress rounded
down to a thousandth**, at every moment inside the track's transition. -/
theorem spline_reading {κ : Type} (k : κ) (a b : Rat) (tr : Transition) (y1 y2 : Int)
    (he : tr.ease = .cubic y1 y2) (t : Nat) (h1 : tr.delay < t) (h2 : t < tr.delay + tr.duration) :
    (⟨k, .width a b, tr⟩ : Track κ).at t =
      .width (lerp a b
        (((1000 * Easing.cubicExact y1 y2 (((t - tr.delay : Nat) : Rat) / (tr.duration : Rat))).floor : Rat) /
          1000)) := by
  simp only [Track.at, Change.at]
  rw [spline_share tr y1 y2 he t h1 h2]

/-- **And so is its reading of a window with no pose between**, its start and its length alike. -/
theorem spline_reading_window {κ : Type} (k : κ) (a b : Rat × Rat) (tr : Transition) (y1 y2 : Int)
    (he : tr.ease = .cubic y1 y2) (t : Nat) (h1 : tr.delay < t) (h2 : t < tr.delay + tr.duration) :
    (⟨k, .window a b none, tr⟩ : Track κ).at t =
      .window
        (lerp a.1 b.1
          (((1000 * Easing.cubicExact y1 y2 (((t - tr.delay : Nat) : Rat) / (tr.duration : Rat))).floor : Rat) /
            1000))
        (lerp a.2 b.2
          (((1000 * Easing.cubicExact y1 y2 (((t - tr.delay : Nat) : Rat) / (tr.duration : Rat))).floor : Rat) /
            1000)) := by
  simp only [Track.at, Change.at]
  rw [spline_share tr y1 y2 he t h1 h2]

/-- A share rounded down to a thousandth stands below it by less than a thousandth. -/
theorem floor_thousandth (c : Rat) :
    ((1000 * c).floor : Rat) / 1000 ≤ c ∧ c - ((1000 * c).floor : Rat) / 1000 < 1 / 1000 := by
  have h1 := Rat.floor_le (1000 * c)
  have h2 := Rat.lt_floor_add_one (1000 * c)
  constructor <;> grind

/-- **The spline and the kit's reading stand less than a thousandth of the change apart**: what a browser
reads of the spline at the progress `p` (`splineValue`) less the kit's value there is the change times the
part of a thousandth that the kit rounds away. -/
theorem spline_near (a b : Rat) (y1 y2 : Int) (p : Rat) :
    splineValue a b y1 y2 p - lerp a b (((1000 * Easing.cubicExact y1 y2 p).floor : Rat) / 1000) =
      (b - a) * (Easing.cubicExact y1 y2 p - ((1000 * Easing.cubicExact y1 y2 p).floor : Rat) / 1000) ∧
    0 ≤ Easing.cubicExact y1 y2 p - ((1000 * Easing.cubicExact y1 y2 p).floor : Rat) / 1000 ∧
    Easing.cubicExact y1 y2 p - ((1000 * Easing.cubicExact y1 y2 p).floor : Rat) / 1000 < 1 / 1000 := by
  simp only [splineValue]
  generalize Easing.cubicExact y1 y2 p = c
  have h := floor_thousandth c
  refine ⟨?_, ?_, h.2⟩
  · simp only [lerp]
    grind
  · grind

/-- **A swell carried by a translation is the swell drawn where it stands**: its outline at its first
place, moved along the run by the distance it has come, is its outline at its place. -/
theorem Swell.moved_reading (sw : Swell) (place top : Rat) :
    (sw.outlineAt sw.from_ top).map (Cubic.move (Vec.scale (place - sw.from_) sw.d)) = sw.outlineAt place top := by
  simp only [Swell.outlineAt]
  rw [← straightBulge_move]
  congr 1
  apply Vec.ext <;> simp only [Vec.add_def, Vec.scale] <;> grind

/-- **The rise's first half is its spline**: with the controls `0, 2/3, 1, 1` at the abscissae `0, 1/3,
2/3, 1`, the spline's height at `u` is `2u - u²`, the rise `4 l (1 - l)` at `l = u / 2`. -/
theorem rise_up (u : Rat) :
    3 * (2 / 3) * u * (1 - u) * (1 - u) + 3 * 1 * u * u * (1 - u) + u * u * u = 4 * (u / 2) * (1 - u / 2) := by
  grind

/-- **The rise's second half is its spline**: with the controls `0, 0, 1/3, 1`, the spline's height at
`u` is `u²`, the share of the fall from the peak, so the top is `1 - u²`, the rise at `l = (1 + u) / 2`. -/
theorem rise_down (u : Rat) :
    1 - (3 * 0 * u * (1 - u) * (1 - u) + 3 * (1 / 3) * u * u * (1 - u) + u * u * u) =
      4 * ((1 + u) / 2) * (1 - (1 + u) / 2) := by
  grind

/-- **A bulb carried by a translation is the bulb drawn where it stands**: each of its interiors at its
first place, moved along the run by the distance it has come, is the interior at its place, its disc's
and each notch's web. -/
theorem Bulb.moved_reading (b : Bulb) (place R : Rat) :
    (b.shapes b.from_ R).map (Option.map (List.map (Cubic.move (Vec.scale (place - b.from_) b.dir)))) =
      b.shapes place R := by
  have hp : b.o + Vec.scale place b.dir = (b.o + Vec.scale b.from_ b.dir) + Vec.scale (place - b.from_) b.dir := by
    apply Vec.ext <;> simp only [Vec.add_def, Vec.scale] <;> grind
  simp only [Bulb.shapes]
  rw [hp, Join.bulbOn_move (b.o + Vec.scale b.from_ b.dir) (Vec.scale (place - b.from_) b.dir)]
  simp only [List.map_cons, Option.map_some, List.map_map]
  congr 1
  · rw [similar_one, outline_move]
  · apply List.map_congr_left
    intro n _
    simp only [Function.comp, Notch.band_move, Notch.radius_move, Notch.web_move]

end Smil

end Whatwg.Html
