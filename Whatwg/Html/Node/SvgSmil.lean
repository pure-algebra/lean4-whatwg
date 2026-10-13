import Whatwg.Html.Node.SvgDraw
import Whatwg.Svg.Geometry.Tube.Motion

/-!
# Whatwg.Html.Node.SvgSmil

Owner: the motion of a step as SVG animation elements, beside the CSS writer of
`Whatwg/Html/Node/SvgMotion.lean` (slice S23 of `docs/SVG-PACKAGE-PLAN.md`; ruling SV-125;
lean4-effect4's ask W32).

The CSS writer animates a change of shape as the property `d`. WebKit animates no CSS `d`
(lean4-effect4's decisions row 354, by a probe of 2026-10-11), and lean4-effect4's viewer is WebKit.
An `animate` element changes an attribute in every browser that runs SVG animation: the
attribute's values at evenly spaced moments, straight lines between them (`calcMode="linear"`),
begun at a moment and held at its end (`fill="freeze"`). A change of a tube is exact in the kit and
not linear in its points, so the writer samples it: its values at `n + 1` moments of the span of its
tracks (`Smil.moments`), and the browser draws straight between close samples. lean4-effect4's
`animate` of `tools/Tools/View/Tube/Motion.lean` at its commit `fb74420d0`.

- `Smil.Play`: how a film is played: the milliseconds of a step of a thousand, the moment it starts
  after the page loads, and the identifier of the picture whose click plays it again.
- `Smil.animate`: one attribute through its values over a span of a step. Nothing is written where
  every value is the first (`animate_still`), so a thing that does not change carries no element.
- `Smil.moments` and `Smil.values`: the moments of a span, and a function's values at them.
- `Smil.curves`: an outline as path data with every segment a `C`, so that outlines of one count of
  segments, as the bodies of a tube of one count of pieces are at every moment of a bend
  (`Tube.length_outline`), are written with the same commands.
- `Smil.under`: the values of a plain stroke's attributes under its tracks
  (`Whatwg/Svg/Geometry/Tube/Motion.lean`), for its `d`, its width and its window.

The element `animate` and its attributes are in the sealed definitions
(`vendor/w3c-svgwg-47e645ef/specs/animations/master/definitions.xml`). What `values`, `begin`, `dur`,
`fill` and `calcMode` mean is from memory: SVG Animations is not sealed. SMIL does not read
`prefers-reduced-motion`: a page that honours it shows a still picture in its place, which this
module does not write.

What this module does not claim: that a browser draws the sampled moments as the exact change;
that the moments of two tracks with different spans line up.
-/

namespace Whatwg.Html

open Whatwg.Svg.Value

namespace Smil

/-- **How a film is played**: the milliseconds of a step of a thousand, the milliseconds after the
page loads that the film starts, and the identifier of the picture whose click plays it again. -/
structure Play where
  beat : Nat := 1000
  lead : Nat := 500
  replay : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- The milliseconds of `pm` per mille of a step. -/
def Play.ms (play : Play) (pm : Nat) : Nat := pm * play.beat / 1000

/-- **The moments of a span** of a step, in per mille: `n` steps of it, both ends included. -/
def moments (span : Nat × Nat) (n : Nat := 20) : List Nat :=
  (List.range (n + 1)).map fun k => span.1 + k * (span.2 - span.1) / max 1 n

/-- **A function's values at the moments of a span.** -/
def values {α : Type} (f : Nat → α) (span : Nat × Nat) (n : Nat := 20) : List α :=
  (moments span n).map f

/-- **One attribute animated** through its values over the span `span` of the step that starts
`at` milliseconds into the film: begun at the span's start, again as long after a click on the
replay picture, for the span's length, held at its end, straight between values. Nothing where
every value is the first. -/
def animate (play : Play) (at_ : Nat) (span : Nat × Nat) (attr : String) (vs : List String) :
    List SvgNode :=
  if vs.all (· == vs.headD "") then []
  else
    let b := play.lead + at_ + play.ms span.1
    let begins := s!"{b}ms" :: (play.replay.map fun ident => s!"{ident}.click+{b - min b play.lead}ms").toList
    [.element .animate
      [.attr .attributeName attr, .attr .values (";".intercalate vs), .attr .begin (";".intercalate begins),
        .attr .dur s!"{max 1 (play.ms (span.2 - span.1))}ms", .attr .fill "freeze", .attr .calcMode "linear"] []]

/-- **An outline as path data with every segment a `C`**: a moveto at its start, a curveto for each
segment, each point at `places` places, and a closepath for a closed one. The kit's writer of
segments (`Path.ofCubics` of `Whatwg/Svg/Geometry/Write.lean`) writes each with its shortest command,
which is right for a still picture and wrong for a moving one: a browser goes from one path to
another point by point only where the two have the same commands. Two outlines of one count of
segments are written here with the same commands, so the moments of a morph can be its values. -/
def curves (cs : List Cubic) (places : Nat := 3) (closed : Bool := true) : Path :=
  match cs with
  | [] => .empty
  | c :: rest =>
    let pen := (c :: rest).foldl
      (fun pen s => pen.curveTo (s.p1.round places) (s.p2.round places) (s.p3.round places))
      (Pen.begin (c.p0.round places))
    (if closed then pen.close else pen).path

/-- An outline's path data with every segment a `C`, as text. -/
def curvesText (cs : List Cubic) (places : Nat := 3) (closed : Bool := true) : String :=
  String.ofList (Path.grammar.print (curves cs places closed))

/-- **Nothing is written where no value changes.** -/
theorem animate_still (play : Play) (at_ : Nat) (span : Nat × Nat) (attr : String) (vs : List String)
    (h : vs.all (· == vs.headD "") = true) : animate play at_ span attr vs = [] := by
  unfold animate
  rw [if_pos h]

/-- **A plain stroke's values under its tracks**: at each moment of the span, the stroke under all
its tracks, read by `read`. -/
def under {κ : Type} [BEq κ] (m : Tube.Mark κ) (trs : List (Tube.Track κ)) (span : Nat × Nat)
    (read : Tube.Mark κ → String) (n : Nat := 20) : List String :=
  values (fun t => read (m.under trs t)) span n

end Smil

end Whatwg.Html
