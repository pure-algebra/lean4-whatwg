import Whatwg.Svg.Geometry.Tube.Motion
import Whatwg.Html.Node.SvgSmil
import Whatwg.Html.Node.SvgCasing
import Whatwg.Html.Print.Picture

/-! A probe of solid tubes (slice S23 of `docs/SVG-PACKAGE-PLAN.md`). Run it from the repository
root after `lake build`:

    lake env lean workshop/TubeProbe.lean

It writes three pictures into `docs/research/2026-10-13-tube-probe/`, in the look of
lean4-effect4's docs, a line of ink round a ground, every casing drawn before every interior:

- `bodies.svg`: bodies with round caps, a straight run, an S, a U at the least bend, a disc, a
  thin tube that turns both ways, and one cut square at its start; where two bodies overlap, one
  outline;
- `joins.svg`: lean4-effect4's crotch, a branch that leaves at 45 degrees with both corners
  rounded, a branch at a right angle, a swell, a vessel, and a parting with its rings;
- `film.svg`: a body that bends from a straight run into an S, as one SVG `animate` of its path,
  defined once and drawn twice by `use`.

A browser renders each; the seat looked at the renders of Chrome 152 at one, three and ten times
the size, and at two moments of the film. No module imports this file, and no gate reads its
output. -/

open Whatwg.Html
open Whatwg.Svg.Value
open Whatwg.Svg.Value.Tube

def ink : Rgb := .ofNat 0x1b1b1b
def ground : Rgb := .ofNat 0xf4efe6
def pi : Rat := Angle.pi
def look : Svg.Casing := ⟨.rgb ink, .rgb ground, 1⟩

def frame (w h : Nat) (children : List SvgNode) : SvgNode :=
  Svg.svg [.attr .width (.user (.ofNat w)), .attr .height (.user (.ofNat h)), .attr .viewBox (ViewBox.ofSize w h)]
    (Svg.box (.ofSize ⟨0, 0⟩ w h) [.fill (.rgb ground)] :: children)

/-! ## Bodies -/

def bodies : List (Tube × Cap) :=
  [(straight ⟨40, 40⟩ 0 22 200, .round),
   (⟨⟨40, 110⟩, 0, 22, [⟨60, 0⟩, ⟨24 * pi / 2, pi / 2⟩, ⟨40, 0⟩, ⟨24 * pi / 2, -(pi / 2)⟩, ⟨60, 0⟩]⟩, .round),
   (⟨⟨300, 40⟩, pi / 2, 22, [⟨30, 0⟩, ⟨24 * pi, pi⟩, ⟨30, 0⟩]⟩, .round),
   (⟨⟨470, 60⟩, 0, 22, []⟩, .round),
   (⟨⟨430, 140⟩, 0, 14, [⟨30 * pi / 4, pi / 4⟩, ⟨30 * pi / 4, -(pi / 4)⟩, ⟨20, 0⟩, ⟨30 * pi / 2, pi / 2⟩]⟩, .round),
   (straight ⟨40, 250⟩ 0 22 200, .cut)]

def bodiesPicture : SvgNode :=
  frame 640 300 (Svg.cased look (bodies.map fun (t, start) => t.outline (t.width / 2 - 1) start .round))

/-! ## Joins -/

def body1 : Tube := straight ⟨20, 60⟩ 0 22 260
def branch1 : Tube := ⟨⟨60, 60⟩, 0, 22, [⟨26 * pi / 4, -(pi / 4)⟩, ⟨34, 0⟩, ⟨26 * pi / 4, pi / 4⟩, ⟨60, 0⟩]⟩
def body2 : Tube := straight ⟨20, 200⟩ 0 22 260
def branch2 : Tube := ⟨⟨130, 200⟩, -(pi / 4), 16, [⟨90, 0⟩]⟩
def body3 : Tube := straight ⟨320, 210⟩ 0 22 240
def branch3 : Tube := ⟨⟨440, 210⟩, -(pi / 2), 14, [⟨60, 0⟩]⟩
def radii : List Rat := [18, 16, 14, 12, 10, 8, 6, 4, 2]
def pipe : Tube := straight ⟨330, 40⟩ 0 14 260
def vessel : Tube := straight ⟨330, 100⟩ 0 30 200
def valve : Tube := straight ⟨330, 300⟩ 0 22 240

/-- The webs of the docks, inset by `g`. -/
def webs (g : Rat) : List (List Cubic) :=
  [crotch body1 branch1 radii g,
   dock branch2.start (Angle.dir 0) 11 (-1) branch2 8 1 radii g,
   dock branch2.start (Angle.dir 0) 11 (-1) branch2 8 (-1) radii g,
   dock branch3.start (Angle.dir 0) 11 (-1) branch3 7 1 radii g,
   dock branch3.start (Angle.dir 0) 11 (-1) branch3 7 (-1) radii g].filterMap (·.map (·.web))

def interiors : List (List Cubic) :=
  [body1.outline 10, branch1.outline 10 .cut .round, body2.outline 10, branch2.outline 7 .cut .round,
   body3.outline 10, branch3.outline 6 .cut .round, pipe.outline 6, valve.outline 10,
   pipe.stretch 100 (Stretch.inset ⟨60, 14, 26, 14, 30⟩ 1),
   vessel.stretch 0 (Stretch.inset ⟨200, 14, 30, 10, 20⟩ 1)] ++ webs 1

def joinsPicture : SvgNode :=
  frame 600 340 (Svg.cased look interiors ++
    [Svg.loops [valve.parting 110 8 22 4] [.fill (.rgb ground)]] ++
    (valve.rings 110 8 22 4 1).map fun cs => Svg.loops [cs] [.fill (.rgb ink)])

/-! ## A film -/

def straightRun : Tube := ⟨⟨40, 120⟩, 0, 22, [⟨240, 0⟩]⟩
def esse : Tube := ⟨⟨40, 120⟩, 0, 22, [⟨60, 0⟩, ⟨24 * pi / 2, -(pi / 2)⟩, ⟨40, 0⟩, ⟨24 * pi / 2, pi / 2⟩, ⟨60, 0⟩]⟩
def bendTrack : Track Nat := ⟨0, .bend straightRun esse none, {}⟩
def bendMark : Mark Nat := { key := 0, tube := straightRun, width := 22 }

def filmPicture : SvgNode :=
  let vs := Smil.under bendMark [bendTrack] (0, 1000) (fun x => Smil.curvesText (x.tube.outline (x.width / 2 - 1))) 20
  let first := Smil.curves ((straightRun.mix esse 0).outline 10)
  frame 360 200 (Svg.withDefs "film" (Svg.casedByUse look [(first, Smil.animate {} 0 (0, 1000) "d" vs)]))

#eval IO.FS.writeFile "docs/research/2026-10-13-tube-probe/bodies.svg" bodiesPicture.renderXmlUnchecked
#eval IO.FS.writeFile "docs/research/2026-10-13-tube-probe/joins.svg" joinsPicture.renderXmlUnchecked
#eval IO.FS.writeFile "docs/research/2026-10-13-tube-probe/film.svg" filmPicture.renderXmlUnchecked
