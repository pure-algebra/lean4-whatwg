import Whatwg.Svg.Geometry.Vessel
import Whatwg.Svg.Geometry.Ribbon.Channel
import Whatwg.Svg.Geometry.Monotone
import Whatwg.Html.Node.SvgDraw
import Whatwg.Html.Node.SvgPaint
import Whatwg.Html.Print.Picture

/-! A probe of the ribbon and the vessel (asks W17 and W22 of
`docs/research/2026-10-12-whatwg-requests.md`). Run it from the repository root after
`lake build`:

    lake env lean workshop/RibbonProbe.lean

It writes `docs/research/2026-10-13-living-quantities/ribbon.html`. No module imports this
file, and no gate reads its output.

The page draws the hand-placed sketch of `docs/research/2026-10-13-living-quantities/sketch.html`
again, from the package's values: the capsule with its inlet and its outlet, a vessel whose
wall opens where its channels meet it, the totals of a run as a trunk that divides and joins,
a ribbon with a width at each joint, and the same totals laid out as a flow network
(`Whatwg/Svg/Scene/Network.lean`) and drawn. Every outline on the page is `Ribbon.outline`,
`Vessel.hull` or `Vessel.wall`. The numbers under a panel are computed by the same values. -/

open Whatwg.Html
open Whatwg.Svg.Value
open Whatwg.Svg.Value.Ribbon (Cut Span)

def ink : Rgb := .ofNat 0xece6dc
def ground : Rgb := .ofNat 0x14110d
def dim : Rgb := .ofNat 0x48433c
def warm : Rgb := .ofNat 0xe0a458

def east : Vec := ⟨1, 0⟩

/-- A number at two places. -/
def num (q : Rat) : String := toString (Decimal.ofRat q 2).trim

/-- A ribbon as a filled mark. -/
def mark (r : Ribbon) (opacity : Rat) (colour : Rgb := ink) : SvgNode :=
  Svg.loops [r.outline] [.fill (.rgb colour), .fillOpacity (Decimal.ofRat opacity)]

/-- A closed outline as a faint body with a line round it. -/
def body (outline : List Cubic) : SvgNode :=
  Svg.loops [outline]
    [.fill (.rgb ink), .fillOpacity (Decimal.ofRat 0.05), .stroke (.rgb ink),
      .strokeOpacity (Decimal.ofRat 0.35), .strokeWidth (Decimal.ofRat 1.4)]

/-- An open chain as a line. -/
def line (chain : List Cubic) (opacity : Rat := 0.6) (width : Rat := 1.4) : SvgNode :=
  Svg.cubics chain
    [.fill .none, .stroke (.rgb ink), .strokeOpacity (Decimal.ofRat opacity),
      .strokeWidth (Decimal.ofRat width)]

/-- A unit that is held, and the room for one. -/
def droplet (p : Vec) (held : Bool) : SvgNode :=
  if held then Svg.dot p 10.5 [.fill (.rgb ink)]
  else Svg.dot p 10.5 [.fill .none, .stroke (.rgb dim), .strokeWidth (Decimal.ofRat 1)]

def face (size : Rat) (opacity : Rat) : List (SvgAttr .text) :=
  [.fontFamily "Source Serif 4, Georgia, serif", .fontSize (Decimal.ofRat size),
    .fill (.rgb ink), .fillOpacity (Decimal.ofRat opacity), .textAnchor .middle]

/-- A picture `w` by `h` user units, shown `shownW` by `shownH`. -/
def pictureIn (shownW shownH w h : Nat) (children : List SvgNode) : String :=
  (Svg.svg
    [.attr .width (.user (.ofNat shownW)), .attr .height (.user (.ofNat shownH)),
      .attr .viewBox (ViewBox.ofSize w h)] children).render

def picture (w h : Nat) (children : List SvgNode) : String := pictureIn w h w h children

/-! ## 1. The capsule of the sketch, with its inlet and its outlet -/

/-- The room of the two slots: two circles of radius 10.5 about (141, 52) and (169, 52). -/
def room : Box := ⟨130.5, 41.5, 179.5, 62.5⟩

/-- The capsule: the vessel around the room. The sketch's `rect` is 118, 35, 74 by 34, with a
radius of 17. -/
def capsule : Vessel := Vessel.around room ⟨12.5, 6.5⟩ 17

def inletOf (w : Rat) : Vessel.Opening := { side := .left, width := w, inset := 4 }
def outletOf (w : Rat) : Vessel.Opening := { side := .right, width := w, inset := 4 }

/-- The width of a channel that carries `q` in the step: 7 for each unit, and 1.6 when idle. -/
def gauge (q : Rat) : Rat := Ribbon.widthOf 7 1.6 q

/-- How far the collar of the sketch opens: 3.7 for an idle channel and 6.2 for one that
carries. -/
def bell (q : Rat) : Rat := if q = 0 then 3.7 else 6.2

def inletChannel (q : Rat) : Ribbon :=
  (Ribbon.link .linear (Cut.facing ⟨6, 52⟩ east (gauge q))
    (capsule.inlet (inletOf (gauge q)) 19)).flare ((inletOf (gauge q)).inward 19) (1 / 3)
      (bell q / 19)

def outletChannel (q : Rat) : Ribbon :=
  (Ribbon.link .linear (capsule.outlet (outletOf (gauge q)) 19)
    (Cut.facing ⟨330, 52⟩ east (gauge q))).flareStart ((outletOf (gauge q)).inward 19) (1 / 3)
      (bell q / 19)

/-- One state of the place, moved to `d`: what the inlet and the outlet carry, and which slots
hold a unit. Everything is built at the origin and moved. -/
def state (d : Vec) (title : String) (inQ outQ : Rat) (back front : Bool) : List SvgNode :=
  [mark ((inletChannel inQ).move d) (if inQ = 0 then 0.16 else 0.42),
    mark ((outletChannel outQ).move d) (if outQ = 0 then 0.16 else 0.42),
    body ((capsule.move d).hull),
    droplet (⟨169, 52⟩ + d) front, droplet (⟨141, 52⟩ + d) back,
    Svg.label (⟨60, 86⟩ + d) "inlet" (face 10.5 0.5),
    Svg.label (⟨155, 86⟩ + d) "held" (face 10.5 0.5),
    Svg.label (⟨270, 86⟩ + d) "outlet" (face 10.5 0.5),
    Svg.label (⟨168, 16⟩ + d) title (face 12 0.85)]

def panel1 : String :=
  picture 720 220
    (state ⟨0, 0⟩ "full, both channels idle" 0 0 true true ++
      state ⟨360, 0⟩ "full, and a unit presses at the inlet" 1 0 true true ++
      state ⟨0, 110⟩ "empty, both channels idle" 0 0 false false ++
      state ⟨360, 110⟩ "a unit enters and one leaves" 1 1 false true)

/-! ## 2. A vessel whose wall opens -/

/-- A vessel with corners of radius 10 around a room for two units. -/
def tank : Vessel := Vessel.around ⟨150, 34, 230, 90⟩ ⟨12, 10⟩ 10

def tankIn : Vessel.Opening := { side := .left, width := gauge 2 }
def tankOutA : Vessel.Opening := { side := .right, width := gauge 1, offset := -16 }
def tankOutB : Vessel.Opening := { side := .right, width := gauge 1, offset := 16 }
def tankIdle : Vessel.Opening := { side := .bottom, width := gauge 0, offset := -10 }

/-- The radius of a collar: in the proportion of the width, as lean4-effect4 has it. -/
def collarOf (w : Rat) : Rat := 3 + w / 4

def tankChannels : List (Ribbon × Rat) :=
  let rIn := collarOf tankIn.width
  let rA := collarOf tankOutA.width
  let rI := collarOf tankIdle.width
  [((Ribbon.link (.bumpX (1 / 2)) (Cut.facing ⟨20, 40⟩ east tankIn.width)
      (tank.inlet tankIn rIn)).flare (tankIn.inward rIn), 0.42),
    ((Ribbon.link (.bumpX (1 / 2)) (tank.outlet tankOutA rA)
      (Cut.facing ⟨360, 30⟩ east tankOutA.width)).flareStart (tankOutA.inward rA), 0.42),
    ((Ribbon.link (.bumpX (1 / 2)) (tank.outlet tankOutB rA)
      (Cut.facing ⟨360, 96⟩ east tankOutB.width)).flareStart (tankOutB.inward rA), 0.42),
    ((Ribbon.link (.bumpY (1 / 2)) (tank.outlet tankIdle rI)
      (Cut.facing ⟨150, 150⟩ ⟨0, 1⟩ tankIdle.width)).flareStart (tankIdle.inward rI), 0.16)]

def tankWall : List (List Cubic) := tank.wall [tankIn, tankOutA, tankOutB, tankIdle]

def panel2 : String :=
  picture 380 160
    (Svg.loops [tank.hull] [.fill (.rgb ink), .fillOpacity (Decimal.ofRat 0.05)] ::
      (tankChannels.map fun x => mark x.1 x.2) ++ tankWall.map (line ·) ++
      [droplet ⟨172, 62⟩ true, droplet ⟨208, 62⟩ true])

/-! ## 3. Where the units went: a trunk, its branches, and their merge -/

/-- The width of a channel in the totals: 9 for each unit. -/
def unit : Rat := 9

def hold : Vessel := Vessel.around ⟨312, 44, 372, 84⟩ ⟨12, 16⟩ 12
def holdIn : Vessel.Opening := { side := .left, width := unit * 4 }
def holdOut : Vessel.Opening := { side := .right, width := unit * 4 }

/-- Where the trunk divides, where its branches join again, and the same on the way out. -/
def forkA : Cut := Cut.facing ⟨96, 64⟩ east (unit * 4)
def joinA : Cut := Cut.facing ⟨262, 64⟩ east (unit * 4)
def forkB : Cut := Cut.facing ⟨422, 64⟩ east (unit * 4)
def joinB : Cut := Cut.facing ⟨588, 64⟩ east (unit * 4)

/-- The shade of the three that go straight on, and of the one that waits. -/
def shades : List Rat := [0.3, 0.5]

/-- A trunk as its two lanes, of three and of one, each in its shade. -/
def asLanes (r : Ribbon) : List (Ribbon × Rat) := (r.lanes [3, 1]).zip shades

/-- A trunk that divides in three and one and joins again: the three go straight on, and the
one goes by a place where it waits. The branches start and end at the parts of two cuts. -/
def detour (fork join : Cut) (wait : Vec) : List (Ribbon × Rat) :=
  match fork.parts [3, 1], join.parts [3, 1] with
  | [a3, a1], [b3, b1] =>
    [(Ribbon.link .linear a3 b3, 0.3),
      (Ribbon.link (.bumpX (1 / 2)) a1 (Cut.facing wait east unit) ++
        Ribbon.link (.bumpX (1 / 2)) (Cut.facing wait east unit) b1, 0.5)]
  | _, _ => []

/-- The ribbons of the totals, each with its shade. A trunk is drawn as its lanes. -/
def totals : List (Ribbon × Rat) :=
  asLanes (Ribbon.link .linear (Cut.facing ⟨14, 64⟩ east (unit * 4)) forkA) ++
    detour forkA joinA ⟨179, 112⟩ ++
    asLanes ((Ribbon.link .linear joinA (hold.inlet holdIn 6)).flare (holdIn.inward 6)) ++
    asLanes ((Ribbon.link .linear (hold.outlet holdOut 6) forkB).flareStart (holdOut.inward 6)) ++
    detour forkB joinB ⟨505, 112⟩ ++
    asLanes (Ribbon.link .linear joinB (Cut.facing ⟨670, 64⟩ east (unit * 4)))

/-- The lips of the parts of a cut, as small marks: where the branches tile the trunk. -/
def lips (c : Cut) : List SvgNode :=
  ((c.parts [3, 1]).flatMap fun p => [p.left, p.right]).map fun p =>
    Svg.dot p 1.6 [.fill (.rgb warm)]

def panel3 : String :=
  picture 690 150
    ((totals.map fun x => mark x.1 x.2) ++ (hold.wall [holdIn, holdOut]).map (line ·) ++
      lips forkA ++ lips joinA ++ lips forkB ++ lips joinB ++
      [Svg.label ⟨55, 40⟩ "offered: 4" (face 10.5 0.5),
        Svg.label ⟨179, 40⟩ "entered at once: 3" (face 10.5 0.5),
        Svg.label ⟨179, 136⟩ "waited at the inlet: 1" (face 10.5 0.5),
        Svg.label ⟨342, 68⟩ "4" (face 13 0.9),
        Svg.label ⟨505, 40⟩ "taken at once: 3" (face 10.5 0.5),
        Svg.label ⟨505, 136⟩ "taken after a wait: 1" (face 10.5 0.5),
        Svg.label ⟨630, 40⟩ "taken: 4" (face 10.5 0.5)])

/-! ## 4. A width at each joint -/

/-- What the place holds after each of the nine commands of the sketch's run. -/
def held : List Rat := [0, 1, 2, 2, 2, 1, 0, 0, 1, 0]

/-- The beats of the run, along `x`, on a line that sags with what is held. -/
def beats : List Vec :=
  (held.zipIdx).map fun (q, i) => ⟨40 + 70 * (i : Rat), 60 + 6 * q⟩

/-- The run as one ribbon: the monotone curve through the beats, as wide at each beat as what
the place holds there. With a finest line of nothing an empty stretch is not drawn. -/
def level (fine : Rat) : Ribbon :=
  Ribbon.across ⟨0, 1⟩ (Curve.monotoneX beats) (held.map (Ribbon.widthOf 14 fine))

/-- A quarter turn as one segment, and as four parts of it. -/
def turn : Cubic := Cubic.corner ⟨0, 0⟩ ⟨70, 0⟩ ⟨70, 70⟩
def turnParts : List Cubic :=
  [turn.between 0 (1 / 4), turn.between (1 / 4) (1 / 2), turn.between (1 / 2) (3 / 4),
    turn.between (3 / 4) 1]

def bend (line : List Cubic) (d : Vec) : Ribbon :=
  (Ribbon.along line (line.map (fun _ => (18 : Rat)) ++ [18])).move d

def panel4 : String :=
  picture 720 250
    ([mark (level 0) 0.3, line (Curve.monotoneX beats) 0.5 0.6,
        mark ((level 1.2).move ⟨0, 60⟩) 0.3] ++
      (beats.map fun p => Svg.dot p 1.6 [.fill (.rgb warm)]) ++
      [mark (bend [turn] ⟨60, 160⟩) 0.3, line ([turn].map (Cubic.move ⟨60, 160⟩)) 0.5 0.6,
        mark (bend turnParts ⟨260, 160⟩) 0.3, line (turnParts.map (Cubic.move ⟨260, 160⟩)) 0.5 0.6,
        Svg.label ⟨95, 246⟩ "one span" (face 10.5 0.5),
        Svg.label ⟨295, 246⟩ "four spans" (face 10.5 0.5),
        Svg.label ⟨560, 30⟩ "no finest line" (face 10.5 0.5),
        Svg.label ⟨560, 92⟩ "a finest line of 1.2" (face 10.5 0.5)])

/-! ## 5. A flow network, laid out and drawn -/

open Whatwg.Svg.Scene (Network)

/-- The totals of the run as a network, as `WhatwgTest/Svg/UseNetwork.lean` has them: the
stages offered, entered at once, waited, held, taken and taken after a wait, numbered from
nought, and how many units went from one to another. -/
def flow : Network (Nat × Nat × Nat) Nat where
  nodes := [0, 1, 2, 3, 4, 5]
  links := [(0, 1, 3), (0, 2, 1), (1, 3, 3), (2, 3, 1), (3, 4, 3), (3, 5, 1)]
  src := fun e => e.1
  dst := fun e => e.2.1
  carry := fun e => e.2.2

/-- The column of a stage. -/
def flowCol : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | _ => 3

/-- A node 12 thick, columns 96 apart, 16 between two nodes of a column, 9 for a unit. -/
def flowMeasure : Network.Measure := ⟨12, 96, 16, Network.times 9⟩

/-- Each link as a ribbon between its two bands, and each node as a vessel around its box. The
layout is in whole units; the picture is shown at twice its size. -/
def panel5 : String :=
  pictureIn 640 136 320 68
    (((flow.channels flowMeasure flowCol).map fun c =>
        mark ((Ribbon.ofChannel 1 c).move ⟨10, 8⟩) 0.3) ++
      flow.nodes.map fun v =>
        body ((Vessel.ofRoom 1 (flow.box flowMeasure flowCol v) ⟨0, 0⟩ 3).move ⟨10, 8⟩).hull)

/-! ## The page -/

def facts : String :=
  let parts := forkA.parts [3, 1]
  "<p class=\"note\">Computed by the same values. The trunk ends at lips " ++
    String.intercalate ", "
      (parts.map fun p => "(" ++ num p.left.x ++ ", " ++ num p.left.y ++ ")") ++
    " and (" ++ num forkA.right.x ++ ", " ++ num forkA.right.y ++ "); its parts tile it: " ++
    toString (Cut.Tiled parts) ++ ". Every ribbon of the page is joined: " ++
    toString ((totals.map (·.1) ++ tankChannels.map (·.1) ++
      [inletChannel 0, inletChannel 1, outletChannel 0, outletChannel 1, level 0]).all
        fun r => r.Joined) ++
    ", and every outline is a chain that ends where it starts: " ++
    toString ((totals.map (·.1) ++ tankChannels.map (·.1)).all
      fun r => Cubic.Closed r.outline) ++
    ". The capsule clears its room: " ++ toString (decide (capsule.Clears room)) ++
    ". The wall of the vessel of panel 2 is " ++ toString tankWall.length ++
    " chains for its four openings, each a chain: " ++
    toString (tankWall.all fun c => Cubic.Chained c) ++ ".</p>\n"

def page : String :=
  "<!doctype html>\n<html lang=\"en\"><head><meta charset=\"utf-8\">\n" ++
    "<title>Ribbons and vessels</title>\n<style>\n" ++
    "body { background: #14110d; color: #ece6dc; font-family: Source Serif 4, Georgia, serif; " ++
    "margin: 0; padding: 32px 40px 64px; max-width: 980px; }\n" ++
    "h1 { font-weight: 400; font-size: 26px; margin: 0 0 6px; }\n" ++
    "h2 { font-weight: 400; font-size: 18px; margin: 40px 0 6px; }\n" ++
    "p { font-size: 15px; line-height: 1.55; max-width: 44em; opacity: .82; " ++
    "margin: 6px 0 14px; }\n" ++
    ".note { font-size: 13px; opacity: .55; }\n" ++
    "svg { display: block; margin: 8px 0; max-width: 100%; height: auto; }\n" ++
    "</style></head><body>\n<h1>Ribbons and vessels</h1>\n" ++
    "<p class=\"note\">Written by <code>workshop/RibbonProbe.lean</code> from the values of " ++
    "<code>Whatwg/Svg/Geometry/Ribbon.lean</code> and <code>Vessel.lean</code>. Nothing here is " ++
    "placed by hand but the ends of the channels and the rooms.</p>\n" ++
    "<h2>1. The capsule of the sketch</h2>\n" ++
    "<p>The vessel around the room of two slots, with an opening on each round end, four " ++
    "inside the edge. A channel is one outline: a straight ribbon and a collar that runs the " ++
    "last nineteen. Its width is what it carries in the step, seven for a unit, and the finest " ++
    "line, 1.6, when idle. The four states are one picture built at the origin and moved.</p>\n" ++
    panel1 ++
    "<h2>2. A wall that opens</h2>\n" ++
    "<p>A vessel with corners of radius ten. Each opening lies on the straight part of a " ++
    "side, so the wall is interrupted there and the collar of the channel, a quarter turn, " ++
    "stands on it. Two units enter on the left and one leaves by each outlet on the right; " ++
    "the channel below is idle.</p>\n" ++
    panel2 ++
    "<h2>3. Where the units went</h2>\n" ++
    "<p>The totals of the run as channels nine wide for each unit. A trunk of four divides in " ++
    "three and one, the one goes by the place where it waited, and the two join again before " ++
    "the vessel; the same on the way out. The branches start and end at the parts of a cut, " ++
    "so they tile the end of the trunk: the small marks are their lips. Each trunk is drawn " ++
    "as its two lanes, the three and the one, which share an edge along its whole length, the " ++
    "collar included.</p>\n" ++
    panel3 ++
    "<h2>4. A width at each joint</h2>\n" ++
    "<p>Above: the run as one ribbon along the monotone curve through its beats, as wide at " ++
    "each beat as what the place holds there. Between two beats the width goes from one to " ++
    "the other and is never outside them. With no finest line an empty stretch has no area " ++
    "and is not drawn; with one it is that line. Below: a ribbon across the normal of a " ++
    "quarter turn. As one span its half steps between the normals of its two ends, and it is " ++
    "narrower in the middle; cut in four it keeps its width.</p>\n" ++
    panel4 ++
    "<h2>5. A flow network, laid out and drawn</h2>\n" ++
    "<p>The same totals as a network. Where each stage stands, and the band of each link at " ++
    "its two ends, are the layout of <code>Whatwg/Svg/Scene/Network.lean</code>, in whole " ++
    "units. Each link is drawn from its two bands by <code>Ribbon.ofChannel</code>, and each " ++
    "stage is a vessel around its box. No place on this panel is set by hand.</p>\n" ++
    panel5 ++ facts ++ "</body></html>\n"

#eval IO.FS.writeFile "docs/research/2026-10-13-living-quantities/ribbon.html" page
