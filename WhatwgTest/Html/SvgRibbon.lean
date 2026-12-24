import Whatwg.Svg.Geometry.Vessel.Laws
import Whatwg.Svg.Geometry.Ribbon.Channel
import Whatwg.Svg.Geometry.Stroke
import Whatwg.Svg.Geometry.Convert

/-!
# WhatwgTest.Html.SvgRibbon

The channels of lean4-effect4 on the ribbon and the vessel of slice S22 of
`docs/SVG-PACKAGE-PLAN.md` (asks W17 and W22). Two pieces of the consumer are here, each on the
package's values. This module imports nothing of that package.

**A forward edge with its collars** (`channel`): `organicCalls` of
`tools/Tools/View/Graph.lean`, lines 634 to 651, read at the consumer's checkout `6ad8f7b8d`.
There an edge is three filled outlines laid over each other: the stroke of the line
(`Grow.stroke`), a collar where it leaves a box or a bar and a collar where it meets one
(`Grow.collar` of `tools/Tools/View/Organic.lean`). Here it is one ribbon, and so one outline:
a link between two cuts with a collar at each end. The width is the consumer's, the trunk's
times the share and never finer than the finest line (line 638: `Ribbon.widthOf`), and so is
the radius of a collar (line 639).

| The consumer's | Here |
| --- | --- |
| `max o.fine (o.trunk * share / 1000000)` | `Ribbon.widthOf`, as `Organic.width` |
| `o.flare * w / max 1 o.trunk` | `Organic.radius` |
| `Grow.stroke seed o w cs tip`, without noise | `Ribbon.link`, between two cuts that face down |
| `Grow.collar x y w R true`, a second outline | `Ribbon.flareStart`, in the one outline |
| `Grow.collar x y w R false`, a third outline | `Ribbon.flare`, in the one outline |
| `stroke_move` | `channel_move` |

How it differs. The consumer's line runs from surface to surface and its collars lie over the
first and the last `R` of it. A ribbon has one outline, so the link here runs between the two
points `R` from the surfaces and each collar is the straight `R` beyond: the curve of the edge
is `2 R` shorter. The quarter turns of the two collars are the consumer's, number for number
(the guards). The noise of the consumer's stroke is not here: since its slice D2 the default
noise is zero, and a ribbon has none.

**The sketch of living quantities** (`docs/research/2026-10-13-living-quantities/sketch.html`,
placed by hand in the consumer): the capsule of two slots with its inlet and its outlet, and
the trunk of four units that divides in three and one. The guards rebuild its numbers from a
vessel around the room of the slots, two openings, and a split.

What exact arithmetic gives, which the consumer does not state: every channel is one chain
that ends where it starts (`closed_channel`); a channel between moved ends is the channel,
moved (`channel_move`); a channel with a collar ends on the surface it meets
(`channel_finish`); the widths of two branches add to their trunk's where neither is at the
finest line (`width_add`).

What this battery does not claim: that a channel here is the consumer's picture of an edge.
No theorem relates this module to that package, and the curve between the collars is shorter
than the consumer's, as said. The guards compare numbers, each worked by hand from the
consumer's code or read from its sketch, as its comment says.
-/

namespace WhatwgTest.Html.SvgRibbon

open Whatwg.Svg.Value
open Whatwg.Svg.Value.Ribbon (Cut Span)

/-! ## A forward edge with its collars -/

/-- The settings of organic strokes that a channel reads (`Tools.View.Organic`), in logical
pixels. -/
structure Organic where
  /-- the width of a line that carries all the work -/
  trunk : Rat := 2.4
  /-- the width of the thinnest line -/
  fine : Rat := 0.8
  /-- the radius of a collar where a line of the trunk's width meets a box or a bar -/
  flare : Rat := 6
  deriving Repr, DecidableEq

/-- The circle constant of a quarter arc by one cubic, as the consumer has it (`Grow.KAPPA`). -/
def KAPPA : Rat := 552 / 1000

/-- **The width of a forward edge** with a share of the work (`organicCalls`, line 638): the
trunk's times its share, never finer than the finest line. The share is a number from `0` to
`1`, where the consumer counts millionths. -/
def Organic.width (o : Organic) (share : Rat) : Rat := Ribbon.widthOf o.trunk o.fine share

/-- **The radius of the collar** of an edge `w` wide (`organicCalls`, line 639): the flare of a
trunk, in the proportion of the width to the trunk's. -/
def Organic.radius (o : Organic) (w : Rat) : Rat := o.flare * w / o.trunk

/-- **A forward edge as one channel** (`organicCalls`, lines 634 to 651): from `a` down to `b`,
as wide as its share says, with a collar where it leaves a surface at `a` (`leaves`) and one
where it meets a surface at `b` (`meets`). The link runs between the points a radius from the
surfaces, and each collar is the straight radius beyond. -/
def channel (o : Organic) (share : Rat) (a b : Vec) (leaves meets : Bool) : Ribbon :=
  let w := o.width share
  let R := o.radius w
  let body := Ribbon.link (.bumpY (1 / 2))
    (Cut.facing (if leaves then a + ⟨0, R⟩ else a) ⟨0, 1⟩ w)
    (Cut.facing (if meets then b - ⟨0, R⟩ else b) ⟨0, 1⟩ w)
  let body := if leaves then body.flareStart ⟨0, -R⟩ KAPPA else body
  if meets then body.flare ⟨0, R⟩ KAPPA else body

/-- **Every channel is one chain that ends where it starts**: for every setting, share, pair
of ends and pair of collars. The consumer writes an edge as three outlines; this is one. -/
theorem closed_channel (o : Organic) (share : Rat) (a b : Vec) (leaves meets : Bool) :
    Cubic.Closed (channel o share a b leaves meets).outline = true := by
  apply Ribbon.closed_outline
  cases leaves <;> cases meets
  · exact Ribbon.joined_link_bumpY _ _ _
  · exact Ribbon.joined_flare _ _ _ _ (Ribbon.joined_link_bumpY _ _ _)
  · exact Ribbon.joined_flareStart _ _ _ _ (Ribbon.joined_link_bumpY _ _ _)
  · exact Ribbon.joined_flare _ _ _ _
      (Ribbon.joined_flareStart _ _ _ _ (Ribbon.joined_link_bumpY _ _ _))

/-- A point less a step, moved, is the moved point less the step. -/
theorem sub_move (p q d : Vec) : p + d - q = p - q + d := by
  apply Vec.ext <;> simp only [Vec.add_def, Vec.sub_def] <;> grind

/-- **A channel between two moved ends is the channel, moved** (`Grow.stroke_move`, and the
collars with it): a program may keep the channel of an edge at the origin and move it into
place. -/
theorem channel_move (o : Organic) (share : Rat) (a b d : Vec) (leaves meets : Bool) :
    channel o share (a + d) (b + d) leaves meets = (channel o share a b leaves meets).move d := by
  cases leaves <;> cases meets <;>
    simp only [channel, Bool.false_eq_true, ite_false, ite_true, sub_move, Vec.add_right_comm _ d,
      Cut.facing_move, Ribbon.link_move, Ribbon.flare_move, Ribbon.flareStart_move]

/-- **A channel with a collar ends on the surface it meets**: its last cut has its middle at
`b`, and is wider than the channel by the radius of the collar on each side. -/
theorem channel_finish (o : Organic) (share : Rat) (a b : Vec) (leaves : Bool) :
    (channel o share a b leaves true).finish? =
      some ⟨b, ⟨-(o.width share / 2) - o.radius (o.width share), 0⟩⟩ := by
  have hb : ∀ p : Vec, (Ribbon.link (.bumpY (1 / 2)) (Cut.facing p ⟨0, 1⟩ (o.width share))
      (Cut.facing (b - ⟨0, o.radius (o.width share)⟩) ⟨0, 1⟩ (o.width share))).finish? =
        some (Cut.facing (b - ⟨0, o.radius (o.width share)⟩) ⟨0, 1⟩ (o.width share)) :=
    fun p => Ribbon.finish?_link _ _ _
  have e : (some (Cut.mk (b - ⟨0, o.radius (o.width share)⟩ + ⟨0, o.radius (o.width share)⟩)
      (Vec.scale (o.width share / 2) (Vec.perp ⟨0, 1⟩) +
        Vec.scale 1 (Vec.perp ⟨0, o.radius (o.width share)⟩))) : Option Cut) =
      some ⟨b, ⟨-(o.width share / 2) - o.radius (o.width share), 0⟩⟩ := by
    congr 1
    apply Cut.ext <;> apply Vec.ext <;>
      simp only [Vec.perp, Vec.scale, Vec.add_def, Vec.sub_def] <;> grind
  cases leaves
  · exact (Ribbon.finish?_flare _ _ KAPPA 1 _ (hb a)).trans e
  · have hs := Ribbon.finish?_flare
      ((Ribbon.link (.bumpY (1 / 2)) (Cut.facing (a + ⟨0, o.radius (o.width share)⟩) ⟨0, 1⟩
        (o.width share)) (Cut.facing (b - ⟨0, o.radius (o.width share)⟩) ⟨0, 1⟩
        (o.width share))).flareStart ⟨0, -o.radius (o.width share)⟩ KAPPA)
      ⟨0, o.radius (o.width share)⟩ KAPPA 1
      (Cut.facing (b - ⟨0, o.radius (o.width share)⟩) ⟨0, 1⟩ (o.width share))
      (by
        rw [Ribbon.flareStart, Ribbon.finish?_reverse, Ribbon.start?_flare,
          Ribbon.start?_reverse, hb, Option.map_some, Option.map_some, Cut.flip_flip])
    exact hs.trans e

/-- **The widths of two branches add to their trunk's**, where neither branch is at the finest
line: a fork drawn at the consumer's widths shows what it conserves. -/
theorem width_add (o : Organic) {p q : Rat} (hf : 0 ≤ o.fine) (hp : o.fine ≤ o.trunk * p)
    (hq : o.fine ≤ o.trunk * q) : o.width (p + q) = o.width p + o.width q :=
  Ribbon.widthOf_add hf hp hq

/-! ## The edge beside the consumer

Each guard is a finite evaluation. A comment says what the consumer computes for the same
input and how that number was found. -/

/-- Asymmetric right-edge controls, in the connected-stroke consumer's milli grid. -/
def pairedRight : Cubic := Cubic.ofGrid 1000
  ⟨⟨0, 0⟩, ⟨2, 5⟩, ⟨9, 12⟩, ⟨10, 20⟩⟩

/-- Asymmetric left-edge controls, whose midpoint need not lie on the milli grid. -/
def pairedLeft : Cubic := Cubic.ofGrid 1000
  ⟨⟨4, 0⟩, ⟨5, 8⟩, ⟨14, 13⟩, ⟨14, 20⟩⟩

-- Readers: both complete supplied edges return through the existing span projections.
example : (Span.ofEdges pairedRight pairedLeft).right = pairedRight :=
  Span.ofEdges_right pairedRight pairedLeft
example : (Span.ofEdges pairedRight pairedLeft).left = pairedLeft :=
  Span.ofEdges_left pairedRight pairedLeft

-- Control: rounding the centre first loses the half-milli control coordinate.
#guard (Span.ofEdges pairedRight pairedLeft).centre.p1.x = 7 / 2000
#guard Vec.snap 1000 (Span.ofEdges pairedRight pairedLeft).centre.p1 ≠
  (Span.ofEdges pairedRight pairedLeft).centre.p1

-- The widths of line 638. A whole share is the trunk, 2.4; a quarter is 0.6, below the finest
-- line, so it is drawn at 0.8; and an idle edge is the finest line. By hand from the
-- consumer's line: `max 800 (2400 * 250000 / 1000000)` is 800 thousandths.
#guard ([1, 1 / 2, 1 / 4, 0] : List Rat).map ({} : Organic).width = [2.4, 1.2, 0.8, 0.8]

-- `width_add` at the default look: two branches of a half each add to their trunk. The
-- control: two branches of a quarter each are at the floor, where the premise of the law
-- fails, and are together wider than their trunk of a half.
example : ({} : Organic).width (1 / 2 + 1 / 2) =
    ({} : Organic).width (1 / 2) + ({} : Organic).width (1 / 2) :=
  width_add {} (by decide +kernel) (by decide +kernel) (by decide +kernel)
#guard ({} : Organic).width (1 / 4) + ({} : Organic).width (1 / 4) ≠ ({} : Organic).width (1 / 2)

-- The radius of line 639: 6 for a trunk, and 2 for the finest line.
#guard [({} : Organic).radius 2.4, ({} : Organic).radius 0.8] = [6, 2]

-- The collar where an edge 2.4 wide leaves a surface at (10, 20) downward. The consumer's
-- `Grow.collar 10000 20000 2400 6000 true`, by hand in `WhatwgTest/Html/SvgStroke.lean`, has
-- the arcs (8800, 26000) (8800, 22688) (6112, 20000) (2800, 20000) and
-- (17200, 20000) (13888, 20000) (11200, 22688) (11200, 26000). The kit's `Stroke.collar` at
-- the consumer's roundness has those numbers, and the first span of the channel has the same
-- two arcs as its edges: the right edge is the first, run the other way, and the left edge is
-- the second.
#guard (channel {} 1 ⟨10, 20⟩ ⟨10, 80⟩ true false).rights.head?.map Cubic.reverse ==
  (Stroke.collar ⟨10, 20⟩ 2.4 6 true KAPPA).head?
#guard (channel {} 1 ⟨10, 20⟩ ⟨10, 80⟩ true false).lefts.head? ==
  ((Stroke.collar ⟨10, 20⟩ 2.4 6 true KAPPA).drop 2).head?

-- The collar where it meets a surface at (10, 80): `Grow.collar 10000 80000 2400 6000 false`.
#guard (channel {} 1 ⟨10, 20⟩ ⟨10, 80⟩ false true).rights.getLast? ==
  (Stroke.collar ⟨10, 80⟩ 2.4 6 false KAPPA).head?
#guard (channel {} 1 ⟨10, 20⟩ ⟨10, 80⟩ false true).lefts.getLast?.map Cubic.reverse ==
  ((Stroke.collar ⟨10, 80⟩ 2.4 6 false KAPPA).drop 2).head?

-- A whole edge from (10, 20) to (40, 80) with both collars, as `Path.ofLoop` writes it: one
-- subpath of six curves and two straight caps, where the consumer writes three subpaths. The
-- link runs from (10, 26) to (40, 74).
#guard toString (Path.ofLoop (channel {} 1 ⟨10, 20⟩ ⟨40, 80⟩ true true).outline) ==
  "M2.8,20C6.112,20 8.8,22.688 8.8,26C8.8,50 38.8,50 38.8,74C38.8,77.312 36.112,80 32.8,80" ++
  "H47.2C43.888,80 41.2,77.312 41.2,74C41.2,50 11.2,50 11.2,26C11.2,22.688 13.888,20 17.2,20Z"

-- An edge that carries a quarter is drawn at the finest line, with a collar of radius 2.
#guard toString (Path.ofLoop (channel {} (1 / 4) ⟨10, 20⟩ ⟨40, 80⟩ true true).outline) ==
  "M7.6,20C8.704,20 9.6,20.896 9.6,22C9.6,50 39.6,50 39.6,78C39.6,79.104 38.704,80 37.6,80" ++
  "H42.4C41.296,80 40.4,79.104 40.4,78C40.4,50 10.4,50 10.4,22C10.4,20.896 11.296,20 12.4,20Z"

/-! ## The sketch of living quantities

The numbers of `docs/research/2026-10-13-living-quantities/sketch.html`, which the consumer
placed by hand. -/

/-- The direction of a channel that runs across the screen. -/
def east : Vec := ⟨1, 0⟩

/-- The width of a channel for each unit that it carries, in the totals of the sketch. -/
def unit : Rat := 9

/-- The room of the two slots of the capsule: two circles of radius 10.5 about (141, 52) and
(169, 52). -/
def room : Box := ⟨130.5, 41.5, 179.5, 62.5⟩

/-- **The capsule of the sketch**: the vessel around the room of its slots. The sketch writes
it as `rect x="118" y="35" width="74" height="34" rx="17"`. -/
def capsule : Vessel := Vessel.around room ⟨12.5, 6.5⟩ 17

/-- The inlet of the capsule, for a channel `w` wide: on its left end, 4 inside the edge. -/
def inletOf (w : Rat) : Vessel.Opening := { side := .left, width := w, inset := 4 }

/-- The outlet of the capsule: on its right end, 4 inside the edge. -/
def outletOf (w : Rat) : Vessel.Opening := { side := .right, width := w, inset := 4 }

/-- **The inlet channel of the sketch**: from (6, 52) to the capsule, `w` wide, with a collar
that runs the last 19 and opens by `spread` on each side. -/
def inletChannel (w spread : Rat) : Ribbon :=
  (Ribbon.link .linear (Cut.facing ⟨6, 52⟩ east w) (capsule.inlet (inletOf w) 19)).flare
    ((inletOf w).inward 19) (1 / 3) (spread / 19)

/-- **The outlet channel of the sketch**: from the capsule to (330, 52). -/
def outletChannel (w spread : Rat) : Ribbon :=
  (Ribbon.link .linear (capsule.outlet (outletOf w) 19) (Cut.facing ⟨330, 52⟩ east w)).flareStart
    ((outletOf w).inward 19) (1 / 3) (spread / 19)

-- The capsule is the box that the sketch writes, and a capsule: its radius is half its height.
#guard capsule.box = ⟨118, 35, 192, 69⟩
#guard capsule.fit = 17 ∧ capsule.straight .left = 0

-- The corners do not cut the room: the two margins, 12.5 and 6.5, are together more than the
-- radius (`Vessel.around_clears`). So no point of the outline of the capsule is inside the
-- room of its slots (`Vessel.hull_clear`). The control: with a margin of 6.5 on every side
-- the premise fails, and the corners would cut the room.
theorem capsule_clears : capsule.Clears room :=
  Vessel.around_clears room _ 17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
example (c : Cubic) (h : c ∈ capsule.hull) {t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ¬ (room.x0 < (c.pointAt t).x ∧ (c.pointAt t).x < room.x1 ∧ room.y0 < (c.pointAt t).y ∧
      (c.pointAt t).y < room.y1) :=
  Vessel.hull_clear capsule room Cubic.kappa capsule_clears (by decide +kernel)
    (by decide +kernel) c h h0 h1
#guard !decide ((Vessel.around room ⟨6.5, 6.5⟩ 17).Clears room)

-- An idle inlet, 1.6 wide. The sketch draws its outline from (6, 52.8) along to (103, 52.8),
-- opening to (122, 56.5), across to (122, 47.5) and back by (103, 51.2) to (6, 51.2): read
-- from the first path of the sketch. The channel has those knots, and ends on the opening,
-- 9 wide.
#guard toString (Path.ofLoop (inletChannel 1.6 3.7).outline) ==
  "M6,52.8H103C109.333,52.8 122,55.267 122,56.5V47.5C122,48.733 109.333,51.2 103,51.2H6Z"
#guard (inletChannel 1.6 3.7).finish? = some ⟨⟨122, 52⟩, ⟨0, 4.5⟩⟩

-- An inlet that carries one unit, 7 wide: the sketch opens it from (103, 55.5) to (122, 61.7).
#guard toString (Path.ofLoop (inletChannel 7 6.2).outline) ==
  "M6,55.5H103C109.333,55.5 122,59.633 122,61.7V42.3C122,44.367 109.333,48.5 103,48.5H6Z"

-- The idle outlet: the sketch draws it from (188, 56.5) narrowing to (207, 52.8), along to
-- (330, 52.8) and back. It starts on the opening.
#guard toString (Path.ofLoop (outletChannel 1.6 3.7).outline) ==
  "M188,56.5C188,55.267 200.667,52.8 207,52.8H330V51.2H207C200.667,51.2 188,48.733 188,47.5Z"
#guard (outletChannel 1.6 3.7).start? = some ⟨⟨188, 52⟩, ⟨0, 4.5⟩⟩

-- Each channel meets its opening, for every width and every spread: the middle of its end is
-- the middle of the cut that the vessel gives (`Vessel.flare_inlet`,
-- `Vessel.flareStart_outlet`), and each outline is one chain that ends where it starts
-- (`Ribbon.closed_outline`).
example (w spread : Rat) :
    (inletChannel w spread).finish? =
      some ⟨(capsule.inlet (inletOf w)).mid,
        (capsule.inlet (inletOf w)).half + Vec.scale (spread / 19) ((inletOf w).inward 19).perp⟩ :=
  Vessel.flare_inlet capsule (inletOf w) 19 (1 / 3) (spread / 19) _ (Ribbon.finish?_link _ _ _)
example (w spread : Rat) :
    (outletChannel w spread).start? =
      some ⟨(capsule.outlet (outletOf w)).mid,
        (capsule.outlet (outletOf w)).half -
          Vec.scale (spread / 19) ((outletOf w).inward 19).perp⟩ :=
  Vessel.flareStart_outlet capsule (outletOf w) 19 (1 / 3) (spread / 19) _
    (Ribbon.start?_link _ _ _)
example (w spread : Rat) : Cubic.Closed (inletChannel w spread).outline = true :=
  Ribbon.closed_outline _ (Ribbon.joined_flare _ _ _ _ (Ribbon.joined_link_linear _ _))
example (w spread : Rat) : Cubic.Closed (outletChannel w spread).outline = true :=
  Ribbon.closed_outline _ (Ribbon.joined_flareStart _ _ _ _ (Ribbon.joined_link_linear _ _))

-- The inlet channel stays in the band of its line: the box of its centre line, from (6, 52)
-- to (122, 52), wider by the 9.7 of its widest half (`Ribbon.outline_within`). That box is
-- from (-3.7, 42.3) to (131.7, 61.7), and no segment of the outline is outside it.
example (c : Cubic) (h : c ∈ (inletChannel 7 6.2).outline) :
    (Box.pad 9.7 ⟨6, 52, 122, 52⟩).Includes c.box :=
  Ribbon.outline_within (inletChannel 7 6.2) ⟨6, 52, 122, 52⟩ 9.7 (by decide +kernel)
    (by decide +kernel) c h
#guard Box.pad 9.7 ⟨6, 52, 122, 52⟩ = ⟨-3.7, 42.3, 131.7, 61.7⟩

-- A capsule has no straight part on its ends, so no opening fits them and the wall is the
-- hull. On a vessel with corners of radius 8 the same two openings fit, and the wall is two
-- chains, each from the right lip of one opening to the left lip of the other. That each is a
-- chain is `Vessel.wall_chained`; where they end is this evaluation.
#guard !decide (capsule.Fits { side := .left, width := 7 })
#guard capsule.wall [inletOf 7, outletOf 7] = [capsule.hull]
#guard ((Vessel.mk ⟨100, 20, 200, 80⟩ 8).wall
    [{ side := .left, width := 10 }, { side := .right, width := 10 }]).map
      (fun c => toString (Path.ofCubics c)) ==
  ["M200,55V72C200,76.418 196.418,80 192,80H108C103.582,80 100,76.418 100,72V55",
    "M100,45V28C100,23.582 103.582,20 108,20H192C196.418,20 200,23.582 200,28V45"]

/-! ### Where the units went: a trunk and its branches -/

/-- The end of the trunk of the sketch's totals: four units wide, at (96, 64). -/
def trunkEnd : Cut := Cut.facing ⟨96, 64⟩ east (unit * 4)

-- The trunk: four units offered, 36 wide, from (14, 64) to (96, 64). The sketch draws the
-- rectangle from (14, 82) to (96, 82), up to (96, 46) and back to (14, 46).
#guard toString (Path.ofLoop
    (Ribbon.link .linear (Cut.facing ⟨14, 64⟩ east (unit * 4)) trunkEnd).outline) ==
  "M14,82H96V46H14Z"

-- Three entered at once and one waited: the trunk divides in three and one. The branches
-- start at the lips (96, 46), (96, 73) and (96, 82): the first is 27 wide and the second 9,
-- as the sketch draws them. They tile the end of the trunk (`Cut.parts_tiled`), and a branch
-- that leaves along `x` from a part stays in every box that holds its four lips
-- (`Ribbon.link_bumpX_within`).
#guard (trunkEnd.parts [3, 1]).map (fun c => (c.left, c.right)) =
  [(⟨96, 46⟩, ⟨96, 73⟩), (⟨96, 73⟩, ⟨96, 82⟩)]
#guard trunkEnd.parts [3, 1] =
  [Cut.facing ⟨96, 59.5⟩ east (unit * 3), Cut.facing ⟨96, 77.5⟩ east unit]

-- The trunk as its two lanes, the three and the one, before they part: two rectangles that
-- share the edge at 73 along the whole trunk. The lanes end at the parts of the cut at which
-- the trunk ends (`Ribbon.lanes_finish`), where the branches start.
#guard ((Ribbon.link .linear (Cut.facing ⟨14, 64⟩ east (unit * 4)) trunkEnd).lanes [3, 1]).map
    (fun r => toString (Path.ofLoop r.outline)) == ["M14,73H96V46H14Z", "M14,82H96V73H14Z"]
example :
    ((Ribbon.link .linear (Cut.facing ⟨14, 64⟩ east (unit * 4)) trunkEnd).lanes [3, 1]).map
      Ribbon.finish? = (trunkEnd.parts [3, 1]).map some :=
  Ribbon.lanes_finish _ _ _ (Ribbon.finish?_link _ _ _)

-- A branch that carries nothing has no width at the joint, and the others tile the trunk
-- without it.
#guard (trunkEnd.parts [3, 0, 1]).map (fun c => (c.left, c.right)) =
  [(⟨96, 46⟩, ⟨96, 73⟩), (⟨96, 73⟩, ⟨96, 73⟩), (⟨96, 73⟩, ⟨96, 82⟩)]

/-! ### The totals as a flow network

`WhatwgTest/Svg/UseNetwork.lean` lays the same totals out as a network in whole units
(`Whatwg/Svg/Scene/Network.lean`) and evaluates the bands of its links. `Ribbon.ofChannel`
draws a link from its two bands. -/

-- The leg of the message that waited: that test evaluates its band at the source as the
-- upright from (12, 27) to (12, 36), and at the target from (96, 43) to (96, 52). Its ribbon
-- is one outline between those four ends, 9 wide at both: along the lower edge, up the band
-- at the target, back along the upper edge, and closed up the band at the source.
#guard toString (Path.ofLoop (Ribbon.ofChannel 1
    (⟨(), ⟨12, 27, 12, 36⟩, ⟨96, 43, 96, 52⟩⟩ : Whatwg.Svg.Scene.Network.Channel Unit)).outline) ==
  "M12,36C54,36 54,52 96,52V43C54,43 54,27 12,27Z"

-- The leg of the three that entered at once runs level, so its ribbon is a rectangle.
#guard toString (Path.ofLoop (Ribbon.ofChannel 1
    (⟨(), ⟨12, 0, 12, 27⟩, ⟨96, 0, 96, 27⟩⟩ : Whatwg.Svg.Scene.Network.Channel Unit)).outline) ==
  "M12,27H96V0H12Z"

end WhatwgTest.Html.SvgRibbon
