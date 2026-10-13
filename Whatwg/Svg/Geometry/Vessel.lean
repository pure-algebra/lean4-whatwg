import Whatwg.Svg.Geometry.Ribbon
import Whatwg.Svg.Geometry.Outline
import Whatwg.Svg.Scene.Extent

/-!
# Whatwg.Svg.Geometry.Vessel

Owner: a bounded place drawn as a rounded hull, with the openings where channels meet it
(slice S22 of `docs/SVG-PACKAGE-PLAN.md`; ask W22 of
`docs/research/2026-10-12-whatwg-requests.md`). A picture of quantities holds the units of a
bounded place in a vessel: a capsule around the room that a layout gave them, with an inlet
where units enter and an outlet where they leave.

- `Vessel`: the box of the hull and the radius of its corners. `Vessel.around room margin
  radius` is the vessel around a room, and `Vessel.ofRoom` the same from a room of whole units
  (`IBox` of `Whatwg/Svg/Scene/Extent.lean`).
- `Vessel.hull`: **the closed outline**, the box with round corners of
  `Whatwg/Svg/Geometry/Outline.lean`.
- `Vessel.Opening`: a place on a side: the side, how wide, how far from the middle of the side,
  and how far inside the edge. `Vessel.outlet v o` is the cut of a ribbon that leaves through
  it (`Ribbon.Cut`), and `Vessel.inlet v o` the cut of one that enters. With a `reach` the cut
  stands that far outside the edge, where a ribbon stops for its collar
  (`Ribbon.flare`, `Ribbon.flareStart`, with `Vessel.Opening.inward`).
- `Vessel.wall`: **the outline, interrupted at its openings**: the chains of the hull between
  one opening and the next, for a writer that strokes the wall and leaves the channels open.
- `Vessel.Clears v room`: the corners do not cut the room. `Vessel.Fits v o`: the opening lies
  on the straight part of its side.

**The hull and its openings are two things, and a writer draws both.** The vessel does not
fuse its channels into its outline. A channel is a ribbon with its own fill, which changes with
what it carries from one step to the next, and the vessel is drawn in another. What joins them
is a value that both have: an opening gives a cut, and a ribbon ends in a cut. That a channel
meets its opening is then an equation that a program can test, and the hull is the same path
while the channels change.

**A round end.** The capsule of a row of round units has no straight part on its short sides:
its radius is half its height. An opening there is on the line of the side, at the one point
where the hull touches it, and a channel that is to end inside the hull is set in by `inset`.
No cut of a corner at a given width is here: the point of a cubic at a given height is a root
of a cubic. So `Vessel.wall` interrupts a straight part only, and passes over an opening that
does not fit.

The laws are in `Whatwg/Svg/Geometry/Vessel/Laws.lean`.

What this module does not claim: that a point of the room is inside the hull as a curve
encloses a region, which is a statement of topology (the laws say that the room is in the box
of the hull and that no point of the outline is inside the room); an opening on a corner; that
two openings of one side are apart, which a caller sees to.
-/

namespace Whatwg.Svg.Value

open Whatwg.Svg.Scene (IBox)

/-- **A vessel**: the box of its hull, and the radius of its corners. The radius is fitted to
the box where it is drawn (`Cubic.fitRadius`), so a radius of half the height or more makes a
capsule. -/
structure Vessel where
  /-- the box of the hull -/
  box : Box
  /-- the radius of the corners, before it is fitted -/
  radius : Rat
  deriving DecidableEq, Repr, Inhabited

namespace Vessel

/-- A side of a box, as a screen shows it. -/
inductive Side where
  | top
  | right
  | bottom
  | left
  deriving DecidableEq, Repr, Inhabited

/-- The direction out of the box through a side, of length one. -/
def Side.outward : Side → Vec
  | .top => ⟨0, -1⟩
  | .right => ⟨1, 0⟩
  | .bottom => ⟨0, 1⟩
  | .left => ⟨-1, 0⟩

/-- The axis along a side, towards the greater coordinate: `x` for the top and the bottom, `y`
for the left and the right. -/
def Side.axis : Side → Vec
  | .top => ⟨1, 0⟩
  | .right => ⟨0, 1⟩
  | .bottom => ⟨1, 0⟩
  | .left => ⟨0, 1⟩

/-- **An opening**: a place on a side of a vessel where a channel meets it. -/
structure Opening where
  /-- the side it is on -/
  side : Side
  /-- how wide it is: the width of the channel that meets it -/
  width : Rat
  /-- how far its middle is from the middle of the side, along the side towards the greater
  coordinate -/
  offset : Rat := 0
  /-- how far inside the edge it stands: zero on the edge -/
  inset : Rat := 0
  deriving DecidableEq, Repr, Inhabited

/-- The run of a collar that reaches the opening from `reach` outside it: into the vessel. -/
def Opening.inward (o : Opening) (reach : Rat) : Vec := Vec.scale (-reach) o.side.outward

/-- **The vessel around a room**: the room with a margin, across and down, and a radius. -/
def around (room : Box) (margin : Vec) (radius : Rat) : Vessel :=
  ⟨⟨room.x0 - margin.x, room.y0 - margin.y, room.x1 + margin.x, room.y1 + margin.y⟩, radius⟩

/-- **The vessel around a room of whole units**, each `1 / s` long: the room that a layout of
`Whatwg/Svg/Scene/` gives. -/
def ofRoom (s : Nat) (room : IBox) (margin : Vec) (radius : Rat) : Vessel :=
  around ⟨(room.x0 : Rat) / (s : Rat), (room.y0 : Rat) / (s : Rat), (room.x1 : Rat) / (s : Rat),
    (room.y1 : Rat) / (s : Rat)⟩ margin radius

/-- The radius of the corners as they are drawn: fitted to the box. -/
def fit (v : Vessel) : Rat := Cubic.fitRadius v.box v.radius

/-- **The hull**: the closed outline of the vessel, clockwise as a screen shows it. -/
def hull (v : Vessel) (k : Rat := Cubic.kappa) : List Cubic := Cubic.roundRect v.box v.radius k

/-- The vessel moved by `d`. -/
def move (d : Vec) (v : Vessel) : Vessel := ⟨v.box.move d, v.radius⟩

/-- The middle of a side. -/
def middle (v : Vessel) : Side → Vec
  | .top => v.box.top
  | .right => v.box.right
  | .bottom => v.box.bottom
  | .left => v.box.left

/-- How long the straight part of a side is: the side less a corner at each end. -/
def straight (v : Vessel) : Side → Rat
  | .top => v.box.width - 2 * v.fit
  | .right => v.box.height - 2 * v.fit
  | .bottom => v.box.width - 2 * v.fit
  | .left => v.box.height - 2 * v.fit

/-- The straight part of a side, as a box of no thickness. -/
def edge (v : Vessel) : Side → Box
  | .top => ⟨v.box.x0 + v.fit, v.box.y0, v.box.x1 - v.fit, v.box.y0⟩
  | .right => ⟨v.box.x1, v.box.y0 + v.fit, v.box.x1, v.box.y1 - v.fit⟩
  | .bottom => ⟨v.box.x0 + v.fit, v.box.y1, v.box.x1 - v.fit, v.box.y1⟩
  | .left => ⟨v.box.x0, v.box.y0 + v.fit, v.box.x0, v.box.y1 - v.fit⟩

/-- **The cut of a ribbon that leaves through an opening**: as wide as the opening, facing out
of the vessel, its middle on the edge of the side, or `inset` inside it. With a `reach` the
cut stands that far outside: a ribbon that starts there has room for a collar of that run
(`Ribbon.flareStart` with `Opening.inward`). -/
def outlet (v : Vessel) (o : Opening) (reach : Rat := 0) : Ribbon.Cut :=
  Ribbon.Cut.facing
    (v.middle o.side + Vec.scale o.offset o.side.axis + Vec.scale (reach - o.inset) o.side.outward)
    o.side.outward o.width

/-- **The cut of a ribbon that enters through an opening**: the cut of one that leaves, its
lips on the other sides. A ribbon that ends at the cut `reach` outside has room for a collar
of that run (`Ribbon.flare` with `Opening.inward`). -/
def inlet (v : Vessel) (o : Opening) (reach : Rat := 0) : Ribbon.Cut := (v.outlet o reach).flip

/-- **The opening lies on the straight part of its side**: it is not negative in width, and
neither lip is beyond an end of the straight part. -/
def Fits (v : Vessel) (o : Opening) : Prop :=
  0 ≤ o.width ∧ o.width / 2 + o.offset ≤ v.straight o.side / 2 ∧
    o.width / 2 - o.offset ≤ v.straight o.side / 2

instance (v : Vessel) (o : Opening) : Decidable (v.Fits o) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **The corners do not cut the room**: the room is in the box of the hull, and at each
corner the two margins are together no less than the radius as it is drawn. A corner of a
quarter circle of radius `r` leaves a room whose two margins sum to `r` whole. -/
def Clears (v : Vessel) (room : Box) : Prop :=
  v.box.Includes room ∧
    v.fit ≤ (room.x0 - v.box.x0) + (room.y0 - v.box.y0) ∧
    v.fit ≤ (v.box.x1 - room.x1) + (room.y0 - v.box.y0) ∧
    v.fit ≤ (v.box.x1 - room.x1) + (v.box.y1 - room.y1) ∧
    v.fit ≤ (room.x0 - v.box.x0) + (v.box.y1 - room.y1)

instance (v : Vessel) (room : Box) : Decidable (v.Clears room) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-! ## The wall -/

/-- How far along the outline an opening is on its side: the outline runs the top towards the
greater `x`, the right side down, the bottom towards the lesser `x` and the left side up. -/
def Opening.along (o : Opening) : Rat :=
  match o.side with
  | .top => o.offset
  | .right => o.offset
  | .bottom => -o.offset
  | .left => -o.offset

/-- The openings of one side that fit and stand on the edge, in the order in which the outline
meets them. -/
def openingsOn (v : Vessel) (side : Side) (openings : List Opening) : List Opening :=
  (openings.filter fun o => o.side = side ∧ o.inset = 0 ∧ v.Fits o).mergeSort fun a b =>
    a.along ≤ b.along

/-- One straight part of the wall, from `start` to `finish`, with a gap at each cut: a segment
to the left lip of the cut, which the outline meets first, and on from its right lip. A gap is
`none`. -/
def sideWall (start finish : Vec) : List Ribbon.Cut → List (Option Cubic)
  | [] => [some (Cubic.line start finish)]
  | m :: ms => some (Cubic.line start m.left) :: none :: sideWall m.right finish ms

/-- The chains between the gaps of a list. -/
def chains : List (Option Cubic) → List (List Cubic)
  | [] => [[]]
  | none :: rest => [] :: chains rest
  | some c :: rest =>
    match chains rest with
    | first :: more => (c :: first) :: more
    | [] => [[c]]

/-- What each segment of the hull is: the outline of `Cubic.roundRect` is a side and then a
corner, four times, from the top. -/
def hullSides : List (Option Side) :=
  [some .top, none, some .right, none, some .bottom, none, some .left, none]

/-- One segment of the hull as segments and gaps: a side with a gap at each of its openings, and
a corner as it is. -/
def wallBlock (v : Vessel) (openings : List Opening) : Cubic × Option Side → List (Option Cubic)
  | (c, some side) => sideWall c.p0 c.p3 ((v.openingsOn side openings).map fun o => v.outlet o)
  | (c, none) => [some c]

/-- The outline as segments and gaps, from the start of the top side round to it again. -/
def wallItems (v : Vessel) (openings : List Opening) (k : Rat := Cubic.kappa) :
    List (Option Cubic) :=
  ((v.hull k).zip hullSides).flatMap (v.wallBlock openings)

/-- The segments before the first gap of a list, and what stands after that gap: none for a
list with no gap. -/
def cutAtGap : List (Option Cubic) → Option (List Cubic × List (Option Cubic))
  | [] => none
  | none :: rest => some ([], rest)
  | some c :: rest => (cutAtGap rest).map fun x => (c :: x.1, x.2)

/-- **The wall of a vessel**: its outline, interrupted at each opening that fits its side and
stands on the edge. With no such opening it is the hull, one closed chain. With some, it is the
open chains between them, one for each opening, in the order of the outline: each from the
right lip of one opening round to the left lip of the next. The first starts after the first
opening that the outline meets from the start of its top side, and the last passes that
start. -/
def wall (v : Vessel) (openings : List Opening) (k : Rat := Cubic.kappa) : List (List Cubic) :=
  match cutAtGap (v.wallItems openings k) with
  | some (before, after) => chains (after ++ before.map some)
  | none => [v.hull k]

end Vessel

end Whatwg.Svg.Value
