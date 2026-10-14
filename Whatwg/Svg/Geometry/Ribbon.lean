import Whatwg.Svg.Geometry.Shape
import Whatwg.Svg.Geometry.Root
import Whatwg.Svg.Geometry.Stack

/-!
# Whatwg.Svg.Geometry.Ribbon

Owner: a channel drawn as one filled outline, whose width is data (slice S22 of
`docs/SVG-PACKAGE-PLAN.md`; ask W17 of `docs/research/2026-10-12-whatwg-requests.md`). A picture
of quantities draws a flow as a channel that is as wide as what it carries: wide where much
moves, the finest line where nothing does, and where one flow divides, branches that are
together as wide as their trunk.

`Whatwg/Svg/Geometry/Stroke.lean` draws a line of varying width by reading its centre line at
samples, moving each along a rounded normal, and putting a spline through the points. That is
right for a line drawn by hand, and it leaves four things that a channel needs: a width that a
caller sets at a joint, an edge whose place is known exactly, an end that meets another end with
no gap, and the collar in the same outline. This module has those, and no second stroke.

**A span is two cubics.** `Ribbon.Span` holds the centre of a stretch of ribbon, and its half:
the vector from the centre to the right edge, as a cubic of its own. The right edge is the two
added, point by point, and the left edge the centre less the half. So the edge at a parameter
is the centre at that parameter and the half at that parameter, exactly, and a law of a ribbon
is a law of two cubics.

- `Ribbon.Cut`: a ribbon at one place across it: its middle and its half vector.
  `Cut.facing p dir w` is the cut of a ribbon `w` wide that passes `p` along the direction
  `dir`, and `Cut.ofLips left right` the cut between two points.
- `Cut.parts c weights`: **a split, and its mirror, a merge.** The cut divided in the
  proportions of the weights, from its left lip to its right. Each part starts where the one
  before it ends, so the branches of a trunk tile its end.
- `Ribbon.widthOf unit fine q`: the width of a channel that carries `q`.
- `Span.eased c a b`: the half goes from `a` to `b` along `Noise.smooth`, level at both ends.
  `Span.even c h` keeps one half.
- `Span.flare cut run spread`, `Span.collar cut run`: **where a ribbon meets a body.** A
  straight run from a cut, on which each edge turns outwards by a rounded corner. A collar is
  the quarter turn of lean4-effect4's `collar`, here part of the one outline.
- `Ribbon`: spans in a row. `Ribbon.eased line halves` takes a centre line and a half at each
  joint; `Ribbon.across u line widths` a width at each joint across one direction;
  `Ribbon.along line widths` a width at each joint across the normal of the line there;
  `Ribbon.link form a b` joins two cuts, as d3's link joins two points.
- `Ribbon.outline`: **the one closed outline**: out along the right edge, across the end, back
  along the left edge, across the start.
- `Ribbon.lane r f g`, `Ribbon.lanes r weights`: a ribbon divided along its whole length, as
  `Cut.parts` divides it at one place.
- `Ribbon.flare`, `Ribbon.flareStart`: a collar at the end, and at the start.

The laws of a cut, of a split and of a width are in `Whatwg/Svg/Geometry/Ribbon/Split.lean`,
and those of a span and of a ribbon in `Whatwg/Svg/Geometry/Ribbon/Laws.lean`.

**A width of nothing.** A span whose half is zero has both edges on its centre line. Its
outline is closed and has no area, so a fill draws nothing. A caller that wants an idle channel
drawn as the finest line gives it that width: `Ribbon.widthOf` has the floor.

**Which way is right.** The half points to the right of the direction of travel on a screen,
where `y` grows downwards (`Vec.perp`), as in `Stroke.lean`. A half that points to the left
draws the same region with its outline run the other way.

What this module does not claim. The width of a ribbon is across its half vectors, and a half
is a right angle to the line only where a caller makes it so: `Ribbon.along` takes a rounded
normal at each joint and steps between two of them inside a span, so a span that turns far is
narrower in its middle than at its ends. Cut the line into more spans where it turns. No
outline is claimed not to cross itself, and two branches of a split meet at their joint and
nowhere else by any law here. A cap is a straight segment.
-/

namespace Whatwg.Svg.Value

/-! ## A cut across a ribbon -/

/-- **A ribbon at one place across it**: its middle, and the vector from the middle to its
right lip. The left lip is as far the other way. -/
structure Ribbon.Cut where
  /-- the middle: a point of the centre line -/
  mid : Vec
  /-- from the middle to the right lip -/
  half : Vec
  deriving DecidableEq, Repr, Inhabited

namespace Ribbon.Cut

/-- The right lip: to the right of the direction of travel. -/
def right (c : Cut) : Vec := c.mid + c.half

/-- The left lip. -/
def left (c : Cut) : Vec := c.mid - c.half

/-- **The cut of a ribbon `w` wide that passes `p` along the direction `dir`.** Its half is
`w / 2` of the quarter turn of `dir`, so for a `dir` of length one along an axis the lips are
`w` apart, exactly. -/
def facing (p dir : Vec) (w : Rat) : Cut := ⟨p, Vec.scale (w / 2) dir.perp⟩

/-- **The cut between two lips**: its middle is half way between them. A layout that has the
two ends of a band, as a flow network has of each link, makes its cut so. -/
def ofLips (left right : Vec) : Cut := ⟨left.mid right, Vec.scale (1 / 2) (right - left)⟩

/-- The cut moved by `d`. -/
def move (d : Vec) (c : Cut) : Cut := ⟨c.mid + d, c.half⟩

/-- The same cut, of a ribbon that travels the other way: its lips change sides. -/
def flip (c : Cut) : Cut := ⟨c.mid, -c.half⟩

/-- The part of the cut from the share `f` to the share `g` of the way from its left lip to
its right: the whole for `0` and `1`. -/
def part (c : Cut) (f g : Rat) : Cut :=
  ⟨c.mid + Vec.scale (f + g - 1) c.half, Vec.scale (g - f) c.half⟩

/-- **A split of a cut by weights**, from its left lip to its right: each part is the share of
its weight in the sum, and starts where the part before it ends (`stack` of
`Whatwg/Svg/Geometry/Stack.lean`). The branches of a trunk start at these, and the branches
that merge into a trunk end at them. For weights that sum to zero every part is at the left
lip and has no width. -/
def parts (c : Cut) (weights : List Rat) : List Cut :=
  (stack 0 weights).map fun p => c.part (p.1 / total weights) (p.2 / total weights)

/-- Each cut of the list has its left lip where the one before it has its right lip. -/
def Tiled : List Cut → Bool
  | a :: b :: rest => a.right = b.left && Tiled (b :: rest)
  | _ => true

end Ribbon.Cut

/-! ## A stretch of ribbon -/

/-- **A stretch of ribbon**: its centre, and its half, the vector from the centre to the right
edge as a cubic of its own. At a parameter the right edge is the centre and the half, and the
left edge the centre less the half. -/
structure Ribbon.Span where
  /-- the centre line of the stretch -/
  centre : Cubic
  /-- from the centre to the right edge, at each parameter -/
  half : Cubic
  deriving DecidableEq, Repr, Inhabited

namespace Ribbon.Span

/-- The span between two cubic edges in their direction of travel: each centre control is
their midpoint, and each half control is half their difference, from left to right. -/
def ofEdges (right left : Cubic) : Span :=
  ⟨⟨right.p0.mid left.p0, right.p1.mid left.p1, right.p2.mid left.p2, right.p3.mid left.p3⟩,
    ⟨Vec.scale (1 / 2) (right.p0 - left.p0), Vec.scale (1 / 2) (right.p1 - left.p1),
      Vec.scale (1 / 2) (right.p2 - left.p2), Vec.scale (1 / 2) (right.p3 - left.p3)⟩⟩

/-- The right edge. -/
def right (s : Span) : Cubic :=
  ⟨s.centre.p0 + s.half.p0, s.centre.p1 + s.half.p1, s.centre.p2 + s.half.p2,
    s.centre.p3 + s.half.p3⟩

/-- The left edge. -/
def left (s : Span) : Cubic :=
  ⟨s.centre.p0 - s.half.p0, s.centre.p1 - s.half.p1, s.centre.p2 - s.half.p2,
    s.centre.p3 - s.half.p3⟩

/-- The cut at which the span starts. -/
def start (s : Span) : Cut := ⟨s.centre.p0, s.half.p0⟩

/-- The cut at which the span ends. -/
def finish (s : Span) : Cut := ⟨s.centre.p3, s.half.p3⟩

/-- **A span whose half goes from `a` to `b`**, level at both ends: at the parameter `t` the
half is the step from `a` to `b` at `Noise.smooth t` (`eased_half_pointAt` of the laws). So it
is never outside the two, and each edge leaves and arrives along the centre. -/
def eased (c : Cubic) (a b : Vec) : Span := ⟨c, ⟨a, a, b, b⟩⟩

/-- A span of one half from end to end. -/
def even (c : Cubic) (h : Vec) : Span := eased c h h

/-- **A flare from a cut**: the ribbon runs straight on by `run`, and each edge turns outwards
by `spread` with a rounded corner (`Cubic.corner`, of roundness `k`): the right edge from the
right lip towards the point `run` on, and from there `spread` out; the left edge the mirror
of it (`flare_right`, `flare_left` of the laws). -/
def flare (c : Cut) (run spread : Vec) (k : Rat := Cubic.kappa) : Span :=
  ⟨⟨c.mid, c.mid + Vec.scale k run, c.mid + run, c.mid + run⟩,
    ⟨c.half, c.half, c.half + Vec.scale (1 - k) spread, c.half + spread⟩⟩

/-- **A collar from a cut**: a flare whose spread is the quarter turn of its run, `wide` times.
With a `wide` of one each edge is a quarter of a circle, nearly, of the radius that `run` is
long: where a ribbon meets a body, as a branch widens into its trunk. A lesser `wide` is a
longer and gentler bell, and a lesser roundness `k` opens it earlier along the run. -/
def collar (c : Cut) (run : Vec) (k : Rat := Cubic.kappa) (wide : Rat := 1) : Span :=
  flare c run (Vec.scale wide run.perp) k

/-- The span moved by `d`: its centre moved, its half kept. -/
def move (d : Vec) (s : Span) : Span := ⟨s.centre.move d, s.half⟩

/-- The span run from its end to its start. Right and left change sides with the direction of
travel, so the half is turned about. -/
def reverse (s : Span) : Span := ⟨s.centre.reverse, s.half.reverse.map fun v => -v⟩

/-- The part of the span from the parameter `a` to the parameter `b`: a span again, whose
edges are those parts of the edges (`between_right` of the laws). -/
def between (s : Span) (a b : Rat) : Span := ⟨s.centre.between a b, s.half.between a b⟩

/-- **A lane of a span**: the part of it from the share `f` to the share `g` of the way from
its left edge to its right, at every parameter. The whole span for `0` and `1`. It starts and
ends at those parts of the two cuts of the span (`Cut.part`). -/
def part (s : Span) (f g : Rat) : Span :=
  ⟨⟨s.centre.p0 + Vec.scale (f + g - 1) s.half.p0, s.centre.p1 + Vec.scale (f + g - 1) s.half.p1,
      s.centre.p2 + Vec.scale (f + g - 1) s.half.p2,
      s.centre.p3 + Vec.scale (f + g - 1) s.half.p3⟩,
    s.half.map (Vec.scale (g - f))⟩

end Ribbon.Span

/-! ## A ribbon -/

/-- **A ribbon**: stretches in a row. It is joined where each starts at the cut at which the
one before it ends (`Ribbon.Joined`). -/
structure Ribbon where
  /-- the stretches, from the start of the ribbon to its end -/
  spans : List Ribbon.Span
  deriving DecidableEq, Repr, Inhabited

namespace Ribbon

/-- **The width of a channel that carries `q`**: `unit` for each one that it carries, and never
finer than `fine`, the finest line. A channel that carries nothing is drawn as the finest line,
and with a `fine` of zero it is not drawn. -/
def widthOf (unit fine q : Rat) : Rat := max fine (unit * q)

/-- One ribbon after another. -/
instance : Append Ribbon := ⟨fun r s => ⟨r.spans ++ s.spans⟩⟩

/-- The cut at which the ribbon starts, and none for a ribbon of no span. -/
def start? (r : Ribbon) : Option Cut := r.spans.head?.map Span.start

/-- The cut at which the ribbon ends, and none for a ribbon of no span. -/
def finish? (r : Ribbon) : Option Cut := r.spans.getLast?.map Span.finish

/-- Each span starts at the cut at which the one before it ends: the centres are a chain, and
so are the halves. -/
def Joined (r : Ribbon) : Bool :=
  Cubic.Chained (r.spans.map fun s => s.centre) && Cubic.Chained (r.spans.map fun s => s.half)

/-- The right edge, span by span. -/
def rights (r : Ribbon) : List Cubic := r.spans.map Span.right

/-- The left edge, span by span, in the direction of travel. -/
def lefts (r : Ribbon) : List Cubic := r.spans.map Span.left

/-- **The closed outline of a ribbon**: out along its right edge, straight across its end, back
along its left edge, and straight across its start. One chain that ends where it starts for a
joined ribbon (`closed_outline` of the laws), which `Path.ofLoop` writes as one subpath. No
outline for no span. -/
def outline (r : Ribbon) : List Cubic :=
  match r.start?, r.finish? with
  | some a, some z =>
    r.rights ++ [Cubic.line z.right z.left] ++ Cubic.reverseAll r.lefts ++
      [Cubic.line a.left a.right]
  | _, _ => []

/-- The ribbon moved by `d`. -/
def move (d : Vec) (r : Ribbon) : Ribbon := ⟨r.spans.map (Span.move d)⟩

/-- The ribbon run from its end to its start. -/
def reverse (r : Ribbon) : Ribbon := ⟨r.spans.reverse.map Span.reverse⟩

/-- **A lane of a ribbon**: the part of it from the share `f` to the share `g` of the way
across, along its whole length. -/
def lane (r : Ribbon) (f g : Rat) : Ribbon := ⟨r.spans.map fun s => s.part f g⟩

/-- **The lanes of a ribbon by weights**, from its left edge to its right: a trunk drawn as
what its branches carry, before they part. Two lanes that are neighbours share an edge along
the whole ribbon (`lane_rights` of the laws), and the lanes end at the parts of the cut at
which the ribbon ends (`Cut.parts`), where its branches start. -/
def lanes (r : Ribbon) (weights : List Rat) : List Ribbon :=
  (stack 0 weights).map fun p => r.lane (p.1 / total weights) (p.2 / total weights)

/-- The spans of a centre line with a half at each joint. -/
def easedSpans : List Cubic → List Vec → List Span
  | c :: cs, a :: b :: hs => Span.eased c a b :: easedSpans cs (b :: hs)
  | _, _ => []

/-- **A ribbon along a centre line, with a half at each joint**: the half at the start, and one
at the end of each segment, so one more than the segments. Between two joints the half goes
from one to the other, level at both. A list of halves that is too short ends the ribbon
early. -/
def eased (line : List Cubic) (halves : List Vec) : Ribbon := ⟨easedSpans line halves⟩

/-- **A ribbon along a centre line, with a width at each joint, across one direction**: the
half at a joint is half its width along `u`. For a line that runs along `x`, `u` is `⟨0, 1⟩`,
and the ribbon is as wide as its widths down the screen. -/
def across (u : Vec) (line : List Cubic) (widths : List Rat) : Ribbon :=
  eased line (widths.map fun w => Vec.scale (w / 2) u)

/-- The directions of travel at the joints of a line: how the first segment leaves its start,
and how each segment arrives at its end. -/
def headings : List Cubic → List Vec
  | [] => []
  | c :: rest => c.direction 0 :: (c :: rest).map fun s => s.direction 1

/-- **A ribbon along a centre line, with a width at each joint, across the line**: the half at
a joint is half its width along the normal of the line there (`Vec.normal`, a root rounded at
`places`). A normal is of length one only nearly, and inside a span the half steps between the
normals of its two ends: cut a line that turns far into more segments. -/
def along (line : List Cubic) (widths : List Rat) (places : Nat := 3) : Ribbon :=
  eased line ((headings line).zipWith (fun d w => Vec.scale (w / 2) (d.normal places)) widths)

/-- **The ribbon from one cut to another**, its centre the form's curve between their middles:
d3's link, with a width at each end. A form that joins two points with one segment (`bumpX`,
`bumpY`, `linear`) gives one span, and each edge is then the form's curve between two lips
where the two halves lie along the axis that the form does not bend (`link_bumpX_rights`
of the laws). A form of several segments gives a joined ribbon only between two equal halves. -/
def link (form : Curve) (a b : Cut) : Ribbon :=
  ⟨(form.pair a.mid b.mid).map fun c => Span.eased c a.half b.half⟩

/-- **The ribbon with a collar at its end**: one more span, a collar from the cut at which the
ribbon ends, `run` on (`Span.collar`). A caller ends its ribbon `run` short of the body. -/
def flare (r : Ribbon) (run : Vec) (k : Rat := Cubic.kappa) (wide : Rat := 1) : Ribbon :=
  match r.finish? with
  | some c => ⟨r.spans ++ [Span.collar c run k wide]⟩
  | none => r

/-- **The ribbon with a collar at its start**, which reaches `run` back from there: the collar
of the ribbon run the other way. A caller starts its ribbon `run` short of the body. -/
def flareStart (r : Ribbon) (run : Vec) (k : Rat := Cubic.kappa) (wide : Rat := 1) : Ribbon :=
  (r.reverse.flare run k wide).reverse

end Ribbon

end Whatwg.Svg.Value
