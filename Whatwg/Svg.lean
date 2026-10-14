import Whatwg.Svg.Data.Universe
import Whatwg.Svg.Data.Mask
import Whatwg.Svg.Data.Mask.Laws
import Whatwg.Svg.Data.NameTable
import Whatwg.Svg.Schema.Tags
import Whatwg.Svg.Schema.Categories
import Whatwg.Svg.Schema.Attributes
import Whatwg.Svg.Schema.ContentModel
import Whatwg.Svg.Schema.Readings
import Whatwg.Svg.Schema.Universe
import Whatwg.Svg.Content.Context
import Whatwg.Svg.Value.Grammar
import Whatwg.Svg.Value.Grammar.Laws
import Whatwg.Svg.Value.Greedy
import Whatwg.Svg.Value.Deterministic
import Whatwg.Svg.Value.Refusal
import Whatwg.Svg.Value.Number
import Whatwg.Svg.Value.Cohort
import Whatwg.Svg.Value.Path
import Whatwg.Svg.Value.Points
import Whatwg.Svg.Value.ViewBox
import Whatwg.Svg.Value.Transform
import Whatwg.Svg.Value.Length
import Whatwg.Svg.Value.Extent
import Whatwg.Svg.Value.Lists
import Whatwg.Svg.Value.Attribute
import Whatwg.Svg.Value.Bank
import Whatwg.Svg.Geometry.Arith
import Whatwg.Svg.Geometry.Arith.Laws
import Whatwg.Svg.Geometry.Arith.Same
import Whatwg.Svg.Geometry.Order
import Whatwg.Svg.Geometry.Convert
import Whatwg.Svg.Geometry.Cursor
import Whatwg.Svg.Geometry.Pen
import Whatwg.Svg.Geometry.Pen.Laws
import Whatwg.Svg.Geometry.Affine
import Whatwg.Svg.Geometry.Affine.Laws
import Whatwg.Svg.Geometry.Vec
import Whatwg.Svg.Geometry.Rational
import Whatwg.Svg.Geometry.Rational.Laws
import Whatwg.Svg.Geometry.Cubic
import Whatwg.Svg.Geometry.Cubic.Laws
import Whatwg.Svg.Geometry.Box
import Whatwg.Svg.Geometry.Affine.Map
import Whatwg.Svg.Geometry.Outline
import Whatwg.Svg.Geometry.Outline.Laws
import Whatwg.Svg.Geometry.Root
import Whatwg.Svg.Geometry.Root.Laws
import Whatwg.Svg.Geometry.Write
import Whatwg.Svg.Geometry.Shape
import Whatwg.Svg.Geometry.Shape.Laws
import Whatwg.Svg.Geometry.Smooth
import Whatwg.Svg.Geometry.Near
import Whatwg.Svg.Geometry.Noise
import Whatwg.Svg.Geometry.Stroke
import Whatwg.Svg.Geometry.Stroke.Laws
import Whatwg.Svg.Geometry.Ribbon
import Whatwg.Svg.Geometry.Ribbon.Split
import Whatwg.Svg.Geometry.Ribbon.Laws
import Whatwg.Svg.Geometry.Ribbon.Channel
import Whatwg.Svg.Geometry.Vessel
import Whatwg.Svg.Geometry.Vessel.Laws
import Whatwg.Svg.Scene.Moves
import Whatwg.Svg.Scene.Belt
import Whatwg.Svg.Scene.Skeleton
import Whatwg.Svg.Scene.PegFigure
import Whatwg.Svg.Scene.Ribbon
import Whatwg.Svg.Scene.Join
import Whatwg.Svg.Scene.Join.Laws
import Whatwg.Svg.Scene.Motion
import Whatwg.Svg.Scene.Motion.Laws
import Whatwg.Svg.Scene.Tree
import Whatwg.Svg.Scene.Tree.Edit
import Whatwg.Svg.Scene.Between
import Whatwg.Svg.Scene.Branch
import Whatwg.Svg.Scene.Score
import Whatwg.Svg.Scene.Plan
import Whatwg.Svg.Scene.Row
import Whatwg.Svg.Scene.Scale
import Whatwg.Svg.Scene.Metrics
import Whatwg.Svg.Scene.Label
import Whatwg.Svg.Scene.Cross
import Whatwg.Svg.Scene.Stage
import Whatwg.Svg.Scene.Frame
import Whatwg.Svg.Scene.Together
import Whatwg.Svg.Scene.Resume
import Whatwg.Svg.Scene.Strip
import Whatwg.Svg.Scene.Step
import Whatwg.Svg.Scene.Step.Laws
import Whatwg.Svg.Scene.Vector
import Whatwg.Svg.Scene.Machine
import Whatwg.Svg.Scene.Layers
import Whatwg.Svg.Scene.Extent
import Whatwg.Svg.Scene.Layout
import Whatwg.Svg.Scene.Ease
import Whatwg.Svg.Scene.Timeline
import Whatwg.Svg.Scene.Join.Whole
import Whatwg.Svg.Scene.Patch
import Whatwg.Svg.Scene.Patch.Laws
import Whatwg.Svg.Scene.Patch.Order
import Whatwg.Svg.Scene.Step.Patch
import Whatwg.Svg.Scene.Tree.Fold
import Whatwg.Svg.Scene.Scale.Invert
import Whatwg.Svg.Scene.Scale.Linear
import Whatwg.Svg.Scene.Scale.Band
import Whatwg.Svg.Scene.Scale.Band.Laws
import Whatwg.Svg.Scene.Scale.Chain
import Whatwg.Svg.Scene.Row.Laws
import Whatwg.Svg.Scene.Layout.Laws
import Whatwg.Svg.Scene.Layered
import Whatwg.Svg.Scene.Layout.Frame
import Whatwg.Svg.Scene.Layers.Sorted
import Whatwg.Svg.Scene.Order
import Whatwg.Svg.Scene.Layout.Order
import Whatwg.Svg.Scene.Pick
import Whatwg.Svg.Scene.Row.Spread
import Whatwg.Svg.Scene.Tree.Room
import Whatwg.Svg.Scene.Strip.Room
import Whatwg.Svg.Scene.Rank
import Whatwg.Svg.Scene.Units
import Whatwg.Svg.Scene.Units.Laws
import Whatwg.Svg.Scene.Network
import Whatwg.Svg.Scene.Network.Laws
import Whatwg.Svg.Scene.Network.Fit
import Whatwg.Svg.Geometry.Ticks
import Whatwg.Svg.Geometry.Ticks.Laws
import Whatwg.Svg.Geometry.Ticks.Count
import Whatwg.Svg.Geometry.Ticks.Nice
import Whatwg.Svg.Geometry.Ticks.Axis
import Whatwg.Svg.Geometry.Monotone
import Whatwg.Svg.Geometry.Monotone.Laws
import Whatwg.Svg.Geometry.Ease
import Whatwg.Svg.Geometry.Through
import Whatwg.Svg.Geometry.Through.Laws
import Whatwg.Svg.Geometry.Stack.Layers
import Whatwg.Svg.Geometry.Stack.Layers.Laws
import Whatwg.Svg.Geometry.Natural
import Whatwg.Svg.Geometry.Natural.Laws
import Whatwg.Svg.Geometry.Around
import Whatwg.Svg.Scene.Nearest
import Whatwg.Svg.Geometry.Nearest
import Whatwg.Svg.Scene.Reel
import Whatwg.Svg.Geometry.Ease.Turn
import Whatwg.Svg.Geometry.Monotone.Mirror
import Whatwg.Svg.Geometry.Grid
import Whatwg.Svg.Geometry.Easing
import Whatwg.Svg.Geometry.Stack
import Whatwg.Svg.Geometry.Moment
import Whatwg.Svg.Geometry.Spring
import Whatwg.Svg.Geometry.Spring.Laws
import Whatwg.Svg.Geometry.Spring.Resume
import Whatwg.Svg.Geometry.Spring.Follow
import Whatwg.Svg.Geometry.Angle
import Whatwg.Svg.Geometry.Anchor
import Whatwg.Svg.Geometry.Tube
import Whatwg.Svg.Geometry.Tube.Laws
import Whatwg.Svg.Geometry.Tube.Body
import Whatwg.Svg.Geometry.Tube.Stretch
import Whatwg.Svg.Geometry.Tube.Parting
import Whatwg.Svg.Geometry.Tube.Dock
import Whatwg.Svg.Geometry.CatmullRom
import Whatwg.Svg.Geometry.Tube.Motion
import Whatwg.Svg.Geometry.Corner
import Whatwg.Svg.Geometry.Joint
import Whatwg.Svg.Geometry.Tube.Blend
import Whatwg.Svg.Geometry.Tube.Coalesce
import Whatwg.Svg.Geometry.Tube.Bulge
import Whatwg.Svg.Geometry.Comb
import Whatwg.Svg.Geometry.Tube.Route
import Whatwg.Svg.Geometry.Tube.Share
import Whatwg.Svg.Geometry.Tube.Moments
import Whatwg.Svg.Geometry.Tube.Carry
import Whatwg.Svg.Geometry.Tube.Stage
import Whatwg.Svg.Geometry.Tube.Rows

/-!
# Whatwg.Svg

SVG 2 for inline use: the elements, categories, content models and attributes of the W3C
standard, as the schema an HTML tree's SVG subtree is checked against. The plan is
`docs/SVG-PACKAGE-PLAN.md`. The authority is SVG 2 at the pin `vendor/w3c-svgwg-47e645ef/`
(`SPEC-MANIFEST.md`).

The library has five layers:

- `Whatwg.Svg.Data` names no schema: a finite universe, a set as a mask over it, and a name
  table with its two laws. `Mask.Laws` registers the laws of membership in the bank
  `Whatwg.Mask`, in a module of its own so that `Mask` imports no proof search;
- `Whatwg.Svg.Schema.Tags`, `Categories`, `Attributes` and `ContentModel` are generated from
  the pin's definitions files by `lake exe whatwg_svgdefinitions`, which fails on a byte of
  drift. `Readings` is authored: it reads the four content models that the definitions state
  as a sentence. `Universe` is authored: it says what the generated data is an instance of;
- `Whatwg.Svg.Content.Context` is the position in an SVG subtree, its transition, and the
  judgments of one node;
- `Whatwg.Svg.Value.Grammar` is the one description that reads and prints an attribute value,
  with its retraction and the soundness of its reader proved once (slice S4a). Each grammar is
  one value of it: `Number` (the number and the separators), `Path`, `Points`, `ViewBox`,
  `Transform`, `Length` and `Extent` (slices S4b to S5). `Cohort` holds the law of a number's
  canonical value. `Greedy` states the reader's rule as a relation and proves the reader
  against it. `Deterministic` proves that the reader of a deterministic description accepts
  exactly the language of its expression, and `Refusal` gives a refused value the offset at
  which no reading continues. `Attribute` is the table that says which grammar judges which
  attribute on which element, and gives the type of an attribute's value. `Bank` registers the
  rules of totality in the bank `Whatwg.Syn`, in a module of its own so that no grammar imports
  proof search.
- `Whatwg.Svg.Geometry` is what a program computes with, on those typed values (slice S10).
  It is under the repository's ordinary axiom ceiling, so that it can use the arithmetic of
  Lean's core library; the four layers above stay under the strict one. `Arith` is the exact
  sum, difference and product of the numbers, with the rounded quotients, `Order` their order,
  and `Convert` a number where a typed value stands. `Cursor` is what a path means for the
  point it has reached, by the path chapter, and `Pen` builds a path call by call. `Affine` is
  what a transform does to a point, in the order that CSS Transforms gives a list, with the
  view that is moved and scaled.

  Since slice S11 the geometry itself is exact: it computes in `Rat`, the rational numbers of
  core, and a number is rounded once, where it is written. `Vec` is a point and `Rational` the
  number that a typed value denotes, with the three roundings that write one. `Cubic` is one
  cubic Bézier segment, with the point at a parameter, the part between two parameters, and
  its velocity; `Box` a box, with the theorem that the box of a segment's four points holds
  the segment; `Affine.Map` an affine map with its inverse, the exact rotations, the map of a
  view box onto a viewport, and a segment under a map; `Outline` a box with round corners, a
  frame and an ellipse as segments; `Root` a square root to a number of places, and the
  normal of a segment. `Write` turns segments
  into a `Path` and a box into a `ViewBox`. `Shape` is the curves of d3-shape through a list
  of points, as segments: each form in d3's three ways, from end to end, open and closed.

  Since slice S12: `Smooth` says that the splines have no corner at a joint, and `Near` what
  the one rounding does to a curve. `Noise` is value noise with its bands, and `Stroke` a
  line as a filled outline whose width changes along it, with a collar, an arrowhead and a
  reveal. `Grid` is the seam between whole units and exact numbers: rounding commutes with a
  move by a whole count. `Easing` says what an easing of the layer below means exactly.
  Since slice S13: `Stack` is intervals in a row, each as long as its weight, with the ports
  at which the branches of a node leave it side by side. Since slice S15: `Moment` is a motion
  at every rational time, in exact numbers: what `Between` says of the whole moments holds
  between them, and the whole-number reading is within a unit and a thousandth of the travel
  of the exact one.
- `Whatwg.Svg.Scene` is what a picture is made of, with no rational number in it (slice
  S12), under the strict ceiling: a program that keeps its own proofs to that ceiling can
  neither call the geometry nor cite a law of it. `Moves` is things that move, and the law
  that a stored result stands for a computation that moves with its input. `Join` is the
  join of two lists by key. `Motion` is motion as data: easings in the two forms that CSS
  writes exactly, transitions, and the tracks of a step, with the law that a step's last
  moment is the next picture. Since slice S13 a track can change a shape, so that an edge stays
  joined to two things that move differently, and `Tree` places the nodes of a tree: each over
  the middle of its leaves, with the law that two subtrees of one node do not interleave.
  `Between` says what holds at every moment of a step: a gap that both pictures have is a gap
  of every moment between them, for things that take one timing and an easing in range.
  `Branch` is the width of each branch of a fork, with the law that the branches together
  carry what the trunk carries. `Score` puts tracks in order in time, with the law that a thing
  does not appear before what it comes from.

  Since slice S14: `Plan` is the motion of a join as one value, what a kept thing does, how a
  new thing enters and how an old one leaves, with the law that the step's last moment is the
  new picture. `Row` is a row whose lengths change: its edges move, so it tiles, keeps its
  length and keeps its gaps at every moment. `Scale` is a quantity as a length, with the values
  that the rounding ties. `Metrics` is what a host says of a face, and the width of a text as
  two bounds. `Label` fits a label to a room, and never shows two labels that differ as one
  text.

  Since slice S15: `Frame` is what a thing looks like at a moment, the reader of a motion: a
  later track of one property wins, as it does in CSS. `Stage` is a step in stages, where the
  kept things come to rest before the first new thing appears and each level of new things is
  done before the next begins. `Cross` says where two lines cross, with the laws that the
  crossings of a layered picture are the inversions of its order and that a step which keeps
  the order creates no crossing on the way.

  Since slice S16: `Together` is the law of a whole step that lean4-effect4's check of a look
  buys: kept things that take one timing with an easing in range keep, where they stand at
  every moment, each relation that their places have in both pictures. `Resume` is a step that
  is interrupted and resumes from where each thing is seen, with the law that nothing jumps.
  `Tree.Edit` says what an edit of a tree does to the placement of the nodes it did not touch:
  each is as it was, stretched, or shifted, and the shifted ones move as one. `Strip` is a
  sequence in the room of a word: lanes of states over the steps of a run, where one more step
  changes no earlier box.

  Since slice S23: `Angle` is a direction of length one exactly, as a point of the unit circle with
  a rational half-angle tangent, and `Anchor` a curve through anchors, with the law that smooth
  anchors make no kink. `Tube` is the one body of lean4-effect4's marks: a centre line of pieces,
  each a length and a turn, its bend law and its intrinsic mix, every moment of which keeps the law.
  `Tube.Body` is a tube's parallels and its outline, with the law that a body thinner than its least
  bend, every piece of it longer than nothing, has no kink at a joint; `Tube.Stretch` a width that changes along a tube; `Tube.Parting` an air gap
  between two round ends; `Tube.Dock` the fillet where a branch leaves a body; `Tube.Motion` the
  changes of a stroke and a mark under its tracks. `CatmullRom` is d3's spline with `alpha`.

  Since slice S24: `Corner` rounds a corner with no jump of curvature, exactly: the cubic smooth
  minimum of two straight edges, the one-cubic corner, and the Hermite cubic from a straight edge
  into an arc. `Joint` reads the class of every joint of an outline from its control points. `Tube.Blend`
  is the one join: every notch where two bodies meet, found in closed form where their walls cross
  and blended by those corners, or by a ball where the walls are arcs, in the figure's own frame.
  `Tube.Coalesce` merges two discs: closed by a ball on each side, twelve anchors with no kink, its
  area in closed form, the neck growing as the square root of time and the centres closing so that the
  closing of the exact circles keeps two discs' area (the outline as drawn, within `3·10⁻⁴` of it). `Tube.Bulge` changes a body's width by a profile given as data, its sides on a straight
  tube the profile's exact cubics (the trapezoid spline, G2 where it meets the pipe), and draws a
  swell as a bulb, a disc round the unit joined to the pipe by the blend. `Comb` is the curvature
  comb of any list of cubics, with no root, and the marks of its joints. `Tube.Route` draws graph
  edges as tubes: a route of stubs and bend-law arcs that arrives square, a split by da Vinci's rule
  (angled at Murray's 75° or tangential), and an arrival docked on a frame.

  Since slice S25: `Tube.Share` splits a stroke under its tracks into its tube under its bends and its
  scalars under the rest, so a stroke that shares a line's bends is the line's tube with its own
  scalars at every moment of a film. `Tube.Moments` chooses the moments of a bend greedily, so that a
  browser's straight reading between exact samples stays within a stated distance of the mix, and checks the
  written film's reading against the exact mix. `Tube.Carry`
  moves a stretch and a bulb along a straight run by a translation. `Tube.Stage` gives tube motions the
  scene's order in time through a timing shadow, less motion, a plan and a run. `Tube.Rows` writes a
  film's samples as rows whose straight reading is SMIL's linear one.

The library imports no module of `Whatwg.Html` (ruling SV-6). The seam that admits `svg` in an
HTML tree is in `Whatwg.Html`, and so is the judgment of the values of a tree.
`generated/svg-dangling.tsv` lists the names the definitions cite and never declare.
-/
