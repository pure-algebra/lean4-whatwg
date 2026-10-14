import WhatwgTest.Ledger.DataQueue
import WhatwgTest.Ledger.PromiseFirst
import WhatwgTest.Ledger.ConfigurationOrdering
import WhatwgTest.Ledger.ReadableDefault
import WhatwgTest.Ledger.WritableDefault
import WhatwgTest.Ledger.TransformBackpressure
import WhatwgTest.Ledger.PipingForwardShutdown
import WhatwgTest.Ledger.InfraUtf8
import WhatwgTest.Ledger.InfraScalar
import WhatwgTest.Ledger.UrlPercent
import WhatwgTest.Ledger.UrlCensus
import WhatwgTest.Ledger.PromiseAgent
import WhatwgTest.Ledger.SvgSeam
import WhatwgTest.Ledger.SvgMotion
import WhatwgTest.Ledger.SvgPeg
import WhatwgTest.Ledger.SvgRibbon
import WhatwgTest.Ledger.CssSyntax

/-!
# WhatwgTest.Ledger

The graph ledger (`test/contracts/graph-ledger.contract.md`, ruling R-W6):
every graph's entry, every leaf-receipt record, every unrouted module prefix,
and the kernel-checked statement that the ledger has no structural finding.

`ledger_wellFormed` is decided by `decide +kernel`, which evaluates
`Gates.Ledger.Ledger.wellFormed` in the kernel alone; no command, macro or
elaborator is declared. A structural defect fails `lake build` here with no
name, and `lake exe whatwg_ledger` prints the same findings, named.

Slice A seeded `DATA-PG-QUEUE`, `PROMISE-PG-FIRST`,
`CONFIGURATION-PG-ORDERING` and the leaf `INFRA-LF-INTEGER`; slice B seeded the
graphs of the other nine graph documents, `PROMISE-PG-AGENT` among them, so
every graph document but the pointer `docs/SHA256-DAG.md` has an entry. Slice D
(addendum D of the contract, ruling R-W22) added the unrouted prefixes: the
module `Whatwg.Html` and twelve Infra modules, recorded by debt D57, and
`Whatwg.Streams.Kernel`, recorded by debt D68; it also added six
`Whatwg.Streams.Semantics` modules to the fence of `CONFIGURATION-PG-ORDERING`.
Since slice D, `lake exe whatwg_ledger` requires every module under `Whatwg`
that declares a constant whose name is not internal to have exactly one owner
among the graph fences, the leaf records and the unrouted prefixes, so a
landing that adds such a module adds its claim here (ruling R-W22(5)). The
coordinator owns this tree: a cell changes with the ruling that carries its
edge token.
-/

namespace WhatwgTest.Ledger
open Gates.Ledger

/-- The one leaf-receipt record of the tree, `INFRA-LF-INTEGER`
(`docs/INFRA-INTEGER-CONSTRUCTIVE.md`), standalone. -/
def infraInteger : Leaf where
  id := "INFRA-LF-INTEGER"
  document := "docs/INFRA-INTEGER-CONSTRUCTIVE.md"
  declarations := [`Whatwg.Infra.Unsigned8, `Whatwg.Infra.Unsigned16, `Whatwg.Infra.Unsigned32,
    `Whatwg.Infra.Unsigned64, `Whatwg.Infra.Unsigned128, `Whatwg.Infra.Signed8,
    `Whatwg.Infra.Signed16, `Whatwg.Infra.Signed32, `Whatwg.Infra.Signed64]
  parent := none
  receipts := [
    .theorems [`Whatwg.Infra.Unsigned8.inRange, `Whatwg.Infra.Unsigned16.inRange,
      `Whatwg.Infra.Unsigned32.inRange, `Whatwg.Infra.Unsigned64.inRange,
      `Whatwg.Infra.Unsigned128.inRange, `Whatwg.Infra.Signed8.inRange,
      `Whatwg.Infra.Signed16.inRange, `Whatwg.Infra.Signed32.inRange,
      `Whatwg.Infra.Signed64.inRange],
    .ascriptions `WhatwgTest.Infra.IntegerConstructiveContract 9,
    .rows ⟨"INFRA-INTEGER-CE", 1, 1⟩ .closed]

/-- The leaf-receipt record `SVG-LF-GRAMMAR`: the value-grammar library of slice S4a of
`docs/SVG-PACKAGE-PLAN.md` and the grammars of slices S4b to S5, each an exact
representation whose laws the library proves once, with the reader's rule as a relation, its
bridge to the expression's language and the located refusal of a text. Since slice S10 it also
holds the geometry on those values: exact arithmetic, the cursor of a path with the pen, and
a transform on a point. Since slice S11 it holds the exact geometry in `Rat`: the number of a
value, a cubic segment, a box, an affine map, outlines, a root, the curves of d3-shape as
segments, and the writer of segments. Since slice S12 it holds the seam between whole units and
exact numbers, and a stroke of varying width. From slice S12 to slice S13 it also held the layer
with no rational number, `Whatwg.Svg.Scene`: since slice S14 the passive data of that layer is
the leaf `SVG-LF-SCENE` and motion is the graph `SVG-PG-MOTION` (ruling SV-79). Since slice S23 it
holds the tube and its bodies, since slice S24 the joins of bodies, their corners, the check of a
joint and the comb, a coalescence, bulges and routes, and since slice S25 a stretch and a bulb moved
along a straight run. It contributes to the representation edge of
`SVG-PG-SEAM`. -/
def svgGrammar : Leaf where
  id := "SVG-LF-GRAMMAR"
  document := "docs/SVG-PACKAGE-PLAN.md"
  declarations := [`Whatwg.Svg.Value.CharSet, `Whatwg.Svg.Value.Syn, `Whatwg.Svg.Value.Regex,
    `Whatwg.Svg.Value.Grammar, `Whatwg.Svg.Value.Syn.read_print, `Whatwg.Svg.Value.Magnitude,
    `Whatwg.Svg.Value.Decimal,
    `Whatwg.Svg.Value.Point, `Whatwg.Svg.Value.Decimal.same_iff_reduce,
    `Whatwg.Svg.Value.Arc, `Whatwg.Svg.Value.Command, `Whatwg.Svg.Value.Path,
    `Whatwg.Svg.Value.PathData, `Whatwg.Svg.Value.Points, `Whatwg.Svg.Value.ViewBox,
    `Whatwg.Svg.Value.Transform, `Whatwg.Svg.Value.TransformList, `Whatwg.Svg.Value.LengthUnit,
    `Whatwg.Svg.Value.Length, `Whatwg.Svg.Value.Extent, `Whatwg.Svg.Value.AutoExtent,
    `Whatwg.Svg.Value.LengthList, `Whatwg.Svg.Value.NumberList,
    `Whatwg.Svg.Value.Greedy, `Whatwg.Svg.Value.Syn.deterministic,
    `Whatwg.Svg.Value.Syn.run,
    `Whatwg.Svg.Value.Syn.explain,
    `Whatwg.Svg.Value.Decimal.fixed, `Whatwg.Svg.Value.Decimal.mul_add,
    `Whatwg.Svg.Value.Decimal.compare, `Whatwg.Svg.Value.AutoExtent.clamp,
    `Whatwg.Svg.Value.Decimal.add_same, `Whatwg.Svg.Value.Cursor, `Whatwg.Svg.Value.Pen,
    `Whatwg.Svg.Value.Pen.cursor_path, `Whatwg.Svg.Value.Curve,
    `Whatwg.Svg.Value.Curve.chained_cubics, `Whatwg.Svg.Value.Matrix,
    `Whatwg.Svg.Value.Matrix.apply_mul,
    `Whatwg.Svg.Value.Vec, `Whatwg.Svg.Value.Decimal.toRat,
    `Whatwg.Svg.Value.Decimal.same_iff_toRat, `Whatwg.Svg.Value.Cubic,
    `Whatwg.Svg.Value.Cubic.between_pointAt, `Whatwg.Svg.Value.Box,
    `Whatwg.Svg.Value.Affine, `Whatwg.Svg.Value.Cubic.roundRect,
    `Whatwg.Svg.Value.Cubic.roundRect_within, `Whatwg.Svg.Value.sqrtDown,
    `Whatwg.Svg.Value.sqrtDown_mul_self_le, `Whatwg.Svg.Value.Pen.cubic,
    `Whatwg.Svg.Value.Vec.toGrid_add_ofGrid, `Whatwg.Svg.Value.Curve.smooth_windows,
    `Whatwg.Svg.Value.Cubic.written_near, `Whatwg.Svg.Value.Noise.two_band,
    `Whatwg.Svg.Value.Stroke.stroke, `Whatwg.Svg.Value.Stroke.stroke_move,
    `Whatwg.Svg.Value.stack, `Whatwg.Svg.Value.Length.tail_total,
    `Whatwg.Svg.Value.Curve.monotoneX, `Whatwg.Svg.Value.Curve.monotoneX_within,
    `Whatwg.Svg.Value.Ticks.ticks, `Whatwg.Svg.Value.Ticks.mem_ticks,
    `Whatwg.Svg.Value.Ticks.plain_count, `Whatwg.Svg.Value.Ticks.nice_contains,
    `Whatwg.Svg.Value.Ticks.marks, `Whatwg.Svg.Value.Curve.Through,
    `Whatwg.Svg.Value.Curve.Through.commutes, `Whatwg.Svg.Value.Stack.pile,
    `Whatwg.Svg.Value.Stack.heights_pile, `Whatwg.Svg.Value.Curve.natural,
    `Whatwg.Svg.Value.Curve.smooth_natural, `Whatwg.Svg.Value.Cubic.around,
    `Whatwg.Svg.Value.Ribbon, `Whatwg.Svg.Value.Ribbon.Span.ofEdges,
    `Whatwg.Svg.Value.Ribbon.Cut.parts_tiled, `Whatwg.Svg.Value.Ribbon.outline_within,
    `Whatwg.Svg.Value.Ribbon.ofChannel, `Whatwg.Svg.Value.Vessel,
    `Whatwg.Svg.Value.Vessel.hull_clear,
    `Whatwg.Svg.Value.Curve.monotoneX_falls, `Whatwg.Svg.Value.Angle.dir, `Whatwg.Svg.Value.Anchor,
    `Whatwg.Svg.Value.Tube, `Whatwg.Svg.Value.Tube.mix_bends, `Whatwg.Svg.Value.Tube.outline,
    `Whatwg.Svg.Value.Tube.stretch, `Whatwg.Svg.Value.Tube.parting, `Whatwg.Svg.Value.Tube.fillet,
    `Whatwg.Svg.Value.Curve.catmullRomCubics, `Whatwg.Svg.Value.Corner.smin, `Whatwg.Svg.Value.Cubic.joint,
    `Whatwg.Svg.Value.Cubic.comb, `Whatwg.Svg.Value.Tube.Notch.blend, `Whatwg.Svg.Value.Coalesce.outline,
    `Whatwg.Svg.Value.Tube.bulge, `Whatwg.Svg.Value.Tube.route, `Whatwg.Svg.Value.Tube.Join.bulbOn]
  parent := some ("SVG-PG-SEAM", .representation)
  receipts := [
    .theorems [`Whatwg.Svg.Value.Syn.read_print, `Whatwg.Svg.Value.Syn.check_print,
      `Whatwg.Svg.Value.Syn.read_sound, `Whatwg.Svg.Value.Syn.print_matches,
      `Whatwg.Svg.Value.Grammar.read_print, `Whatwg.Svg.Value.Grammar.check_print,
      `Whatwg.Svg.Value.Grammar.print_injective, `Whatwg.Svg.Value.Grammar.matches_of_check,
      `Whatwg.Svg.Value.Decimal.isReduced_reduce, `Whatwg.Svg.Value.Decimal.reduce_of_isReduced,
      `Whatwg.Svg.Value.Decimal.same_reduce, `Whatwg.Svg.Value.Decimal.same_iff_reduce,
      `Whatwg.Svg.Value.Decimal.same_trim, `Whatwg.Svg.Value.Decimal.trim_exponent_nonpos,
      `Whatwg.Svg.Value.Magnitude.ofInt?_of_nonneg, `Whatwg.Svg.Value.Magnitude.ofInt?_of_neg,
      `Whatwg.Svg.Value.Path.ofSubpaths_singleton,
      `Whatwg.Svg.Value.Syn.greedy_iff_read, `Whatwg.Svg.Value.Syn.check_iff_greedy,
      `Whatwg.Svg.Value.Syn.read_complete, `Whatwg.Svg.Value.Syn.check_iff_matches,
      `Whatwg.Svg.Value.Syn.run_answer, `Whatwg.Svg.Value.Syn.explain_eq_none_iff,
      `Whatwg.Svg.Value.Syn.explain_le, `Whatwg.Svg.Value.Grammar.explain_print,
      `Whatwg.Svg.Value.Syn.run_local, `Whatwg.Svg.Value.Syn.explain_local,
      `Whatwg.Svg.Value.Grammar.explain_local,
      `Whatwg.Svg.Value.Extent.print_eq_length,
      `Whatwg.Svg.Value.Decimal.add_assoc, `Whatwg.Svg.Value.Decimal.mul_assoc,
      `Whatwg.Svg.Value.Decimal.mul_add, `Whatwg.Svg.Value.Decimal.add_same,
      `Whatwg.Svg.Value.Decimal.mul_same, `Whatwg.Svg.Value.Decimal.roundQuotient_bound,
      `Whatwg.Svg.Value.Decimal.compare_eq_iff_same, `Whatwg.Svg.Value.Decimal.le_trans,
      `Whatwg.Svg.Value.Decimal.le_total, `Whatwg.Svg.Value.Decimal.add_le_add_right,
      `Whatwg.Svg.Value.Path.cursor_ofSubpaths_append, `Whatwg.Svg.Value.Pen.cursor_path,
      `Whatwg.Svg.Value.Matrix.apply_mul,
      `Whatwg.Svg.Value.TransformList.image?_append,
      `Whatwg.Svg.Value.PanZoom.image?_toList, `Whatwg.Svg.Value.PanZoom.apply_andThen,
      `Whatwg.Svg.Value.Decimal.toRat_add, `Whatwg.Svg.Value.Decimal.toRat_mul,
      `Whatwg.Svg.Value.Decimal.same_iff_toRat, `Whatwg.Svg.Value.Decimal.le_iff_toRat,
      `Whatwg.Svg.Value.Decimal.ofRat_div_pow, `Whatwg.Svg.Value.Decimal.toRat_ofRat_le,
      `Whatwg.Svg.Value.Vec.round_fixed,
      `Whatwg.Svg.Value.Cubic.between_pointAt, `Whatwg.Svg.Value.Cubic.map_pointAt,
      `Whatwg.Svg.Value.Cubic.between_velocity, `Whatwg.Svg.Value.Box.contains_lerp,
      `Whatwg.Svg.Value.Cubic.contains_pointAt, `Whatwg.Svg.Value.Cubic.includes_between,
      `Whatwg.Svg.Value.Affine.apply_mul, `Whatwg.Svg.Value.Affine.inverse_apply,
      `Whatwg.Svg.Value.Affine.normSq_turn, `Whatwg.Svg.Value.Cubic.transform_pointAt,
      `Whatwg.Svg.Value.TransformList.toVec_image?,
      `Whatwg.Svg.Value.Cubic.closed_roundRect, `Whatwg.Svg.Value.Cubic.roundRect_within,
      `Whatwg.Svg.Value.sqrtDown_mul_self_le, `Whatwg.Svg.Value.lt_sqrtDown_succ,
      `Whatwg.Svg.Value.Vec.dist_move, `Whatwg.Svg.Value.Cubic.offsetAt_move,
      `Whatwg.Svg.Value.Pen.current_cubic, `Whatwg.Svg.Value.Pen.done_cubics,
      `Whatwg.Svg.Value.Path.endPoint_ofCubics,
      `Whatwg.Svg.Value.Curve.chained_cubics, `Whatwg.Svg.Value.Curve.cubics_last,
      `Whatwg.Svg.Value.Curve.cardinal_starts, `Whatwg.Svg.Value.Curve.closed_cubicsClosed,
      `Whatwg.Svg.Value.Curve.cubics_move, `Whatwg.Svg.Value.Shape.endPoint_line,
      `Whatwg.Svg.Value.Vec.toGrid_ofGrid, `Whatwg.Svg.Value.Vec.toGrid_add_ofGrid,
      `Whatwg.Svg.Value.Vec.snap_add_ofGrid, `Whatwg.Svg.Scene.Commutes.grid,
      `Whatwg.Svg.Value.mix_eq_floor, `Whatwg.Svg.Value.Curve.smooth_windows,
      `Whatwg.Svg.Value.Curve.smooth_cubics_cardinal, `Whatwg.Svg.Value.Cubic.pointAt_near,
      `Whatwg.Svg.Value.Cubic.written_near, `Whatwg.Svg.Value.Cubic.chord_error,
      `Whatwg.Svg.Value.Noise.two_band, `Whatwg.Svg.Value.Stroke.closed_stroke,
      `Whatwg.Svg.Value.Stroke.stroke_move, `Whatwg.Svg.Value.Stroke.organic_band,
      `Whatwg.Svg.Value.Stroke.commutes_onGrid, `Whatwg.Svg.Value.Curve.through_move,
      `Whatwg.Svg.Value.stack_lengths, `Whatwg.Svg.Value.stack_apart,
      `Whatwg.Svg.Value.ports_move, `Whatwg.Svg.Value.Curve.chained_monotoneX,
      `Whatwg.Svg.Value.Curve.monotoneX_within, `Whatwg.Svg.Value.Curve.monotoneX_range,
      `Whatwg.Svg.Value.Curve.monotoneX_rises, `Whatwg.Svg.Value.Curve.monotoneX_move,
      `Whatwg.Svg.Value.Ticks.step_mantissa, `Whatwg.Svg.Value.Ticks.mem_ticks,
      `Whatwg.Svg.Value.Ticks.ticks_rising, `Whatwg.Svg.Value.Ticks.plain_count,
      `Whatwg.Svg.Value.Ticks.nice_contains, `Whatwg.Svg.Value.Ticks.nice_settled,
      `Whatwg.Svg.Value.Ticks.marks_rise, `Whatwg.Svg.Value.Curve.Through.commutes,
      `Whatwg.Svg.Value.Curve.Through.chained_areaCubics,
      `Whatwg.Svg.Value.Curve.Through.monotoneX_area_range,
      `Whatwg.Svg.Value.Curve.Through.chained_between, `Whatwg.Svg.Value.Stack.heights_pile,
      `Whatwg.Svg.Value.Stack.bases_pile, `Whatwg.Svg.Value.Stack.heights_signed,
      `Whatwg.Svg.Value.Stack.over_level, `Whatwg.Svg.Value.Curve.chained_natural,
      `Whatwg.Svg.Value.Curve.smooth_natural, `Whatwg.Svg.Value.Curve.natural_move,
      `Whatwg.Svg.Value.Cubic.around_x_le, `Whatwg.Svg.Value.Cubic.around_touches,
      `Whatwg.Svg.Value.Curve.monotoneX_falls, `Whatwg.Svg.Value.Curve.monotoneY_within,
      `Whatwg.Svg.Value.Ribbon.Cut.parts_tiled, `Whatwg.Svg.Value.Ribbon.Cut.parts_sum,
      `Whatwg.Svg.Value.Ribbon.widthOf_add, `Whatwg.Svg.Value.Ribbon.Span.eased_band,
      `Whatwg.Svg.Value.Ribbon.Span.ofEdges_right, `Whatwg.Svg.Value.Ribbon.Span.ofEdges_left,
      `Whatwg.Svg.Value.Ribbon.closed_outline, `Whatwg.Svg.Value.Ribbon.outline_within,
      `Whatwg.Svg.Value.Ribbon.outline_move, `Whatwg.Svg.Value.Ribbon.outline_even_line,
      `Whatwg.Svg.Value.Ribbon.lane_rights, `Whatwg.Svg.Value.Ribbon.closed_ofChannel,
      `Whatwg.Svg.Value.Ribbon.ofChannel_within, `Whatwg.Svg.Value.Vessel.closed_hull,
      `Whatwg.Svg.Value.Vessel.hull_clear, `Whatwg.Svg.Value.Vessel.ofRoom_holds,
      `Whatwg.Svg.Value.Vessel.outlet_span, `Whatwg.Svg.Value.Vessel.outlet_on_edge,
      `Whatwg.Svg.Value.Vessel.wall_chained, `Whatwg.Svg.Value.Vessel.wall_move,
      `Whatwg.Svg.Value.Angle.dir_normSq, `Whatwg.Svg.Value.Anchor.closed_loop,
      `Whatwg.Svg.Value.Anchor.path_move, `Whatwg.Svg.Value.Anchor.kinklessLoop_loop,
      `Whatwg.Svg.Value.Tube.Piece.mix_bends, `Whatwg.Svg.Value.Tube.mix_bends,
      `Whatwg.Svg.Value.Tube.cubics_move, `Whatwg.Svg.Value.Tube.kinkless_cubics,
      `Whatwg.Svg.Value.Tube.Piece.parallel_bends, `Whatwg.Svg.Value.Tube.closed_outline,
      `Whatwg.Svg.Value.Tube.outline_move, `Whatwg.Svg.Value.Tube.kinklessLoop_outline,
      `Whatwg.Svg.Value.Tube.anchor_dist, `Whatwg.Svg.Value.Tube.closed_stretch,
      `Whatwg.Svg.Value.Tube.stretch_move, `Whatwg.Svg.Value.Tube.closed_parting,
      `Whatwg.Svg.Value.Tube.parting_move, `Whatwg.Svg.Value.Tube.closed_web,
      `Whatwg.Svg.Value.Tube.fillet_centre_line, `Whatwg.Svg.Value.Curve.catmullRom_move,
      `Whatwg.Svg.Value.Curve.catmullRomSegment_meets, `Whatwg.Svg.Value.Corner.smin_velocity,
      `Whatwg.Svg.Value.Corner.smin_bend, `Whatwg.Svg.Value.Corner.smin_start_flat,
      `Whatwg.Svg.Value.Corner.smin_end_flat, `Whatwg.Svg.Value.Corner.one_flat,
      `Whatwg.Svg.Value.Corner.hermite_flat, `Whatwg.Svg.Value.Corner.hermite_bend,
      `Whatwg.Svg.Value.Tube.inFrame_similar, `Whatwg.Svg.Value.Tube.Notch.blend_similar,
      `Whatwg.Svg.Value.Tube.Notch.web_similar, `Whatwg.Svg.Value.Tube.Blend.closed_web,
      `Whatwg.Svg.Value.Tube.touch_normal, `Whatwg.Svg.Value.Coalesce.closed_outline,
      `Whatwg.Svg.Value.Coalesce.outline_move, `Whatwg.Svg.Value.Coalesce.kinklessLoop_outline,
      `Whatwg.Svg.Value.Coalesce.bisect_bracket, `Whatwg.Svg.Value.Coalesce.bisect_width,
      `Whatwg.Svg.Value.Tube.closed_bulge, `Whatwg.Svg.Value.Cubic.tooth_line,
      `Whatwg.Svg.Value.Cubic.tooth_still, `Whatwg.Svg.Value.Cubic.sweep_line,
      `Whatwg.Svg.Value.Tube.route_finishHeading, `Whatwg.Svg.Value.Tube.route_bends,
      `Whatwg.Svg.Value.Tube.route_pos,
      `Whatwg.Svg.Value.Tube.splitWidth_square_le, `Whatwg.Svg.Value.Tube.bendGuard_firm,
      `Whatwg.Svg.Value.Tube.straightBulge_move, `Whatwg.Svg.Value.Tube.Join.bulbOn_move,
      `Whatwg.Svg.Value.Tube.Notch.web_move, `Whatwg.Svg.Value.Tube.Notch.webCurve_move],
    .modules [`WhatwgTest.Svg.Grammar, `WhatwgTest.Svg.Number, `WhatwgTest.Svg.Path,
      `WhatwgTest.Svg.Points, `WhatwgTest.Svg.ViewBox, `WhatwgTest.Svg.Transform,
      `WhatwgTest.Svg.Length, `WhatwgTest.Svg.Extent, `WhatwgTest.Svg.Lists,
      `WhatwgTest.Svg.Greedy,
      `WhatwgTest.Svg.Deterministic,
      `WhatwgTest.Svg.Refusal, `WhatwgTest.Svg.D3Shape, `WhatwgTest.Svg.D3Monotone,
      `WhatwgTest.Svg.Monotone, `WhatwgTest.Svg.D3Through, `WhatwgTest.Svg.StackLayers,
      `WhatwgTest.Svg.D3Natural, `WhatwgTest.Svg.Around, `WhatwgTest.Svg.Tube,
      `WhatwgTest.Svg.D3CatmullRom, `WhatwgTest.Svg.Blend, `WhatwgTest.Svg.Bulge, `WhatwgTest.Svg.Route,
      `WhatwgTest.Svg.Share]]

/-- The leaf-receipt record `SVG-LF-SCENE`: the passive data of the layer with no rational
number, `Whatwg.Svg.Scene`, under the strict axiom ceiling (ruling SV-79 of
`docs/SVG-PACKAGE-PLAN.md`). A thing that moves and the law of a stored result, the join of two
lists by key, the placement of a tree, the share of a branch, a row whose lengths change, a scale
with its ties, what a host says of a face, a label fitted to a room, where two lines cross
(since slice S15), what an edit does to a tree's placement and lanes of states over a run
(since slice S16), and the layers of a graph with no cycle, a box of whole units, parts of a
picture put together, a change of a picture as a value and the fold of a tree (since slice S22).
Each is a value with
its laws and has no reading in time: motion, which has one, is the graph `SVG-PG-MOTION`. The
record is standalone. -/
def svgScene : Leaf where
  id := "SVG-LF-SCENE"
  document := "docs/SVG-PACKAGE-PLAN.md"
  declarations := [`Whatwg.Svg.Scene.IVec, `Whatwg.Svg.Scene.Moves, `Whatwg.Svg.Scene.join,
    `Whatwg.Svg.Scene.join_new, `Whatwg.Svg.Scene.Tree, `Whatwg.Svg.Scene.Share,
    `Whatwg.Svg.Scene.Row.between, `Whatwg.Svg.Scene.Scale, `Whatwg.Svg.Scene.Metrics,
    `Whatwg.Svg.Scene.Piece, `Whatwg.Svg.Scene.Label.fit, `Whatwg.Svg.Scene.crosses,
    `Whatwg.Svg.Scene.Tree.replace, `Whatwg.Svg.Scene.Strip.runs,
    `Whatwg.Svg.Scene.Layers.heights, `Whatwg.Svg.Scene.IBox, `Whatwg.Svg.Scene.Boxed,
    `Whatwg.Svg.Scene.Layout, `Whatwg.Svg.Scene.Join.map, `Whatwg.Svg.Scene.Store,
    `Whatwg.Svg.Scene.Patch, `Whatwg.Svg.Scene.diff, `Whatwg.Svg.Scene.apply_diff,
    `Whatwg.Svg.Scene.Reorder, `Whatwg.Svg.Scene.Step.patch, `Whatwg.Svg.Scene.Tree.fold,
    `Whatwg.Svg.Scene.Scale.invert, `Whatwg.Svg.Scene.Scale.baseline, `Whatwg.Svg.Scene.Band,
    `Whatwg.Svg.Scene.Band.fit_inside, `Whatwg.Svg.Scene.Scale.andThen,
    `Whatwg.Svg.Scene.Row.spans_ordered, `Whatwg.Svg.Scene.Layout.Stands,
    `Whatwg.Svg.Scene.Layout.layered, `Whatwg.Svg.Scene.Layout.framed,
    `Whatwg.Svg.Scene.Layers.sorted, `Whatwg.Svg.Scene.AGraph,
    `Whatwg.Svg.Scene.Layout.Realizes, `Whatwg.Svg.Scene.Boxed.pick,
    `Whatwg.Svg.Scene.Row.spread, `Whatwg.Svg.Scene.Span.box, `Whatwg.Svg.Scene.Strip.box,
    `Whatwg.Svg.Scene.Rank.reorder, `Whatwg.Svg.Scene.Units.vessel,
    `Whatwg.Svg.Scene.Units.stays, `Whatwg.Svg.Scene.Network,
    `Whatwg.Svg.Scene.Network.conserved_fills, `Whatwg.Svg.Scene.Network.fit_fits]
  parent := none
  receipts := [
    .theorems [`Whatwg.Svg.Scene.Commutes.stored, `Whatwg.Svg.Scene.Commutes.from_origin,
      `Whatwg.Svg.Scene.Commutes.transport, `Whatwg.Svg.Scene.join_new,
      `Whatwg.Svg.Scene.join_old, `Whatwg.Svg.Scene.length_enter_add_update,
      `Whatwg.Svg.Scene.mem_update_iff, `Whatwg.Svg.Scene.Tree.spans_within,
      `Whatwg.Svg.Scene.Tree.spansAll_apart, `Whatwg.Svg.Scene.Tree.spans_shift,
      `Whatwg.Svg.Scene.Tree.spans_values, `Whatwg.Svg.Scene.rootDown_pow_le,
      `Whatwg.Svg.Scene.lt_rootDown_succ_pow, `Whatwg.Svg.Scene.Row.tiles_between,
      `Whatwg.Svg.Scene.Row.between_conserves, `Whatwg.Svg.Scene.Row.between_mem,
      `Whatwg.Svg.Scene.Scale.at_mono, `Whatwg.Svg.Scene.Scale.linear_strict,
      `Whatwg.Svg.Scene.Scale.at_lt_or_tie, `Whatwg.Svg.Scene.Metrics.width_draws,
      `Whatwg.Svg.Scene.Metrics.fits_draws, `Whatwg.Svg.Scene.Metrics.width_append,
      `Whatwg.Svg.Scene.Metrics.fits_any, `Whatwg.Svg.Scene.Metrics.tabular_aligns,
      `Whatwg.Svg.Scene.Label.fit_fits, `Whatwg.Svg.Scene.Label.fit_subsequence,
      `Whatwg.Svg.Scene.Label.fit_mono, `Whatwg.Svg.Scene.Label.fitAmong_alone,
      `Whatwg.Svg.Scene.Label.fitAll_distinct, `Whatwg.Svg.Scene.IVec.turn_move,
      `Whatwg.Svg.Scene.crosses_shared, `Whatwg.Svg.Scene.crosses_layered,
      `Whatwg.Svg.Scene.crosses_on_way, `Whatwg.Svg.Scene.mem_crossings,
      `Whatwg.Svg.Scene.crossings_move, `Whatwg.Svg.Scene.crossings_links_length,
      `Whatwg.Svg.Scene.Tree.leaves_replace, `Whatwg.Svg.Scene.Tree.spans_replace,
      `Whatwg.Svg.Scene.Tree.spans_replace_old, `Whatwg.Svg.Scene.Span.Shifted.moment,
      `Whatwg.Svg.Scene.Tree.spansAll_apart_between, `Whatwg.Svg.Scene.Strip.runs_expand,
      `Whatwg.Svg.Scene.Strip.boxes_tile, `Whatwg.Svg.Scene.Strip.boxes_snoc,
      `Whatwg.Svg.Scene.Strip.lane_absent, `Whatwg.Svg.Scene.Strip.line_mono,
      `Whatwg.Svg.Scene.Strip.marks_least, `Whatwg.Svg.Scene.Layers.heights_meets,
      `Whatwg.Svg.Scene.Layers.heights_least, `Whatwg.Svg.Scene.Layers.heights_unique,
      `Whatwg.Svg.Scene.Layers.serves_iff, `Whatwg.Svg.Scene.IBox.hull_least,
      `Whatwg.Svg.Scene.IBox.disjoint_iff, `Whatwg.Svg.Scene.IBox.hullAll_append,
      `Whatwg.Svg.Scene.Boxed.commutes, `Whatwg.Svg.Scene.Layout.beside_assoc,
      `Whatwg.Svg.Scene.Layout.above_assoc, `Whatwg.Svg.Scene.Layout.room_beside,
      `Whatwg.Svg.Scene.Layout.Fits.stack, `Whatwg.Svg.Scene.Layout.Clear.stack,
      `Whatwg.Svg.Scene.Layout.Clear.place, `Whatwg.Svg.Scene.update_self,
      `Whatwg.Svg.Scene.join_map, `Whatwg.Svg.Scene.Patch.get?_applyTo,
      `Whatwg.Svg.Scene.apply_diff, `Whatwg.Svg.Scene.diff_self, `Whatwg.Svg.Scene.diff_moved,
      `Whatwg.Svg.Scene.apply_append_diff, `Whatwg.Svg.Scene.Patch.append_assoc,
      `Whatwg.Svg.Scene.Reorder.apply_ofBy, `Whatwg.Svg.Scene.Step.apply_patch,
      `Whatwg.Svg.Scene.Tree.fold_fusion, `Whatwg.Svg.Scene.Tree.spans_map,
      `Whatwg.Svg.Scene.Scale.invert_galois, `Whatwg.Svg.Scene.Scale.invert_galois_of_falling,
      `Whatwg.Svg.Scene.Scale.linear_height, `Whatwg.Svg.Scene.Scale.linear_undo_value,
      `Whatwg.Svg.Scene.Band.fit_inside, `Whatwg.Svg.Scene.Band.fit_plain_tiles,
      `Whatwg.Svg.Scene.Band.invert_at, `Whatwg.Svg.Scene.Band.row_ofGap,
      `Whatwg.Svg.Scene.Scale.andThen_galois, `Whatwg.Svg.Scene.Layout.column_items,
      `Whatwg.Svg.Scene.Layout.columnParts_below, `Whatwg.Svg.Scene.Layers.rows_down,
      `Whatwg.Svg.Scene.Layout.layered_link, `Whatwg.Svg.Scene.Layout.clear_framed_iff,
      `Whatwg.Svg.Scene.Layout.ruledRow_joint, `Whatwg.Svg.Scene.Layout.Clear.ruledRow,
      `Whatwg.Svg.Scene.Layers.sorted_serves, `Whatwg.Svg.Scene.Layers.sorted_of_serves,
      `Whatwg.Svg.Scene.AGraph.decompose, `Whatwg.Svg.Scene.Layout.Realizes.above,
      `Whatwg.Svg.Scene.Boxed.pick_iff, `Whatwg.Svg.Scene.Row.spread_pairwise,
      `Whatwg.Svg.Scene.Row.spread_least, `Whatwg.Svg.Scene.Tree.spans_clear,
      `Whatwg.Svg.Scene.Strip.lanes_clear, `Whatwg.Svg.Scene.Rank.reorder_nodup,
      `Whatwg.Svg.Scene.Units.slots_units, `Whatwg.Svg.Scene.Units.slots_held,
      `Whatwg.Svg.Scene.Units.row_clear, `Whatwg.Svg.Scene.Units.stays,
      `Whatwg.Svg.Scene.Units.front_leaves, `Whatwg.Svg.Scene.Units.back_enters,
      `Whatwg.Svg.Scene.Network.conserved_fills, `Whatwg.Svg.Scene.Network.outs_stacked,
      `Whatwg.Svg.Scene.Network.outs_total, `Whatwg.Svg.Scene.Network.channel_inside,
      `Whatwg.Svg.Scene.Network.layout_clear, `Whatwg.Svg.Scene.Network.depth_lt,
      `Whatwg.Svg.Scene.Network.channel_misses, `Whatwg.Svg.Scene.Network.fit_fits],
    .modules [`WhatwgTest.Svg.UseLayers, `WhatwgTest.Svg.UseLayout, `WhatwgTest.Svg.UseJoin,
      `WhatwgTest.Svg.UsePatch, `WhatwgTest.Svg.UseFold, `WhatwgTest.Svg.UseScale,
      `WhatwgTest.Svg.UseLevel, `WhatwgTest.Svg.UseLayered, `WhatwgTest.Svg.UseFrame,
      `WhatwgTest.Svg.UseSorted, `WhatwgTest.Svg.UseOrder, `WhatwgTest.Svg.UsePlaces,
      `WhatwgTest.Svg.UseUnits, `WhatwgTest.Svg.UseNetwork],
    .gate .build]

/-- The ledger: the twelve graphs of slices A and B, the graph
`SVG-PG-SEAM` of slice S3b of `docs/SVG-PACKAGE-PLAN.md` (ruling R-S9) and the
graph `SVG-PG-MOTION` of its slice S14 (ruling R-S29), the three leaf
records, and the fourteen unrouted prefixes of slice D (ruling
R-W22): the thirteen of debt D57, in the order of the contract's section 12,
and `Whatwg.Streams.Kernel`, of debt D68. The prefix `Whatwg.Svg` of debt
D78 (ruling R-S4) is gone: the fence of `SVG-PG-SEAM` owns its modules.
The rule banks of `Whatwg.Auto` (ruling R-S10) declare no constant that a
graph routes, so no prefix names them. -/
def ledger : Ledger where
  graphs := [dataQueue, promiseFirst, configurationOrdering, readableDefault, writableDefault,
    transformBackpressure, pipingForwardShutdown, infraUtf8, infraScalar, urlPercent, urlCensus,
    promiseAgent, svgSeam, svgMotion, svgPeg, svgRibbon, cssSyntax]
  leaves := [infraInteger, svgGrammar, svgScene]
  unrouted := [⟨`Whatwg.Html, "D57"⟩, ⟨`Whatwg.Css.Values.Definition, "D141"⟩, ⟨`Whatwg.Css.Values.Admits, "D141"⟩,
    ⟨`Whatwg.Css.Data.Pairs, "D141"⟩, ⟨`Whatwg.Infra.Namespaces, "D57"⟩,
    ⟨`Whatwg.Infra.Bytes.Byte, "D57"⟩, ⟨`Whatwg.Infra.Bytes.Sequence, "D57"⟩,
    ⟨`Whatwg.Infra.Primitive.Singleton, "D57"⟩, ⟨`Whatwg.Infra.Text.Case, "D57"⟩,
    ⟨`Whatwg.Infra.Text.Codec, "D57"⟩, ⟨`Whatwg.Infra.Text.CodePoint, "D57"⟩,
    ⟨`Whatwg.Infra.Text.Order, "D57"⟩, ⟨`Whatwg.Infra.Text.Scan, "D57"⟩,
    ⟨`Whatwg.Infra.Text.String, "D57"⟩, ⟨`Whatwg.Infra.Text.Substring, "D57"⟩,
    ⟨`Whatwg.Infra.Text.Whitespace, "D57"⟩, ⟨`Whatwg.Streams.Kernel, "D68"⟩]

/-- The ledger has no structural finding (contract section 4). -/
theorem ledger_wellFormed : ledger.wellFormed = true := by decide +kernel

end WhatwgTest.Ledger
