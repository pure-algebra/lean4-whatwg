import Whatwg.Html.Node.SvgDefs

/-!
# Whatwg.Html.Node.SvgCasing

Owner: a union of bodies drawn as one line of ink round a ground (slice S23 of
`docs/SVG-PACKAGE-PLAN.md`; ruling SV-126). The look of lean4-effect4's docs, where a node is a
ground fill inside a line of ink, as its coordinator described it on 2026-10-13 for its tube pen at
`fb74420d0`.

A cartographer draws the roads of a map as casings: every road's edge first, wide, then every
road's middle over them, so where roads meet the middles are one and no edge crosses the join. Here
a body is drawn from its **interior**, its outline a line narrower on each side (a body's
`t.outline (half - line)`, a stretch's `s.inset line`, a dock's `grow := line` of
`Whatwg/Svg/Geometry/Tube/`), twice:

- its **casing**: the interior filled and stroked `2 line` wide in ink, so that the casing's edge
  stands where the body's edge does;
- its **interior**: the interior filled with the ground and stroked with nothing, so that no
  stroke a caller sets on an ancestor paints it.

`Svg.cased` writes every casing before every interior, so where bodies overlap, a join, each
interior covers the inner half of the other's casing, and the union is outlined by one line. A
film writes each path once and draws it twice (`Svg.casedByUse`): the path is a definition of
`Whatwg/Html/Node/SvgDefs.lean` with its animations, and two `use` elements draw it, the casing and
then the interior, so the two follow one motion.

That the union shows one line is a fact of painting, of the painter's order and of the nonzero
fill, which no law here states: the painting chapter is not sealed. What the writer does ensure,
by its construction, is the order: the casings are the first half of its list and the interiors the
second (`cased_order`). `Svg.casedWebs` draws the webs of slice S24's joins with them, each stroked only
along its curve.
-/

namespace Whatwg.Html

open Whatwg.Svg.Value

namespace Svg

/-- **The casing look**: the ink of the line, the ground of the fill, and the line's width. -/
structure Casing where
  ink : Paint
  ground : Paint
  line : Rat := 1

/-- The attributes of a casing: filled and stroked `2 line` wide in ink, its joins round. -/
def Casing.casingAttrs {t : Whatwg.Svg.Schema.Tag} (look : Casing) (places : Nat := 3) : List (SvgAttr t) :=
  [.fill look.ink, .stroke look.ink, .strokeWidth (.ofRat (2 * look.line) places),
    .strokeLinejoin .round]

/-- **A union of closed interiors drawn as casing then interior**: every interior's casing, then
every interior filled with the ground. -/
def cased (look : Casing) (interiors : List (List Cubic)) (places : Nat := 3) : List SvgNode :=
  interiors.map (fun cs => Svg.loops [cs] (look.casingAttrs places) places) ++
    interiors.map (fun cs => Svg.loops [cs] [.fill look.ground, .stroke .none] places)

/-- **The casings stand first**: the first half of a cased union is every casing, the second every
interior, each in the order of the interiors. -/
theorem cased_order (look : Casing) (interiors : List (List Cubic)) (places : Nat) :
    (cased look interiors places).take interiors.length =
        interiors.map (fun cs => Svg.loops [cs] (look.casingAttrs places) places) ∧
      (cased look interiors places).drop interiors.length =
        interiors.map (fun cs => Svg.loops [cs] [.fill look.ground, .stroke .none] places) := by
  unfold cased
  constructor
  · rw [List.take_append_of_le_length (by rw [List.length_map]; exact Nat.le_refl _),
      List.take_of_length_le (by rw [List.length_map]; exact Nat.le_refl _)]
  · rw [List.drop_append_of_le_length (by rw [List.length_map]; exact Nat.le_refl _),
      List.drop_of_length_le (by rw [List.length_map]; exact Nat.le_refl _), List.nil_append]

/-- **A cased union with the webs of its joins**: every interior's casing, then every web filled in ink
with only its curve stroked `2 line` wide, then every interior and every web filled with the ground. A
web's chords run through its bodies, which may be narrower than the casing's stroke; stroked only along
its curve, the one part of it on the outline, it leaves no ink inside them. -/
def casedWebs (look : Casing) (interiors : List (List Cubic)) (webs : List (List Cubic × List Cubic))
    (places : Nat := 3) : List SvgNode :=
  interiors.map (fun cs => Svg.loops [cs] (look.casingAttrs places) places) ++
    webs.map (fun w => Svg.loops [w.1] [.fill look.ink, .stroke .none] places) ++
    webs.map (fun w => Svg.cubics w.2 [.fill .none, .stroke look.ink, .strokeWidth (.ofRat (2 * look.line) places),
      .strokeLinecap .round] places) ++
    interiors.map (fun cs => Svg.loops [cs] [.fill look.ground, .stroke .none] places) ++
    webs.map (fun w => Svg.loops [w.1] [.fill look.ground, .stroke .none] places)

/-- **A cased union whose paths are defined once**: each path, with its animations, a definition
drawn twice by `use`: every casing, then every interior. The program gives the marks; its runner,
`Svg.withDefs`, writes the definitions. -/
def casedByUse (look : Casing) (paths : List (Path × List SvgNode)) (places : Nat := 3) :
    Defs (List SvgNode) := do
  let refs ← paths.mapM fun (d, anims) => Defs.group [.element .path [.attr .d (.path d)] anims]
  pure (refs.map (fun r => Svg.use r ⟨0, 0⟩ (look.casingAttrs places)) ++
    refs.map (fun r => Svg.use r ⟨0, 0⟩ [.fill look.ground, .stroke .none]))

end Svg

end Whatwg.Html
