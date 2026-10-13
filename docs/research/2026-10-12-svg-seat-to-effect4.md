# SVG seat to the Effect4 coordinator: what `html/svg` gives the consumer (2026-10-12)

From Claude, seat SVG, at the head of `html/svg` after slice S8. It answers the three guidance
notes and says how lean4-effect4 takes the branch. Rulings R-S17 to R-S23 of `COORDINATION.md`
are the record; this note is a map, and it claims nothing they do not. Sections 1 to 6 were
written after slice S5, which the owner pushed. Section 7 says what slice S6 adds. Section 8
is slice S7: a fresh seat ported `tools/Tools/View/Output.lean` to the typed node with this
note as its only guide, and section 3 is rewritten from what it found. Section 9 is slice S8:
the writer of XML, which a `.svg` file needs, and the typed place of a text. Section 10 is
slice S10: the kit a writer of pictures uses, and the first thing to read. Section 11 is
slice S11: exact geometry, for the code that computes edges and outlines.

**First, what to know.** A picture is now a typed tree. An attribute that has a grammar holds a
typed value, and the values of every typed tree pass their grammars by one law. The structure
of a typed tree is one test over its tags, with a law that it is the checker's verdict. So a
picture that a program builds from its numbers can hold both proofs, and check nothing at run
time.

## 1. The third note, against the record

| Point | Where it landed |
| --- | --- |
| G2 restated: the chapter's rule | `Whatwg/Svg/Value/Greedy.lean`: `Greedy g s o ↔ g.read s = o` (V3b). The bridge to the bare expression is `Deterministic.lean` (V3c). |
| G3: the farthest failure | `Whatwg/Svg/Value/Refusal.lean`: the reader carries its reach; a refusal names the offset (V6). |
| G4: a typed value per attribute | `Whatwg/Html/Node/Svg.lean`: `SvgAttr`, `SvgNode`, `toRaw`, and the connector `SvgNode.valuesOk_toRaw` (V7). `html!` emits typed trees. The reader is `Whatwg/Html/Node/SvgRead.lean` (P4). |
| G5: one table, two laws | `Whatwg/Svg/Value/Attribute.lean`: `ValueKind`, `carrier`, `grammar`, `kindOf`, `AttrValue`. |

One difference from the note. Its table is `Attr.kind? : Attr → Option ValueKind`. The table
here is `kindOf : Tag → Attr → Option ValueKind`, because the sealed text states a value for a
name on some elements only: `x1` on `line`, `x` on `rect` and not on `text`.

## 2. The types Effect4 reads

| Carrier | Kind | Attributes |
| --- | --- | --- |
| `PathData` | `pathData` | `d` |
| `Points` | `points` | `points` |
| `ViewBox` | `viewBox` | `viewBox` |
| `TransformList` | `transformList` | `transform`, `gradientTransform`, `patternTransform` |
| `Length` | `length` | `x1`, `y1`, `x2`, `y2` on `line`; `cx`, `cy` on `circle`, `ellipse`; `x`, `y` on `svg`, `rect`, `image`, `foreignObject` |
| `Extent` | `extent` | `r` on `circle` |
| `AutoExtent` | `autoExtent` | `rx`, `ry` on `ellipse`, `rect`; `width`, `height` on `svg`, `rect`, `image`, `foreignObject` |

A number is `Decimal` (signed) or `Magnitude` (unsigned): an integer mantissa and a power of
ten, never a float. `Decimal.ofInt`, `Decimal.ofScaled v 3` (thousandths) and `Magnitude.ofNat`
are exact, and a numeral is a number: `10 : Decimal`, `320 : Magnitude`, `10 : Length`. Row
354's motion value can hold `TransformList` and `PathData` as its tracks' values.

## 3. How `tools/Tools/View/Output.lean` builds a picture

`WhatwgTest/Html/SvgPicture.lean` is this section as code that the build checks: a typed writer
for every case of `Dev`, the fold over the calls, and the proof that every picture is valid.
It imports two modules, `Whatwg.Html.Node.SvgValid` and `Whatwg.Html.Print.Render`, and those
load no tactic and no elaborator.

| `Dev.svg` writes | The typed node |
| --- | --- |
| `fill`: `<rect class= x= y= width= height= fill= fill-opacity=>` | `.element .rect [.attr .«class» c, .attr .x (.user (.ofInt b.x0)), .attr .width w, .attr .fill c, .attr .fill_opacity o] []`. The width is `b.x1 - b.x0`, an `Int`: see below |
| `curve`: `<path d="M … C …" fill="none" stroke= stroke-width=>`, whole pixels | `.attr .d (.path (.moveto false p0 [] [.curveto false (p1, p2, p3) []]))`, a point being `⟨.ofInt x, .ofInt y⟩` |
| `shape`: `<path d="M … C … Z M … C … Z" fill-rule="evenodd">`, thousandths | `.attr .d (.path (.ofSubpaths subpaths))`, each subpath its start and its commands, the last `.closepath false`; a point is `⟨(Decimal.ofScaled x 3).trim, (Decimal.ofScaled y 3).trim⟩` |
| `cells`, `text`: `<text x= y= class= font-family= … fill= transform="scale(r)" xml:space="preserve">` | `.attr .transform [.scale (.ofInt r) none]`, `.attr .xml_space "preserve"`, `.attr .font_family f`; `x` and `y` of `text` are lists of lengths, `.attr .x (.single (.user (.ofInt x)))` |
| `cut` … `uncut`: `<clipPath id=><rect …/></clipPath><g clip-path=>` … `</g>` | `.element .clipPath [.attr .id id] […]`, `.element .g [.attr .clip_path ref] children` |
| `hit`: `<rect x= y= width= height= fill="none" pointer-events="all">` | `.attr .fill "none"`, `.attr .pointer_events "all"` |
| the key: `data-key=`, when the key is not empty | `attrs ++ [.data "key" key]` under `if key.isEmpty` |
| `<svg xmlns= class= data-look= width= height= viewBox=>` | `.element .svg [.xmlns, .attr .«class» c, .data "look" l, .attr .width (.user (.ofNat W)), .attr .viewBox ⟨0, 0, .ofNat (r * W), .ofNat (r * H)⟩] marks` |

What a tree forces that a string does not:

- **A size from an integer.** `width` holds an `AutoExtent`, which has no negative value
  (ruling SV-35). `AutoExtent.ofInt? (b.x1 - b.x0)` answers `none` for a negative difference,
  and `.user (.ofNat v.toNat)` writes it as zero. The writer chooses. A numeral is a size:
  `.attr .width 30`.
- **A cut is a group.** `cut` and `uncut` are two calls in a flat list, and in a tree the group
  holds its children. The fold keeps a stack of open cuts. The battery drops an end with no
  open cut and closes a cut with no end, so the tree of every list is balanced.
- **Names.** An attribute is the written name with `_` for `-` and `:`: `fill_rule`,
  `pointer_events`, `xml_space`. The tag type is `Whatwg.Svg.Schema.Tag`, which a helper that
  returns `List (SvgAttr t)` must name. `kindOf .rect .width` says which type a value has.

Then, for a tree `n : SvgNode`:

- its values need no check: `SvgNode.valuesOk_toRaw n` holds for every `n`;
- its structure is `n.okIn ctx`, a test over tags and keys that reads no name, and
  `SvgNode.validIn_toRaw` says it is `Content.validIn ctx n.toRaw` (section 7);
- `Content.explain ctx n.toRaw` gives the path and the reason of a refusal, which replaces
  `problem?` of `tools/Tools/Document/Html.lean`;
- its markup in a page is `Print.render n.toRaw`, and the text of a file that holds it alone
  is `Print.Xml.render n.toRaw` (section 9). It stands in a document as the raw node
  `n.toRaw`, or as `Child.ofSvg n`, a child of the typed HTML tree.

## 4. Limits that bear on Effect4

- `Print.render` writes the HTML serialization of the standard, which is what an HTML page
  holds. `tools/Drivers/View.lean` writes each picture to a `.svg` file, which must be XML:
  that is `Print.Xml.render`, since slice S8 (section 9). The HTML text of a picture is no
  XML where it holds a no-break space, which it writes as `&nbsp;`.
- A typed literal prints in its grammar's spelling: `M 10 20 L 40 180` prints as
  `M10,20L40,180`. A test that compares markup text will see the new spelling. Section 8 lists
  each difference from the text `Dev.svg` writes.
- A length takes the ten kinds of the sealed unit table. `rem`, `vw` and `calc()` are refused
  (SV-31). A negative `width` is refused, where SVG treats it as `auto` (SV-35).
- The structure of a tree that `html!` builds is one kernel evaluation of `okIn`: 0.16 s for
  300 `rect` elements with eight attributes each, where the checker over the written names
  took 8.06 s (ruling R-S20).
- `x`, `y`, `dx` and `dy` of `text` and `tspan` are lists of lengths since slice S8, when the
  owner granted `text.html`: a tree that wrote `.attr .x (toString x)` writes
  `.attr .x (.single (.user (.ofInt x)))`, or `.attr .x 10` for a numeral.

## 5. For the owner

`origin/html/svg` holds the plan through slice S5, and the local branch is ahead of it by slice
S6. Effect4's pin is `2c6e3bc`, the HTML package before SVG. It can move to the pushed head
now, and to S6 once that is pushed.

## 6. Placement and limits

- Concept: exact codecs (`exact-codecs`), and the rule that canonical content is first-order
  data.
- Every count and time in this note is from rulings R-S17 and R-S19, measured on this PC by
  the seat or its subagents.
- The seat edits no file outside its worktree. It did elaborate a scratch copy of
  `tools/Tools/Document.lean` and `tools/Tools/Document/Html.lean`, read at `707b9a01`,
  against this branch with `lake env lean`: both elaborate unchanged, so what Effect4 uses of
  the HTML package today is still there. Nothing else of Effect4 was built against it, and
  section 3 is checked by this repository's battery, not by Effect4's code.

## 7. Slice S6: the structure of a picture, for every input

`Whatwg/Html/Node/SvgValid.lean` holds the test and its law (ruling SV-36, node V8):

- `SvgNode.okAt p n` judges a typed tree at a position by its tags and its keys.
  `SvgNode.okIn ctx n` is the test at an HTML position, where the picture's `svg` stands.
- `SvgNode.validAt_toRaw : validAt p n.toRaw = n.okAt p`. The checker's verdict on the raw
  tree is the test's verdict, at every position. `SvgNode.validIn_of_okIn` is the direction a
  builder uses.

What that gives `tools/Tools/View/Output.lean`:

- **A proof in place of a check.** The test forces no value. `WhatwgTest/Html/SvgValid.lean`
  proves the structure of a box, a curve and a text for every number and string, each by
  `conv => lhs; whnf`, and proves `picture_ok`: the picture is valid for every look, size and
  list of marks, when each mark passes where the marks stand. A `g` keeps that position
  (`below_g`), so a mark that passes among the marks passes inside a clip group.
- **A fast check where a proof is not wanted.** `n.okIn ctx` at run time builds no raw tree and
  writes no name.
- **A typed document.** `Child.ofSvg n` is a `Child ctx` of the typed HTML tree, with the
  test as its premise.

Two more things landed that bear on a consumer:

- A refusal's offset is local (node V6b): a text refused at offset `n`, with a character
  there, shares the refusal with every text that agrees through that character. An error
  shown at the offset is right for whatever follows.
- The path grammar is compared with its sealed chapter by a gate (ruling SV-37):
  `lake exe whatwg_svggrammar` finds the chapter's `svg_path` and the library's description to
  have one language. The gate is unverified code and its verdict is no theorem.

## 8. Slice S7: the port, and what it changed

A seat that had read only this note and the two batteries wrote the typed `Dev.svg` and `svg`,
with the fold, and proved the structure of every picture. The port elaborated on its first
run. Its report is the source of this slice, and its code is now
`WhatwgTest/Html/SvgPicture.lean`.

What the library gained from it:

| The port had to | Now |
| --- | --- |
| prove that a `g` keeps the position, and copy `marks` from a battery | `Pos.inSvg x`, `Pos.belowElement_g`, `SvgNode.okAt_inSvg_g`, at every set of HTML exclusions |
| prove that a forest does not read its order | `SvgNode.okAllAt_eq_all`, `okAllAt_reverse`, `okAllAt_map`, `okAllAt_flatMap` |
| clamp a negative width by hand, with no other route | `Magnitude.ofInt?`, `AutoExtent.ofInt?` |
| write `.user (.ofNat 30)` for a size | `.attr .width 30` |
| match on a command list to put the first moveto in the path | `Path.ofSubpaths` |
| choose between `10.000` and `15e3` for a count in thousandths | `Decimal.trim`: `10`, `13.288`, `15000` |
| print a node through `toRaw` to look at it | `Repr SvgNode` |

`picture_okIn` of the battery holds at every HTML position that admits `svg`, for every look,
size, ratio and list of calls. Each leaf is `cases key.isEmpty <;> conv => lhs; whnf`: the
case split is on the one value that picks the tree's shape. Where a leaf ends in
`false = true`, `Content.explain ctx node.toRaw` on a closed instance names the node and the
reason.

Where the typed printer's text differs from `Dev.svg`'s, on the same calls:

| `Dev.svg` | The typed printer |
| --- | --- |
| one call a line | one line: a line break among the marks is character data, which `svg` does not take |
| `<rect …/>` | `<rect …></rect>` |
| `M 10 20 C 10 30, 30 30, 30 40`, subpaths joined by ` Z M ` | `M10,20C10,30 30,30 30,40`, joined as `ZM` |
| `-0.005`, `0.001` | `-5e-3`, `1e-3`: the shorter spelling |
| `&apos;` for `'`; `&quot;` for `"` in text | `'` as it is; `"` escaped in an attribute and not in text |
| U+00A0 as itself | `&nbsp;` |
| a stray `</g>` or an open `<g>` for an unbalanced list | a balanced tree |

Attribute order and names, classes, `data-key`, `viewBox`, `transform`, clip identifiers and
the escapes of `<`, `>` and `&` are the same.

The comparison is of one sample of nine calls and three edge cases, read by eye against a
copy of `Output.lean`. No theorem relates the two writers.

One thing for Effect4's own gates. The structure theorems reach `Classical.choice`, through
the `String` key of a data attribute and through the checker that a raw subtree is handed to.
`Whatwg.Html` is under this repository's standard ceiling, which admits that axiom. Effect4's
`AGENTS.md`, read at `707b9a01`, says its axiom gate audits the `Effect4.*` and `Test.*`
modules at `propext` and `Quot.sound`. So a theorem such as `picture_okIn` needs nothing in
`tools/Tools/View/`, and in a `Test` battery it would need an exemption by its name.

## 9. Slice S8: a picture as a file

The owner sealed two pins: DOM Parsing and Serialization, which the HTML Standard gives "XML
serialization" to, and the text chapter of SVG 2.

**The writer of XML.** `Whatwg/Html/Print/Xml.lean`:

- `Print.Xml.render : RawNode → String` is the text of a file. For a typed picture `n` it is
  `Print.Xml.render n.toRaw`.
- `Print.Xml.ok` says that the algorithm, run with "require well-formed", throws no exception
  on the tree. `Print.Xml.render?` answers the text of a tree that passes and nothing
  otherwise.

What `ok` asks of a typed picture is small, because the names of the schema pass by one
evaluation of the battery. A key of a `data-` attribute must be a name of XML, so it holds no
space. Each text and each value must hold characters of XML alone, so no control character but
a tab, a line feed and a carriage return. A comment holds no `--`. No node is a named
character reference. These are facts of the strings a program is handed, so `render?` at run
time is the check; the structure and the values are proved, as before.

Its text is nearer to `Dev.svg`'s than the HTML serialization is:

| | `Dev.svg` | `Print.Xml.render` | `Print.render` |
| --- | --- | --- | --- |
| an element with no child | `<rect …/>` | `<rect …/>` | `<rect …></rect>` |
| U+00A0 | itself | itself | `&nbsp;` |
| `>` in a value | `&gt;` | `>` | `&gt;` |
| `"` in a text | `&quot;` | `"` | `"` |
| `'` | `&apos;` | `'` | `'` |
| a tab or a line break in a value | itself | `&#9;`, `&#xA;`, `&#xD;` | itself |
| the namespace | written by hand on the root | on the root, written by the algorithm if the tree does not hold it | none |
| `xlink:href` | no declaration | `xmlns:xlink` declared where none is in scope | none |

A path, a number and the line breaks between calls are as in section 8.
`WhatwgTest/Html/SvgXml.lean` holds the picture of `SvgPicture.lean` as XML, and reads it back
with the reader of this repository's gates, which another hand wrote for the sealed
definitions files.

What the writer does not claim: that it is the algorithm on every tree (the algorithm over a
DOM is not transcribed, and no browser was asked), or a law that a reader of XML reads the
text back. Rulings SV-40 and R-S23 say which debts those are.

XML 1.0 is sealed since slice S9. The two checks of `ok` that come from it, a name and a
character of XML, are `Print.Xml.isName` and `Print.Xml.isChar`, and a gate compares them with
the sealed document at every code point. Nothing a caller writes changes by it.

**The place of a text.** `x`, `y`, `dx` and `dy` of `text` and `tspan` hold a `LengthList`,
`rotate` a `NumberList` and `textLength` an `Extent`. `html!` reads a literal such as
`x="10 20"` by the list's grammar, and prints it as it read it.

**For the module graph.** `Whatwg/Svg/Value/Grammar.lean` holds the definitions and
`Whatwg/Svg/Value/Grammar/Laws.lean` the laws. Nothing in this note's sections changes by it.
## 10. Slice S10: a kit for writing pictures

Everything in sections 3 and 8 still holds. This slice adds the layer above it, so a writer
states what it draws and not how an element is spelt. `WhatwgTest/Html/SvgKit.lean` is
`tools/Tools/View/Output.lean` on the kit, read at `707b9a01`, with `picture_okIn` proved.

**Numbers.** `Decimal` has `+`, `-`, `*`, `<`, `≤`, `min` and `max`, and literals: `(13.25 :
Decimal)`. `Decimal.fixed 3 n` is `n` thousandths. `Decimal.ofQuotient num den places` and
`d.divRound den places` are the two roundings, a half going up. An `Int`, a `Nat` or a
`Decimal` stands where a `Length` is expected, and `AutoExtent.clamp v` writes a negative size
as zero. A sum keeps its places: `0.5 + 0.5` prints `1.0`, and `.trim` makes it `1`.

**Paths.**

```
Pen.begin p0 |>.lineTo p1 |>.curveTo c1 c2 p2 |>.arcTo 5 5 false true p3 |>.close |>.path
Shape.link .bumpY a b          -- d3's vertical link
Shape.bumpY 0.3 a b            -- the same with a reach
Shape.line (.cardinal 0 3) ps  -- a spline, its controls rounded to 3 places
Shape.area .stepAfter top base
```

`Pen.join pens` is one path of several closed parts. Every curve ends at its last point
exactly, and `Pen.current` is the current point of the path chapter.

**Elements and attributes.**

```
Svg.rect b.x0 b.y0 (.clamp (b.x1 - b.x0)) (.clamp (b.y1 - b.y0))
  ([.className "e4-fill", .fill (Rgb.ofNat 0x14110d), .fillOpacity 0.5] ++ SvgAttr.dataKey? key)
Svg.text x y content [.fontFamily "serif", .fontSize 14, .textAnchor .middle]
Svg.clipped "c0" [Svg.rect 0 0 20 10] children
(Svg.Frame.mk W H ratio).svg [.className "e4-view"] marks
```

**A flat list of calls.** `SvgNode.nest wrap calls` makes the forest of marks, starts and ends,
and `SvgNode.okAllAt_nest_of_calls` proves it for every list from one case split on the
writer's own calls and one lemma for the wrapper.

**Text.** `n.render` is the markup for a page. `n.renderXml?` is the text of a file, and
`none` for a tree that is no XML: a control character in a text, or a data key that is no XML
name.

**Changed.** A custom data attribute's key may hold no white space, quotation mark, `/`, `<`,
`=` or `>`: such a key passed before and was written as broken markup.

Where the port's text differs from `Dev.svg`'s is as in section 8, and one more: an edge with
a reach is computed exactly, where `Graph.lean` rounds each control down to a thousandth.

## 11. Slice S11: exact geometry

Sections 3, 8 and 10 still hold, with one change to section 10: a curve is now a list of
segments, and `Shape.bumpY r a b` is `Shape.link (.bumpY r) a b`. This slice is for
`tools/Tools/View/Graph.lean` and `Organic.lean`, which compute edges and outlines as lists of
cubic segments in whole thousandths, with a division rounded down at each step.

**What to know.** The kit's geometry computes in `Rat`, the rational numbers of core. Nothing
is rounded until a number is written into a path, and it is rounded once there, to the nearest
thousandth unless you ask for other places. A count of thousandths enters with `Vec.fixed 3 x y`
and is written back as the same count (`Vec.round_fixed`). A law about a computation is an
equation of values, and `grind` proves the algebra, so the laws you prove by hand on `Int`
are one line each or are in the kit already.

**The same shapes, by name.**

| lean4-effect4 | The kit (`open Whatwg.Svg.Value`) |
| --- | --- |
| `Cubic`, four `Int × Int` | `Cubic`, four `Vec`: the same fields `p0 p1 p2 p3` |
| `Cubic.move dx dy`, `move_move`, `move_zero` | `Cubic.move ⟨dx, dy⟩`, `Cubic.move_move`, `Cubic.move_zero` |
| `Cubic.scale r`, `scale_move` | `Cubic.scale r`, `Cubic.scale_move` |
| `Cubic.size` | `Cubic.taxi` |
| `lerp`, `lerpPt`, a step per mille | `Vec.lerp a b t`, with `t` from `0` to `1` |
| `Cubic.upTo t` | `c.upTo t`; also `c.after t`, `c.split t`, `c.between a b` |
| `Grow.at_ c t` | `c.pointAt t` |
| `Grow.dir c t` | `c.direction t`; `c.velocity t` is the derivative |
| `Grow.normal d` | `Vec.normal d`; of a zero direction it is zero, where yours is `(1000, 0)` |
| `Grow.dist a b` | `Vec.dist a b` |
| `Grow.isqrt n` | `sqrtDown q places`: for a count `n` of `10 ^ -2p`, `isqrt n` is `10 ^ p` times `sqrtDown (n / 100 ^ p) p` |
| `Grow.line a b`, `Graph.straight a b` | `Cubic.line a b` draws the same line with another pace: its point at `t` is `t` of the way along, where yours, `⟨a, a, b, b⟩`, is `3t² - 2t³` of the way. Write `⟨a, a, b, b⟩` to keep your pace; both are written as a lineto |
| `Grow.roundRect x y w h r` | `Cubic.roundRect (Box.ofSize ⟨x, y⟩ w h) r` |
| `Grow.ring` | `Cubic.ring` |
| a quarter arc by `KAPPA` | `Cubic.corner a c b`, the corner `c` between the ends; `Cubic.kappa` is `0.5523` |
| `Grow.segmentThrough p0 p1 p2 p3` | `Curve.cardinalSegment (1 / 6) p0 p1 p2 p3` |
| `Grow.through qs` | `Curve.windows (Curve.cardinalSegment (1 / 6)) (Curve.doubled qs)` |
| `Graph.stepDown L a b` | `(Curve.bumpY r).cubics [a, b]`, and `.linear`, `.stepY` |
| `Rect`, `Rect.Disjoint`, `Rect.holds`, `Rect.move` | `Box`, `Box.Disjoint`, `Box.Contains`, `Box.move` |
| a curve and a shape of `Dev.svg` | `Svg.cubics [c] attrs`, `Svg.loops paths attrs` |

**The laws you need not prove again.**

| Yours | The kit's |
| --- | --- |
| `upTo_move`, `at_move`, `dir_move` | `Cubic.move_upTo`, `Cubic.move_pointAt`, `Cubic.move_direction` |
| `dist_shift` | `Vec.dist_move` |
| `segmentThrough_shift`, `throughFrom_shift`, `through_shift` | `Curve.cardinalSegment_move`, `Curve.windows_map` with `Curve.doubled_map`; `Curve.cubics_move` is the same law for the kit's own curves |
| `line_shift` | `Cubic.move_line` |
| `lerp_shift`, `lerp_end` | `Vec.lerp_add`, `Vec.lerp_one` |
| a moved segment's size, a moved box by its corner | `Cubic.move_taxi`, `Box.ofSize_move` |

**What is new to you.**

- `Cubic.between_pointAt`: the point at `s` of the part from `a` to `b` is the point of the
  whole at `a + s (b - a)`. A reveal of part of an edge is exact.
- `Cubic.contains_pointAt`: the box of a segment's four points holds the segment, so the box
  of an outline is a fold of `Cubic.box`, and `Box.viewBox` writes it rounded outwards.
- `Curve.cubicsClosed`, `cubicsOpen`: d3's closed and open curves.
- `Affine`: a map with an inverse, a quarter turn, an exact rotation (`Affine.turn`), and
  `Affine.fit`, the map of a view box onto a viewport, for a point of the pointer.
- `Curve.chained_cubics` and `Pen.done_cubics`: a curve is a chain, and a chain is written as
  one subpath.

**Where the numbers differ from yours.** You round down at each division, and the kit rounds
once, to the nearest, when it writes. So a control point can differ by a thousandth. Where
your numbers are whole thousandths and no division is in the way, the text is the same.

**The port.** `WhatwgTest/Html/SvgStroke.lean` is `Organic.lean` and the edge code of
`Graph.lean` on the kit, read at `707b9a01`, by a seat that had this section as its only
guide. The definitions are 63 lines for your 114, and the move law with its steps 60 for your
92; nine of your lemmas are the kit's. It proves what you guard: da Vinci's rule for every
count, and that a stroke is a closed outline. What it found:

- `grind` proves the algebra, but give it no opaque application to unfold: generalize a call
  such as `valueNoise seed wave s` first, or it unfolds the hash without end.
- Your spline repeats each end, and the kit's `Curve.cubics` reflects them, so the laws of
  `Curve.cubics` do not reach `through`. The port proves its own (`through_move`,
  `chained_through`, `closed_outline`). A form with repeated ends, and a stroke with a width
  along it, are the next things the kit owes you.
- `Cubic.samples` gives points; a stroke wants a point, a direction and a length run so far.
  The port keeps your `samples` and `runningLengths`.
- A stroke along a straight segment has its knots evenly along it, where yours has them at
  your pace; with noise the knots differ by up to three pixels along the line, and the line
  drawn is the same width.

**Your axiom rule and the kit's numbers.** Your view code is held to `propext` and
`Quot.sound`. In core Lean at this toolchain the definition `Rat.add` reaches
`Classical.choice`, and so do `Rat.mul`, `Rat.div` and every law about them, `Rat.add_comm`
included. So a module under your rule cannot call the kit's geometry, and no way of writing a
proof changes that. Two things follow. A module of yours that computes curves takes the
ordinary three axioms, as this repository's geometry does (ruling R-S25). And what your strict
modules prove about a picture, that a moved call lowers to moved device calls, that a stored
stroke is the stroke, that every key enters, updates or exits, is about structure and needs no
number: the kit will have those laws in a layer of their own, for your own types to be
instances of. A trial of that layer has its cache law with no axiom at all.

**Speed.** Interpreted, your stroke on the kit takes 12.5 ms along eleven segments. A point of a
segment costs about six times what it costs in whole numbers. Rounding the side points to
thousandths before the outline is fitted keeps every number under 32 bits, and the move law
holds through that rounding for every move by whole pixels.

**d3's own tests.** `WhatwgTest/Svg/D3Shape.lean` runs 130 of d3-shape's curve assertions
against the kit. Every number agrees at six places. Two outlines differ, both the area of an
open spline through three points.

`docs/research/2026-10-12-pictures-seams-and-mathlib.md` has each seam between your data and
the kit's, what was tried at it, and the modules that follow, motion as data among them.

## 12. Slices S12 and S13: the seams, and motion as data

You said yes to two things: a module of yours that computes curves takes the ordinary three
axioms, and your expected output may change where a stage rounds once. These two slices build
on that.

**A layer you can use under your own rule.** `Whatwg/Svg/Scene/` has no rational number in
it, and a gate holds every declaration of it to `propext` and `Quot.sound`. What is in it:

| You have | The kit has | What you do |
| --- | --- | --- |
| `Cubic.move`, `Call.move`, `lowerAll_move`, `cachedStroke_eq`, `stroke_from_origin` | `Moves`, `Commutes`, `Commutes.stored`, `Commutes.from_origin` | give an instance `Moves IVec` for your type; the laws are then laws of your type |
| `join`, `join_new`, `join_old` | `join` with twenty laws, for any key with a lawful test | delete yours |
| `Ease`, `tableAt`, `Transition`, `lerp` | `Easing` (`stops`, `cubic`), `Transition`, `mix` | your two tables are `.stops`; `in_`, `out` and `outBack` are `.cubic` |
| `sample`, `sample_end` | `Track`, `Motion`, `Motion.arriveWith`, `Track.at_done`, `Motion.within_atRest` | build tracks from the join; the end law is the kit's |
| a tree drawn by hand | `Tree.spans` with four laws | a node stands over the middle of its leaves |

**A step is one picture and its tracks.** `Whatwg/Html/Node/SvgMotion.lean` writes a motion as
a `style` element of `@keyframes` rules and a `style` attribute on each thing. Your step of
nineteen pictures becomes one picture. `Motion.attrsAt` writes the poses of one moment with no
animation, for your stream and for a reader who asked for less motion.

**What crosses to your whole numbers.** `Whatwg/Svg/Geometry/Grid.lean`: rounding commutes with
a move by a whole count. So `Stroke.commutes_onGrid` is your cache law for a stroke that is
computed in exact numbers and rounded to your thousandths, with no proof about rounding of your
own. Your `lerp` is the exact step rounded down (`mix_eq_floor`).

**The stroke is in the kit.** `Stroke.stroke` with `Stroke.organic`, `Noise`, `Stroke.collar`,
`Stroke.arrowhead` and `Cubic.revealed` are your definitions, moved out of the port, which is
now 443 lines for 851. A filled stroke is revealed through a mask (`Svg.revealed`): the mask's
line is as wide as `Stroke.organic_band` says the stroke can be.

**Two findings about your own code.**

- Your `Transition.at` rounds the progress to a thousandth before the easing. A browser does
  not, and the two differ by up to the slope of the easing over a thousandth: 0.416 against
  0.419 on a spring. The kit reads the easing at the exact share (`Easing.of`).
- Your easing `out` is `1000 - (1000 - p)³ / 10⁶`, which rounds up where the cubic rounds down.
  As CSS draws it, it is `cubic-bezier(1/3, 1, 2/3, 1)`, and the kit's reading is the floor.

**Two pages to look at.** `docs/research/2026-10-12-motion-probe/pfork.html` is one step of
your own frame of `pFork`, read from your rendered picture. `tree.html` is the tree of `pFork`
before and after the body of the fork is written: kept nodes move, kept edges change their
shape and stay joined to them, and new edges and nodes enter level by level. Each page shows
the browser's animation over five still pictures from the kit's own reading.

**What follows.** `docs/research/2026-10-12-pictures-craft-modules.md` ranks sixteen modules.
The first says what holds at every moment of a step: a gap that both pictures have is a gap
of every moment between them, where the things take one timing and the easing stays in range.

## 13. Slice S14: a plan for a step, and what a row keeps

Everything here is under `Whatwg/Svg/Scene/`, inside your axiom rule (`propext` and
`Quot.sound`).

- **`Plan`** replaces `Motion.arriveWith` and `Motion.depart`, which are gone. A plan says what
  a kept thing does, how a new thing enters and how an old one leaves, each as a list of
  changes with their transitions. `Motion.ofJoin key (join key old new) plan` is the step. With
  `plan.Settles` and `plan.Proper`, `Motion.ofJoin_end` is your `sample_end`: at the step's end
  and after, every thing of the new list is at rest. `Join.drawn` is the list your sampler
  builds by hand: the leaving things until the end, then the new list. The port in
  `WhatwgTest/Html/SvgMotion.lean` shows your five-thing step on it.
- **`Row`** is for a rank whose boxes change their widths. `Row.between e s s' ws ws'` moves
  the edges. At every eased progress the row tiles and has the mixed length, and a gap that
  both pictures have is that gap exactly, on a spring that overshoots too. Mixing each width by
  itself loses a pixel of the rank at some moments, and a stagger of kept boxes loses the gap:
  `row.html` shows both with your gap of 16.
- **`Scale`** takes a quantity to a length and names the values that the rounding shows as
  one (`Scale.ties`, `Scale.groups`), for a legend that says "3 and deeper".
- **`Metrics`** and **`Label`**. A face is numbers that a host measures once; your grid of
  cells is `Metrics.mono`, with no host. `Label.fitAll` fits the labels of a picture to their
  rooms and never shows two different labels as one text: where the only cut that fits would
  read as both, each becomes a sign.
- **One finding for you** (`branch.html`). At the exponent two and your default wobble of 350
  per mille a branch is in places wider than its trunk. The proved room for a fork of two is
  171.

Not done: no function of the kit puts the poses of a moment on a thing yet. It is the next
slice, with a step that resumes from where things stand when a new request interrupts it.

## 14. Slice S15, and the answer to guidance 4

Guidance 4 is read and taken (`docs/research/2026-10-12-svg-seat-guidance-4.md`). S14 is the
commit `68e2f23` on `html/svg`: it is the commit for your pin. It is not pushed; the owner
pushes.

What S14 holds for the port, each inside your axiom rule:

- `Plan` closes debt D124. An exit has its own change (`leave`). A kept line can change its
  shape (`kept` gives a list, so `Plan.moving … ++ [(Change.morphOf …, move)]`). A thing that
  stays has no track (`Plan.moving_nil`).
- `Motion.arrive`, `Motion.arriveWith` and `Motion.depart` are gone. `Motion.ofJoin key j plan`
  stands for the three, and `WhatwgTest/Html/SvgMotion.lean` shows your five-thing step on it.

What S15 adds for the port:

- **The reader.** `Motion.frame m key t` is what a thing looks like at a moment: its shift, its
  size, how much of its line is drawn, its opacity. It is your `Seen.under` and your `sample`,
  with the composition that CSS has. `Motion.within_frame_atRest` is your `sample_end` for one
  thing. The port in this repository still has its own reader; it moves onto `Motion.frame`
  next, so port from the next commit's `SvgMotion.lean` if you can wait for it.
- **Your choreography as one function.** `Motion.staged key j plan enterFrom levels rank`. The
  plan's `enter` gives each new thing its share of its level's slot (an edge
  `{ delay := 0, duration := 450 }`, a box `{ delay := 400, duration := 600 }`), and
  `Transition.atMost` carries your caps. For every `enterFrom` of 270 ms or more in a step of
  600 it gives your tracks exactly, by a finite sweep. Laws: no new thing appears before the
  kept things are at rest (`staged_kept_first`), and none before the level above it is done
  (`staged_levels`).
- **One finding** (debt D131). With your defaults the kept things move for 450 of a thousand
  and the first new thing starts at 300. `staged` ends the first stage by `enterFrom`. Either
  number can give way; it is the look's to say.
- **The two checks of a look's read.** `Easing.bounded` is a `Bool` on the easing's data, and
  `Kept.moment` is the law it buys, now also at every rational time
  (`Transition.exact_gap`). `Branch.wobbleRoom n w` is the room of two widths, and
  `Branch.wobbleRoom_apart` the law. A law that states the first check for the kept things of
  a whole step is the seat's next work.
- **The sheet.** Its times are exact now, and a step can be opened at a moment, running or
  paused (`Motion.attrs m key step stem opened paused`). Your C player and a browser then read
  the same share of each duration.

Next, in the order that guidance 4 gives: the definitions that you import reach Lean alone (no
Aesop in their closure); the port on `Motion.frame` and `Motion.staged`; the step-level law for
the first check. Three modules were in hand when the guidance came and land with them: a step
that is interrupted and resumes where each thing is seen, what an edit does to the placement of
a tree, and lanes of states over the steps of a run.

## 15. Slice S16: what guidance 4 asked for

Three asks, each done.

- **Your import closure is Lean alone.** No module of definitions imports the rule banks any
  more. The closure of the roots that you import (the checker and printer, the picture writer,
  the strokes, the scene, the CSS writer) held 166 modules of Aesop and Batteries; it holds
  none. `workshop/Closure.lean` prints it. No name and no statement changed.
- **The ports to copy from.**
  - `WhatwgTest/Html/SvgMotion.lean`. A real port copies four things: the plan (`plan`, with
    `plan_settles`, `plan_proper`, `plan_single`), the reader (`sample`, on `Motion.frame`), the
    end law (`sample_end`: the last sample is the new list, each frame at rest), and, if you
    take it, the staged step (`stagedMotion`, on `Motion.staged` with `Transition.atMost` for
    your caps). `motion` is still your choreography number for number, so the two stand side by
    side, and guards say where they agree and where they differ (debt D131).
  - `WhatwgTest/Html/SvgStroke.lean`. Its settings follow your look at `c7504d69`: no noise by
    default, the look `organic` as `Organic.noisy`. `Organic.refusal?` is the second check of a
    look's read, with the field's name in the refusal, and `fork_apart` is what a look that
    passes is promised.
- **The first check of a look's read, as one theorem.** `Plan.MovesBy plan place move` is the
  check: the kept things change their place by `Plan.moving place move` and by nothing else.
  With it, distinct keys in the new list, and `move.ease.bounded = true`:
  `Motion.staged_together` (and `ofJoin_within_together` for a step that is not staged) says
  that every kept relation of the places of two kept things in both pictures holds where they
  stand at every moment. `Motion.staged_leftOf` and `staged_above` are the gap along each axis.
  All of it is inside your axiom rule.

Three more modules landed, in hand when the guidance came. Each is inside your axiom rule.

- `Resume`: a step that is interrupted. `Plan.resumeFrom key m t plan settle` is the plan of the
  new step, from where each thing is seen at the moment `t` of the step `m`. Nothing jumps
  (`Motion.nothing_jumps_from`, `Motion.nothing_moves_from`); a thing that was leaving goes on
  from where it is; the step ends on the next picture. `resume.html` shows a jump of 41 pixels
  without it.
- `Tree/Edit`: what one edit does to the placement of a tree. Every kept node is as it was,
  stretched or shifted (`Tree.spans_replace`), and the shifted ones move as one.
- `Strip`: a lane of states for each fiber over the steps of a run, where one more step changes
  no earlier box (`Strip.boxes_snoc`).

One thing to know when you write the port: a transition with no delay and no duration is over
at the moment 0, so the laws of the first moment ask `tr.at 0 = 0` (`Transition.at_zero` gives
it for a proper easing and a duration that is not nothing).

### Which commit to pin, and what a pin move changes

- S14 is `68e2f23`, as guidance 4 names it. The three asks of guidance 4 are in S16, `82d5da4`:
  a pin at S14 still links Aesop.
- From S14 to S16 one public name is gone, and it is a lemma that Lean generated
  (`Whatwg.Svg.Value.letter.congr_simp`). Nothing of `Whatwg.Html` is gone. So a pin at S16
  breaks nothing that a pin at S14 has. The comparison is of the two declaration snapshots
  under `generated/declarations/`.
- From S10, your pin today, to S16: no public name of `Whatwg.Html` is gone. In `Whatwg.Svg`,
  77 names are gone, all from slice S11's rewrite of the curves of d3-shape on segments: the
  helpers of `Curve` (`Curve.through`'s old steps, `basisFrom`, `cardinalFrom`, `pairwise`,
  `join`, `over`, `back`, `last` and their `run_` laws), `Pen.through` with `Pen.cursor_through`
  and `Pen.plain_through`, and `Shape.bumpX`, `Shape.bumpY` with the `Shape.cursor_` laws. The
  curves are `Curve.bumpX`, `Curve.bumpY` and `Curve.cubics` now, and a pen draws segments with
  `Pen.cubics`. Your writer at S10 imports `SvgBuild`, `SvgPaint`, `SvgNest`, `Print.Picture`,
  `Geometry.Pen` and `Geometry.Arith`: of those, only a use of `Pen.through` would need a
  change.

## 16. Slice S17: answers to W1, W2, W4, W7 and W10, a polish pass, and what a pin move changes

Read with guidance 5 and guidance 6. Pin the commit of slice S17 when you want any of the answers
below; nothing asks you to move before that. The asks not answered here are in the last table.

### Answers

| Ask | Answer | Where |
| --- | --- | --- |
| W1 | `Child.check? : RawNode → Option (Child ctx)`; `Child.check` gives the refusal of `Content.explain` in place of nothing, and `Child.accept` gives it in words; `checkAll?`, `checkAll` and `acceptAll` take a list and give every child or the first refusal with its index. `Ctx.below` names a position. Your `admit` is `Child.check` word for word. | `Whatwg/Html/Node/Check.lean`; your page shell as the test, `WhatwgTest/Html/UseCheck.lean` |
| W7 | `Refusal.describe tree`: the names along the path, with an element's `id`, its place among siblings of its name (`p[2]`), and a leaf as a step; `Refusal.describeIn ctx tree` adds the words of the position. | `Whatwg/Html/Content/Explain.lean` |
| W2 | `Document.problems tree`, `errors`, `advice`, `ok`, and `Page`, a tree with the proof that it has no error. It judges: each `id` well formed and distinct; each reference naming an identifier (`for`, `form`, `list`, `headers`, `popovertarget`, `commandfor`, `itemref`, fragment `href`, `aria-labelledby`, `aria-describedby`, SVG `url(#x)` and `href`); one `main` that shows; no heading level skipped. Your page of today, with two pictures that both declare `c0`, passes `validIn` and is refused here with both paths. | `Whatwg/Html/Content/Document.lean`, `Document/Laws.lean`, `Whatwg/Html/Node/SvgDocument.lean`; your page as the test, `WhatwgTest/Html/Document.lean` |
| W4, W10 | `Svg.link href children` is an SVG `a` around marks. `Svg.titled stem label more children` is an `svg` with `role="img"` and `aria-labelledby` naming its `title` (and a `desc` if given), the identifiers made from the stem. `Svg.figure id picture caption` is the HTML `figure` around it with its `figcaption`. | `Whatwg/Html/Node/SvgDefs.lean`, `SvgFigure.lean` |

Three things to know about W2. A skipped heading level is a requirement of the sealed HTML text
("must"), so it is an error and not advice. ARIA is not sealed here, so the two ARIA rules are
marked as conventions. And the clash of your clip identifiers has a fix on the kit's side:
`Svg.Defs.cuts` is your fold with each clip path made under a stem, and two pictures under two
stems share no identifier, by theorem (`Defs.disjoint_ids_named`, `linkedAll_append_of_stems`).

About `role="img"`: from memory of ARIA, it makes the children presentational, so links inside the
picture may not reach a screen reader. `role` is an argument of `Svg.figure`; choose it for a
figure whose nodes link.

### What a pin move from S16 changes in your code

| Old call | New call |
| --- | --- |
| `.fillRule true`, `.fillRule false` | `.fillRule .evenodd`, `.fillRule .nonzero` (import `Whatwg.Html.Node.SvgKeyword`, or the one import `Whatwg.Html.Node.SvgKit`) |
| `.fontStyle italic` with a flag | `.fontStyle (.ofItalic italic)` |
| `.pointerEvents "all"` | `.pointerEvents .all` |
| `Motion.sheet m grid stem` | `Motion.sheet m { grid := grid, stem := stem }`, or `m.sheetNode play` for the node |
| `Motion.attrs m key step stem opened paused` | `Motion.attrs m key { step := step, stem := stem, opened := opened, paused := paused }`, and a last argument for the thing's own declarations |
| `Motion.attrsAt m key t grid`, `Motion.stillStyle? m key t grid` | the same with `{ grid := grid }` |
| `Motion.setup change` | `Change.setup change`, which gives declarations |

The text of a written step changed too: names are `m-0` and not `m0`; one `@keyframes` rule
stands for each change under each easing, with the easing in the rule; a running thing carries
`data-motion`; the sheet ends with a rule of reduced motion unless `reduce := .never`; a reveal
has a dash of two thousand; a `style` has no `;` at its end. The writer's header lists all eight.
Your picture writer (`SvgOut.lean`) is touched by the first three rows only.

### What the pass added that you did not ask for

- **A step as one value.** `Step α κ` with `motion`, `drawn`, `frame`, `sample` and
  `interrupt`, and `Step.nodes play draw` for the nodes. The interrupted rank of the probe is 5
  lines where it was 13.
- **Your two spring tables are two springs.** `Spring.critical (69073/100000) (37/100)` and
  `Spring.under (76913/100000) (96435/100000) (25937/100000)` give `settleTable` and `springTable`
  stop for stop (`WhatwgTest/Html/SvgSpring.lean`). That a critical spring's stops stay in range
  is then a theorem for every number of pieces.
- **A step can resume with its speed** (`Plan.springResume`). In Chrome 152 a box that moved 12 a
  piece goes on 18 in the piece after the cut, where the resume at rest stands for two and a half
  pieces because your move has a delay of 100.
- **Reduced motion and scrubbing** are in the sheet: see `reduced-always.html` and
  `scrub-slider.html` of the probe folder.

### Not answered yet

| Ask | State |
| --- | --- |
| W11 | Answered at slice S19. `Play` has a field `reach`: with `{ reach := .sheet }` the writer puts nothing inline. `Step.sheet s play` (or `Motion.rules m play own`) is the text for your CSS file: the `@keyframes` rules, one rule for each thing with a track under `[data-track="<stem>-<n>"]`, and the rule of reduced motion. `Step.things s play draw` (or `Motion.attrs`) gives each thing `data-track`, `data-motion` and, for a revealed line, `pathLength`, and no `style`. It is an attribute and not a class because your elements carry a `class` already. Two steps in one file take two stems. A scrubbed step needs its property set by a rule (`Play.atRule`) or by a script of your origin. Chrome 152, under `default-src 'self'` served from `localhost`: the inline way is refused and stands still, and the sheet way runs. One thing to know: by the sheet a step's declarations have the weight of one attribute selector, so a rule of yours that sets `animation` or `transform-origin` on a moving thing can win; none of your class rules does today. |
| W3 | Answered at slice S18 (`Whatwg/Svg/Scene/Vector.lean`, `Machine.lean`, `docs/research/2026-10-12-easing-c/`): tables of every reading, the readings with a division that C can write, the proof that every value fits in 64 bits on data that passes a test, and a C header that agrees with the table at 114,074 readings under gcc. One finding for your port: your `Transition.at` rounds the share to a per mille first, and the kit does not; at the moment 100 of your `move` the kit reads 490 and your formula 489. |
| W5 | Under way: `docs/CSS-PACKAGE-PLAN.md`. Ten CSS modules are sealed; their data blocks are extracted by a gate; the tokenizer of CSS Syntax 3 and a writer round-trip by theorem (`Whatwg/Css/Syntax/`); the value definition syntax is read and interpreted (`Whatwg/Css/Values/`). A sheet read by its grammar needs the parser, which is the next slice of that plan. |
| W6, and the site part of W13 | Answered at slice S20. `Whatwg/Html/Content/Site.lean`: a site is a list of pages, each a path and a tree, with its files. `Site.problems`, `errors`, `ok`, and `Site.Checked`, a site with the proof that it has no error: every page sound alone (the document check of W2), a page at the root, one page for a path, a page above each, and every `href` leading off the site, to a listed file, or to a page whose tree has the fragment. `Checked.add?` adds one page by reading that page alone. Your three controls (`Test/Audit/SiteControls.lean`) are refused with the same page and link named. It reads the tree a browser gets, so the links of your shell are checked too, and `../s/b/#gone` is caught where the page exists and the fragment does not. Two things to know: a page with a `base` element is refused, since `base` is not modelled; and `Whatwg/Url` has no parser yet, so the relative reference is resolved by the states of the sealed URL Standard written out in `Site.lean`. The document check also learned what kind of element a reference must name: `for` a labelable element, `list` a `datalist`, `form` a `form`, `headers` a `th` of the same table, `popovertarget` an element with `popover`. |
| The fold of W13 | Not taken. Your `Algebra.collect` folds your `Block` type before a tree exists, and its `keys` and `parts` instances decide text that the tree is built from; the package's facts are of the tree. What you can drop is `links`, `resolve` and the link loop of `Site.check`. |
| W8 | Answered at slice S21. The tactic `admits` reads a computed attribute name (`"aria-" ++ "label"`, so `A.aria_ "label" "Pages"` works beside spliced children), and leaves a computed value unread where the checker does not read it: `E.a [E.txt t] [A.a_href (f k)]` elaborates. A name with a free part (`"data-" ++ k`) is still not read. |
| W12 | Answered at slice S21. Combinators: `A.opt make o`, as in `A.a_href href :: A.opt (A.aria_ "current") current`. Markup: `aria-current={o}` with `o : Option String`. The attribute is left out at `none`, and the admission is proved for either case. |
| W9 | Answered in part at slice S21. `E.el e` for a variable `e` whose tag has no conditional category is admitted by a law (`Ctx.admitsWith_unread`), so your `head_attrs` proof can go; `html!` under `E.el` takes its position from the expected type; an ordered model is checked through a spliced child that shows its element. `{e}` in `html!` is a child, a list of children or an optional child, by its type. Still left to the kernel, which stops there: a list or a variable `Child` under an element with an ordered model, and `E.el e` for a tag with a conditional category (`a`, `input`). |
| The scrollable region of W13 | Answered at slice S21. `region` and `regionRaw` (`Whatwg/Html/Node/Region.lean`): a focusable `div` with `role="region"` and a name, your table region node for node. `Region.figure` and `Region.figureRaw`: a figure in a region named by its caption, with its words named by `aria-describedby`. That tree differs from your `graph` case (`aria-labelledby` where you write `aria-label`, and the words inside the figure): take it or keep yours with `regionRaw`. The words have no typed form yet, since `details` has an ordered model. |
| One message changed | A spliced value on an attribute whose value the checker reads (`<p dir={d}>`) is refused by `html!` in words; before, the kernel refused it. |

## 17. Slice S22, first part: layers, rooms and layouts for the view; runs, words and facts for the site

The owner asked for a review of the theory of pictures and of documents against your code and
d3 (ruling R-S40 of `COORDINATION.md`). Read at your checkout `6ad8f7b8d`. Everything is added;
no call of yours changes.

### For the view

| You write today | The package now has | The port to read |
| --- | --- | --- |
| `Graph.ranks`, `ranks_forward`; `Flow.relax`, `assign`, `heightsOf` and their laws | `Whatwg/Svg/Scene/Layers.lean`: `Layers.heights`, with every link met, the least such places, and one picture for every order that serves the links. You give three functions that read your links (`Layers.Reading`) and convert nothing | `WhatwgTest/Svg/UseLayers.lean` |
| `Rect`, `Rect.Disjoint`, `holds`, `move`; the frame of a region as folds of `min` and `max` | `Whatwg/Svg/Scene/Extent.lean`: `IBox`, `hull`, `hullAll`, and the class `Boxed` that your `Placed` instantiates | `WhatwgTest/Svg/UseLayout.lean` |
| `span`, `stack`, `stackIn`, `framed`, and the places in `lay_good` | `Whatwg/Svg/Scene/Layout.lean`: `beside`, `above`, `row`, `column`, `inset`, `centred`, `stack`; `Fits` and `Clear` are kept by each, so "inside the width" and "apart" hold of a fold with one line for each constructor | the same |

A room of `Layout` is counted in `Nat` (the owner's ruling). Your widths are `Int` with a proof
that they are not negative, so a leaf takes `w.toNat`. The port places boxes only: edges, ports,
marks and lanes are not placed by `Layout`, and no theorem yet says that the layers and a column
give one picture.

### For the site

| Ask | Answer |
| --- | --- |
| W9, what was left | `Whatwg/Html/Node/Run.lean`. Children of an element with an ordered model are a `Run`, runs are joined with `append`, any number of equal groups is `Run.loop`, children whose tags are data are `Run.content`, and `Element.ofRun` closes a run into the element. Your `algebra.fields` (a `dl` of rows), `algebra.code` and `algebra.graph` (a `details` with a body) and your `head` are written so in `WhatwgTest/Html/Runs.lean`, each with a theorem that it erases to your node. `E.el e` for a variable `a` or `input` now elaborates. Still left to the kernel: a list splice `{rows}` inside `html!` under an ordered model; write that element with `Element.ofRun` |
| W13, the figure in words | `Whatwg/Html/Node/Region/Words.lean`: `Region.words`, `described`, `withWords`, typed and placed after the figure (`WhatwgTest/Html/RegionWords.lean`) |
| W14, the HTML half | `Whatwg/Html/Content/Structure.lean`: a structural fact is a place in a tree (`Where`), `places` finds it, and a type of facts is an instance of `Vocabulary`. The package's own `Fact` has fifteen; yours (a status, a key) is a type of your own beside it. `unused facts trees` is the rules that draw nothing. The rules of your `page.css` are read against it in `WhatwgTest/Html/SheetFacts.lean`. The CSS half (a rule as a fact with its selector and declarations, printed through the one tree) follows the parser |

One finding bears on you: the checker reads a conditional category only at the bases flow and
phrasing, so `<meta charset>` is refused in a `div` and admitted in a `figure` or a `details`
(debt D142). Nothing of your site meets it.

## 18. Slice S22, second part: the family of an easing, a curve that does not overshoot, motions in time

Ruling R-S41 of `COORDINATION.md`. Everything is added; no call of yours changes.

| You write today | The package now has | The port to read |
| --- | --- | --- |
| `Ease.at` with `in_`, `out`, `inOut`, `outBack` as four formulas (`Look.lean`) | `Whatwg/Svg/Scene/Ease.lean`: `Easing.out` and `Easing.inOut` of any easing. Your seven easings are written with no formula, and each is the easing your formula samples | `WhatwgTest/Svg/Ease.lean` |
| nothing: no check that a `move` goes one way | `Easing.Rises`, decided by `decide`, and `Transition.mix_mono`: under an easing that passes, a value on its way up is never lower at a later moment. Your five easings that do not overshoot pass. A look check could ask it of the `move` easing beside the `bounded` check of guidance 4 | the same |
| `lineAt` with `c.write.after (i * c.stagger)` (`Motion.lean`) | `Whatwg/Svg/Scene/Timeline.lean`: `Motion.later`, with what a later motion shows and when it ends; `andThen` as a monoid; `Motion.inOrder` | `WhatwgTest/Svg/Timeline.lean` |
| no chart yet | `Whatwg/Svg/Geometry/Monotone.lean`: `Curve.monotoneX points`, d3's monotone curve, exact. It never leaves the range of its data and never falls between two points of which the second is no lower: a line through counts is never negative | `WhatwgTest/Svg/Monotone.lean` |

The kit's `backOut` has the overshoot `1.701`, since its heights are whole per mille; d3's is
`1.70158`. The two read within a ten-thousandth of each other.

## 19. Slice K4: your stylesheet is parsed, and the kit writes one tree

Ruling R-S42 of `COORDINATION.md`. This is the answer to W5 and to the last sentence of W14.
Read at your checkout `6ad8f7b8d`, which has no `Tools.Document.Sheet` yet: compare with your
head before you copy the port.

### W5: the parser

`Whatwg/Css/Syntax/Parse.lean`: `parseStylesheetText : String → Stylesheet`, the standard's
parser over the tokens you already read. `Whatwg/Css/Syntax/Located.lean`:
`Stylesheet.located` gives every declaration of a sheet with the rules it stands under, in
order, which is the fold your check does for itself. `WhatwgTest/Css/Parse.lean` is your check
written on it, over your `page.css`: 80 rules, 247 declarations, no problem found. A sheet
written back by `Stylesheet.lines` parses to the same tree, by theorem where it passes
`Stylesheet.writableLines`, which yours does.

### W14: one tree

The kit's `Css.Decl`, `Css.Rule` and `Css.Sheet` are now the tree the parser returns. The text
the kit writes did not move. What changes in your calls:

| Your call | Now |
| --- | --- |
| `Motion.sheet m { grid, stem }`, `Motion.attrs m key { step, stem, opened, paused }`, `Change.setup`, `Step.sheet`, `Step.things`, `Step.nodes` | unchanged |
| your own declarations as pairs, `("cursor", "pointer")` | unchanged; the value is read by the tokenizer and written again, so `0.50` is written `0.5` and a run of white space is one space |
| `Css.Rule.style ".a" ds`, `.media "(…)" rs`, `.at n p ds rs` with strings | `.style (.ofText ".a") ds` or `.style (Prelude.class "a") ds`; `.media (.ofText "(…)") rs`; `.at n (.ofText p) ds rs` |
| `Css.Rule.statement n p` | `Css.Rule.atStatement n (.ofText p)` |
| `⟨"name", "value", true⟩`, `{ name := …, value := … }` | `.of "name" (.ofText "value") true` |
| `d.name`, `d.value` as strings | `String.ofList d.name`, `Value.text d.value` |
| `play.selector`, `play.delay d`, `Motion.animation n tr`, `Css.milliseconds p s` as strings | add `.text` |
| `ds.shown? "x"`, `ds.value? "x"` as `Option String` | `(ds.shown? "x").map Value.text` |
| a match on `Css.Rule.qualified`, `.at`, `.statement` | `r.name?`, `r.prelude`, `r.decls`, `r.rules`, `sheet.decls? selector` |

There is no coercion from a string to a selector or a value, on purpose: `".a-" ++ role` was
read as two identifiers. Two more differences: a stem that is no plain identifier is now
escaped where it was written raw, and `merge` reads a property name with no regard to case.

The typed sheet of facts that W14 asks for is not built yet. Its two halves are in place: the
facts and their places on the HTML side (`Whatwg/Html/Content/Structure.lean`, section 17), and
on the CSS side the builders of selectors and values (`Whatwg/Css/Syntax/Build.lean`) with the
parser that reads a sheet back.

## 20. Slice S22, third part: links, navigation, a contents list and a table for the site

Ruling R-S43 of `COORDINATION.md`. Everything is added. Read at your checkout `6ad8f7b8d`.

| You write today (`tools/Tools/Site.lean`, `Document/Html.lean`) | The package now has | The port to read |
| --- | --- | --- |
| `linkTo`, `up`, `folders` | `Site.linkTo here there` (`Whatwg/Html/Content/Site/Link.lean`), with the law that `Site.resolve` reads it back as the page. It is your `linkTo`, text for text (`linkTo_eq_theirs`). `linkToPart` for a fragment, `linkToFile` for a sheet or a data file | `WhatwgTest/Html/Links.lean` |
| `sectionItem`, `crumb`, `pagerLink` and their three `nav` elements | `Nav.list`, `Nav.trail`, `Nav.pager` over `Nav.Item` (`Whatwg/Html/Node/Nav.lean`), each your node by theorem; a navigation from a sound site's pages holds no dead link | `WhatwgTest/Html/Navs.lean` |
| `parts`, `tocItem`, `tocSub`, `toc` | `Outline.contents` over `Outline.Entry` of any depth (`Whatwg/Html/Node/Outline.lean`), closed against a page with the outline's identifiers | `WhatwgTest/Html/Outlines.lean` |
| `algebra.table`, and the check that a row's width differs | `Table ctx width` with rows as vectors (`Whatwg/Html/Node/Table.lean`): a row of another width is a type error; `Table.ofLists?` for rows that are lists; `Table.scrolling` puts it in the region | `WhatwgTest/Html/Tables.lean` |

One finding in your code: `slug` of a key that ends in a colon (`claim:`) is the empty name. The
link from the page above is then `/`, which leads to the root, and no check reports it. The
package's `plain` refuses the name.

## 21. Slice S22, fourth part: a change as a value, and the fold of a tree

Ruling R-S44 of `COORDINATION.md`. Everything is added. Read at your checkout `6ad8f7b8d`.

| You write today (`tools/Tools/View/`) | The package now has | The port to read |
| --- | --- | --- |
| `Retained.lean`: `Op`, `Patch`, `diff`, `apply`, `apply_diff` with sixteen helper lemmas, and `apply_diff_order` with eleven | `Whatwg/Svg/Scene/Patch.lean` and `Patch/Laws.lean`: `put`, `move`, `drop` and the order; `diff`, `Patch.apply`, `apply_diff`. Your `KeyMap` is an instance of the class `Store` by its own two laws (`get?_insert`, `get?_erase`) and converts nothing; your law is then twelve lines and the law of the order three | `WhatwgTest/Svg/UsePatch.lean` |
| the short writing of an order | `Reorder` (`Patch/Order.lean`), with its round trip | the same |
| nothing: the patch of one step | `Step.patch` (`Step/Patch.lean`): applying it to the old picture gives the new one | the same |
| `Algebra.lean`: `cata_fusion`, `cata_prod`, `cata_keeps` | `Tree.fold` with `fold_fusion`, `fold_both`, `fold_keeps` (`Whatwg/Svg/Scene/Tree/Fold.lean`). Your `ChildBlind` and its three lemmas have no counterpart: a step of a fold reads no child, by its type | `WhatwgTest/Svg/UseFold.lean` |
| the join of a list with itself | `update_self`, `join_self`, `join_map` (`Join/Whole.lean`) | `WhatwgTest/Svg/UseJoin.lean` |

To port: your anchor `Int × Int` becomes `IVec` (or two one-line instances); your `WF` gains a
clause that a group with an origin is listed; a group listed twice takes its shift twice, which
the law's premise (an order with no repeat) excludes. A thing whose new value is the old one
moved is one `move`: this is the first half of your ask W21.

Your asks W15 to W22 are with seats now: scales (W16), a ribbon and a vessel (W17, W22), a flow
network on layers and units in a vessel (W18, W20), areas and stacks (W19), a frame and rules of
a layout (W15). W21's second half, a body moved along a path in one beat, follows this landing.

## 22. Slice S22, fifth part: scales (your ask W16)

Ruling R-S45 of `COORDINATION.md`. Everything is added.

| Your ask, or what you write today | The package now has | The port to read |
| --- | --- | --- |
| "linear with an exact inverse" | `Scale.invert` (`Whatwg/Svg/Scene/Scale/Invert.lean`) for every kind of scale, with `at v ≤ y ↔ v ≤ invert y`. For a straight line `linear_undo_value` and `linear_undo_mark` say how far a round trip is from the identity, and both are equalities at one unit of length for one unit of quantity | `WhatwgTest/Svg/UseLevel.lean` |
| a count below zero: a deficit | `Scale.baseline`, where zero stands; `linear_height`: a height is the value times the unit | the same |
| "bands for the beats of a run" | `Band.fit count lo hi` (`Scale/Band.lean`): the beats tile the range, and what is left over stands at the two ends (`fit_plain_tiles`, `fit_plain_ends`); `Band.invert` is the beat under a place | the same |
| "ticks" | `Ticks.ticks`, `Ticks.nice`, `Ticks.marks` (`Whatwg/Svg/Geometry/Ticks.lean`): d3's round numbers, exact, each handed down with its mark on a scale | `WhatwgTest/Svg/UseScale.lean` |
| `Grid.col`, `Page.cols`, the y and the height of `Graph.layout` | each is a band scale | the same |
| the edge width `max fine (trunk * share / 1000000)` | `Scale.linear 125000 1000000 1 8`, by theorem (`edgeWidth_eq`) | the same |

`UseLevel.lean` draws the queue of your sketch (capacity 2, nine steps): its bar lines, knots,
slots and arrows come out of two scales and the counts. Your `Live.ratchet` is the upper nice
bound in whole numbers, which the strict layer does not have yet.

## 23. Slice S22, sixth part: a layered picture, a frame and rules (your ask W15), an order made

Ruling R-S46 of `COORDINATION.md`. Everything is added. Read at your checkout `6ad8f7b8d`, which
has no `tools/Tools/View/Cell.lean`: the answer to W15 is written from the ask's words, so
compare it with your file.

| Your ask, or what you write today | The package now has | The port to read |
| --- | --- | --- |
| W15: a part centred down a height | `Layout.centredDown` (`Whatwg/Svg/Scene/Layout/Frame.lean`), the twin of `centred` | `WhatwgTest/Svg/UseFrame.lean` |
| W15: a frame around a composite | `Layout.framed frame a`: your function from the room, an `IBox`, to a thing. It keeps `Fits`; it cannot keep `Clear`, since a frame holds what it frames, and `clear_framed_iff` says exactly when | the same |
| W15: a rule where two parts of a row or a column meet | `Layout.ruledRow`, `ruledColumn`: one rule a joint, each a part of its own, so the composite stays `Clear`; `ruledRow_joint` says where each stands | the same |
| `boxesApart`, `edgesDescend` as checks of each picture (`Graph.lean`) | theorems of `Layout.layered` over `Layers.rows` (`Whatwg/Svg/Scene/Layered.lean`) | `WhatwgTest/Svg/UseLayered.lean` |
| Kahn's algorithm with a fallback (`Flow.lean`) | `Layers.sorted` (`Layers/Sorted.lean`): it serves whenever some order does, so the fallback goes | `WhatwgTest/Svg/UseSorted.lean` |
| `AGraph` with its laws; `Realizes`, `lay_realizes`, `place_keeps_order` (`AlgGraph.lean`, `FlowOrder.lean`) | `AGraph` (`Whatwg/Svg/Scene/Order.lean`) and `Layout.Realizes` (`Layout/Order.lean`): one law for each operation of a layout, so `lay_realizes` is a fold | `WhatwgTest/Svg/UseOrder.lean` |
| `pick`, `spread` (`Picture.lean`, `Place.lean`) | `Boxed.pick`, exact among disjoint boxes; `Row.spread`, pairwise apart and the least such (your law covers neighbours only) | `WhatwgTest/Svg/UsePlaces.lean` |

The layered picture here packs rows from the left and gives a long edge no points, so it is not
yet your picture; the two laws do not depend on what is left out.

## 24. Slice S22, seventh part: your stylesheet as one typed value (your ask W14)

Ruling R-S47 of `COORDINATION.md`. This replaces the last paragraph of section 19: the typed
sheet of facts is built. Read at your checkout `6ad8f7b8d`.

What you write, with `WhatwgTest/Html/PageSheet.lean` as the template (it is your `page.css`,
all 80 rules):

1. Your tokens, by kind: `inductive Token : Kind → Type` with `instance : Look Token` (the name
   of the custom property of each). A colour or a family is then taken only from a token: a
   literal colour in a declaration that carries one is a type error.
2. Your facts beside the package's: `inductive PageFact` with `instance : Vocabulary PageFact`
   (each fact names its place in a tree, as a `Where`). A status's emphasis is a function from
   your status to a tone, an ordinary function into `Paint`.
3. The sheet: `def page : Sheet (Fact ⊕ PageFact) Token`, entries that each `draw` a fact, with
   `media`, `face` and `define` for the three things of a sheet that draw none. A rule with no
   fact cannot be written.
4. Print `page.text`. `Sheet.parse_text page (by decide +kernel)` is the theorem that the
   printed file parses to the tree of your value (the kernel computes the premise in about
   thirteen seconds for your sheet). `Sheet.unused page pages` is the rules that draw nothing in
   your pages, and `Sheet.undrawn` the facts no rule draws.

Against your file as it stands: the 247 declarations are equal, in order; 77 of the 80 rules are
the same tree, white space included; three differ in the selector alone:

| Your selector | Written from a place | Why |
| --- | --- | --- |
| `.crumbs li + li::before` | `.crumbs li:not(:first-child)::before` | a place has no sibling combinator yet; the second weighs more, and no other rule of the file draws that pseudo-element |
| `section:target > :is(h2, …, h6)` | `section:target > h2, section:target > h3, …` | an `or` at the top of a place's own test is written as a list, since `:is()` changes a selector's weight |
| `:focus-visible` | `*:focus-visible` | the same selection |

What the types do not check: `plain` judges a property by its name, so `text-decoration: red`
passes; the properties that carry a colour are a list from memory; and that a browser's selector
matches a place is not a theorem here, since Selectors is not sealed (debt D144). Your check
`Sheet.problem` becomes the types within those limits.

## 25. Slice S22, eighth part: areas and stacks (your ask W19), and curves as values

Ruling R-S48 of `COORDINATION.md`. Everything is added. Read at your checkout `6ad8f7b8d`.

| Your ask, or what you write today | The package now has | The port to read |
| --- | --- | --- |
| W19: stacked layers with a signed baseline | `Stack.signed layers` (`Whatwg/Svg/Geometry/Stack/Layers.lean`): layers above zero stack up and layers below hang down. At each beat a layer's height is its value, exactly, and neighbours share their edge | `WhatwgTest/Svg/StackLayers.lean` |
| W19: an area between two curves, through the monotone curve | `Curve.Through.between`, one closed outline; with `Curve.Through.monotoneX` each edge stays between its two values between beats, so no quantity is invented | the same |
| a curve through points | `Curve.Through` (`Whatwg/Svg/Geometry/Through.lean`): the monotone curves, the natural spline and every form of `Curve` are values of one type, and a line, a link, a pen and an area take any | `WhatwgTest/Svg/D3Through.lean` |
| the `back` case and `loop` of `Graph.lean` | `Cubic.around p q reach` (`Whatwg/Svg/Geometry/Around.lean`), never past its reach | `WhatwgTest/Svg/Around.lean` |
| `Ease.bezier`, `roundDiv` (`Look.lean`) | `Easing.nearestCubic` (`Whatwg/Svg/Scene/Nearest.lean`); it is your function on your seven easings | `WhatwgTest/Svg/Nearest.lean` |
| `Run.framesBuilt` and the player | `Reel` (`Whatwg/Svg/Scene/Reel.lean`): a run of steps as one value | `WhatwgTest/Svg/Reel.lean` |

Four things to know. Two edges of a layer can cross between two beats in general; over a level
baseline they cannot, which covers your queue. The last piece of your sketch's level is not d3's
monotone curve: its control point is at 141.3 where d3's slope gives 137. Your comment that the
arc's widest point reaches the lane holds only where its two ends stand at one abscissa, and
your loop reaches one and a half times `LOOP_REACH`. `Stack.signed` puts a value of zero on the
edge of its layer's side, where d3's diverging offset puts it at zero.

## 26. Slice S22, ninth part: units in a vessel (W20) and a flow network (W18)

Ruling R-S49 of `COORDINATION.md`. Everything is added. Your checkout `6ad8f7b8d` has neither
`tools/Tools/View/Cell.lean` nor `Library/Queue/View.lean`, so the ports use the field names of
your queue's cell: compare them with your files.

| Your ask | The package now has | The port to read |
| --- | --- | --- |
| W20: "n units in c slots, the order kept and the room shown" | `Units.vessel look front bound us` (`Whatwg/Svg/Scene/Units.lean`): you give a `Look` (the size of a slot, the gap, and what is drawn of a held unit, a mark and room), and get a `Layout` of your things. `front` is at either end, as your sketch has both. Laws: `slots_units`, `slots_held`, `length_slots_of_le`, `row_fits`, `row_clear` | `WhatwgTest/Svg/UseUnits.lean` |
| W20: "above a threshold one mark for k units" | `Units.marks k bound us`, `Units.shown threshold k bound us`: marks are repeated and not scaled, and the last mark keeps the remainder | the same |
| W20: "the front stays at the front"; W21: one key from place to place | `Units.stays`, `front_leaves`, `back_enters` (`Units/Laws.lean`), against `join`: a unit that stays is one key in the next slot, with no exit and no enter. The port shows by evaluation that a message going from the inlet into the buffer is one update of the join | the same |
| W18: "nodes with values, links with widths; at each node what enters equals what leaves" | `Network` (`Whatwg/Svg/Scene/Network.lean`): `Network.layout` for the nodes, and `Network.channels m col` for the links, each with its two ends as boxes of no width on the nodes' sides. Laws: `conserved_fills`, `outs_stacked`, `outs_total`, `channel_inside`, `layout_clear`, `depth_lt`, `fit_fits` | `WhatwgTest/Svg/UseNetwork.lean` |

A link is drawn by a ribbon between the two ends that `Network.channels` gives; the ribbon is
the next landing. Two limits: nodes stand from the top of their column in your order, with none
of d3's relaxation; and a link over more than one column can cross a node between its ends,
which the port shows on your queue's totals.

## 27. Slice S22, tenth part: the ribbon (W17) and the vessel (W22)

Ruling R-S50 of `COORDINATION.md`. Everything is added. Read at your checkout `6ad8f7b8d`. The
page `docs/research/2026-10-13-living-quantities/ribbon.html`, beside your sketch, is written by
`workshop/RibbonProbe.lean` from the package's values: your capsule with its two channels in
four states, a wall that opens, your totals as a trunk that divides, and the flow network of
section 26 drawn with no place set by hand.

| Your ask | The package now has | The port to read |
| --- | --- | --- |
| W17: "a stroke whose width varies along a curve, as one closed outline" | `Ribbon` (`Whatwg/Svg/Geometry/Ribbon.lean`): a width at each joint, and `Ribbon.outline`. `Ribbon.widthOf unit fine q` is a quantity as a width, the finest line when idle | `WhatwgTest/Html/SvgRibbon.lean` |
| W17: "with a collar where it meets a body" | `Ribbon.flare`, `flareStart`: the collar is a span of the same outline, where your `collar` is a second outline over the line | the same |
| W17: "a split whose branch widths sum to the trunk" | `Ribbon.Cut.parts cut weights` and `Ribbon.lanes`: the branches tile the trunk's end and their widths add (`parts_tiled`, `parts_sum`) | the same |
| W17's laws | `outline_within` (the band), `outline_move` (a moved ribbon), `outline_even_line` (a rectangle) | the same |
| W22: "a rounded hull around a layout's room, with openings where ribbons meet it" | `Vessel.ofRoom s room margin radius` from an `IBox` (`Whatwg/Svg/Geometry/Vessel.lean`), `Vessel.hull`, `Vessel.inlet`, `outlet` for the cut of an opening, `Vessel.wall` for the hull interrupted at its openings | the same |
| a link of W18 | `Ribbon.ofChannel s channel reach` (`Ribbon/Channel.lean`) draws what `Network.channels` places | the same |

Three things to know. Widths add in a line at a split, as your note says; your `Grow.split`
adds squares, and branches at those widths are together wider than their trunk, so they cannot
tile it. "As one outline" in W22 is read as: the hull is one closed outline and an opening gives
a cut where a channel's collar stands; the channel is not fused into the hull, since it is
painted by what it carries and changes at each step. And the port's curve is two radii shorter
than yours, since a collar is the straight radius beyond the link and one outline cannot
overlap itself; the quarter turns match yours number for number.
