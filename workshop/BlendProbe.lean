import Whatwg.Svg.Geometry.Tube.Route
import Whatwg.Html.Node.SvgCasing
import Whatwg.Html.Node.SvgInspect
import Whatwg.Html.Print.Picture

/-! A probe of the joins, merges, bulges and edges of slice S24 (`docs/SVG-PACKAGE-PLAN.md`, section
5.17). Run it from the repository root after `lake build`:

    lake env lean workshop/BlendProbe.lean

It writes into `docs/research/2026-10-13-s24-probe/` one picture for each form at each of the widths
10, 14, 20 and 28, eight times larger than drawn, in the look of lean4-effect4's docs (a line of 2 round
a ground, every casing before every interior), with the inspection of `Whatwg/Html/Node/SvgInspect.lean`
over what is seen: each blend's curve with its curvature comb in blue, a small amber mark where a ball
meets a wall (the curvature jumps there), a large red one where two cubics meet with no common tangent;
a bulge's side between the pipe's edges; and a merge's whole outline. `index.html` shows them all. It also prints what
the blend and the coalescence cost, interpreted. No module imports this file, and no gate reads its
output. -/

open Whatwg.Html
open Whatwg.Svg.Value
open Whatwg.Svg.Value.Tube

def ink : Rgb := .ofNat 0x1b1b1b
def ground : Rgb := .ofNat 0xf4efe6
def pi : Rat := Angle.pi
def line : Rat := 2
def look : Svg.Casing := ⟨.rgb ink, .rgb ground, line⟩
def lens : Svg.Inspect := ⟨.rgb (.ofNat 0x2f6fd0), .rgb (.ofNat 0xd02020), .rgb (.ofNat 0xe09010), 1 / 16, 3 / 8, 8, 40⟩
def dir : String := "docs/research/2026-10-13-s24-probe"

/-- The interior of a body for the casing look. -/
def interior (t : Tube) : List Cubic := t.outline (t.width / 2 - line)

/-- A picture `w` by `h` from `(x₀, y₀)`, eight times larger: the cased union of the interiors, and an
overlay. -/
def picture (w h : Nat) (x₀ y₀ : Int) (interiors : List (List Cubic)) (overlay : List SvgNode) : SvgNode :=
  Svg.svg [.attr .width (.user (.ofNat (8 * w))), .attr .height (.user (.ofNat (8 * h))),
    .attr .viewBox ⟨.ofInt x₀, .ofInt y₀, .ofNat w, .ofNat h⟩]
    (Svg.box (.ofSize ⟨x₀, y₀⟩ w h) [.fill (.rgb ground)] :: Svg.cased look interiors ++ overlay)

/-- **The inspection of a join**: the comb of each notch's blend curve on the interiors, a small amber
mark where a ball meets a wall (its curvature jumps), and the marks of the curve's own joints. -/
def inspectJoin (ns : List Notch) (g2 : Bool := true) (share : Rat := 1) : List SvgNode :=
  let shown := ns.filter fun n => match n.fallbackOf with
    | some j => ((ns.getD j default).blend (share * (ns.getD j default).band) (share * (ns.getD j default).radius) line 2 9 g2).isNone
    | none => true
  shown.flatMap fun n =>
    match n.blend (share * n.band) (share * n.radius) line 2 9 g2 with
    | some b =>
      Svg.inspect lens b.curve (closed := false) ++
        match b.kind, b.curve.head?, b.curve.getLast? with
        | .ball, _, _ => [Svg.dot b.touch₁ (lens.mark / 2) [.fill lens.jump], Svg.dot b.touch₂ (lens.mark / 2) [.fill lens.jump]]
        | k, some first, some last =>
          -- the exact joint check where a curve meets a straight wall: the wall as a line along its tangent;
          -- an arc wall is drawn by cubics whose curvature is not the circle's, and is not checked
          let before := Cubic.line (first.p0 - (first.p1 - first.p0)) first.p0
          let after := Cubic.line last.p3 (last.p3 + (last.p3 - last.p2))
          let ends := (if k == .smin || (k == .hermite && first.p2 != first.p1) then [(first.p0, Cubic.joint before first)] else []) ++
            (if k == .smin then [(last.p3, Cubic.joint last after)] else [])
          ends.filterMap fun (p, j) => if j == .curvature then none else some (Svg.dot p lens.mark [.fill lens.kink])
        | _, _, _ => []
    | none => []

/-- A join's figure: its bodies' interiors and its webs, cased with the webs stroked only along their
curves, and its inspection. -/
def joinFigure (w h : Nat) (x₀ y₀ : Int) (bodies : List Tube) (ns : List Notch) (g2 : Bool := true) (share : Rat := 1) :
    SvgNode :=
  Svg.svg [.attr .width (.user (.ofNat (8 * w))), .attr .height (.user (.ofNat (8 * h))),
    .attr .viewBox ⟨.ofInt x₀, .ofInt y₀, .ofNat w, .ofNat h⟩]
    (Svg.box (.ofSize ⟨x₀, y₀⟩ w h) [.fill (.rgb ground)] ::
      Svg.casedWebs look (bodies.map interior) (Join.pairs ns line 2 9 share g2) ++ inspectJoin ns g2 share)

def save (name : String) (n : SvgNode) : IO Unit := IO.FS.writeFile s!"{dir}/{name}.svg" n.renderXmlUnchecked

/-- The widths of the proportion, each with the next narrower for a branch, and no branch narrower than
the proportion's least body, 10. -/
def widths : List (Rat × Rat × String) := [(10, 10, "10"), (14, 10, "14"), (20, 14, "20"), (28, 20, "28")]

/-! ## The fork of lean4-effect4's `parallel` glyph: three notches -/

def glyphBodies (w a : Rat) : List Tube :=
  [⟨⟨84, 48⟩, pi, w, [⟨33, 0⟩]⟩,
   ⟨⟨62569 / 1000, 48⟩, pi, a, [⟨24 * pi / 3, pi / 3⟩, ⟨24 * pi / 3, -(pi / 3)⟩, ⟨9, 0⟩]⟩,
   ⟨⟨62569 / 1000, 48⟩, pi, a, [⟨24 * pi / 3, -(pi / 3)⟩, ⟨24 * pi / 3, pi / 3⟩, ⟨9, 0⟩]⟩]

def glyphFork (w a : Rat) (g2 : Bool) : SvgNode :=
  match glyphBodies w a with
  | [trunk, b, c] => joinFigure 96 96 0 0 [trunk, b, c] (Join.fork trunk b c) g2
  | _ => picture 96 96 0 0 [] []

/-! ## The angled wye: a split at Murray's 75° -/

def angledSplit (w : Rat) : SvgNode :=
  let (trunk, b, c, ns) := split ⟨8, 48⟩ 0 w 36 (1 / 2) (stub := 2 * w) (armLen := 16)
  joinFigure 110 96 0 0 [trunk, b, c] ns

/-! ## A dock at 45°, a wye, an arrival -/

def dock45 (w a : Rat) : SvgNode :=
  let body := straight ⟨10, 60⟩ 0 w 110
  let branch : Tube := ⟨⟨60, 60⟩, -(pi / 4), a, [⟨50, 0⟩]⟩
  joinFigure 110 70 10 15 [body, branch] (Join.dock body branch (-1))

def wye (w : Rat) : SvgNode :=
  let a : Tube := ⟨⟨100, 30⟩, 0, w, [⟨20, 0⟩, ⟨55, 11 / 10⟩, ⟨55, -(11 / 10)⟩]⟩
  let b : Tube := ⟨⟨100, a.finish.y⟩, 0, w, [⟨180, 0⟩]⟩
  joinFigure 170 80 100 15 [a, b] (Join.wye b a (-1))

/-- An edge routed from a port above to a frame below, `w` wide, docked on the frame's side, the
frame's body 30 deep below it; its flare a `share` of the rule's. -/
def arrive (w : Rat) (share : Rat) : SvgNode :=
  let frameBody := straight ⟨0, 135⟩ 0 30 120
  let frameSide := straight ⟨0, 120⟩ 0 0 120
  match route ⟨⟨30, 10⟩, pi / 2⟩ ⟨⟨70, 120⟩, pi / 2⟩ w 24 (pi / 2) 10 with
  | some t => joinFigure 120 150 0 0 [frameBody, t] (Join.arrival frameSide t (-1)) (share := share)
  | none => picture 120 150 0 0 [] []

/-! ## Bulges -/

/-- A vessel from `w` to `top` and back on a straight pipe, its interior cased with the pipe's, and the
inspection of its upper side between the pipe's edges. -/
def vessel (w top : Rat) (p : Profile) : SvgNode :=
  let pipe := straight ⟨0, 40⟩ 0 w 160
  let s : Stretch := (⟨100, w, top, w, Stretch.rampFor w top⟩ : Stretch).inset line
  let outline := pipe.bulge 30 s p
  let side := outline.take (outline.length / 2 - 1)
  let edge := 40 - (w / 2 - line)
  let path := Cubic.line ⟨10, edge⟩ ⟨30, edge⟩ :: side ++ [Cubic.line ⟨130, edge⟩ ⟨150, edge⟩]
  picture 160 80 0 0 [interior pipe, outline] (Svg.inspect lens path (closed := false))

/-- A swell drawn as a bulb on a pipe `w` wide: a disc three wider than the pipe's half round a unit. -/
def bulb (w : Rat) : SvgNode :=
  let pipe := straight ⟨0, 40⟩ 0 w 120
  let (disc, ns) := Join.bulb pipe 60 (w / 2 + 3)
  joinFigure 120 80 0 0 [pipe, disc] ns

/-! ## Coalescence -/

/-- Two units of 10 merging in six steps of the neck, filled in ink as units are, with their inspection. -/
def merge : SvgNode :=
  let outlines := (Coalesce.film 5 6).zipIdx.map fun ((_, n, d), k) =>
    Coalesce.outline ⟨(20 + 30 * k : Nat), 20⟩ ⟨1, 0⟩ 5 d n
  Svg.svg [.attr .width (.user (.ofNat (8 * 210))), .attr .height (.user (.ofNat (8 * 40))),
    .attr .viewBox ⟨.ofInt 0, .ofInt 0, .ofNat 210, .ofNat 40⟩]
    (Svg.box (.ofSize ⟨0, 0⟩ 210 40) [.fill (.rgb ground)] :: Svg.loops outlines [.fill (.rgb ink)] ::
      outlines.flatMap (Svg.inspect { lens with comb := .rgb (.ofNat 0x6fa8ff), scale := 1 / 2 }))

/-! ## Writing -/

def figures : List (String × SvgNode) :=
  widths.flatMap fun (w, a, n) =>
    [(s!"fork-{n}", glyphFork w a true), (s!"fork-ball-{n}", glyphFork w a false),
     (s!"split-{n}", angledSplit w), (s!"dock-{n}", dock45 w a), (s!"wye-{n}", wye w),
     (s!"arrive-{n}", arrive a 1), (s!"arrive-half-{n}", arrive a (1 / 2)),
     (s!"vessel-{n}", vessel w (w + w * 2 / 5) .trapezoid),
     (s!"vessel-smoothstep-{n}", vessel w (w + w * 2 / 5) .smoothstep), (s!"bulb-{n}", bulb w)]

def page : String :=
  let row := fun (w : String) => String.join (["fork", "fork-ball", "split", "dock", "wye", "arrive", "arrive-half",
    "vessel", "vessel-smoothstep", "bulb"].map fun f => s!"<figure><img src=\"{f}-{w}.svg\" width=\"100%\"><figcaption>{f}, width {w}</figcaption></figure>\n")
  "<!doctype html><meta charset=\"utf-8\"><title>S24 probe</title>\n" ++
  "<style>body{background:#f4efe6;color:#1b1b1b;font:15px/1.5 Georgia,serif;margin:24px}figure{margin:0 0 28px}figcaption{font:12px ui-monospace,Menlo,monospace;color:#555}img{max-width:880px;border:1px solid #ddd}</style>\n" ++
  "<h1>Slice S24: joins, merges, bulges and edges, eight times their size</h1>\n" ++
  "<p>Every form of the slice in the casing look (a line of 2 round a ground), eight times its size. In blue, the curvature comb of what is seen: each blend's curve, a bulge's side between the pipe's edges, a merge's outline. A small amber mark where the curvature jumps (G1: a ball meeting a wall); a large red one where two cubics meet with no common tangent. A joint with no mark has one curvature (G2). The joint where a smooth minimum meets a straight wall is checked exactly (a red mark if it is not G2); a Hermite cubic is G2 against the circle of its arc wall, not against the cubic that draws it, and is checked at its straight end only. The fork is lean4-effect4's parallel glyph (at width 10 its arms are as wide as its trunk, so their outer walls leave it tangentially and need no blend); fork-ball is the same with every notch a rolling ball; split is the angled wye at Murray's 75°, G2 at its three crotches at the widths 20 and 28, with a ball where the room is short at 10 and 14; arrive-half has the arrival's flare at half the rule's. A notch more acute than about 73° is a round ball.</p>\n" ++
  "<h2>Coalescence: two units of 10 merge in six steps of the neck, at the moments (k/6)²</h2><figure><img src=\"merge.svg\" width=\"100%\"><figcaption>The area stays two discs' area at every moment. The pill's red marks are its two segments of no length, kept so that every moment has twelve commands.</figcaption></figure>\n" ++
  String.join (["10", "14", "20", "28"].map fun w => s!"<h2>Width {w}</h2>\n" ++ row w)

#eval do
  for (name, n) in figures do
    save name n
  save "merge" merge
  IO.FS.writeFile s!"{dir}/index.html" page

/-! ## What it costs -/

/-- A digest of cubics, so that evaluation is forced. -/
def digest (cs : List (List Cubic)) : Rat :=
  cs.foldl (fun acc l => l.foldl (fun a c => a + c.p1.x + c.p2.y + c.p3.x) acc) 0

def clock (name : String) (f : Unit → Rat) : IO Unit := do
  let t₀ ← IO.monoNanosNow
  IO.println s!"{name}: digest {(f ()).num % 1000}"
  let t₁ ← IO.monoNanosNow
  IO.println s!"  {(t₁ - t₀) / 1000000} ms"

def trunkF : Tube := ⟨⟨84, 48⟩, pi, 20, [⟨33, 0⟩]⟩
def armB : Tube := ⟨⟨62569 / 1000, 48⟩, pi, 14, [⟨24 * pi / 3, pi / 3⟩, ⟨24 * pi / 3, -(pi / 3)⟩, ⟨9, 0⟩]⟩
def armC : Tube := ⟨⟨62569 / 1000, 48⟩, pi, 14, [⟨24 * pi / 3, -(pi / 3)⟩, ⟨24 * pi / 3, pi / 3⟩, ⟨9, 0⟩]⟩
def body2 : Tube := straight ⟨20, 200⟩ 0 22 260
def branch2 : Tube := ⟨⟨130, 200⟩, -(pi / 4), 16, [⟨90, 0⟩]⟩

#eval clock "glyph fork, 21 moments x 5 notches" fun _ => digest <| (List.range 21).flatMap fun (i : Nat) =>
  Join.webs (Join.fork trunkF (armB.root.mix armB ((i : Rat) / 20)) (armC.root.mix armC ((i : Rat) / 20))) line
#eval clock "45-degree dock, 21 moments x 2 notches, the blend" fun _ => digest <| (List.range 21).flatMap fun (i : Nat) =>
  Join.webs (Join.dock body2 (branch2.root.mix branch2 ((i : Rat) / 20)) (-1)) line
#eval clock "45-degree dock, 21 moments x 2 sides, S23's dock" fun _ => digest <| (List.range 21).flatMap fun (i : Nat) =>
  let br := branch2.root.mix branch2 ((i : Rat) / 20)
  [dock br.start (Angle.dir 0) 11 (-1) br 8 1 [18, 16, 14, 12, 10, 8, 6, 4, 2] line,
   dock br.start (Angle.dir 0) 11 (-1) br 8 (-1) [18, 16, 14, 12, 10, 8, 6, 4, 2] line].filterMap (·.map (·.web))
#eval clock "coalescence, a film of 21 moments" fun _ => digest <| (Coalesce.film 5 20).map fun (_, n, d) =>
  Coalesce.outline ⟨0, 0⟩ ⟨1, 0⟩ 5 d n
#eval clock "one notch of the fork (the arms' crotch)" fun _ => digest <|
  Join.webs ((Join.fork trunkF armB armC).take 1) line
