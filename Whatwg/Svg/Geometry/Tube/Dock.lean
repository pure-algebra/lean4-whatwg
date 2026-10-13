import Whatwg.Svg.Geometry.Tube.Parting

/-!
# Whatwg.Svg.Geometry.Tube.Dock

Owner: where a branch leaves a body, a fillet that rounds the notch between them (slice S23 of
`docs/SVG-PACKAGE-PLAN.md`; ruling SV-122). The owner's words: "joins should be organic rounded
docks like tree branch widening or joints smooth with appropriate curves".

A branch that leaves a body meets the body's edge at a corner on each side. A **fillet** rounds a
corner: the circle of radius `R` that touches the body's edge and the branch's edge, outside both.
A branch whose two corners are rounded widens into what it leaves, as a tree's branch does. Two
bodies that meet so share one fill; two that must share nothing stand an air gap apart
(`Whatwg/Svg/Geometry/Tube/Parting.lean`).

**The construction.** d3-shape rounds the corners of an arc so (`cornerTangents` of `src/arc.js`,
d3-shape 3.2.0, ISC licence, Copyright 2010-2022 Mike Bostock): the centre of the corner's circle
stands `R` off a line and `R` off a circle, where the line moved by `R` meets the circle grown or
shrunk by `R`. Here the body is straight at the dock, so its edge is a line, and each piece of the
branch's edge is a line or an arc of a known centre, since the parallel of an arc is an arc
(`Whatwg/Svg/Geometry/Tube/Body.lean`). The fillet's centre stands on the body's edge moved `R`
out, and on the branch's edge piece moved `R` out: two lines meet at one point, and a line meets a
circle at two, of which the one whose touching point lies on the piece is taken
(`Tube.pieceFillet`). The branch's pieces are tried in order, from its start, and the first that
holds the touching point gives the fillet (`Tube.fillet`). Where the branch leaves no room for the
radius, a smaller one of the caller's list is tried (`Tube.dock`).

lean4-effect4's `crotch` (`tools/Tools/View/Tube/Outline.lean` at `fb74420d0`) finds a fillet by
sampling the branch every pixel up to a reach and halving a step. The kit finds its circle from the
pieces, with one square root where an arc is met, and need not find the same one: on lean4-effect4's
own guard the kit's crotch has the radius 8, in the notch, where a model of the sampled search
takes a circle of 10 near the end of its reach (the review of slice S23).

**The web** (`Tube.Fillet.web`): the closed region that fills the notch: from where the fillet
touches the body, `deep` into the body, by a straight chord to the root of the branch, by another to
`deep` into the branch beside where the fillet touches it, to that place, and round the fillet back.
lean4-effect4's web follows the branch's edge through thirteen points instead; the chords here
overlap both bodies where the branch does not turn sharply between its root and the fillet, so in
the look of lean4-effect4's docs, every casing drawn before every interior, the inner line of each
body is covered there and the joined bodies are outlined as one line.

**The inset** for that look: a dock whose bodies are narrower by `grow` on each side and whose
radius is wider by `grow` has its centre on the same line, `bodyHalf + R` off the body's centre line
(`fillet_centre_line`, which holds by construction). Its web is meant as the interior of the web, a
line of `grow` inside it; no law says that it is, since the inset can change which piece holds the
touching point. The battery evaluates the two centres equal on lean4-effect4's crotch.

The laws: the web is closed (`closed_web`); the fillet stands exactly `R` off the body's edge, and
it leaves the body's edge along the edge (`fillet_touches`, `web_tangent`); the centre of a dock
inset by `grow` stands as far off the body's centre line as the dock's.

What this module does not claim: that the fillet touches the branch's edge exactly where the edge
is an arc, since the meeting of a line and a circle takes a square root; that the web lies inside
the union of the two bodies and the notch; a dock on a body that bends at the dock.
-/

namespace Whatwg.Svg.Value

namespace Tube

/-- **A fillet**: its centre and radius, where it touches the body and the branch, the points a
little inside each body beside them, and the root of the branch. -/
structure Fillet where
  centre : Vec
  radius : Rat
  onBody : Vec
  onBranch : Vec
  inBody : Vec
  inBranch : Vec
  root : Vec
  deriving DecidableEq, Repr, Inhabited

/-- The handle of the cubic of an arc round `c` from `p` to `q`, in units of the quarter turn of
each radius: Riškus's `4/3 (√(2 q₁ q₂) - q₂) / (a × b)`, with `a` and `b` the two radii, `q₁ = a · a`
and `q₂ = q₁ + a · b`, the root rounded down at `places` places. -/
def arcHandle (c p q : Vec) (places : Nat := 9) : Rat :=
  let a := p - c
  let b := q - c
  4 * (sqrtDown (2 * a.dot a * (a.dot a + a.dot b)) places - (a.dot a + a.dot b)) / (3 * a.cross b)

/-- **The cubic of an arc** round the centre `c` from `p` to `q`, the shorter way, by Riškus's handle
`4/3 (√(2 q₁ q₂) - q₂) / (a × b)`, the root rounded down at `places` places; a straight segment
where the two are in line with the centre. Each handle is a quarter turn from its radius, exactly,
so the arc leaves `p` and reaches `q` along the circle. lean4-effect4's `arcC`. -/
def arcAround (c p q : Vec) (places : Nat := 9) : Cubic :=
  if (p - c).cross (q - c) = 0 then Cubic.line p q
  else ⟨p, p + Vec.scale (arcHandle c p q places) (p - c).perp, q - Vec.scale (arcHandle c p q places) (q - c).perp, q⟩

/-- **The fillet on one piece of the branch's edge**: how far along the line its centre stands, the
point where it touches the branch, and the branch's inward normal there; or none where the piece
does not hold its touching point. The piece starts at `at` with the heading `h`. The body's edge, moved `R` out, is
the line through `line` along `bodyDir`; the branch's edge is on the side `side` (`1` the side of the
normal, `-1` the other), its parallel at the half width `branchHalf`. `reach` is the branch's half
width and the radius together, the distance of the fillet's centre from the branch's centre line on
a straight piece. A touching point must stand outside the body, the side `bodyOut` of the point
`edge` of its edge. -/
def pieceFillet (line bodyDir bodyOut edge : Vec) (side branchHalf reach R : Rat) (at_ : Vec)
    (h : Rat) (q : Piece) (places rootPlaces : Nat) : Option (Rat × Vec × Vec) :=
  let d := Angle.dir h places
  let n := d.perp
  let outside (p : Vec) : Bool := 0 ≤ (p - edge).dot bodyOut
  if q.turn = 0 then
    let e' := at_ + Vec.scale (side * reach) n
    let x := bodyDir.cross d
    if x = 0 then none
    else
      let s := (e' - line).cross d / x
      let u := (e' - line).cross bodyDir / x
      let f := line + Vec.scale s bodyDir
      let t2 := f - Vec.scale (side * R) n
      if 0 ≤ u ∧ u ≤ q.len ∧ outside t2 then some (s, t2, Vec.scale (-side) n) else none
  else
    let rc := q.len / q.turn
    let c := at_ + Vec.scale rc n
    let outer := side * rc < 0
    let mag := max rc (-rc)
    let ringF := if outer then mag + reach else mag - reach
    let ringE := if outer then mag + branchHalf else mag - branchHalf
    if ringF ≤ 0 ∨ ringE ≤ 0 then none
    else
      let w := line - c
      let b := bodyDir.dot w
      let disc := b * b - (w.dot w - ringF * ringF)
      if disc < 0 then none
      else
        let root := sqrtDown disc rootPlaces
        let u0 := at_ + Vec.scale (side * branchHalf) n - c
        let e1 := q.finish at_ h places + Vec.scale (side * branchHalf) (Angle.dir (h + q.turn) places).perp
        let u1 := e1 - c
        let sg : Rat := if 0 < q.turn then 1 else -1
        let candidate (s : Rat) : Option (Rat × Vec × Vec) :=
          let f := line + Vec.scale s bodyDir
          let t2 := c + Vec.scale (ringE / ringF) (f - c)
          if 0 ≤ sg * u0.cross (t2 - c) ∧ 0 ≤ sg * (t2 - c).cross u1 ∧ outside t2 then
            some (s, t2, Vec.scale ((if outer then -1 else 1) / ringE) (t2 - c))
          else none
        match candidate (-b - root), candidate (-b + root) with
        | some x, some y => if u0.dot (y.2.1 - c) ≤ u0.dot (x.2.1 - c) then some x else some y
        | some x, none => some x
        | none, y => y

/-- The first piece from `at` heading `h` that holds the fillet's touching point. -/
def firstFillet (line bodyDir bodyOut edge : Vec) (side branchHalf reach R : Rat) (places rootPlaces : Nat) :
    Vec → Rat → List Piece → Option (Rat × Vec × Vec)
  | _, _, [] => none
  | at_, h, q :: rest =>
    match pieceFillet line bodyDir bodyOut edge side branchHalf reach R at_ h q places rootPlaces with
    | some x => some x
    | none => firstFillet line bodyDir bodyOut edge side branchHalf reach R places rootPlaces
        (q.finish at_ h places) (h + q.turn) rest

/-- **The fillet of radius `R`** where `branch` leaves a body that is straight along `dir` (of
length one) through `at`, `bodyHalf` wide each side, through its edge on the side `bodySide`
(`1` the side of the normal, `-1` the other): the circle that touches the body's edge and the
branch's edge on the side `branchSide`, outside both, at the first piece of the branch that holds
its touching point; none where no piece does. `deep` is how far inside each body the web reaches
beside the fillet's two touching points. With `grow`, the bodies are narrower and the radius wider
by it, round the same centre: the interior of the web for a line of `grow`. -/
def fillet (at_ dir : Vec) (bodyHalf bodySide : Rat) (branch : Tube) (branchHalf branchSide R : Rat)
    (grow : Rat := 0) (deep : Rat := 2) (places : Nat := 12) (rootPlaces : Nat := 9) : Option Fillet :=
  let n := dir.perp
  let out := Vec.scale bodySide n
  let line := at_ + Vec.scale (bodySide * ((bodyHalf - grow) + (R + grow))) n
  let edge := at_ + Vec.scale (bodySide * (bodyHalf - grow)) n
  match firstFillet line dir out edge branchSide (branchHalf - grow) ((branchHalf - grow) + (R + grow))
      (R + grow) places rootPlaces branch.start branch.heading branch.pieces with
  | some (s, t2, inward) =>
    let f := line + Vec.scale s dir
    let t1 := f - Vec.scale (R + grow) out
    some ⟨f, R + grow, t1, t2, t1 - Vec.scale deep out, t2 + Vec.scale deep inward, branch.start⟩
  | none => none

/-- **The dock at the widest radius that fits**: the first of `radii` that gives a fillet. -/
def dock (at_ dir : Vec) (bodyHalf bodySide : Rat) (branch : Tube) (branchHalf branchSide : Rat)
    (radii : List Rat) (grow : Rat := 0) (deep : Rat := 2) (places : Nat := 12) (rootPlaces : Nat := 9) :
    Option Fillet :=
  radii.findSome? fun R => fillet at_ dir bodyHalf bodySide branch branchHalf branchSide R grow deep
    places rootPlaces

/-- **The web of a fillet**: from where it touches the body, into the body, to the root of the
branch, into the branch beside where it touches the branch, to that place, and round the fillet
back, as one closed loop. -/
def Fillet.web (f : Fillet) (rootPlaces : Nat := 9) : List Cubic :=
  let arc := arcAround f.centre f.onBranch f.onBody rootPlaces
  Anchor.loop
    [⟨f.onBody, f.onBody - arc.p2, lineAhead f.onBody f.inBody⟩,
      ⟨f.inBody, lineAhead f.onBody f.inBody, lineAhead f.inBody f.root⟩,
      ⟨f.root, lineAhead f.inBody f.root, lineAhead f.root f.inBranch⟩,
      ⟨f.inBranch, lineAhead f.root f.inBranch, lineAhead f.inBranch f.onBranch⟩,
      ⟨f.onBranch, lineAhead f.inBranch f.onBranch, arc.p1 - f.onBranch⟩]

/-- **The crotch** where a branch leaves a straight body from its centre line on its tangent and
turns away, as lean4-effect4's: the branch leaves through the body's edge on the side it first
turns to, and the fillet rounds the notch between that edge and the branch's other edge. -/
def crotch (body : Tube) (branch : Tube) (radii : List Rat) (grow : Rat := 0) (places : Nat := 12) :
    Option Fillet :=
  match branch.pieces.find? (·.turn != 0) with
  | none => none
  | some p =>
    let side : Rat := if 0 < p.turn then 1 else -1
    dock branch.start (Angle.dir branch.heading places) (body.width / 2) side branch (branch.width / 2)
      (-side) radii grow 2 places

/-! ## Laws -/

/-- **The web of a fillet is closed.** -/
theorem closed_web (f : Fillet) (rootPlaces : Nat) : Cubic.Closed (f.web rootPlaces) = true := by
  unfold Fillet.web
  exact Anchor.closed_loop _

/-- **A fillet stands exactly its radius off the body's edge**: its touching point on the body is
its centre moved its radius back along the body's normal, on the side the branch leaves. -/
theorem fillet_touches {at_ dir : Vec} {bodyHalf bodySide : Rat} {branch : Tube}
    {branchHalf branchSide R grow deep : Rat} {places rootPlaces : Nat} {f : Fillet}
    (h : fillet at_ dir bodyHalf bodySide branch branchHalf branchSide R grow deep places rootPlaces = some f) :
    f.onBody = f.centre - Vec.scale (R + grow) (Vec.scale bodySide dir.perp) ∧ f.radius = R + grow ∧
      f.root = branch.start := by
  simp only [fillet] at h
  split at h
  · cases h
    exact ⟨rfl, rfl, rfl⟩
  · cases h

/-- **A fillet's arc leaves along a quarter turn of its radius**, at both ends: its handles are
multiples of the quarter turns of the two radii, so the arc is tangent to its circle there. -/
theorem arcAround_tangent (c p q : Vec) (places : Nat) (h : (p - c).cross (q - c) ≠ 0) :
    (arcAround c p q places).p1 - p = Vec.scale (arcHandle c p q places) (p - c).perp ∧
      q - (arcAround c p q places).p2 = Vec.scale (arcHandle c p q places) (q - c).perp := by
  unfold arcAround
  simp only [if_neg h]
  constructor <;> apply Vec.ext <;> simp only [Vec.add_def, Vec.sub_def, Vec.scale] <;> grind

/-- The quarter turn of a multiple of a quarter turn of `d` is along `d`. -/
theorem perp_scale_perp (k : Rat) (d : Vec) : (Vec.scale k d.perp).perp = Vec.scale (-k) d := by
  apply Vec.ext <;> simp only [Vec.perp, Vec.scale] <;> grind

/-- **The fillet leaves the body's edge along the edge**: at its touching point on the body, its
radius is along the body's normal, so its tangent there is along the body's direction. -/
theorem web_tangent {at_ dir : Vec} {bodyHalf bodySide : Rat} {branch : Tube}
    {branchHalf branchSide R grow deep : Rat} {places rootPlaces : Nat} {f : Fillet}
    (h : fillet at_ dir bodyHalf bodySide branch branchHalf branchSide R grow deep places rootPlaces = some f) :
    (f.onBody - f.centre).perp = Vec.scale (bodySide * (R + grow)) dir := by
  obtain ⟨h1, _, _⟩ := fillet_touches h
  rw [h1]
  apply Vec.ext <;> simp only [Vec.perp, Vec.scale, Vec.sub_def] <;> grind

/-- **The centre of a fillet stands `bodyHalf + R` off the body's centre line**, along its normal on
the side the branch leaves, for every `grow`: a dock inset by `grow`, its bodies narrower by `grow`
and its radius wider by it, has its centre on the same line. -/
theorem fillet_centre_line {at_ dir : Vec} {bodyHalf bodySide : Rat} {branch : Tube}
    {branchHalf branchSide R grow deep : Rat} {places rootPlaces : Nat} {f : Fillet}
    (h : fillet at_ dir bodyHalf bodySide branch branchHalf branchSide R grow deep places rootPlaces = some f) :
    ∃ s : Rat, f.centre = at_ + Vec.scale (bodySide * (bodyHalf + R)) dir.perp + Vec.scale s dir := by
  have e1 : bodyHalf - grow + (R + grow) = bodyHalf + R := by grind
  simp only [fillet] at h
  split at h
  · next s0 t2 inward _ =>
    cases h
    exact ⟨s0, by rw [e1]⟩
  · cases h

end Tube

end Whatwg.Svg.Value
