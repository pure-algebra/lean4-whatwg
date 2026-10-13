import Whatwg.Svg.Geometry.Tube.Dock
import Whatwg.Svg.Geometry.Corner

namespace Whatwg.Svg.Value

namespace Tube

/-!
# Whatwg.Svg.Geometry.Tube.Blend

Owner: the one join of the kit (slice S24 of `docs/SVG-PACKAGE-PLAN.md`; ruling SV-127). The owner's
words of 2026-10-13: "still sharp bits on forks / joins... aesthetic joining and merging of streams
that scales, conserves, and has known nice aesthetic detailing". Every concave corner where two
bodies meet, a notch, is blended in closed form, with no sampled search: at most three radii of a ball
and three legs of a Hermite cubic, each in closed form. By the G2 corners of
`Whatwg/Svg/Geometry/Corner.lean` where its walls are straight, or where one is an arc that turns away
from the notch (the inside of a turn),
as lean4-effect4's research note recommends (`docs/research/2026-10-13-tube-language/algorithms.md`
at its commit `d826610a9`, A3, A6, A8 and A11), and otherwise by the rolling ball of its prototype
(`crotchWeb` of `tools/view/out/proto/physics.html`), the G1 fallback. S23's dock
(`Whatwg/Svg/Geometry/Tube/Dock.lean`) is one case of it.

**Medial elements** (`Tube.Medial`). Near a join a body is its centre line's pieces, each a straight
run or an arc, and its two ends, each a point that a round cap is drawn round; a disc is one point.
Each comes with the body's half width. Their points are rounded at `places` places, so the numbers
stay short.

**Where the walls cross** (`nearestOf`). A body's wall on the side `σ` stands its half width `h` off
its centre line: beside a run, a line; round an arc's centre, a circle (the parallel of an arc is an
arc); round a point, a circle (`Medial.guide`). Two such curves meet in at most two points, two lines
in one, a line and a circle where a quadratic has its roots, two circles where their radical line
meets one of them (`Guide.meet`), with one square root rounded down at `places` places. Every element
of the one body is tried against every element of the other: the search is bounded by the product of
their counts. A meeting point counts where it lies on both elements (`Medial.holds`) and outside every
body of the join (`Medial.clear`), and the one nearest the junction is the notch's corner `X`. The
walls of the pieces are tried before the round caps, and a straight first or last piece is run on past
the tube's end by its half width (`wallMedials`): a cap is tangent to that line and inside it.

**The blend** (`Notch.blendIn`). Where both walls are straight at `X`, the cubic smooth minimum of
band `k` (`Corner.smin`), `k` held to the room on both runs; where one is an arc that turns away from
the notch, the Hermite cubic from the straight wall into the circle (`Corner.hermite`), legs of
`k / sin φ`, halved at most twice to fit. A circle convex towards the notch (a disc, a round cap, the
outside of a turn) would make one cubic change the sign of its curvature, and is refused: there, and
otherwise, or where those do not fit, the ball of radius `ρ` that touches both walls
from outside, found the same way at `h + ρ` (`ballBlend`): it touches each wall on the line from its
centre to the foot (`touch_normal`). `k` and `ρ` are rules of the widths (`Blend.band`,
`Blend.radius`).

The smooth minimum's curvature peaks at its middle, where its radius is
`k sin(φ/2) / (4 cos²(φ/2))` (from its parabola `s = k/6 + d²/(2k)` in the distance coordinates and the
map to the plane): `0.354 k` at a right angle, `0.112 k` at 45°. So a notch more acute than about 73°
(`acute`, its cosine above `2/7`, where that radius is a third of the ball's) is the ball's, round, and
G1 where it meets the walls; a wider one is G2. A caller that wants every notch round passes
`g2 := false`.

**In the figure's own frame** (`Notch.blend`). The search runs with the junction as the origin and
`k` as the unit (`Tube.inFrame`), and its result is carried back. So a figure moved and scaled has
exactly the moved and scaled blend, whatever is rounded inside (`Notch.blend_similar`,
`Notch.web_similar`): the law is one of the frame.

**The web** (`Blend.web`): the closed region that a cased union fills over the bodies: the blend's
curve, from where it touches the second body to where it touches the first, then `deep` into the
first body, to a point inside both bodies beside the corner (`inside`, for the G2 corners) or to the
junction (for a ball, whose walls may cross nowhere), `deep` into the second, and back. Closed beside
the corner, it covers both walls' casings round the corner, where neither body's interior does. Computed on the interiors, the bodies
narrower by `grow`, a casing of a line of `grow` draws the outline.

**The joins** (`Join`): each a list of notches, two bodies and the side of each whose walls meet. A
dock: a branch that leaves a body at a point of its centre line, both of its walls against the wall it
leaves through. A crotch: a dock of a branch that leaves on the body's tangent, through the side it
turns to. A wye: a branch that arrives on a trunk's centre line. A fork: two arms that leave one point
of a trunk, between the arms, and each arm's outer and inner walls against the trunk's (the defect
lean4-effect4's coordinator reported: only the first was blended). An arrival: an edge's end on a
frame's side, a straight body of no width.

What this module does not claim: that a web lies inside the union of its bodies and the notch; that a
notch has a blend of the given size; that a ball touches a wall whose guide is a circle closer than the
rounding of the root; the curvature of a Hermite cubic between its ends; G2 against the cubic that
draws an arc wall, whose curvature at its ends is not the circle's (a quarter turn's runs from `0.979/R`
to `1.008/R`): the Hermite cubic is G2 against the circle, and only a straight wall is drawn exactly;
that a figure has the same kinds of corner at every width (the angled split at the widths 10 and 14
has a ball where its room is short).
-/

/-- **A tube under the similarity `p ↦ k p + v`**: its start mapped, its width and every length
scaled by `k`, its heading and every turn kept. For a `k` above nothing it is the image of the tube. -/
def similar (k : Rat) (v : Vec) (t : Tube) : Tube :=
  { start := Vec.scale k t.start + v
    heading := t.heading
    width := k * t.width
    pieces := t.pieces.map fun p => ⟨k * p.len, p.turn⟩ }

/-- **A tube in the frame whose origin is `o` and whose unit is `l`**. -/
def inFrame (o : Vec) (l : Rat) (t : Tube) : Tube := t.similar (1 / l) (Vec.scale (-(1 / l)) o)

/-- **A point of the frame `o`, `l` carried back to the plane.** -/
def fromFrame (o : Vec) (l : Rat) (q : Vec) : Vec := Vec.scale l q + o

/-- A length over a unit, both scaled, is the length over the unit. -/
theorem div_scale (k l a : Rat) (hk : k ≠ 0) : k * a / (k * l) = a / l := by
  by_cases h : l = 0
  · subst h
    simp only [Rat.mul_zero, Rat.div_def, Rat.inv_zero]
  · grind

/-- A share of a length seen in a scaled frame is the share in the frame. -/
theorem frame_div (k l a : Rat) (hk : k ≠ 0) : 1 / (k * l) * (k * a) = 1 / l * a := by
  by_cases h : l = 0
  · subst h
    simp only [Rat.mul_zero, Rat.div_def, Rat.inv_zero, Rat.zero_mul]
  · grind

/-- **A figure moved and scaled is the same figure in its moved and scaled frame.** -/
theorem inFrame_similar (t : Tube) (k l : Rat) (o v : Vec) (hk : k ≠ 0) :
    (t.similar k v).inFrame (Vec.scale k o + v) (k * l) = t.inFrame o l := by
  simp only [inFrame, similar, List.map_map]
  congr 1
  · apply Vec.ext <;> simp only [Vec.scale, Vec.add_def] <;> grind [frame_div]
  · exact frame_div k l _ hk
  · apply List.map_congr_left
    intro p _
    simp only [Function.comp, Piece.mk.injEq, and_true]
    exact frame_div k l _ hk

/-- **A point of a moved and scaled frame is the point, moved and scaled.** -/
theorem fromFrame_similar (o v q : Vec) (k l : Rat) :
    fromFrame (Vec.scale k o + v) (k * l) q = Vec.scale k (fromFrame o l q) + v := by
  apply Vec.ext <;> simp only [fromFrame, Vec.scale, Vec.add_def] <;> grind

/-- A point with each coordinate the nearest number of `places` places. -/
def atPlaces (p : Vec) (places : Nat) : Vec := ⟨Angle.toPlaces p.x places, Angle.toPlaces p.y places⟩

/-! ## Medial elements -/

/-- **A part of a body's centre line that a ball stands off**: a straight run from `a` along the
direction `d`, of length one, `len` long; an arc round `c` from `a` to `b`, of signed radius `rc`
(its centre to the right of the direction of travel for an `rc` above nothing); or a point, an end
whose round cap faces the direction `out`, or a disc's centre, whose `out` is nothing. -/
inductive Medial where
  | run (a d : Vec) (len : Rat)
  | arc (c a b : Vec) (rc : Rat)
  | point (p out : Vec)
  deriving DecidableEq, Repr, Inhabited

/-- The medial elements of pieces drawn from `at` heading `h`, each point rounded at `places`
places, and the end where they stop. -/
def medialsFrom (places : Nat) : Vec → Rat → List Piece → List Medial
  | at_, h, [] => [.point at_ (Angle.dir h places)]
  | at_, h, q :: rest =>
    let d := Angle.dir h places
    let e := atPlaces (q.finish at_ h places) places
    (if q.turn = 0 then Medial.run at_ d q.len
     else Medial.arc (atPlaces (at_ + Vec.scale (q.len / q.turn) d.perp) places) at_ e (q.len / q.turn)) ::
      medialsFrom places e (h + q.turn) rest

/-- **The medial elements of a tube**: its start, a point whose cap faces back; each piece, a run or
an arc; and its end, a point whose cap faces on. A tube of no piece is one point, a disc. -/
def medials (t : Tube) (places : Nat := 9) : List Medial :=
  match t.pieces with
  | [] => [.point (atPlaces t.start places) Vec.zero]
  | ps => .point (atPlaces t.start places) (-(Angle.dir t.heading places)) ::
      medialsFrom places (atPlaces t.start places) t.heading ps

/-- A run lengthened at its start by `before` and at its end by `after`; any other element kept. -/
def Medial.lengthen (before after : Rat) : Medial → Medial
  | .run a d len => .run (a - Vec.scale before d) d (len + before + after)
  | e => e

/-- **The walls of a tube where a crossing is looked for**: its medial elements, a straight first or
last piece run on past the tube's end by its half width. A round cap is tangent to its straight
wall's line there and lies inside it, so a corner found on the line beyond the end blends past the
cap by less than the cap falls short of the line. -/
def wallMedials (t : Tube) (places : Nat := 9) (ms : List Medial := t.medials places) : List Medial :=
  let h := t.width / 2
  let first := ms.map fun e => e
  let n := first.length
  first.zipIdx.map fun (e, i) =>
    if i = 1 ∧ i + 2 = n then e.lengthen h h
    else if i = 1 then e.lengthen h 0
    else if i + 2 = n then e.lengthen 0 h
    else e

/-! ## Where a ball's centre stands -/

/-- **A guide**: where the centre of a ball stands that touches a wall: a line `p + s d`, or a
circle round `c` of radius `r`. -/
inductive Guide where
  | line (p d : Vec)
  | circle (c : Vec) (r : Rat)
  deriving DecidableEq, Repr, Inhabited

/-- **The guide of an element** for a ball whose centre stands `reach` off the centre line on the
side `σ` (`1` the side of the normal, `-1` the other): beside a run, a line; round an arc's centre, a
circle, where the ball is not on the far side of that centre; round a point, a circle. -/
def Medial.guide (σ reach : Rat) : Medial → Option Guide
  | .run a d _ => some (.line (a + Vec.scale (σ * reach) d.perp) d)
  | .arc c _ _ rc =>
    if 0 < (rc - σ * reach) * rc then some (.circle c (max (rc - σ * reach) (-(rc - σ * reach))))
    else none
  | .point p _ => some (.circle p reach)

/-- The tolerance of a ball that touches a wall, in the frame's unit: a millionth. -/
def slack : Rat := 1 / 1000000

/-- **The foot of a point lies on the element**: along a run, within the sweep of an arc, or on the
side of a point that its cap faces, each to within the tolerance, so that a foot at the end of a piece,
where a wall leaves another tangentially, counts on both sides of a mirrored figure alike. -/
def Medial.holds (C : Vec) : Medial → Bool
  | .run a d len => decide (-slack ≤ (C - a).dot d) && decide ((C - a).dot d ≤ len + slack)
  | .arc c a b rc =>
    let sg : Rat := if 0 < rc then 1 else -1
    let e := slack * (a - c).normSq
    decide (-e ≤ sg * (a - c).cross (C - c)) && decide (-e ≤ sg * (C - c).cross (b - c))
  | .point p out => decide (-slack ≤ (C - p).dot out)

/-- **The points of a line at a distance from a point**: `p + s d` with `|p + s d - c| = r`, the roots
of a quadratic, its root rounded down at `places` places. A discriminant less than nothing by no more
than the tolerance is a tangency, so that a crossing of two walls that touch is found on both sides of
a mirrored figure alike. -/
def lineCircle (p d c : Vec) (r : Rat) (places : Nat) : List Vec :=
  let q := d.dot d
  let w := p - c
  let b := d.dot w
  let disc := b * b - q * (w.dot w - r * r)
  if q = 0 ∨ disc < -(slack * q) then []
  else
    let root := sqrtDown (max 0 disc) places
    [p + Vec.scale ((-b - root) / q) d, p + Vec.scale ((-b + root) / q) d]

/-- **Where two guides meet**: two lines in one point; a line and a circle where a quadratic has its
roots; two circles where their radical line meets the first. -/
def Guide.meet (places : Nat) : Guide → Guide → List Vec
  | .line p d, .line p' d' =>
    if d.cross d' = 0 then [] else [p + Vec.scale ((p' - p).cross d' / d.cross d') d]
  | .line p d, .circle c r => lineCircle p d c r places
  | .circle c r, .line p d => lineCircle p d c r places
  | .circle c r, .circle c' r' =>
    if (c' - c).dot (c' - c) = 0 then []
    else lineCircle (c + Vec.scale ((r * r - r' * r' + (c' - c).dot (c' - c)) / (2 * (c' - c).dot (c' - c))) (c' - c))
      (c' - c).perp c r places


/-- **A ball whose centre is `C` keeps out of an element's body**: its centre is at least `reach` off
the element, less the tolerance; every point does so for a reach no more than the tolerance, a body of
no width. -/
def Medial.clear (C : Vec) (reach : Rat) (e : Medial) : Bool :=
  if reach ≤ slack then true
  else
    let D := reach - slack
    match e with
    | .run a d len =>
      let u := max 0 (min len ((C - a).dot d))
      decide (D * D ≤ (C - (a + Vec.scale u d)).normSq)
    | .arc c a b rc =>
      let sg : Rat := if 0 < rc then 1 else -1
      let v := C - c
      let R := max rc (-rc)
      if decide (0 ≤ sg * (a - c).cross v) && decide (0 ≤ sg * v.cross (b - c)) then
        decide ((R + D) * (R + D) ≤ v.normSq) || (decide (D ≤ R) && decide (v.normSq ≤ (R - D) * (R - D)))
      else decide (D * D ≤ (C - a).normSq) && decide (D * D ≤ (C - b).normSq)
    | .point p _ => decide (D * D ≤ (C - p).normSq)

/-- An element is a wall of a piece, a run or an arc, and not an end. -/
def Medial.isPiece : Medial → Bool
  | .point _ _ => false
  | _ => true

/-- The centres of the balls that touch two elements' walls, each from its side and its reach; with
`caps` false, the ends' caps are touched by none. -/
def Medial.touching (places : Nat) (caps : Bool) (e f : Medial) (σe σf De Df : Rat) : List Vec :=
  if caps || (e.isPiece && f.isPiece) then
    match e.guide σe De, f.guide σf Df with
    | some g, some g' => (g.meet places g').filter fun C => e.holds C && f.holds C
    | _, _ => []
  else []

/-- **The nearest meeting of two bodies' guides**, in closed form: of the points that stand `Da` off
an element of the first body on its side and `Db` off an element of the second on its, and keep out
of every body of the join by its reach, the one nearest the origin, rounded at `places` places; with
the two elements. With the reaches the half widths it is where the two walls cross; with the half
widths and a ball's radius, the centre of the ball that touches both. -/
def nearestOf (places : Nat) (caps : Bool) (ma mb : List Medial) (σa σb Da Db : Rat)
    (bodies : List (List Medial × Rat)) : Option (Vec × Medial × Medial) :=
  let found := ma.flatMap fun e => mb.flatMap fun f =>
    (Medial.touching places caps e f σa σb Da Db).map fun C => (C, e, f)
  let ok := found.filter fun x => bodies.all fun b => b.1.all (·.clear x.1 b.2)
  (ok.foldl (fun best x => match best with
    | none => some x
    | some y => if x.1.normSq < y.1.normSq then some x else some y) none).map
    fun x => (atPlaces x.1 places, x.2)

/-- **Where a ball touches an element's wall**, and the wall's normal there: the ball's centre `C`
stands `reach` off the centre line on the side `σ`, and the wall `half` off it. On a run, the foot
moved along the normal; on an arc or round a point, the point of the line from the centre to `C`
`half` off the centre line. -/
def Medial.touch (C : Vec) (σ half reach : Rat) : Medial → Vec × Vec
  | .run _ d _ => (C - Vec.scale (σ * (reach - half)) d.perp, d.perp)
  | .arc c _ _ rc => (c + Vec.scale ((rc - σ * half) / (rc - σ * reach)) (C - c), C - c)
  | .point p _ => (p + Vec.scale (half / reach) (C - p), C - p)

/-- **Where a ball touches, the wall's normal points at its centre**: from the ball's centre the touching
point lies along the wall's normal there. With `arcAround_tangent`, whose handles are a quarter turn
from the radii, the ball's arc then leaves the wall along it; this law states the first half. -/
theorem touch_normal (C : Vec) (σ half reach : Rat) (e : Medial) :
    ((e.touch C σ half reach).1 - C).cross (e.touch C σ half reach).2 = 0 := by
  cases e <;> simp only [Medial.touch, Vec.cross, Vec.sub_def, Vec.add_def, Vec.scale, Vec.perp] <;> grind

/-- **The outward normal of an element's wall** at the point `X` of the wall `half` off its centre
line on the side `σ`: along the run's normal, or along the radius of the arc, away from the body. -/
def Medial.wallNormal (σ half : Rat) (X : Vec) : Medial → Vec
  | .run _ d _ => Vec.scale σ d.perp
  | .arc c _ _ rc => Vec.scale (-σ / (rc - σ * half)) (X - c)
  | .point p _ => Vec.scale (1 / half) (X - p)

/-- **The direction of an element's wall** at its point `X`, either way along it: a run's, or a quarter
turn of the radius of an arc or a point. -/
def Medial.tangentAt (X : Vec) : Medial → Vec
  | .run _ d _ => d
  | .arc c _ _ _ => (X - c).perp
  | .point p _ => (X - p).perp

/-- **Two walls touch at `X`**, crossing within about a degree of each other (the sine of their angle
below `1/50`): no notch, since the outline already keeps its tangent there. -/
def Medial.touches (X : Vec) (e f : Medial) : Bool :=
  let a := e.tangentAt X
  let b := f.tangentAt X
  decide (2500 * (a.cross b * a.cross b) < a.normSq * b.normSq)

/-- The circle of an element's wall `half` off its centre line on the side `σ`, as its centre and the
factor of its outward normal: an arc's, and a point's; none for a run. -/
def Medial.circle (σ half : Rat) : Medial → Option (Vec × Rat)
  | .run _ _ _ => none
  | .arc c _ _ rc => some (c, -σ / (rc - σ * half))
  | .point p _ => some (p, 1 / half)

/-! ## A blend -/

/-- How a corner is rounded: by the cubic smooth minimum of two straight walls, by the Hermite cubic
from a straight wall into an arc, or by a ball. -/
inductive Blend.Kind where
  | smin
  | hermite
  | ball
  deriving DecidableEq, Repr, Inhabited

/-- **A blend**: how it rounds its corner; where the walls cross, or the ball's centre; its size, the
band of the smooth minimum, the leg of the Hermite cubic or the ball's radius; its curve, from where
it touches the second body to where it touches the first; a point `deep` inside each body beside
those; and the junction. -/
structure Blend where
  kind : Blend.Kind
  corner : Vec
  size : Rat
  curve : List Cubic
  touch₁ : Vec
  touch₂ : Vec
  in₁ : Vec
  in₂ : Vec
  junction : Vec
  /-- Points inside the first body's wall, from beside where the blend touches it to the junction. -/
  via₁ : List Vec := []
  /-- Points inside the second body's wall, from the junction to beside where the blend touches it. -/
  via₂ : List Vec := []
  deriving DecidableEq, Repr, Inhabited

namespace Blend

/-- **A blend carried by the similarity `p ↦ l p + o`**: its points and curve mapped, its size
scaled. -/
def map (l : Rat) (o : Vec) (b : Blend) : Blend :=
  { kind := b.kind
    corner := fromFrame o l b.corner
    size := l * b.size
    curve := b.curve.map (Cubic.map (fromFrame o l))
    touch₁ := fromFrame o l b.touch₁
    touch₂ := fromFrame o l b.touch₂
    in₁ := fromFrame o l b.in₁
    in₂ := fromFrame o l b.in₂
    junction := fromFrame o l b.junction
    via₁ := b.via₁.map (fromFrame o l)
    via₂ := b.via₂.map (fromFrame o l) }

/-- Two similarities, one after the other, are one. -/
theorem map_map (b : Blend) (k l : Rat) (o v : Vec) :
    (b.map l o).map k v = b.map (k * l) (Vec.scale k o + v) := by
  have hp : ∀ q : Vec, fromFrame v k (fromFrame o l q) = fromFrame (Vec.scale k o + v) (k * l) q := by
    intro q
    apply Vec.ext <;> simp only [fromFrame, Vec.scale, Vec.add_def] <;> grind
  have hc : ∀ c : Cubic, Cubic.map (fromFrame v k) (Cubic.map (fromFrame o l) c) =
      Cubic.map (fromFrame (Vec.scale k o + v) (k * l)) c := by
    intro c
    simp only [Cubic.map, hp]
  simp only [map, hp, List.map_map, Function.comp_def, hc, Rat.mul_assoc]

/-- The anchors at the ends of a chain of cubics after the first, the last leaving along `ahead`. -/
def endAnchors (ahead : Vec) (c : Cubic) : List Cubic → List Anchor
  | [] => [⟨c.p3, c.p3 - c.p2, ahead⟩]
  | d :: rest => ⟨c.p3, c.p3 - c.p2, d.p1 - d.p0⟩ :: endAnchors ahead d rest

/-- **The anchors of a chain of cubics**, the first arriving along `back` and the last leaving along
`ahead`: the path through them is the chain. -/
def curveAnchors (back ahead : Vec) : List Cubic → List Anchor
  | [] => []
  | c :: rest => ⟨c.p0, back, c.p1 - c.p0⟩ :: endAnchors ahead c rest

/-- **The web of a blend**: its curve, from where it touches the second body to where it touches the
first; into the first body, along it to the junction, along the second body, into it, and back to the
curve's start, as one closed loop of anchors, the straight pieces each a line. -/
def web (b : Blend) : List Cubic :=
  let inner := b.in₁ :: b.via₁ ++ b.junction :: b.via₂ ++ [b.in₂]
  let last := b.curve.getLast?.map (·.p3) |>.getD b.touch₁
  Anchor.loop (curveAnchors (lineAhead b.in₂ b.touch₂) (lineAhead last b.in₁) b.curve ++
    ((List.zip (last :: inner) (List.zip inner (inner.tail ++ [b.touch₂]))).map fun (p, q, r) =>
      ⟨q, lineAhead p q, lineAhead q r⟩))

/-- **The web of a blend is closed.** -/
theorem closed_web (b : Blend) : Cubic.Closed b.web = true := by
  unfold web
  exact Anchor.closed_loop _

/-- **The band of a corner's smooth minimum, a rule of the widths**: the narrower body's width, or
the one body's where the other has no width, a frame's side. Of degree one. -/
def band (w₁ w₂ : Rat) : Rat :=
  if w₁ ≤ 0 then w₂ else if w₂ ≤ 0 then w₁ else min w₁ w₂

/-- **The radius of a corner's ball, a rule of the widths**: seven tenths of the band. Of degree
one. -/
def radius (w₁ w₂ : Rat) : Rat := 7 / 10 * band w₁ w₂

end Blend

/-! ## A notch -/

/-- **A notch of a join**: a concave corner between two bodies, the side of each whose wall meets the
other's there (`1` the side of its normal, `-1` the other), the other bodies of the join, which a
blend keeps out of, the junction, and whether a ball may touch the round cap of a body's end (not
at a join, where an end is buried in the other body or flush with its wall). -/
structure Notch where
  a : Tube
  sideA : Rat
  b : Tube
  sideB : Rat
  others : List Tube := []
  junction : Vec
  caps : Bool := false
  /-- A band of its own, where the rule of the widths does not fit, as for a bulb's small fillets. -/
  size : Option Rat := none
  /-- The place in its join of a notch whose blend, where it has one, closes this one too. -/
  fallbackOf : Option Nat := none
  deriving Repr, Inhabited

namespace Notch

/-- The notch under the similarity `p ↦ k p + v`. -/
def similar (k : Rat) (v : Vec) (n : Notch) : Notch :=
  { n with a := n.a.similar k v, b := n.b.similar k v, others := n.others.map (Tube.similar k v)
           junction := Vec.scale k n.junction + v, size := n.size.map (k * ·) }

/-- The notch in the frame whose origin is its junction and whose unit is `l`. -/
def inFrame (l : Rat) (n : Notch) : Notch :=
  { n with a := n.a.inFrame n.junction l, b := n.b.inFrame n.junction l,
           others := n.others.map (Tube.inFrame n.junction l), junction := Vec.zero,
           size := n.size.map (· / l) }

/-- **The band of a notch**, by the rule of its two widths, or its own. -/
def band (n : Notch) : Rat := n.size.getD (Blend.band n.a.width n.b.width)

/-- **The radius of a notch's ball**, by the rule of its two widths, or seven tenths of its own band. -/
def radius (n : Notch) : Rat := match n.size with
  | some k => 7 / 10 * k
  | none => Blend.radius n.a.width n.b.width

/-- The largest band whose touching point `X + k e` stays on the run from `a` along `d`, `len`
long, and no more than `k`. -/
def room (X a d : Vec) (len k : Rat) (e : Vec) : Rat :=
  if 0 < e.dot d then min k ((len - (X - a).dot d) / e.dot d)
  else if e.dot d < 0 then min k ((X - a).dot d / -(e.dot d))
  else k

/-- **The ball of a notch** of radius `ρ`, the bodies narrower and the ball wider by `grow`, in the
notch's frame. -/
def ballBlend (n : Notch) (ρ grow deep : Rat) (places : Nat) (ma : List Medial := n.a.medials places)
    (mb : List Medial := n.b.medials places) (mo : List (List Medial) := n.others.map (·.medials places)) :
    Option Blend :=
  let Da := n.a.width / 2 + ρ
  let Db := n.b.width / 2 + ρ
  let bodies := (ma, Da) :: (mb, Db) :: (n.others.zip mo).map fun (t, m) => (m, t.width / 2 + ρ)
  (nearestOf places n.caps ma mb n.sideA n.sideB Da Db bodies).map fun (C, e, f) =>
    let t₁ := (e.touch C n.sideA (n.a.width / 2 - grow) Da).1
    let t₂ := (f.touch C n.sideB (n.b.width / 2 - grow) Db).1
    { kind := .ball, corner := C, size := ρ + grow, curve := [arcAround C t₂ t₁ places]
      touch₁ := t₁, touch₂ := t₂, in₁ := t₁ + Vec.scale (deep / (ρ + grow)) (t₁ - C)
      in₂ := t₂ + Vec.scale (deep / (ρ + grow)) (t₂ - C), junction := n.junction }

/-- **A point beside a corner inside both of its bodies**: the corner `X` moved against the sum of the two
walls' outward normals `nA` and `nB`, of length one, until it stands `deep` inside each wall:
`X - deep (nA + nB) / (1 + nA · nB)`, the divisor held to at least `1/8`, so that a notch nearly straight
across puts the point no further than `8 deep` along the sum. A web closed through it covers both walls'
casings round the corner, where neither body's interior does. -/
def inside (X nA nB : Vec) (deep : Rat) : Vec :=
  X - Vec.scale (deep / max (1 / 8) (1 + nA.dot nB)) (nA + nB)

/-- **A notch too acute for a G2 corner**: the cosine of its angle above `2/7`, about 73°. There the
smooth minimum's tip, of radius `k sin(φ/2) / (4 cos²(φ/2))`, is tighter than a third of the ball's,
and reads as a beak; the ball rounds it instead. -/
def acute : Rat := 2 / 7

/-- **The smooth minimum of a notch** whose walls are straight where they cross at `X`: the runs
from `a` along `da` and from `b` along `db`, its band `k` held to the room on both runs. None where
the room is less than a quarter of the band, or where the notch is more acute than `acute`: the cosine
of its angle, `eA · eB / |eA|²` for the dual vectors of two normals of length one. -/
def sminBlend (n : Notch) (X a da : Vec) (la : Rat) (b db : Vec) (lb k deep : Rat) : Option Blend :=
  let nA := Vec.scale n.sideA da.perp
  let nB := Vec.scale n.sideB db.perp
  let eA := Corner.dualA nA nB
  let kk := min (room X a da la k (Corner.dualB nA nB)) (room X b db lb k eA)
  if kk < k / 4 ∨ acute < eA.dot (Corner.dualB nA nB) / eA.normSq then none
  else
    let c := Corner.smin X nA nB kk
    some { kind := .smin, corner := X, size := kk, curve := [c.1, c.2], touch₁ := c.2.p3,
           touch₂ := c.1.p0, in₁ := c.2.p3 - Vec.scale deep nA, in₂ := c.1.p0 - Vec.scale deep nB
           junction := inside X nA nB deep }

/-- **The Hermite cubic of a notch** with legs of `L`, from a straight wall into a circular one that
cross at `X`: the run from `a` along `d`, `len` long, its wall on the side `σS`; the circle round `c`
whose outward normal at a point `p` is `q (p - c)`, of radius `1 / |q|`, the wall of the element `W`.
The leg along the run is held to its room. The cubic runs from the straight wall to the circle; none
where the circle's leg leaves `W`, or passes the place where the circle turns back towards the straight
wall (its tangent there no longer leaving the wall), or the circle turns against the cubic's own turn
(the curvature would change its sign inside the cubic: a convex circle beyond a concave fillet), or the
cubic's handles are not both positive. -/
def hermiteLeg (X a d : Vec) (len σS : Rat) (c : Vec) (q : Rat) (W : Medial) (L deep : Rat) (places : Nat) :
    Option (Cubic × Vec × Vec × Vec × Vec × Vec × List Vec) :=
  let nS := Vec.scale σS d.perp
  let R := 1 / max q (-q)
  let v := if 0 < (Vec.scale q (X - c)).dot d then d else -d
  let s : Rat := if 0 < nS.dot (X - c).perp then 1 else -1
  let T₁ := X + Vec.scale (room X a d len L v) v
  let T₂ := c + (Affine.turn (Angle.halfTan (s * L / R) places)).apply (X - c)
  let t₁ := Vec.scale (s / R) (T₂ - c).perp
  if W.holds T₂ && decide (0 < nS.dot t₁) && decide (0 < s / R * (-v).cross t₁) &&
      Corner.hermiteFits T₁ (-v) T₂ t₁ (s / R) then
    let back := fun (f : Rat) => c + (Affine.turn (Angle.halfTan (s * L * f / R) places)).apply (X - c)
    let along := [2 / 3, 1 / 3].map fun f => back f - Vec.scale deep (Vec.scale q (back f - c))
    some (Corner.hermite T₁ (-v) T₂ t₁ (s / R), T₁, T₂, T₁ - Vec.scale deep nS,
      T₂ - Vec.scale deep (Vec.scale q (T₂ - c)), inside X nS (Vec.scale q (X - c)) deep, along)
  else none

/-- **The Hermite cubic of a notch**: legs of `k / sin φ`, `φ` the notch's angle, at most twice
`k`, or a half or a quarter of that where the circle's element or the handles ask for less: three
closed forms at most. None where the notch is more acute than `acute`. -/
def hermiteBlend (X a d : Vec) (len σS : Rat) (c : Vec) (q : Rat) (W : Medial) (k deep : Rat) (places : Nat) :
    Option (Cubic × Vec × Vec × Vec × Vec × Vec × List Vec) :=
  let nS := Vec.scale σS d.perp
  let s : Rat := if 0 < nS.dot (X - c).perp then 1 else -1
  let τ := Vec.scale (s * max q (-q)) (X - c).perp
  let sinφ := max (d.cross τ) (-(d.cross τ))
  let v := if 0 < (Vec.scale q (X - c)).dot d then d else -d
  let L := k / max sinφ (1 / 2)
  if acute < v.dot τ then none
  else [L, L / 2, L / 4].findSome? fun l => hermiteLeg X a d len σS c q W l deep places

/-- **The blend of a notch in its own frame**: where its two walls cross nearest the junction, clear
of every body, the walls of the pieces first and the round caps only where those cross nowhere: the
smooth minimum of band `k` where both are straight there, the Hermite cubic where
one is an arc; and where they cross nowhere clear, where they are arcs, or where those do not fit,
the ball of radius `ρ`, or a half or a quarter of it where that does not fit, which is also every
blend where `g2` is false. Where the walls only touch at their crossing, within about a degree, there is
no notch, and no blend. The bodies narrower by `grow`; the web reaches `deep₀` into each body, or
half of the narrower body's half width where that is less, so that it stays inside. -/
def blendIn (n : Notch) (k ρ grow deep₀ : Rat) (places : Nat) (g2 : Bool := true) : Option Blend :=
  let pa := n.a.medials places
  let pb := n.b.medials places
  let po := n.others.map (·.medials places)
  let ma := n.a.wallMedials places pa
  let mb := n.b.wallMedials places pb
  let ha := n.a.width / 2 - grow
  let hb := n.b.width / 2 - grow
  let deep := [ha, hb].foldl (fun d h => if 0 < h then min d (h / 2) else d) deep₀
  let walls := (pa, ha) :: (pb, hb) :: (n.others.zip po).map fun (t, m) => (m, t.width / 2 - grow)
  let ball := fun (_ : Unit) => [ρ, ρ / 2, ρ / 4].findSome? fun r => n.ballBlend r grow deep places pa pb po
  if !g2 then ball () else
  let crossing := match nearestOf places false ma mb n.sideA n.sideB ha hb walls with
    | some x => some x
    | none => if n.caps then nearestOf places true ma mb n.sideA n.sideB ha hb walls else none
  match crossing with
  | none => ball ()
  | some (X, e, f) =>
    if e.touches X f then none else
    match e, f with
    | .run a da la, .run b db lb =>
      match n.sminBlend X a da la b db lb k deep with
      | some b => some b
      | none => ball ()
    | .run a da la, _ =>
      match f.circle n.sideB hb with
      | some (c, q) =>
        match hermiteBlend X a da la n.sideA c q f k deep places with
        | some (h, t₁, t₂, i₁, i₂, x', along) =>
          some { kind := .hermite, corner := X, size := k, curve := [h.reverse], touch₁ := t₁
                 touch₂ := t₂, in₁ := i₁, in₂ := i₂, junction := x', via₂ := along.reverse }
        | none => ball ()
      | none => ball ()
    | _, .run b db lb =>
      match e.circle n.sideA ha with
      | some (c, q) =>
        match hermiteBlend X b db lb n.sideB c q e k deep places with
        | some (h, t₂, t₁, i₂, i₁, x', along) =>
          some { kind := .hermite, corner := X, size := k, curve := [h], touch₁ := t₁, touch₂ := t₂
                 in₁ := i₁, in₂ := i₂, junction := x', via₁ := along }
        | none => ball ()
      | none => ball ()
    | _, _ => ball ()

/-- **The blend of a notch**, its band `k` and its ball's radius `ρ`, inset by `grow`, its web
reaching `deep` into each body: computed with the junction as the origin and `k` as the unit, and
carried back. The medial elements' points and the walls' crossing are rounded at `places` places of
that unit. -/
def blend (n : Notch) (k ρ : Rat) (grow : Rat := 0) (deep : Rat := 2) (places : Nat := 9) (g2 : Bool := true) :
    Option Blend :=
  ((n.inFrame k).blendIn 1 (ρ / k) (grow / k) (deep / k) places g2).map (Blend.map k n.junction)

/-- **The web of a notch**: its blend's web, drawn in the notch's own frame and carried back. -/
def web (n : Notch) (k ρ : Rat) (grow : Rat := 0) (deep : Rat := 2) (places : Nat := 9) (g2 : Bool := true) :
    Option (List Cubic) :=
  ((n.inFrame k).blendIn 1 (ρ / k) (grow / k) (deep / k) places g2).map
    fun b => b.web.map (Cubic.map (fromFrame n.junction k))

/-- **The web of a notch and its curve**, each drawn in the notch's own frame and carried back: the web
to fill, and the curve to stroke, the only part of the web on the outline. -/
def webCurve (n : Notch) (k ρ : Rat) (grow : Rat := 0) (deep : Rat := 2) (places : Nat := 9) (g2 : Bool := true) :
    Option (List Cubic × List Cubic) :=
  ((n.inFrame k).blendIn 1 (ρ / k) (grow / k) (deep / k) places g2).map
    fun b => (b.web.map (Cubic.map (fromFrame n.junction k)), b.curve.map (Cubic.map (fromFrame n.junction k)))

/-- A notch moved and scaled is the same notch in its own frame. -/
theorem inFrame_similar (n : Notch) (k l : Rat) (v : Vec) (hk : k ≠ 0) :
    (n.similar k v).inFrame (k * l) = n.inFrame l := by
  simp only [inFrame, similar, List.map_map, Option.map_map]
  congr 1
  · exact Tube.inFrame_similar n.a k l n.junction v hk
  · exact Tube.inFrame_similar n.b k l n.junction v hk
  · apply List.map_congr_left
    intro t _
    exact Tube.inFrame_similar t k l n.junction v hk
  · congr 1
    funext x
    exact div_scale k l x hk

/-- **A notch moved and scaled has the moved and scaled blend**, whatever is rounded inside, its band,
radius, inset and depth scaled with it. -/
theorem blend_similar (n : Notch) (c : Rat) (v : Vec) (hc : c ≠ 0) (k ρ grow deep : Rat) (places : Nat)
    (g2 : Bool) :
    (n.similar c v).blend (c * k) (c * ρ) (c * grow) (c * deep) places g2 =
      (n.blend k ρ grow deep places g2).map (Blend.map c v) := by
  simp only [blend, inFrame_similar n c k v hc, div_scale c k _ hc, Option.map_map]
  congr 1
  funext b
  simp only [Function.comp, similar, Blend.map_map]

/-- **A notch moved and scaled has the moved and scaled web**, drawn in its own frame. -/
theorem web_similar (n : Notch) (c : Rat) (v : Vec) (hc : c ≠ 0) (k ρ grow deep : Rat) (places : Nat)
    (g2 : Bool) :
    (n.similar c v).web (c * k) (c * ρ) (c * grow) (c * deep) places g2 =
      (n.web k ρ grow deep places g2).map (List.map (Cubic.map fun p => Vec.scale c p + v)) := by
  simp only [web, inFrame_similar n c k v hc, div_scale c k _ hc, Option.map_map]
  congr 1
  funext b
  simp only [Function.comp, List.map_map]
  apply List.map_congr_left
  intro q _
  cases q
  simp only [Function.comp, Cubic.map, similar, fromFrame_similar]

end Notch

/-! ## Joins -/

/-- The side a tube turns to first: `1` towards its normal, `-1` away, and `0` for a straight tube. -/
def firstSide (t : Tube) : Rat :=
  match t.pieces.find? (·.turn != 0) with
  | some p => if 0 < p.turn then 1 else -1
  | none => 0

/-- **The side a branch leaves a trunk to**: the side its heading turns to from the trunk's at the
trunk's end, or where the two are one, the side it turns to first. -/
def sideFrom (trunk branch : Tube) : Rat :=
  if 0 < Angle.reduce (branch.heading - trunk.finishHeading) then 1
  else if Angle.reduce (branch.heading - trunk.finishHeading) < 0 then -1
  else firstSide branch

namespace Join

/-- **A dock**: a branch that leaves a body at its start, a point of the body's centre line, through
the body's wall on the side `side`: both of the branch's walls against that wall. -/
def dock (body branch : Tube) (side : Rat) : List Notch :=
  [{ a := branch, sideA := 1, b := body, sideB := side, junction := branch.start },
    { a := branch, sideA := -1, b := body, sideB := side, junction := branch.start }]

/-- **A crotch**: a branch that leaves a body on its tangent and turns away, a dock through the side
it turns to. -/
def crotch (body branch : Tube) : List Notch := dock body branch (firstSide branch)

/-- **A wye**: a branch that arrives at its end on a trunk's centre line, from the trunk's side
`side`: both of its walls against that wall. -/
def wye (trunk branch : Tube) (side : Rat) (places : Nat := 12) : List Notch :=
  [{ a := branch, sideA := 1, b := trunk, sideB := side, junction := branch.finish places },
    { a := branch, sideA := -1, b := trunk, sideB := side, junction := branch.finish places }]

/-- **A fork**: two arms that leave one point of a trunk that arrives there, to either side of its
heading: at an angle, each on a straight run (the angled wye that lean4-effect4's research note
recommends), or on the trunk's heading, turning away. Its notches: between the arms; between each
arm's outer wall and the trunk's wall on its side; and between each arm's inner wall and the trunk's
end, where the arms' walls cross inside the trunk's round cap. Each blend keeps out of the third
body, and a notch whose walls cross nowhere outside it has none. -/
def fork (trunk b c : Tube) : List Notch :=
  let σ := sideFrom trunk b
  [{ a := b, sideA := -σ, b := c, sideB := σ, others := [trunk], junction := b.start },
    { a := b, sideA := σ, b := trunk, sideB := σ, others := [c], junction := b.start, caps := true },
    { a := c, sideA := -σ, b := trunk, sideB := -σ, others := [b], junction := b.start, caps := true },
    { a := b, sideA := -σ, b := trunk, sideB := σ, others := [c], junction := b.start, caps := true,
      fallbackOf := some 0 },
    { a := c, sideA := σ, b := trunk, sideB := -σ, others := [b], junction := b.start, caps := true,
      fallbackOf := some 0 }]

/-- **An arrival**: an edge whose end is on the side of a frame, a straight body of no width, from
the frame's side `side`: both of its walls against the side. The junction stands the edge's width
inside the frame, so the webs' chords run through the frame's body, which the caller draws. -/
def arrival (frame edge : Tube) (side : Rat) (places : Nat := 12) : List Notch :=
  let into := Vec.scale (-side * edge.width) (Angle.dir frame.heading places).perp
  [{ a := edge, sideA := 1, b := frame, sideB := side, junction := edge.finish places + into },
    { a := edge, sideA := -1, b := frame, sideB := side, junction := edge.finish places + into }]

/-- **The webs of a join's notches with their curves**, each at the band and radius of its widths'
rule times `share`, inset by `grow`; a notch with no blend has none, and nor has a fallback whose notch
has one. -/
def pairs (ns : List Notch) (grow : Rat := 0) (deep : Rat := 2) (places : Nat := 9) (share : Rat := 1)
    (g2 : Bool := true) : List (List Cubic × List Cubic) :=
  let main := ns.map fun n => match n.fallbackOf with
    | some _ => none
    | none => n.webCurve (share * n.band) (share * n.radius) grow deep places g2
  (ns.zip main).filterMap fun (n, w) =>
    match n.fallbackOf with
    | some j => if (main.getD j none).isSome then none
        else n.webCurve (share * n.band) (share * n.radius) grow deep places g2
    | none => w

/-- **The webs of a join's notches**, each at the band and radius of its widths' rule times `share`,
inset by `grow`; a notch with no blend has none, and nor has a fallback whose notch has one. With `g2`
false every notch is a ball's. -/
def webs (ns : List Notch) (grow : Rat := 0) (deep : Rat := 2) (places : Nat := 9) (share : Rat := 1)
    (g2 : Bool := true) : List (List Cubic) :=
  (pairs ns grow deep places share g2).map (·.1)

end Join

end Tube

end Whatwg.Svg.Value
