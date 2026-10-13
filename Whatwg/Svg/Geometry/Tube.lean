import Whatwg.Svg.Geometry.Anchor

/-!
# Whatwg.Svg.Geometry.Tube

Owner: the tube, one body for every mark: a centre line given by what it does, swept by one width
(slice S23 of `docs/SVG-PACKAGE-PLAN.md`; ruling SV-118; lean4-effect4's ask W30).

d3-shape has no such form; the kit follows lean4-effect4's `tools/Tools/View/Tube/Form.lean` at
its commit `fb74420d0`, in exact numbers. A tube is given **intrinsically**: where it starts
(`start`), its heading there (`heading`, an angle of `Whatwg/Svg/Geometry/Angle.lean`), its width,
and its pieces, each a length along the centre line and the angle it turns by over that length
(`Tube.Piece`): an arc, or a straight run where the turn is nothing. This is Blum's medial axis,
a skeleton swept by a width.

**The bend law** (`Piece.Bends r`): no piece bends tighter than the radius `r`, so a piece `ℓ`
long that turns `θ` has `r |θ| ≤ ℓ`, and a piece turns at most half a turn. Each half of a piece is
drawn as one cubic, of at most a quarter turn. Every inequality of the law is linear in the length
and the turn, and holds of the piece of no length, so the pieces that keep it form a convex cone.

**The mix** (`Piece.mix`, `Tube.mix`): `t` of the way from one piece to another, length and turn
each by a straight line. A mix of two tubes mixes their starts, headings and widths, and their
pieces one by one, the shorter list padded with pieces of no length, which keep the law and draw
nothing. So any two tubes mix, and a tube grows from its root, its pieces at no length
(`Tube.root`). Mixing what a shape *is*, its lengths and turns, and not where its points stand is
the intrinsic solution of Sederberg, Gao, Wang and Mu ("2-D shape blending: an intrinsic solution
to the vertex path problem", SIGGRAPH 1993): a turning shape does not shrink on the way, and no
kink appears that neither end has. The mix is exact here, so it keeps the law with no rounding.

**Reverse, cut and the frame at a length.** `Tube.reverse` runs a tube from its other end, its
pieces in the other order and each turning the other way. `Tube.cut` is the part between two
lengths with as many pieces as the tube, those outside the part of no length, so a part mixes
with any other part. The part of a piece is a mix of the piece of no length and the piece itself.
`Tube.frameAt` is the point and the heading at a length along the centre line.

**Drawing** (`Tube.stations`, `Tube.cubics`). A piece is drawn from its start as two cubics,
each half of its turn, by the arc's chord `(ℓ/2) sinc(θ/4)` along the heading of a quarter of the
turn, and its handle `(ℓ/6) tanc(θ/8)`. The places where the cubics meet are *stations*: a point,
a direction of length one, the length run so far, and the half pieces that arrive and leave. A
station is an anchor of `Whatwg/Svg/Geometry/Anchor.lean` whose handles lie along its direction, so
the centre line is a path of anchors, and the edges of a body are the anchors of its stations
moved along their normals (`Whatwg/Svg/Geometry/Tube/Body.lean`). Two neighbouring cubics share
the direction at their station, one value computed once, so no rounding can put a kink there.

The laws are in `Whatwg/Svg/Geometry/Tube/Laws.lean`.

What this module does not claim: that the drawn cubic is within some distance of its arc; that a
tube does not cross itself; that a mix keeps the places where two tubes meet: only a tube's start
moves on a straight line.
-/

namespace Whatwg.Svg.Value

namespace Tube

/-- **A piece of a centre line**: its length, and the angle it turns by over that length, in
radians, positive clockwise on a screen, towards the right of the direction of travel. -/
structure Piece where
  len : Rat
  turn : Rat
  deriving DecidableEq, Repr, Inhabited

namespace Piece

/-- The piece of no length, which draws nothing. -/
def zero : Piece := ⟨0, 0⟩

/-- **The bend law at the least radius `r`**: the piece turns at most half a turn either way, and
no tighter than `r`: `-ℓ ≤ r θ ≤ ℓ`. -/
def Bends (r : Rat) (p : Piece) : Prop :=
  -p.len ≤ r * p.turn ∧ r * p.turn ≤ p.len ∧ -Angle.pi ≤ p.turn ∧ p.turn ≤ Angle.pi

instance (r : Rat) (p : Piece) : Decidable (p.Bends r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- **Two pieces mixed**: `t` of the way from `p` to `q`, in length and in turn. -/
def mix (p q : Piece) (t : Rat) : Piece := ⟨p.len + t * (q.len - p.len), p.turn + t * (q.turn - p.turn)⟩

/-- The piece run the other way: as long, turning the other way. -/
def reverse (p : Piece) : Piece := ⟨p.len, -p.turn⟩

/-- A share held between nothing and the whole. -/
def clampShare (s : Rat) : Rat := max 0 (min 1 s)

/-- **The first `share` of a piece**: as long, turning in proportion, the share held between
nothing and the whole. It is the mix of the piece of no length and the piece. -/
def part (p : Piece) (share : Rat) : Piece := zero.mix p (clampShare share)

/-- Half of a piece: half as long, turning half as much. -/
def half (p : Piece) : Piece := ⟨p.len / 2, p.turn / 2⟩

/-- **The handle of a cubic that draws a half piece**, on the parallel at the distance `d`: a
third of the parallel's length, `ℓ - d θ`, times `tanc` of a quarter of the turn. For the arc of a
circle that is `4/3` of the radius times the tangent of a quarter of the angle. The centre line is
the parallel at `0`. -/
def handle (h : Piece) (d : Rat) (places : Nat := 12) : Rat :=
  (h.len - d * h.turn) / 3 * Angle.tanc (h.turn / 4) places

/-- The chord of a half piece: `ℓ/2 sinc(θ/4)` of the whole piece is the chord of each half. -/
def chord (p : Piece) (places : Nat := 12) : Rat := p.len / 2 * Angle.sinc (p.turn / 4) places

/-- **Where the middle of a piece stands**, drawn from `at` heading `h`: one chord along the
heading of a quarter of the turn. -/
def middle (p : Piece) (at_ : Vec) (h : Rat) (places : Nat := 12) : Vec :=
  at_ + Vec.scale (p.chord places) (Angle.dir (h + p.turn / 4) places)

/-- **Where a piece ends**, drawn from `at` heading `h`: its middle, and one chord on along the
heading of three quarters of the turn. -/
def finish (p : Piece) (at_ : Vec) (h : Rat) (places : Nat := 12) : Vec :=
  p.middle at_ h places + Vec.scale (p.chord places) (Angle.dir (h + 3 * p.turn / 4) places)

end Piece

end Tube

/-- **A tube**: where its centre line starts, its heading there, the width it is swept by, and
its pieces. -/
structure Tube where
  start : Vec
  heading : Rat
  width : Rat
  pieces : List Tube.Piece
  deriving DecidableEq, Repr, Inhabited

namespace Tube

/-- **A tube keeps the bend law** at the least radius `r` in every piece. -/
def Bends (r : Rat) (t : Tube) : Prop := ∀ p ∈ t.pieces, p.Bends r

instance (r : Rat) (t : Tube) : Decidable (t.Bends r) :=
  inferInstanceAs (Decidable (∀ p ∈ t.pieces, p.Bends r))

/-- The length of the centre line: the sum of the lengths of the pieces. -/
def length (t : Tube) : Rat := (t.pieces.map (·.len)).sum

/-- The heading where the centre line ends: the heading at the start and every turn. -/
def finishHeading (t : Tube) : Rat := t.heading + (t.pieces.map (·.turn)).sum

/-- Pieces padded with pieces of no length up to `n`. -/
def pad (n : Nat) (ps : List Piece) : List Piece := ps ++ List.replicate (n - ps.length) Piece.zero

/-- **Two tubes mixed**: the start, the heading and the width `t` of the way, and the pieces mixed
one by one, the shorter list padded with pieces of no length. -/
def mix (a b : Tube) (t : Rat) : Tube :=
  { start := a.start.lerp b.start t
    heading := a.heading + t * (b.heading - a.heading)
    width := a.width + t * (b.width - a.width)
    pieces := List.zipWith (fun p q => p.mix q t)
      (pad (max a.pieces.length b.pieces.length) a.pieces)
      (pad (max a.pieces.length b.pieces.length) b.pieces) }

/-- **The root of a tube**: its pieces at no length. A tube grows from it by a mix. -/
def root (t : Tube) : Tube := { t with pieces := t.pieces.map fun _ => Piece.zero }

/-! ## The frame at a length -/

/-- The point and the heading a length `s` on along pieces drawn from `at` heading `h`: the start
for a length of nothing or less, and the end for a length past the last piece. -/
def frameFrom (places : Nat) : Vec → Rat → Rat → List Piece → Vec × Rat
  | at_, h, _, [] => (at_, h)
  | at_, h, s, q :: rest =>
    if s ≤ 0 then (at_, h)
    else if s < q.len then
      ((q.part (s / q.len)).finish at_ h places, h + (q.part (s / q.len)).turn)
    else frameFrom places (q.finish at_ h places) (h + q.turn) (s - q.len) rest

/-- **The point and the heading at the length `s`** along the centre line: the start for a length
of nothing or less, and the end for a length past it. -/
def frameAt (t : Tube) (s : Rat) (places : Nat := 12) : Vec × Rat :=
  frameFrom places t.start t.heading s t.pieces

/-- Where the centre line ends. -/
def finish (t : Tube) (places : Nat := 12) : Vec := (t.frameAt t.length places).1

/-- **A tube drawn from its other end**: it starts where the tube ends, heading back, and runs its
pieces in the other order, each turning the other way. A tube is mixed from its start, so a tube
whose far end must stay put is given from that end and reversed. -/
def reverse (t : Tube) (places : Nat := 12) : Tube :=
  { start := t.finish places
    heading := t.finishHeading + Angle.pi
    width := t.width
    pieces := t.pieces.reverse.map Piece.reverse }

/-- The parts of pieces between the lengths `s0` and `s1`, the first piece starting at the length
`c`: each piece the share of it that lies between the two, and nothing where none does. -/
def cutPieces (s0 s1 : Rat) : Rat → List Piece → List Piece
  | _, [] => []
  | c, q :: rest =>
    q.part ((min (c + q.len) s1 - max c s0) / q.len) :: cutPieces s0 s1 (c + q.len) rest

/-- **The part of a tube between the lengths `s0` and `s1`**, with as many pieces as the tube: the
pieces outside the part are of no length, so a part mixes with any other part of the tube. -/
def cut (t : Tube) (s0 s1 : Rat) (places : Nat := 12) : Tube :=
  { start := (t.frameAt s0 places).1
    heading := (t.frameAt s0 places).2
    width := t.width
    pieces := cutPieces s0 s1 0 t.pieces }

/-- A straight tube from a point along a heading. -/
def straight (start : Vec) (heading width len : Rat) : Tube := ⟨start, heading, width, [⟨len, 0⟩]⟩

/-! ## Stations -/

/-- **A station of the centre line**: a point, its direction of length one, the length run from the
start, and the half pieces that arrive at it and leave it, of no length at the two ends. -/
structure Station where
  point : Vec
  dir : Vec
  along : Rat
  behind : Piece
  ahead : Piece
  deriving DecidableEq, Repr, Inhabited

/-- The station moved by `d`. -/
def Station.move (d : Vec) (s : Station) : Station := { s with point := s.point + d }

/-- **The anchor of a station on the parallel at the distance `d`**: the point moved `d` along the
normal, to the right of the direction for a `d` above nothing, with the handles of the parallel's
two half pieces along the direction. The centre line is the parallel at `0`. -/
def Station.anchor (s : Station) (d : Rat) (places : Nat := 12) : Anchor :=
  Anchor.along (s.point + Vec.scale d s.dir.perp) s.dir (s.behind.handle d places)
    (s.ahead.handle d places)

/-- The stations of pieces drawn from `at` heading `h`, the length `run` reached, arriving along
the half piece `behind`: for each piece its start and its middle, and the end of the last, which
leaves along `last`. A tube's centre line has the piece of no length at both ends; a body's edge
with round caps has there the straight piece whose handle is the cap's
(`Whatwg/Svg/Geometry/Tube/Body.lean`). -/
def walk (places : Nat) (last : Piece) : Vec → Rat → Rat → Piece → List Piece → List Station
  | at_, h, run, behind, [] => [⟨at_, Angle.dir h places, run, behind, last⟩]
  | at_, h, run, behind, q :: rest =>
    ⟨at_, Angle.dir h places, run, behind, q.half⟩ ::
      ⟨q.middle at_ h places, Angle.dir (h + q.turn / 2) places, run + q.len / 2, q.half, q.half⟩ ::
        walk places last (q.finish at_ h places) (h + q.turn) (run + q.len) q.half rest

/-- **The stations of a tube**: two for each piece and one where it ends. -/
def stations (t : Tube) (places : Nat := 12) : List Station :=
  walk places Piece.zero t.start t.heading 0 Piece.zero t.pieces

/-- **The centre line of a tube as cubics**, two for each piece. -/
def cubics (t : Tube) (places : Nat := 12) : List Cubic :=
  Anchor.path ((t.stations places).map fun s => s.anchor 0 places)

end Tube

end Whatwg.Svg.Value
