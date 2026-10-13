import Whatwg.Svg.Scene.Moves

/-!
# Integer belts round signed pegs

Owner: `SVG-PG-PEG`, `docs/SVG-PEG-DAG.md`.
The belt computes in integer units. Tangent normals use `Belt.ONE`.
`normal_inset` and `normal_move` are exact integer laws.
`chained`, `smooth` and `insetBy` are finite checks of rounded cubics.
They establish no real-curve law, global simplicity, or total tangent admission.
The transfer design is `docs/research/2026-10-13-codex-kit-pegs.md`.
-/

namespace Whatwg.Svg.Scene

/-- **A peg**: a centre, and a radius signed by its side. Above zero the body wraps it; below zero
the string bends back round it. In thousandths of a pixel. -/
structure Peg where
  c : IVec
  r : Int
deriving Repr, DecidableEq, Inhabited

namespace Belt

/-- The fixed-point scale of a tangent normal. -/
def ONE : Int := 1000000000

/-- The square root of a whole number, rounded down; zero below zero. -/
def isqrt (n : Int) : Int := (Nat.sqrt n.toNat : Int)

def dot (u v : IVec) : Int := u.x * v.x + u.y * v.y

def cross (u v : IVec) : Int := u.x * v.y - u.y * v.x

/-- The unit vector along `v`, at the scale `ONE`. -/
def unit (v : IVec) : IVec :=
  let l := isqrt (dot v v)
  if l = 0 then ⟨ONE, 0⟩ else ⟨v.x * ONE / l, v.y * ONE / l⟩

/-- **The common tangent's outward normal** from peg `p` to peg `q`, at the scale `ONE`; nothing
where the pegs share no tangent on this side (one holds the other). Two pegs that touch give
`e · D / |D|²`, the touching point's normal; so do two that overlap by a thousandth of a pixel at
most, the rounding of a peg placed to touch. -/
def normal (p q : Peg) : Option (IVec) :=
  let dx := q.c.x - p.c.x
  let dy := q.c.y - p.c.y
  let l2 := dx * dx + dy * dy
  let e := p.r - q.r
  if l2 = 0 ∨ l2 + 2 * (e.natAbs : Int) < e * e then none
  else
    let s := isqrt ((l2 - e * e) * ONE * ONE)
    some ⟨(e * dx * ONE + s * dy) / l2, (e * dy * ONE - s * dx) / l2⟩

/-- The unit vector half way round from `u` to `v`, turning clockwise on screen (`σ = 1`) or back
(`σ = −1`), the whole turn taken in `[0, 2π)`. From a quarter turn to three quarters the chord's
normal `σ · (u − v)⊥` gives it; nearer no turn the sum `u + v`, and nearer a whole turn the sum's
opposite. Each is at least `√2` long where it is used, so normalization rounds at the scale `ONE`. -/
def half (σ : Int) (u v : IVec) : IVec :=
  if dot u v ≤ 0 then unit ⟨σ * (v.y - u.y), σ * (u.x - v.x)⟩
  else if 0 ≤ σ * cross u v then unit ⟨u.x + v.x, u.y + v.y⟩
  else unit ⟨-(u.x + v.x), -(u.y + v.y)⟩

/-- The straight segment from `a` to `b`, its controls at a third and two thirds. -/
def line (a b : IVec) : ICubic :=
  ⟨a, ⟨a.x + (b.x - a.x) / 3, a.y + (b.y - a.y) / 3⟩,
    ⟨a.x + 2 * (b.x - a.x) / 3, a.y + 2 * (b.y - a.y) / 3⟩, b⟩

end Belt

open Belt

/-- The point of a peg's string at the unit normal `u`: the centre and the signed radius along
`u`, so a concave peg's point stands on the side away from `u`. -/
def Peg.at (p : Peg) (u : IVec) : IVec :=
  ⟨p.c.x + p.r * u.x / ONE, p.c.y + p.r * u.y / ONE⟩

/-- One cubic of a peg's arc, from the unit normal `a` to `b`, with handles `h` long along the
string's travel, `u⊥ = (−u_y, u_x)` at either end, round either kind of peg. -/
def Peg.piece (p : Peg) (h : Int) (a b : IVec) : ICubic :=
  let a₀ := p.at a
  let b₀ := p.at b
  ⟨a₀, ⟨a₀.x - h * a.y / ONE, a₀.y + h * a.x / ONE⟩,
    ⟨b₀.x + h * b.y / ONE, b₀.y - h * b.x / ONE⟩, b₀⟩

/-- **The arc round a peg** from the normal `u` it arrives on to the normal `v` it leaves on, as
four cubics. The turn is halved, `m`, and halved again, `q₁` and `q₃`; the eighth `w` gives
`tan(φ/4) = σ · (u × w) / (1 + u · w)` for a quarter's turn `φ`, and the handles are `4/3` of it
times the radius. -/
def Peg.arc (p : Peg) (u v : IVec) : List ICubic :=
  let σ : Int := if 0 ≤ p.r then 1 else -1
  let m := half σ u v
  let q₁ := half σ u m
  let q₃ := half σ m v
  let w := half σ u q₁
  let t := σ * cross u w * ONE / (ONE * ONE + dot u w)
  let h := 4 * t * (p.r.natAbs : Int) / (3 * ONE)
  [p.piece h u q₁, p.piece h q₁ m, p.piece h m q₃, p.piece h q₃ v]

/-- **The belt** round pegs in order: for each peg, its arc from the normal it arrives on to the
one it leaves on, then the line along the tangent to the next peg. Nothing where two neighbours
share no tangent. -/
def Belt.normals (ps : List Peg) : Option (List (IVec)) :=
  (ps.zip (ps.rotateLeft 1)).mapM fun pq => normal pq.1 pq.2

/-- Build a belt with normals already computed for its cyclic neighbour pairs. -/
def Belt.withNormals (ps : List Peg) (ns : List (IVec)) : List ICubic :=
  (ps.zip ((ps.rotateLeft 1).zip ((ns.rotateRight 1).zip ns))).flatMap fun (p, q, u, v) =>
    p.arc u v ++ [line (p.at v) (q.at v)]

def belt (ps : List Peg) : Option (List ICubic) := do
  let ns ← Belt.normals ps
  pure (Belt.withNormals ps ns)

/-! ## The laws -/

/-- A peg one line `w` smaller: the casing's peg, a line inside the body round either kind. -/
def Peg.inset (w : Int) (p : Peg) : Peg := ⟨p.c, p.r - w⟩

/-- A peg moved by `d`. -/
def Peg.move (d : IVec) (p : Peg) : Peg := ⟨p.c + d, p.r⟩

/-- Outline and casing share one tangent calculation per neighbour pair. -/
def Belt.outlines (w : Int) (ps : List Peg) : Option (List ICubic × List ICubic) := do
  let ns ← Belt.normals ps
  pure (Belt.withNormals ps ns, Belt.withNormals (ps.map (Peg.inset w)) ns)

/-- **The casing's normals are the outline's** (law 3): a tangent depends on the difference of
the radii, which an inset keeps. -/
theorem normal_inset (w : Int) (p q : Peg) : normal (p.inset w) (q.inset w) = normal p q := by
  have h : p.r - w - (q.r - w) = p.r - q.r := by omega
  simp only [normal, Peg.inset, h]

/-- **A moved pair's normal is the pair's** (law 4's first step): a tangent depends on the
difference of the centres, which a move keeps. -/
theorem normal_move (d : IVec) (p q : Peg) : normal (p.move d) (q.move d) = normal p q := by
  have h₁ : q.c.x + d.x - (p.c.x + d.x) = q.c.x - p.c.x := by omega
  have h₂ : q.c.y + d.y - (p.c.y + d.y) = q.c.y - p.c.y := by omega
  simp only [normal, Peg.move, IVec.add_x, IVec.add_y, h₁, h₂]

/-- Each segment ends where the next starts, and the last where the first starts (law 1's
closure). -/
def chained (cs : List ICubic) : Bool :=
  (cs.zip (cs.rotateLeft 1)).all fun ab => ab.1.p3 == ab.2.p0

/-- A segment with every point at its start: a peg's arc of no turn. -/
def ICubic.still (c : ICubic) : Bool := c.p0 == c.p1 && c.p1 == c.p2 && c.p2 == c.p3

/-- The handles at a joint: the first's arriving one and the second's leaving one. Where a handle
is nothing the chord stands for it. -/
def handles (a b : ICubic) : (IVec) × (IVec) :=
  let d (p q : IVec) : IVec := q - p
  (if a.p2 == a.p3 then d a.p0 a.p3 else d a.p2 a.p3,
   if b.p0 == b.p1 then d b.p0 b.p3 else d b.p0 b.p1)

/-- **Every joint keeps its tangent** (law 2), to `tol` thousandths of a pixel: at each joint
the two handles point the same way, and the tip of the shorter stands within `tol` of the longer
one's line. Segments of no turn are passed over. -/
def smooth (tol : Int) (cs : List ICubic) : Bool :=
  let ds := cs.filter (!ICubic.still ·)
  (ds.zip (ds.rotateLeft 1)).all fun ab =>
    let (s, t) := handles ab.1 ab.2
    let x := cross s t
    0 ≤ dot s t && x * x ≤ tol * tol * max (dot s s) (dot t t)

/-- **The casing is the outline moved in by `w`** (law 3), to `tol` thousandths of a pixel: each
segment's start stands `w` from the outline's. -/
def insetBy (w tol : Int) (outline casing : List ICubic) : Bool :=
  outline.length == casing.length &&
    (outline.zip casing).all fun ab =>
      let dx := ab.1.p0.x - ab.2.p0.x
      let dy := ab.1.p0.y - ab.2.p0.y
      let l := isqrt (dx * dx + dy * dy)
      w - tol ≤ l && l ≤ w + tol

end Whatwg.Svg.Scene
