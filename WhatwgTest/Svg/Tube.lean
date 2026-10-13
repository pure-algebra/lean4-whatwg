import Whatwg.Svg.Geometry.Tube.Motion
import Whatwg.Svg.Geometry.Stroke

/-!
# WhatwgTest.Svg.Tube

The battery of the tube of slice S23 (`Whatwg/Svg/Geometry/Tube.lean` and the modules under
`Whatwg/Svg/Geometry/Tube/`). Each line is a reader (a law at a real carrier), a control (a red
case that shows why a premise stands) or a finite evaluation that no theorem covers.

**Source of the finite evaluations.** lean4-effect4 at its commit `fb74420d0`, the guards of
`tools/Tools/View/Tube/Form.lean` and `Outline.lean`, which count in thousandths of a pixel and
millionths of a radian; here each is in pixels and radians, exact.
-/

namespace WhatwgTest.Svg.Tube

open Whatwg.Svg.Value
open Whatwg.Svg.Value.Tube

def pi : Rat := Angle.pi

/-! ## The bend law, and its mix -/

-- an elbow at the least radius of 24 keeps the law, a tighter one does not (Form.lean's guards)
#guard decide ((Piece.mk 37.7 1.570796).Bends 24)
#guard !decide ((Piece.mk 37.6 1.570796).Bends 24)
#guard !decide ((Piece.mk 20 1.570796).Bends 24)

/-- A straight run and a half turn of radius 31.8, both lawful at the radius 24. -/
def run : Tube := straight ⟨0, 0⟩ 0 8 100
def halfTurn : Tube := ⟨⟨0, 0⟩, 0, 8, [⟨100, pi⟩]⟩

theorem run_bends : run.Bends 24 := by
  intro p hp
  simp only [run, straight, List.mem_singleton] at hp
  subst hp
  simp only [Piece.Bends, Angle.pi]
  grind

theorem halfTurn_bends : halfTurn.Bends 24 := by
  intro p hp
  simp only [halfTurn, List.mem_singleton] at hp
  subst hp
  simp only [Piece.Bends, pi, Angle.pi]
  grind

/-- Reader: every moment of the morph from the run to the half turn keeps the law. -/
example (t : Rat) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (run.mix halfTurn t).Bends 24 :=
  mix_bends h0 h1 run_bends halfTurn_bends


/-! ## Drawing -/

/-- A quarter turn of radius 20. -/
def quarter : Tube := ⟨⟨0, 0⟩, 0, 8, [⟨20 * pi / 2, pi / 2⟩]⟩

-- a quarter turn of radius 20 ends 20 across and 20 down, heading down, to `10⁻⁹`
#guard let e := quarter.finish; (e.x - 20) * 10 ^ 9 < 1 ∧ (20 - e.x) * 10 ^ 9 < 1 ∧
  (e.y - 20) * 10 ^ 9 < 1 ∧ (20 - e.y) * 10 ^ 9 < 1
-- a straight piece's handles stand on it, a sixth of its length from each end (Form.lean)
#guard (straight ⟨0, 0⟩ 0 8 60).cubics.head? = some ⟨⟨0, 0⟩, ⟨10, 0⟩, ⟨20, 0⟩, ⟨30, 0⟩⟩
-- a part of a tube keeps its piece count, and a part of a straight tube starts where it is cut
#guard ((straight ⟨0, 0⟩ 0 8 100).cut 20 50).pieces = [⟨30, 0⟩]
#guard ((straight ⟨0, 0⟩ 0 8 100).cut 20 50).start = ⟨20, 0⟩

/-- Reader: the centre line of the quarter turn has no kink, its piece being longer than nothing. -/
example : Cubic.Kinkless quarter.cubics :=
  kinkless_cubics 12 fun p hp => by
    simp only [quarter, List.mem_singleton] at hp
    subst hp
    simp only [pi, Angle.pi]
    grind

/-! ## Bodies -/

-- the parallel of a quarter turn of radius 20, 5 inside, is a quarter turn of radius 15 (Outline.lean)
#guard Piece.parallel 5 ⟨20 * pi / 2, pi / 2⟩ = ⟨15 * pi / 2, pi / 2⟩
/-- Reader: a body of one straight piece is its two edges and two round caps, 4 + 4 cubics. -/
example : (run.outline 11).length = 8 := by
  rw [length_outline]
  rfl

/-- Reader: the body of the quarter turn, 8 wide, has no kink anywhere: its half width 4 is less
than its radius 20. -/
example : Cubic.KinklessLoop (quarter.outline 4 .round .round 12) := by
  have hb : quarter.Bends 20 := by
    intro p hp
    simp only [quarter, List.mem_singleton] at hp
    subst hp
    simp only [Piece.Bends, pi, Angle.pi]
    grind
  have hpos : ∀ p ∈ quarter.pieces, 0 < p.len := by
    intro p hp
    simp only [quarter, List.mem_singleton] at hp
    subst hp
    simp only [pi, Angle.pi]
    grind
  obtain ⟨hr, hl⟩ := firm_of_bends (r := 20) (d := 4) (by grind) (by grind) hpos hb
  exact kinklessLoop_outline 12 (by grind) hr hl

-- control: a body wider than its bend folds its inner edge: on the quarter turn of radius 20 at
-- the half width 24, the inner edge's anchor at the middle station has its handle behind pointing
-- back against the direction of travel, so the premise of the no-kink law fails there
#guard let s := quarter.stations.getD 1 default; (s.anchor 24).back.dot s.dir < 0
-- control: a cut cap is a corner: on the run cut square at its end, the left edge arrives at the
-- cut along the tube and the cut leaves across it
#guard let cs := run.outline 11 .round .cut
  ((cs.getD 1 default).velocity 1).cross ((cs.getD 2 default).velocity 0) ≠ 0
-- control: a piece of no length draws a segment of no length, whose velocity is nothing
#guard ((⟨⟨0, 0⟩, 0, 8, [⟨0, 0⟩]⟩ : Tube).cubics.head?.map (·.velocity 1)) = some Vec.zero

/-! ## Stretches, partings and docks -/

-- a stretch of an easing at each end is sampled at eight points over each easing and one every
-- eight along its middle (Outline.lean's `stations`): 9 + 9 + 3 places for a length of 60
#guard (Stretch.stations ⟨60, 22, 26, 22, 15⟩).length = 21
-- one all easing, 17 places; one with no easing, 13
#guard (Stretch.stations ⟨20, 22, 26, 22, 15⟩).length = 17
#guard (Stretch.stations ⟨20, 22, 26, 22, 0⟩).length = 13
-- the width of a stretch is its start at its start, its top along its middle and its end at its end
#guard let s : Stretch := ⟨60, 22, 26, 18, 15⟩; s.width 0 = 22 ∧ s.width 30 = 26 ∧ s.width 60 = 18
-- a parting of a gap under `gap` has its ends eased down: half the radius at half the gap
#guard partRadius 2 11 4 = 11 / 2 ∧ partRadius 0 11 4 = 0 ∧ partRadius 8 11 4 = 11

/-- lean4-effect4's crotch: a branch 22 wide leaves a pipe 22 wide on its tangent and turns 45°
away (Outline.lean's guard). -/
def body : Tube := straight ⟨20, 60⟩ 0 22 260
def branch : Tube := ⟨⟨60, 60⟩, 0, 22, [⟨26 * pi / 4, -(pi / 4)⟩, ⟨34, 0⟩, ⟨26 * pi / 4, pi / 4⟩, ⟨60, 0⟩]⟩

-- it gets a fillet, the widest of the even radii up to 18 that fits: 8, since the branch's edge
-- runs 17.3 from the pipe's once it is parallel to it
#guard (crotch body branch [18, 16, 14, 12, 10, 8, 6, 4, 2]).map (·.radius) = some 8
-- control: no fillet of 10 fits there
#guard (crotch body branch [10]).isNone
-- the inset crotch for a casing of one line has its centre where the crotch has it
#guard ((crotch body branch [8] 1).map (·.centre)) = ((crotch body branch [8]).map (·.centre))

/-- Reader: the fillet of the crotch stands its radius off the pipe's edge. -/
example (f : Fillet) (h : fillet ⟨60, 60⟩ (Angle.dir 0) 11 (-1) branch 11 1 8 = some f) :
    f.onBody = f.centre - Vec.scale (8 + 0) (Vec.scale (-1) (Angle.dir 0).perp) :=
  (fillet_touches h).1

/-! ## Motion -/

/-- A track that bends the run into the half turn. -/
def bend : Track Nat := ⟨0, .bend run halfTurn none, {}⟩

/-- Reader: once its transition is over, the bend stands at the half turn, padded. -/
example : bend.at 1000 = (Change.bend run halfTurn none).stop :=
  Track.at_end bend 1000 (by decide) Whatwg.Svg.Scene.Easing.proper_linear

-- a swell starts at its base and rises to its peak at the middle
#guard (Change.swell 22 4).at 0 = .width 22 ∧ (Change.swell 22 4).at 500 = .width 26

/-- Reader: a stroke under a track of another key is itself. -/
example (m : Mark Nat) (h : m.key = 1) : m.under [bend] 500 = m :=
  under_none Mark.key Mark.apply m [bend] 500 (by rw [h]; decide)

/-! ## A dock at a right angle is the collar -/

/-- A line 8 wide that leaves a surface at a right angle, upwards from the origin. -/
def up : Tube := ⟨⟨0, 0⟩, -(pi / 2), 8, [⟨40, 0⟩]⟩

-- the dock's fillets of radius 6 touch the surface and the line exactly where the quarter turns of
-- `Stroke.collar ⟨0, 0⟩ 8 6 false` do: (-4, -6) to (-10, 0) and (4, -6) to (10, 0)
#guard (fillet ⟨0, 5⟩ (Angle.dir 0) 5 (-1) up 4 (-1) 6).map (fun f => (f.onBranch, f.onBody)) =
    some (⟨-4, -6⟩, ⟨-10, 0⟩) ∧
  (fillet ⟨0, 5⟩ (Angle.dir 0) 5 (-1) up 4 1 6).map (fun f => (f.onBranch, f.onBody)) =
    some (⟨4, -6⟩, ⟨10, 0⟩)
-- and its first handle is the collar's to within `10⁻⁴`, the collar's `kappa` being rounded at
-- four places where the dock's handle is the quarter circle's
#guard match (fillet ⟨0, 5⟩ (Angle.dir 0) 5 (-1) up 4 (-1) 6), (Stroke.collar ⟨0, 0⟩ 8 6 false).head? with
  | some f, some c =>
    let a := arcAround f.centre f.onBranch f.onBody
    ((a.p1.y - c.p1.y) * 10 ^ 4 < 1 ∧ (c.p1.y - a.p1.y) * 10 ^ 4 < 1 ∧ a.p1.x = c.p1.x : Bool)
  | _, _ => false

end WhatwgTest.Svg.Tube
