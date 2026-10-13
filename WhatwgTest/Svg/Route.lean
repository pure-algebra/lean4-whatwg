import Whatwg.Svg.Geometry.Tube.Route

/-!
# WhatwgTest.Svg.Route

The battery of graph edges as tubes, slice S24 (`Whatwg/Svg/Geometry/Tube/Route.lean`). Each line is a
reader (a law at a real carrier), a control (a red case that shows why a premise stands or where a law
stops) or a finite evaluation that no theorem covers.
-/

namespace WhatwgTest.Svg.Route

open Whatwg.Svg.Value
open Whatwg.Svg.Value.Tube

def pi : Rat := Angle.pi

/-- An edge from a port at the origin, leaving downwards, to a port 40 across and 120 down. -/
def edge : Option Tube := route ⟨⟨0, 0⟩, pi / 2⟩ ⟨⟨40, 120⟩, pi / 2⟩ 6 24 (pi / 2) 12

/-- Reader: it arrives on the heading it left with, square to the far box's side. -/
example (t : Tube) (h : edge = some t) : t.finishHeading = t.heading := route_finishHeading h

/-- Reader: it keeps the bend law at 24. -/
example (t : Tube) (h : edge = some t) : t.Bends 24 :=
  route_bends (by grind) (by grind) h

-- it ends at the far port, to within the rounding of its turn's tangent and its directions
#guard edge.map (fun t => let e := t.finish - ⟨40, 120⟩; decide (e.normSq * (10 : Rat) ^ 12 < 1)) = some true
-- an offset of 40 is made by two arcs of 24 alone, with no run between them
#guard edge.map (fun t => decide ((t.pieces.getD 2 default).len * 1000000 < 1)) = some true
-- control: a far port only 30 ahead leaves no room for the S and its stub
#guard (route ⟨⟨0, 0⟩, pi / 2⟩ ⟨⟨40, 30⟩, pi / 2⟩ 6 24 (pi / 2) 12).isNone
-- ports in line: no turn, no run, and those pieces of no length are left out: two straight stubs
#guard (route ⟨⟨0, 0⟩, pi / 2⟩ ⟨⟨0, 120⟩, pi / 2⟩ 6 24 (pi / 2) 12).map (·.pieces) = some [⟨12, 0⟩, ⟨108, 0⟩]

/-- Reader: every piece of the edge is longer than nothing. -/
example (t : Tube) (h : edge = some t) : ∀ p ∈ t.pieces, 0 < p.len := route_pos (by grind) (by grind) h

-- a split of a trunk of 20 into halves: da Vinci's arms of `20 / √2`, to the rounding of the root, and
-- the sum's of 10
#guard splitWidth 20 (1 / 2) = 20 * 707106 / 1000000 ∧ splitWidth 20 (1 / 2) false = 10

/-- Reader: the arms' squares add to no more than the trunk's. -/
example : splitWidth 20 (1 / 2) true 6 * splitWidth 20 (1 / 2) true 6 +
    splitWidth 20 (1 - 1 / 2) true 6 * splitWidth 20 (1 - 1 / 2) true 6 ≤ 20 * 20 :=
  splitWidth_square_le 20 (1 / 2) 6 (by grind) (by grind)

-- the angled wye at Murray's 75°: every notch the smooth minimum, so its three crotches are G2
#guard (split ⟨0, 48⟩ 0 20 40 (1 / 2)).2.2.2.map (fun (n : Notch) => (n.blend n.band n.radius).map (·.kind)) =
  [some .smin, some .smin, some .smin, none, none]
-- the tangential split, as lean4-effect4's `parallel`: the Hermite cubic outside, from the trunk's
-- straight wall into each arm's arc, and the ball between the arms, which are arcs there
#guard (split ⟨0, 48⟩ 0 20 40 (1 / 2) .tangential).2.2.2.map (fun (n : Notch) => (n.blend n.band n.radius).map (·.kind)) =
  [some .ball, some .hermite, some .hermite, none, none]

/-- A frame's side, a straight body of no width along `y = 120`, and the edge's end on it. -/
def frame : Tube := straight ⟨-20, 120⟩ 0 0 100

-- the arrival: both sides of the edge's last stub docked on the frame by the smooth minimum
#guard edge.map (fun t => (Join.arrival frame t (-1)).map (fun (n : Notch) => (n.blend n.band n.radius).map (·.kind))) =
  some [some .smin, some .smin]
-- with the flare a half of the rule's, smaller at the target than at the source: each corner's band is
-- half the rule's, and it touches the frame half as far from the corner
#guard edge.map (fun t => (Join.arrival frame t (-1)).map fun (n : Notch) =>
    match n.blend n.band n.radius, n.blend (n.band / 2) (n.radius / 2) with
    | some b, some h => decide (h.size * 2 = b.size ∧ (h.touch₂ - h.corner).normSq * 4 = (b.touch₂ - b.corner).normSq)
    | _, _ => false) = some [true, true]

-- the bend guard of lean4-effect4's proportion: its bend of 24 is more than half of every body, 10, 14,
-- 20 and 28; control: a body of 50 would reverse its inner parallel at that bend
#guard bendGuard 24 [10, 14, 20, 28] ∧ !bendGuard 24 [10, 14, 20, 28, 50]

/-- Reader: the edge, 6 wide and guarded at 24, is firm at its half width on both sides. -/
example (t : Tube) (h : edge = some t) (hw : t.width = 6) : t.Firm (t.width / 2) ∧ t.Firm (-(t.width / 2)) := by
  have hg : bendGuard 24 [6] = true := by
    simp only [bendGuard, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
    grind
  exact bendGuard_firm (bend := 24) hg (by rw [hw]; exact List.mem_singleton_self _) (by grind)
    (route_pos (by grind) (by grind) h) (route_bends (by grind) (by grind) h)

end WhatwgTest.Svg.Route
