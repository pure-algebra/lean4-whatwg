import Whatwg.Svg.Geometry.Ribbon.Laws
import Whatwg.Svg.Scene.Network

/-!
# Whatwg.Svg.Geometry.Ribbon.Channel

Owner: the ribbon of a placed link of a flow network (slice S22 of
`docs/SVG-PACKAGE-PLAN.md`; asks W17 and W18). `Whatwg/Svg/Scene/Network.lean` lays out a
network in whole units and gives each link as a `Channel`: the band where it leaves its source
and the band where it enters its target, each on an upright line. It says that it does not
draw the ribbon, which is a curve of the exact geometry. This module is that seam.

- `Ribbon.Cut.ofBand s b`: the cut of a ribbon that passes a band towards the greater `x`, on a
  grid of `1 / s`: its left lip at the top of the band and its right lip at the bottom.
- `Ribbon.ofChannel s c reach`: **the ribbon of a link**: the link along `x` from the cut of
  its band at the source to the cut of its band at the target.

What the laws say:

- `ofChannel_rights`, `ofChannel_lefts`: the two edges of the ribbon are the bumps between the
  two lower ends and between the two upper ends of the link (`Channel.lower`,
  `Channel.upper`), read as exact points.
- `closed_ofChannel`: its outline is a chain that ends where it starts.
- `ofChannel_within`: it stays in every box that holds its four ends, for a reach from `0` to
  `1`.
- `ofChannel_move`: the ribbon of a link moved by whole units is the ribbon, moved.

What this module does not claim: that the cuts of the links at one side of a node tile, which
is `Network.outs_stacked` of `Whatwg/Svg/Scene/Network/Laws.lean` in whole units and is not
carried across here; a link between columns that are not neighbours.
-/

namespace Whatwg.Svg.Value

open Whatwg.Svg.Scene (IVec IBox Moves)
open Whatwg.Svg.Scene.Network (Channel)

namespace Ribbon

/-- **The cut of a band** of whole units on an upright line, on a grid of `1 / s`, for a
ribbon that passes it towards the greater `x`: its left lip at the top of the band and its
right lip at the bottom. -/
def Cut.ofBand (s : Nat) (b : IBox) : Cut :=
  Cut.ofLips (Vec.ofGrid s ⟨b.x0, b.y0⟩) (Vec.ofGrid s ⟨b.x0, b.y1⟩)

/-- **The ribbon of a placed link of a flow network**: the link along `x` from its band at the
source to its band at the target, on a grid of `1 / s`. -/
def ofChannel {ε : Type} (s : Nat) (c : Channel ε) (reach : Rat := 1 / 2) : Ribbon :=
  link (.bumpX reach) (Cut.ofBand s c.out) (Cut.ofBand s c.into)

/-- The cut of a band lies along `y`. -/
theorem Cut.ofBand_half_x (s : Nat) (b : IBox) : (Cut.ofBand s b).half.x = 0 := by
  simp only [Cut.ofBand, Cut.ofLips, Vec.ofGrid, Vec.scale, Vec.sub_def]
  grind

variable {ε : Type}

/-- **The right edge of the ribbon of a link is the bump between its two lower ends.** -/
theorem ofChannel_rights (s : Nat) (c : Channel ε) (reach : Rat) :
    (ofChannel s c reach).rights =
      (Curve.bumpX reach).pair (Vec.ofGrid s c.lower.1) (Vec.ofGrid s c.lower.2) := by
  rw [ofChannel, link_bumpX_rights reach _ _
    ((Cut.ofBand_half_x s c.out).trans (Cut.ofBand_half_x s c.into).symm)]
  show (Curve.bumpX reach).pair (Cut.ofLips _ _).right (Cut.ofLips _ _).right = _
  rw [Cut.ofLips_right, Cut.ofLips_right]
  rfl

/-- **The left edge of the ribbon of a link is the bump between its two upper ends.** -/
theorem ofChannel_lefts (s : Nat) (c : Channel ε) (reach : Rat) :
    (ofChannel s c reach).lefts =
      (Curve.bumpX reach).pair (Vec.ofGrid s c.upper.1) (Vec.ofGrid s c.upper.2) := by
  rw [ofChannel, link_bumpX_lefts reach _ _
    ((Cut.ofBand_half_x s c.out).trans (Cut.ofBand_half_x s c.into).symm)]
  show (Curve.bumpX reach).pair (Cut.ofLips _ _).left (Cut.ofLips _ _).left = _
  rw [Cut.ofLips_left, Cut.ofLips_left]
  rfl

/-- The outline of the ribbon of a link is a chain that ends where it starts. -/
theorem closed_ofChannel (s : Nat) (c : Channel ε) (reach : Rat) :
    Cubic.Closed (ofChannel s c reach).outline = true :=
  closed_outline _ (joined_link_bumpX reach _ _)

/-- **The ribbon of a link stays in every box that holds its four ends**, for a reach from `0`
to `1`: the box of every segment of its outline lies in that box. -/
theorem ofChannel_within (s : Nat) (c : Channel ε) {reach : Rat} {B : Box} (h0 : 0 ≤ reach)
    (h1 : reach ≤ 1) (hu1 : B.Contains (Vec.ofGrid s c.upper.1))
    (hl1 : B.Contains (Vec.ofGrid s c.lower.1)) (hu2 : B.Contains (Vec.ofGrid s c.upper.2))
    (hl2 : B.Contains (Vec.ofGrid s c.lower.2)) (seg : Cubic)
    (h : seg ∈ (ofChannel s c reach).outline) : B.Includes seg.box := by
  refine link_bumpX_within reach _ _
    ((Cut.ofBand_half_x s c.out).trans (Cut.ofBand_half_x s c.into).symm) h0 h1 ?_ ?_ ?_ ?_ seg h
  · show B.Contains (Cut.ofLips _ _).left
    rw [Cut.ofLips_left]
    exact hu1
  · show B.Contains (Cut.ofLips _ _).right
    rw [Cut.ofLips_right]
    exact hl1
  · show B.Contains (Cut.ofLips _ _).left
    rw [Cut.ofLips_left]
    exact hu2
  · show B.Contains (Cut.ofLips _ _).right
    rw [Cut.ofLips_right]
    exact hl2

/-- The cut of a band moved by whole units is the cut, moved. -/
theorem Cut.ofBand_move (s : Nat) (k : IVec) (b : IBox) :
    Cut.ofBand s (Moves.move k b) = (Cut.ofBand s b).move (Vec.ofGrid s k) := by
  show Cut.ofLips (Vec.ofGrid s (⟨b.x0, b.y0⟩ + k)) (Vec.ofGrid s (⟨b.x0, b.y1⟩ + k)) = _
  rw [Vec.ofGrid_add, Vec.ofGrid_add, Cut.ofLips_move]
  rfl

/-- **The ribbon of a link moved by whole units is the ribbon, moved.** -/
theorem ofChannel_move (s : Nat) (k : IVec) (c : Channel ε) (reach : Rat) :
    ofChannel s (Moves.move k c) reach = (ofChannel s c reach).move (Vec.ofGrid s k) := by
  show link (.bumpX reach) (Cut.ofBand s (Moves.move k c.out))
    (Cut.ofBand s (Moves.move k c.into)) = _
  rw [Cut.ofBand_move, Cut.ofBand_move, link_move]
  rfl

end Ribbon

end Whatwg.Svg.Value
