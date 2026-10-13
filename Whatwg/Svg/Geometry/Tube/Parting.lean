import Whatwg.Svg.Geometry.Tube.Stretch

/-!
# Whatwg.Svg.Geometry.Tube.Parting

Owner: an air gap that parts a body into two round ends (slice S23 of `docs/SVG-PACKAGE-PLAN.md`;
ruling SV-121). The owner's words: joins "not necessarily by solid trans forms but by airgaps for
some semantics". Two bodies kept apart by an air gap share nothing, and each end that faces the gap
is round. The kit follows lean4-effect4's `partCubics` and `ringCubics` of
`tools/Tools/View/Tube/Outline.lean` at its commit `fb74420d0`, on anchors.

**A parting** (`Tube.parting`): the ground between two round ends of a body that face each other
across the gap `len`, the middle of the gap `at + len / 2` along the tube. It is drawn over the
body, in the ground: a band across the body, `margin` past each edge, less a half disc at each end
of the gap. Each end is a half circle of the body's half width, eased down to nothing as the gap
closes under `gap` (`partRadius`), so a valve that opens fuses its two ends into one body. Ten
segments at every size, the gap of no length included (`length_parting`), so a browser carries
its path from one moment to the next.

**The rings of a parting** (`Tube.rings`): the line of ink, `line` wide, round each round end, as a
closed half ring: for the look of lean4-effect4's docs, where a body is a ground fill inside a line
of ink. An end of less than three lines' radius has a ring of no width: it is still fusing, or just
parting. Six segments each.

The two parted bodies themselves are `t.cut` of `Whatwg/Svg/Geometry/Tube.lean` with a round cap at
the gap, which `Whatwg/Svg/Geometry/Tube/Body.lean` draws: the way to draw a gap that never closes.

The laws: a parting and each ring are closed, and a tube that starts at a moved point has them
moved (`parting_move`, `rings_move`).

What this module does not claim: that the band of a parting covers the body on a tube that bends
across the gap: it is straight, along the tube's direction at the middle of the gap.
-/

namespace Whatwg.Svg.Value

namespace Tube

/-- **The radius of a parting's round ends**: the half width, eased down to nothing as the gap
closes under `gap`. -/
def partRadius (len half gap : Rat) : Rat :=
  if gap ≤ 0 then half else half * max 0 (min len gap) / gap

/-- The anchors of a straight segment's start: its handle ahead a third of the way to `b`. -/
def lineAhead (a b : Vec) : Vec := Vec.scale (1 / 3) (b - a)

/-- **The anchors of a parting** round its middle `c`, its direction `d` and normal `n`. -/
def partingAnchors (c d n : Vec) (len r h : Rat) : List Anchor :=
  let k := Cubic.kappa * r
  let hl := max 0 len / 2
  let a := c - Vec.scale (hl + r) d
  let b := c + Vec.scale (hl + r) d
  let tl := a - Vec.scale h n
  let tr := b - Vec.scale h n
  let bl := a + Vec.scale h n
  let br := b + Vec.scale h n
  let bt := b - Vec.scale r n
  let bm := b - Vec.scale r d
  let bb := b + Vec.scale r n
  let at_ := a - Vec.scale r n
  let am := a + Vec.scale r d
  let ab := a + Vec.scale r n
  [⟨tl, lineAhead at_ tl, lineAhead tl tr⟩, ⟨tr, lineAhead tl tr, lineAhead tr bt⟩,
    ⟨bt, lineAhead tr bt, Vec.scale (-k) d⟩, ⟨bm, Vec.scale k n, Vec.scale k n⟩,
    ⟨bb, Vec.scale k d, lineAhead bb br⟩, ⟨br, lineAhead bb br, lineAhead br bl⟩,
    ⟨bl, lineAhead br bl, lineAhead bl ab⟩, ⟨ab, lineAhead bl ab, Vec.scale k d⟩,
    ⟨am, Vec.scale (-k) n, Vec.scale (-k) n⟩, ⟨at_, Vec.scale (-k) d, lineAhead at_ tl⟩]

/-- **A parting** of a body `width` wide: the ground between two round ends that face each other
across `len`, the middle of the gap `at + len / 2` along the tube, reaching `margin` past each edge,
its ends eased down as the gap closes under `gap`. Ten segments at every size. -/
def parting (t : Tube) (at_ len width gap : Rat) (margin : Rat := 1) (places : Nat := 12) :
    List Cubic :=
  let f := t.frameAt (at_ + max 0 len / 2) places
  let d := Angle.dir f.2 places
  Anchor.loop (partingAnchors f.1 d d.perp len (partRadius len (width / 2) gap) (width / 2 + margin))

/-- **The anchors of a half ring** round the centre `o`, facing the way `sg d` points: the outer
half circle of radius `r` from its top to its bottom, across to the inner one of radius `ri`, back
along it, and across to the start. -/
def ringAnchors (o d n : Vec) (sg r ri : Rat) : List Anchor :=
  let k := Cubic.kappa * r
  let ki := Cubic.kappa * ri
  let top := o - Vec.scale r n
  let mid := o + Vec.scale (sg * r) d
  let bot := o + Vec.scale r n
  let topi := o - Vec.scale ri n
  let midi := o + Vec.scale (sg * ri) d
  let boti := o + Vec.scale ri n
  [⟨top, lineAhead topi top, Vec.scale (sg * k) d⟩, ⟨mid, Vec.scale k n, Vec.scale k n⟩,
    ⟨bot, Vec.scale (-(sg * k)) d, lineAhead bot boti⟩, ⟨boti, lineAhead bot boti, Vec.scale (sg * ki) d⟩,
    ⟨midi, Vec.scale (-ki) n, Vec.scale (-ki) n⟩, ⟨topi, Vec.scale (-(sg * ki)) d, lineAhead topi top⟩]

/-- **The rings of a parting**: the line of ink `line` wide round each of its two round ends, as two
closed half rings; an end of less than three lines' radius has a ring of no width. -/
def rings (t : Tube) (at_ len width gap line : Rat) (places : Nat := 12) : List (List Cubic) :=
  let f := t.frameAt (at_ + max 0 len / 2) places
  let d := Angle.dir f.2 places
  let n := d.perp
  let r := partRadius len (width / 2) gap
  let ri := if r < 3 * line then r else r - line
  let hl := max 0 len / 2
  [Anchor.loop (ringAnchors (f.1 + Vec.scale (hl + r) d) d n (-1) r ri),
    Anchor.loop (ringAnchors (f.1 - Vec.scale (hl + r) d) d n 1 r ri)]

/-! ## Laws -/

/-- **A parting is closed.** -/
theorem closed_parting (t : Tube) (at_ len width gap margin : Rat) (places : Nat) :
    Cubic.Closed (t.parting at_ len width gap margin places) = true := by
  unfold parting
  exact Anchor.closed_loop _

/-- **A parting is ten segments**, at every size, the gap of no length included. -/
theorem length_parting (t : Tube) (at_ len width gap margin : Rat) (places : Nat) :
    (t.parting at_ len width gap margin places).length = 10 := by
  simp only [parting, length_loop, partingAnchors, List.length_cons, List.length_nil]

/-- **Every ring of a parting is closed.** -/
theorem closed_rings (t : Tube) (at_ len width gap line : Rat) (places : Nat) :
    ∀ cs ∈ t.rings at_ len width gap line places, Cubic.Closed cs = true := by
  intro cs hcs
  simp only [rings, List.mem_cons, List.not_mem_nil, or_false] at hcs
  rcases hcs with rfl | rfl <;> exact Anchor.closed_loop _

/-- The anchors of a parting round a moved middle are the anchors, moved. -/
theorem partingAnchors_move (c d n v : Vec) (len r h : Rat) :
    partingAnchors (c + v) d n len r h = (partingAnchors c d n len r h).map (Anchor.move v) := by
  have e1 : ∀ (p : Vec) (k : Rat) (w : Vec), p + v - Vec.scale k w = p - Vec.scale k w + v := fun p k w => by
    apply Vec.ext <;> simp only [Vec.add_def, Vec.sub_def, Vec.scale] <;> grind
  have e2 : ∀ (p : Vec) (k : Rat) (w : Vec), p + v + Vec.scale k w = p + Vec.scale k w + v := fun p k w =>
    Vec.add_right_comm _ _ _
  have e3 : ∀ (a b : Vec), lineAhead (a + v) (b + v) = lineAhead a b := fun a b => by
    simp only [lineAhead]
    congr 1
    apply Vec.ext <;> simp only [Vec.add_def, Vec.sub_def] <;> grind
  simp only [partingAnchors, e1, e2, e3, List.map_cons, List.map_nil, Anchor.move]

/-- **A tube that starts at a moved point has the moved parting.** -/
theorem parting_move (t : Tube) (v : Vec) (at_ len width gap margin : Rat) (places : Nat) :
    ({ t with start := t.start + v } : Tube).parting at_ len width gap margin places =
      (t.parting at_ len width gap margin places).map (Cubic.move v) := by
  simp only [parting, frameAt_move]
  rw [partingAnchors_move, Anchor.loop_move]

/-- The anchors of a half ring round a moved centre are the anchors, moved. -/
theorem ringAnchors_move (o d n v : Vec) (sg r ri : Rat) :
    ringAnchors (o + v) d n sg r ri = (ringAnchors o d n sg r ri).map (Anchor.move v) := by
  have e1 : ∀ (p : Vec) (k : Rat) (w : Vec), p + v - Vec.scale k w = p - Vec.scale k w + v := fun p k w => by
    apply Vec.ext <;> simp only [Vec.add_def, Vec.sub_def, Vec.scale] <;> grind
  have e2 : ∀ (p : Vec) (k : Rat) (w : Vec), p + v + Vec.scale k w = p + Vec.scale k w + v := fun p k w =>
    Vec.add_right_comm _ _ _
  have e3 : ∀ (a b : Vec), lineAhead (a + v) (b + v) = lineAhead a b := fun a b => by
    simp only [lineAhead]
    congr 1
    apply Vec.ext <;> simp only [Vec.add_def, Vec.sub_def] <;> grind
  simp only [ringAnchors, e1, e2, e3, List.map_cons, List.map_nil, Anchor.move]

/-- **A tube that starts at a moved point has the rings of its parting, moved.** -/
theorem rings_move (t : Tube) (v : Vec) (at_ len width gap line : Rat) (places : Nat) :
    ({ t with start := t.start + v } : Tube).rings at_ len width gap line places =
      (t.rings at_ len width gap line places).map (List.map (Cubic.move v)) := by
  have e1 : ∀ (p : Vec) (k : Rat) (w : Vec), p + v - Vec.scale k w = p - Vec.scale k w + v := fun p k w => by
    apply Vec.ext <;> simp only [Vec.add_def, Vec.sub_def, Vec.scale] <;> grind
  have e2 : ∀ (p : Vec) (k : Rat) (w : Vec), p + v + Vec.scale k w = p + Vec.scale k w + v := fun p k w =>
    Vec.add_right_comm _ _ _
  simp only [rings, frameAt_move, e1, e2, ringAnchors_move, List.map_cons, List.map_nil, Anchor.loop_move]

end Tube

end Whatwg.Svg.Value
