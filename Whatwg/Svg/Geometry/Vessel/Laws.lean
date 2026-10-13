import Whatwg.Svg.Geometry.Vessel
import Whatwg.Svg.Geometry.Ribbon.Laws
import Whatwg.Svg.Geometry.Grid

/-!
# Whatwg.Svg.Geometry.Vessel.Laws

Owner: the laws of a vessel (slice S22 of `docs/SVG-PACKAGE-PLAN.md`; ask W22). The definitions
are in `Whatwg/Svg/Geometry/Vessel.lean`.

- **The hull is a closed outline in its box** (`closed_hull`, `hull_within`).
- **The hull holds the room.** The room is in the box of the hull (`around_includes`,
  `ofRoom_holds` for a room of whole units), and **no point of the outline is inside the room**
  (`hull_clear`), where the vessel clears the room. A vessel around a room clears it where its
  two margins are together no less than its radius (`around_clears`). The law of a corner under
  it is general: a rounded corner stays as near its corner, along the axes, as its two ends are
  (`Cubic.corner_taxi_le`).
- **An opening lies on the edge it is given** (`outlet_on_edge`): both lips of its cut are on
  the straight part of its side, moved in by the inset, where the opening fits. **It is as wide
  as the ribbon that meets it** (`outlet_span`): its lips are its width apart along the side.
- **A collar stands on its opening** (`flare_inlet`, `flareStart_outlet`): a ribbon that ends
  at the inlet `reach` outside, with a collar of that run, ends at the middle of the opening,
  wider by the collar; and so for one that starts at the outlet.
- **Moved** (`hull_move`, `outlet_move`, `inlet_move`, `wall_move`, `around_move`, `fit_move`,
  `straight_move`, `fits_move`): a moved vessel has the hull, the cuts and the wall of the
  vessel, moved, and the same openings fit it.
- **The wall** (`wall_chained`, `wall_nil`): every chain of a wall is a chain, for every list
  of openings, and with no opening the wall is the hull. A wall is read from a list of
  segments and gaps: `Linked` is what `Cubic.Chained` is of a list of segments, and the chains
  between the gaps of a linked list are chains (`chained_chains`).

- **A vessel as a thing that moves** (`commutes_hull`, `commutes_wall`, `commutes_outlet`): a
  vessel is an instance of `Moves` of `Whatwg/Svg/Scene/Moves.lean`, and its hull, its wall and
  its cuts commute with every move.

What this module does not claim. Three things are so on the vessels that
`WhatwgTest/Html/SvgRibbon.lean` evaluates and are not proved here: that the chains of a wall
end at the lips of its openings; that they are as many as the openings that make a gap; and
that every segment of a wall lies in the box of the hull. Nor that the room is inside the hull
as a region: see the header of the definitions.
-/

namespace Whatwg.Svg.Value

open Whatwg.Svg.Scene (IBox IVec)

/-! ## For the other modules

Three laws of the distance along the axes, and one of a rounded corner. Their place is beside
`Vec.taxi_move` and `Cubic.corner_within`. -/

namespace Vec

/-- A distance along the axes is not negative. -/
theorem taxi_nonneg (a b : Vec) : 0 ≤ a.taxi b := by
  simp only [taxi]
  grind

/-- A point is no way from itself. -/
theorem taxi_self (a : Vec) : a.taxi a = 0 := by
  simp only [taxi]
  grind

/-- **A step between two points is no further from a third, along the axes, than the further of
the two.** -/
theorem taxi_lerp_le (o p q : Vec) {s m : Rat} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hp : p.taxi o ≤ m)
    (hq : q.taxi o ≤ m) : (p.lerp q s).taxi o ≤ m := by
  have h1' : 0 ≤ 1 - s := by grind
  simp only [taxi] at hp hq
  have px1 : (1 - s) * (p.x - o.x) ≤ (1 - s) * max (p.x - o.x) (o.x - p.x) :=
    Rat.mul_le_mul_of_nonneg_left (by grind) h1'
  have px2 : (1 - s) * (o.x - p.x) ≤ (1 - s) * max (p.x - o.x) (o.x - p.x) :=
    Rat.mul_le_mul_of_nonneg_left (by grind) h1'
  have py1 : (1 - s) * (p.y - o.y) ≤ (1 - s) * max (p.y - o.y) (o.y - p.y) :=
    Rat.mul_le_mul_of_nonneg_left (by grind) h1'
  have py2 : (1 - s) * (o.y - p.y) ≤ (1 - s) * max (p.y - o.y) (o.y - p.y) :=
    Rat.mul_le_mul_of_nonneg_left (by grind) h1'
  have qx1 : s * (q.x - o.x) ≤ s * max (q.x - o.x) (o.x - q.x) :=
    Rat.mul_le_mul_of_nonneg_left (by grind) h0
  have qx2 : s * (o.x - q.x) ≤ s * max (q.x - o.x) (o.x - q.x) :=
    Rat.mul_le_mul_of_nonneg_left (by grind) h0
  have qy1 : s * (q.y - o.y) ≤ s * max (q.y - o.y) (o.y - q.y) :=
    Rat.mul_le_mul_of_nonneg_left (by grind) h0
  have qy2 : s * (o.y - q.y) ≤ s * max (q.y - o.y) (o.y - q.y) :=
    Rat.mul_le_mul_of_nonneg_left (by grind) h0
  have mp := Rat.mul_le_mul_of_nonneg_left hp h1'
  have mq := Rat.mul_le_mul_of_nonneg_left hq h0
  simp only [taxi, lerp]
  generalize max (p.x - o.x) (o.x - p.x) = ax at *
  generalize max (p.y - o.y) (o.y - p.y) = ay at *
  generalize max (q.x - o.x) (o.x - q.x) = bx at *
  generalize max (q.y - o.y) (o.y - q.y) = by' at *
  grind

end Vec

namespace Cubic

/-- A segment whose four points are within `m` of a point, along the axes, stays within `m` of
it. -/
theorem taxi_pointAt_le (o : Vec) (c : Cubic) {m t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (c0 : c.p0.taxi o ≤ m) (c1 : c.p1.taxi o ≤ m) (c2 : c.p2.taxi o ≤ m) (c3 : c.p3.taxi o ≤ m) :
    (c.pointAt t).taxi o ≤ m :=
  Vec.taxi_lerp_le o _ _ h0 h1
    (Vec.taxi_lerp_le o _ _ h0 h1 (Vec.taxi_lerp_le o _ _ h0 h1 c0 c1)
      (Vec.taxi_lerp_le o _ _ h0 h1 c1 c2))
    (Vec.taxi_lerp_le o _ _ h0 h1 (Vec.taxi_lerp_le o _ _ h0 h1 c1 c2)
      (Vec.taxi_lerp_le o _ _ h0 h1 c2 c3))

/-- **A rounded corner stays as near its corner as its two ends are**, along the axes, for a
roundness from `0` to `1`. So the quarter turn of radius `r` about a corner of a box is within
`r` of that corner: it lies in the triangle that the straight cut between its ends takes off
the box. -/
theorem corner_taxi_le (a o e : Vec) {k t m : Rat} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (h0 : 0 ≤ t)
    (h1 : t ≤ 1) (ha : a.taxi o ≤ m) (he : e.taxi o ≤ m) :
    ((corner a o e k).pointAt t).taxi o ≤ m := by
  have hm : 0 ≤ m := Rat.le_trans (Vec.taxi_nonneg a o) ha
  have ho : o.taxi o ≤ m := by
    rw [Vec.taxi_self]
    exact hm
  exact taxi_pointAt_le o _ h0 h1 ha (Vec.taxi_lerp_le o a o hk0 hk1 ha ho)
    (Vec.taxi_lerp_le o e o hk0 hk1 he ho) he

end Cubic

namespace Vessel

/-! ## The hull -/

/-- The hull is a chain that ends where it starts. -/
theorem closed_hull (v : Vessel) (k : Rat) : Cubic.Closed (v.hull k) = true :=
  Cubic.closed_roundRect _ _ _

/-- **The hull stays in its box**: the box of each of its sides and corners, for a roundness
from `0` to `1` and a box that is not inside out. -/
theorem hull_within (v : Vessel) (k : Rat) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hx : v.box.x0 ≤ v.box.x1)
    (hy : v.box.y0 ≤ v.box.y1) (c : Cubic) (h : c ∈ v.hull k) : v.box.Includes c.box :=
  Cubic.roundRect_within v.box v.radius k hk0 hk1 hx hy c h

/-- **The hull of a moved vessel is the hull, moved.** -/
theorem hull_move (d : Vec) (v : Vessel) (k : Rat) :
    (v.move d).hull k = (v.hull k).map (Cubic.move d) :=
  Cubic.roundRect_move d v.box v.radius k

/-- A moved vessel has the corners of the vessel. -/
theorem fit_move (d : Vec) (v : Vessel) : (v.move d).fit = v.fit :=
  Cubic.fitRadius_move d v.box v.radius

/-- A moved vessel has the straight parts of the vessel. -/
theorem straight_move (d : Vec) (v : Vessel) (s : Side) : (v.move d).straight s = v.straight s := by
  cases s <;> simp only [straight, fit_move] <;>
    simp only [move, Box.width_move, Box.height_move]

/-- An opening fits a moved vessel exactly when it fits the vessel. -/
theorem fits_move (d : Vec) (v : Vessel) (o : Opening) : (v.move d).Fits o ↔ v.Fits o := by
  simp only [Fits, straight_move]

/-! ## The hull holds the room -/

/-- The vessel around a room has the room in its box, for margins that are not negative. -/
theorem around_includes (room : Box) (margin : Vec) (radius : Rat) (hx : 0 ≤ margin.x)
    (hy : 0 ≤ margin.y) : (around room margin radius).box.Includes room := by
  simp only [around, Box.Includes]
  grind

/-- The vessel around a moved room is the vessel, moved. -/
theorem around_move (d : Vec) (room : Box) (margin : Vec) (radius : Rat) :
    around (room.move d) margin radius = (around room margin radius).move d := by
  simp only [around, move, Box.move, Vessel.mk.injEq, Box.mk.injEq, and_true]
  grind

/-- **A vessel around a room clears it**, where the two margins are not negative and together
no less than the radius. -/
theorem around_clears (room : Box) (margin : Vec) (radius : Rat) (hx : 0 ≤ margin.x)
    (hy : 0 ≤ margin.y) (hr : radius ≤ margin.x + margin.y) :
    (around room margin radius).Clears room := by
  simp only [Clears, fit, Cubic.fitRadius, around, Box.Includes, Box.width, Box.height]
  grind

/-- **No point of the hull is inside the room**, where the vessel clears the room: not on a
side, which is on the box, and not on a corner, which stays within its radius of the corner of
the box while every point of the room is further from it. -/
theorem hull_clear (v : Vessel) (room : Box) (k : Rat) (hc : v.Clears room) (hk0 : 0 ≤ k)
    (hk1 : k ≤ 1) (c : Cubic) (h : c ∈ v.hull k) {t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ¬ (room.x0 < (c.pointAt t).x ∧ (c.pointAt t).x < room.x1 ∧ room.y0 < (c.pointAt t).y ∧
      (c.pointAt t).y < room.y1) := by
  obtain ⟨hinc, c1, c2, c3, c4⟩ := hc
  have f0 := Cubic.fitRadius_nonneg v.box v.radius
  simp only [hull, Cubic.roundRect, List.mem_cons, List.mem_nil_iff, or_false] at h
  simp only [fit] at c1 c2 c3 c4
  simp only [Box.Includes] at hinc
  generalize Cubic.fitRadius v.box v.radius = f at f0 c1 c2 c3 c4 h
  intro hin
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Cubic.line_pointAt] at hin
    simp only [Vec.lerp] at hin
    grind
  · have hq := Cubic.corner_taxi_le ⟨v.box.x1 - f, v.box.y0⟩ ⟨v.box.x1, v.box.y0⟩
      ⟨v.box.x1, v.box.y0 + f⟩ hk0 hk1 h0 h1 (m := f) (by simp only [Vec.taxi]; grind)
      (by simp only [Vec.taxi]; grind)
    simp only [Vec.taxi] at hq
    grind
  · rw [Cubic.line_pointAt] at hin
    simp only [Vec.lerp] at hin
    grind
  · have hq := Cubic.corner_taxi_le ⟨v.box.x1, v.box.y1 - f⟩ ⟨v.box.x1, v.box.y1⟩
      ⟨v.box.x1 - f, v.box.y1⟩ hk0 hk1 h0 h1 (m := f) (by simp only [Vec.taxi]; grind)
      (by simp only [Vec.taxi]; grind)
    simp only [Vec.taxi] at hq
    grind
  · rw [Cubic.line_pointAt] at hin
    simp only [Vec.lerp] at hin
    grind
  · have hq := Cubic.corner_taxi_le ⟨v.box.x0 + f, v.box.y1⟩ ⟨v.box.x0, v.box.y1⟩
      ⟨v.box.x0, v.box.y1 - f⟩ hk0 hk1 h0 h1 (m := f) (by simp only [Vec.taxi]; grind)
      (by simp only [Vec.taxi]; grind)
    simp only [Vec.taxi] at hq
    grind
  · rw [Cubic.line_pointAt] at hin
    simp only [Vec.lerp] at hin
    grind
  · have hq := Cubic.corner_taxi_le ⟨v.box.x0, v.box.y0 + f⟩ ⟨v.box.x0, v.box.y0⟩
      ⟨v.box.x0 + f, v.box.y0⟩ hk0 hk1 h0 h1 (m := f) (by simp only [Vec.taxi]; grind)
      (by simp only [Vec.taxi]; grind)
    simp only [Vec.taxi] at hq
    grind

/-- **The vessel around a room of whole units holds every point of the room**, read as an
exact point, in the box of its hull: for a grid of more than no parts and margins that are not
negative. -/
theorem ofRoom_holds {s : Nat} (hs : 0 < s) (room : IBox) (margin : Vec) (radius : Rat)
    (hx : 0 ≤ margin.x) (hy : 0 ≤ margin.y) (p : IVec) (hp : room.Holds p) :
    (ofRoom s room margin radius).box.Contains (Vec.ofGrid s p) := by
  have h := rat_natCast_pos hs
  obtain ⟨a, b, c, d⟩ := hp
  have a' := Decimal.rat_div_le_div h (Rat.intCast_le_intCast.mpr a)
  have b' := Decimal.rat_div_le_div h (Rat.intCast_le_intCast.mpr (Int.le_of_lt b))
  have c' := Decimal.rat_div_le_div h (Rat.intCast_le_intCast.mpr c)
  have d' := Decimal.rat_div_le_div h (Rat.intCast_le_intCast.mpr (Int.le_of_lt d))
  simp only [ofRoom, around, Box.Contains, Vec.ofGrid]
  grind

/-! ## An opening -/

/-- **The cut of a ribbon that leaves a moved vessel is the cut, moved.** -/
theorem outlet_move (d : Vec) (v : Vessel) (o : Opening) (reach : Rat) :
    (v.move d).outlet o reach = (v.outlet o reach).move d := by
  apply Ribbon.Cut.ext
  · cases hs : o.side <;> apply Vec.ext <;>
      simp only [outlet, Ribbon.Cut.facing, Ribbon.Cut.move, middle, move, hs, Box.move, Box.top,
        Box.right, Box.bottom, Box.left, Vec.add_def, Vec.scale] <;> grind
  · rfl

/-- The cut of a ribbon that enters a moved vessel is the cut, moved. -/
theorem inlet_move (d : Vec) (v : Vessel) (o : Opening) (reach : Rat) :
    (v.move d).inlet o reach = (v.inlet o reach).move d := by
  rw [inlet, outlet_move]
  rfl

/-- **An opening is as wide as the ribbon that meets it**: the two lips of its cut are its
width apart, along its side. -/
theorem outlet_span (v : Vessel) (o : Opening) (reach : Rat) :
    (v.outlet o reach).right - (v.outlet o reach).left = Vec.scale o.width o.side.outward.perp := by
  apply Vec.ext <;>
    simp only [outlet, Ribbon.Cut.facing, Ribbon.Cut.right, Ribbon.Cut.left, Vec.add_def,
      Vec.sub_def, Vec.scale] <;> grind

/-- **An opening lies on the edge it is given**: both lips of its cut are on the straight part
of its side, moved in by its inset, where the opening fits. -/
theorem outlet_on_edge (v : Vessel) (o : Opening) (hf : v.Fits o) :
    ((v.edge o.side).move (o.inward o.inset)).Contains (v.outlet o).left ∧
      ((v.edge o.side).move (o.inward o.inset)).Contains (v.outlet o).right := by
  obtain ⟨side, width, offset, inset⟩ := o
  cases side <;>
    simp only [Fits, straight, Box.width, Box.height] at hf <;>
    simp only [outlet, Opening.inward, edge, middle, Side.outward, Side.axis, Ribbon.Cut.facing,
      Ribbon.Cut.left, Ribbon.Cut.right, Box.Contains, Box.move, Box.top, Box.right, Box.bottom,
      Box.left, Vec.perp, Vec.scale, Vec.add_def, Vec.sub_def] <;>
    grind

/-- **A collar stands on its opening.** A ribbon that ends at the inlet `reach` outside an
opening, with a collar of that run into the vessel, ends at the middle of the opening, and is
wider than the opening by the collar on each side. -/
theorem flare_inlet (v : Vessel) (o : Opening) (reach k wide : Rat) (r : Ribbon)
    (h : r.finish? = some (v.inlet o reach)) :
    (r.flare (o.inward reach) k wide).finish? =
      some ⟨(v.inlet o).mid, (v.inlet o).half + Vec.scale wide (o.inward reach).perp⟩ := by
  rw [Ribbon.finish?_flare r _ k wide _ h]
  have e : (v.inlet o reach).mid + o.inward reach = (v.inlet o).mid := by
    apply Vec.ext <;>
      simp only [inlet, outlet, Opening.inward, Ribbon.Cut.flip, Ribbon.Cut.facing, Vec.add_def,
        Vec.scale] <;> grind
  rw [e]
  rfl

/-- **A collar at the start of a ribbon stands on its opening.** A ribbon that starts at the
outlet `reach` outside an opening, with a collar of that run back into the vessel, starts at
the middle of the opening, wider than the opening by the collar on each side. -/
theorem flareStart_outlet (v : Vessel) (o : Opening) (reach k wide : Rat) (r : Ribbon)
    (h : r.start? = some (v.outlet o reach)) :
    (r.flareStart (o.inward reach) k wide).start? =
      some ⟨(v.outlet o).mid, (v.outlet o).half - Vec.scale wide (o.inward reach).perp⟩ := by
  rw [Ribbon.start?_flareStart r _ k wide _ h]
  have e : (v.outlet o reach).mid + o.inward reach = (v.outlet o).mid := by
    apply Vec.ext <;>
      simp only [outlet, Opening.inward, Ribbon.Cut.facing, Vec.add_def, Vec.scale] <;> grind
  rw [e]
  rfl

/-! ## The wall

A wall is read from a list of segments and gaps. `Linked` says of such a list what
`Cubic.Chained` says of a list of segments: two segments with no gap between them join. -/

/-- Whether a segment joins what stands after it: so, unless both are segments that do not
meet. -/
def joint : Option Cubic → Option (Option Cubic) → Bool
  | some a, some (some b) => decide (a.p3 = b.p0)
  | _, _ => true

/-- Each segment of the list starts where the one before it ends, where no gap is between
them. -/
def Linked : List (Option Cubic) → Bool
  | [] => true
  | x :: rest => joint x rest.head? && Linked rest

theorem linked_cons (x : Option Cubic) (rest : List (Option Cubic)) :
    Linked (x :: rest) = (joint x rest.head? && Linked rest) := rfl

/-- Two linked lists, the second starting where the first ends unless a gap is between them,
are one linked list. -/
theorem linked_append : ∀ (l1 l2 : List (Option Cubic)), Linked l1 = true → Linked l2 = true →
    (∀ a b, l1.getLast? = some (some a) → l2.head? = some (some b) → a.p3 = b.p0) →
    Linked (l1 ++ l2) = true
  | [], _, _, h2, _ => h2
  | [x], l2, _, h2, hj => by
    show (joint x l2.head? && Linked l2) = true
    rw [h2, Bool.and_true]
    cases x with
    | none => rfl
    | some a =>
      cases hl : l2.head? with
      | none => rfl
      | some y =>
        cases y with
        | none => rfl
        | some b => exact decide_eq_true (hj a b rfl hl)
  | x :: y :: l1, l2, h1, h2, hj => by
    rw [linked_cons, Bool.and_eq_true] at h1
    show (joint x (some y) && Linked (y :: l1 ++ l2)) = true
    rw [Bool.and_eq_true]
    exact ⟨h1.1, linked_append (y :: l1) l2 h1.2 h2 fun a b ha hb =>
      hj a b (by rw [List.getLast?_cons_cons]; exact ha) hb⟩

/-- A linked list with a gap in it is two linked lists. -/
theorem linked_split : ∀ (l1 l2 : List (Option Cubic)), Linked (l1 ++ none :: l2) = true →
    Linked l1 = true ∧ Linked l2 = true
  | [], _, h => ⟨rfl, h⟩
  | [x], l2, h => by
    have h' : (joint x (some none) && Linked (none :: l2)) = true := h
    rw [Bool.and_eq_true] at h'
    exact ⟨by cases x <;> rfl, h'.2⟩
  | x :: y :: l1, l2, h => by
    have h' : (joint x (some y) && Linked (y :: l1 ++ none :: l2)) = true := h
    rw [Bool.and_eq_true] at h'
    have ih := linked_split (y :: l1) l2 h'.2
    exact ⟨by rw [linked_cons, Bool.and_eq_true]; exact ⟨h'.1, ih.1⟩, ih.2⟩

/-- The chains of a list are one or more, and the first starts with the first item of the list
where that is a segment. -/
theorem chains_head : ∀ items : List (Option Cubic),
    ∃ first more, chains items = first :: more ∧ first.head? = items.head?.join
  | [] => ⟨[], [], rfl, rfl⟩
  | none :: rest => ⟨[], chains rest, rfl, rfl⟩
  | some c :: rest => by
    obtain ⟨first, more, e, _⟩ := chains_head rest
    refine ⟨c :: first, more, ?_, rfl⟩
    show (match chains rest with
      | first :: more => (c :: first) :: more
      | [] => [[c]]) = _
    rw [e]

/-- **The chains of a linked list are chains.** -/
theorem chained_chains : ∀ items : List (Option Cubic), Linked items = true →
    ∀ c ∈ chains items, Cubic.Chained c = true
  | [], _, c, hc => by
    rw [List.mem_singleton.mp hc]
    rfl
  | none :: rest, h, c, hc => by
    have hc' : c ∈ [] :: chains rest := hc
    cases List.mem_cons.mp hc' with
    | inl e =>
      rw [e]
      rfl
    | inr hm => exact chained_chains rest h c hm
  | some a :: rest, h, c, hc => by
    obtain ⟨first, more, e, hh⟩ := chains_head rest
    have h' : (joint (some a) rest.head? && Linked rest) = true := h
    rw [Bool.and_eq_true] at h'
    have ec : chains (some a :: rest) = (a :: first) :: more := by
      show (match chains rest with
        | first :: more => (a :: first) :: more
        | [] => [[a]]) = _
      rw [e]
    rw [ec] at hc
    have ih := chained_chains rest h'.2
    cases List.mem_cons.mp hc with
    | inl e1 =>
      rw [e1]
      refine Cubic.chained_cons_of a first (ih first (by rw [e]; exact List.mem_cons_self)) ?_
      intro y hy
      rw [hh] at hy
      cases hr : rest.head? with
      | none =>
        rw [hr] at hy
        cases hy
      | some z =>
        rw [hr] at hy h'
        cases z with
        | none => cases hy
        | some b =>
          cases hy
          exact of_decide_eq_true h'.1
    | inr hm => exact ih c (by rw [e]; exact List.mem_cons_of_mem _ hm)

/-- A list cut at its first gap is the segments before the gap, the gap, and the rest. -/
theorem cutAtGap_spec : ∀ (items : List (Option Cubic)) (before : List Cubic)
    (after : List (Option Cubic)), cutAtGap items = some (before, after) →
    items = before.map some ++ none :: after
  | [], _, _, h => by cases h
  | none :: rest, before, after, h => by
    have e : (([] : List Cubic), rest) = (before, after) := Option.some.inj h
    cases e
    rfl
  | some c :: rest, before, after, h => by
    have h' : (cutAtGap rest).map (fun x => (c :: x.1, x.2)) = some (before, after) := h
    cases hr : cutAtGap rest with
    | none =>
      rw [hr] at h'
      cases h'
    | some x =>
      rw [hr] at h'
      have e : (c :: x.1, x.2) = (before, after) := Option.some.inj h'
      cases e
      have ih := cutAtGap_spec rest x.1 x.2 hr
      show some c :: rest = some c :: (x.1.map some ++ none :: x.2)
      rw [← ih]

/-! ### Under a map of the segments -/

/-- One side of the wall of moved cuts is the side, moved. -/
theorem sideWall_move (d : Vec) : ∀ (ms : List Ribbon.Cut) (s f : Vec),
    sideWall (s + d) (f + d) (ms.map (Ribbon.Cut.move d)) =
      (sideWall s f ms).map (Option.map (Cubic.move d))
  | [], s, f => by
    show [some (Cubic.line (s + d) (f + d))] = [some ((Cubic.line s f).move d)]
    rw [Cubic.move_line]
  | m :: ms, s, f => by
    show some (Cubic.line (s + d) (m.move d).left) :: none ::
        sideWall (m.move d).right (f + d) (ms.map (Ribbon.Cut.move d)) =
      some ((Cubic.line s m.left).move d) :: none ::
        (sideWall m.right f ms).map (Option.map (Cubic.move d))
    rw [Ribbon.Cut.move_left, Ribbon.Cut.move_right, sideWall_move d ms, Cubic.move_line]

/-- The chains of a list whose segments are mapped are the chains, mapped. -/
theorem chains_map (g : Cubic → Cubic) : ∀ items : List (Option Cubic),
    chains (items.map (Option.map g)) = (chains items).map (List.map g)
  | [] => rfl
  | none :: rest => by
    show [] :: chains (rest.map (Option.map g)) = [] :: (chains rest).map (List.map g)
    rw [chains_map g rest]
  | some c :: rest => by
    obtain ⟨first, more, e, _⟩ := chains_head rest
    have ih := chains_map g rest
    rw [e] at ih
    show (match chains (rest.map (Option.map g)) with
      | first :: more => (g c :: first) :: more
      | [] => [[g c]]) =
      (match chains rest with
        | first :: more => (c :: first) :: more
        | [] => [[c]]).map (List.map g)
    rw [ih, e]
    rfl

/-- A list whose segments are mapped is cut at its first gap as the list is. -/
theorem cutAtGap_map (g : Cubic → Cubic) : ∀ items : List (Option Cubic),
    cutAtGap (items.map (Option.map g)) =
      (cutAtGap items).map fun x => (x.1.map g, x.2.map (Option.map g))
  | [] => rfl
  | none :: _ => rfl
  | some c :: rest => by
    show (cutAtGap (rest.map (Option.map g))).map (fun x => (g c :: x.1, x.2)) =
      ((cutAtGap rest).map fun x => (c :: x.1, x.2)).map fun x =>
        (x.1.map g, x.2.map (Option.map g))
    rw [cutAtGap_map g rest]
    cases cutAtGap rest <;> rfl

/-- The openings of a side of a moved vessel are those of the vessel. -/
theorem openingsOn_move (d : Vec) (v : Vessel) (side : Side) (openings : List Opening) :
    (v.move d).openingsOn side openings = v.openingsOn side openings := by
  simp only [openingsOn, fits_move]

/-- A segment of the hull of a moved vessel, as segments and gaps, is that of the vessel,
moved. -/
theorem wallBlock_move (d : Vec) (v : Vessel) (openings : List Opening) (c : Cubic)
    (s : Option Side) :
    (v.move d).wallBlock openings (c.move d, s) =
      (v.wallBlock openings (c, s)).map (Option.map (Cubic.move d)) := by
  cases s with
  | none => rfl
  | some side =>
    have e : ((v.move d).openingsOn side openings).map (fun o => (v.move d).outlet o) =
        ((v.openingsOn side openings).map fun o => v.outlet o).map (Ribbon.Cut.move d) := by
      rw [openingsOn_move, List.map_map]
      exact List.map_congr_left fun o _ => outlet_move d v o 0
    show sideWall (c.p0 + d) (c.p3 + d)
        (((v.move d).openingsOn side openings).map fun o => (v.move d).outlet o) = _
    rw [e, sideWall_move]
    rfl

/-- The segments and gaps of a moved vessel are those of the vessel, moved. -/
theorem wallBlocks_move (d : Vec) (v : Vessel) (openings : List Opening) :
    ∀ l : List (Cubic × Option Side),
      (l.map fun x => (x.1.move d, x.2)).flatMap ((v.move d).wallBlock openings) =
        (l.flatMap (v.wallBlock openings)).map (Option.map (Cubic.move d))
  | [] => rfl
  | x :: l => by
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append,
      wallBlocks_move d v openings l, wallBlock_move]

theorem wallItems_move (d : Vec) (v : Vessel) (openings : List Opening) (k : Rat) :
    (v.move d).wallItems openings k =
      (v.wallItems openings k).map (Option.map (Cubic.move d)) := by
  have e : ((v.move d).hull k).zip hullSides =
      ((v.hull k).zip hullSides).map fun x => (x.1.move d, x.2) := by
    rw [hull_move]
    rfl
  rw [wallItems, e, wallBlocks_move]
  rfl

/-- **The wall of a moved vessel is the wall, moved**, for every list of openings. -/
theorem wall_move (d : Vec) (v : Vessel) (openings : List Opening) (k : Rat) :
    (v.move d).wall openings k = (v.wall openings k).map (List.map (Cubic.move d)) := by
  unfold wall
  rw [wallItems_move, cutAtGap_map]
  cases cutAtGap (v.wallItems openings k) with
  | none =>
    show [(v.move d).hull k] = [(v.hull k).map (Cubic.move d)]
    rw [hull_move]
  | some x =>
    show chains (x.2.map (Option.map (Cubic.move d)) ++ (x.1.map (Cubic.move d)).map some) =
      (chains (x.2 ++ x.1.map some)).map (List.map (Cubic.move d))
    have e : (x.1.map (Cubic.move d)).map some =
        (x.1.map some).map (Option.map (Cubic.move d)) := by
      rw [List.map_map, List.map_map]
      rfl
    rw [e, ← List.map_append, chains_map]

/-! ### The wall is made of chains -/

/-- One side of a wall is linked: no two of its segments stand together. -/
theorem sideWall_linked : ∀ (ms : List Ribbon.Cut) (s f : Vec), Linked (sideWall s f ms) = true
  | [], _, _ => rfl
  | m :: ms, _, f => sideWall_linked ms m.right f

/-- One side of a wall starts with a segment from its start. -/
theorem sideWall_head (ms : List Ribbon.Cut) (s f : Vec) :
    ∃ h, (sideWall s f ms).head? = some (some h) ∧ h.p0 = s := by
  cases ms with
  | nil => exact ⟨_, rfl, rfl⟩
  | cons m ms => exact ⟨_, rfl, rfl⟩

/-- One side of a wall ends with a segment to its end. -/
theorem sideWall_last : ∀ (ms : List Ribbon.Cut) (s f : Vec),
    ∃ z, (sideWall s f ms).getLast? = some (some z) ∧ z.p3 = f
  | [], _, _ => ⟨_, rfl, rfl⟩
  | m :: ms, s, f => by
    obtain ⟨z, hz, e⟩ := sideWall_last ms m.right f
    obtain ⟨h, hh, _⟩ := sideWall_head ms m.right f
    refine ⟨z, ?_, e⟩
    show (some (Cubic.line s m.left) :: none :: sideWall m.right f ms).getLast? = _
    cases hsw : sideWall m.right f ms with
    | nil =>
      rw [hsw] at hh
      cases hh
    | cons y ys =>
      rw [List.getLast?_cons_cons, List.getLast?_cons_cons, ← hsw]
      exact hz

theorem wallBlock_linked (v : Vessel) (openings : List Opening) (x : Cubic × Option Side) :
    Linked (v.wallBlock openings x) = true := by
  obtain ⟨c, s⟩ := x
  cases s with
  | none => rfl
  | some side => exact sideWall_linked _ _ _

theorem wallBlock_head (v : Vessel) (openings : List Opening) (x : Cubic × Option Side) :
    ∃ h, (v.wallBlock openings x).head? = some (some h) ∧ h.p0 = x.1.p0 := by
  obtain ⟨c, s⟩ := x
  cases s with
  | none => exact ⟨c, rfl, rfl⟩
  | some side => exact sideWall_head _ _ _

theorem wallBlock_last (v : Vessel) (openings : List Opening) (x : Cubic × Option Side) :
    ∃ z, (v.wallBlock openings x).getLast? = some (some z) ∧ z.p3 = x.1.p3 := by
  obtain ⟨c, s⟩ := x
  cases s with
  | none => exact ⟨c, rfl, rfl⟩
  | some side => exact sideWall_last _ _ _

/-- The segments and gaps of a list of blocks start with a segment from the start of the first
block. -/
theorem wallBlocks_head (v : Vessel) (openings : List Opening) (x : Cubic × Option Side)
    (l : List (Cubic × Option Side)) :
    ∃ h, ((x :: l).flatMap (v.wallBlock openings)).head? = some (some h) ∧ h.p0 = x.1.p0 := by
  obtain ⟨h, hh, e⟩ := wallBlock_head v openings x
  refine ⟨h, ?_, e⟩
  rw [List.flatMap_cons, List.head?_append, hh]
  rfl

/-- They end with a segment to the end of the last block. -/
theorem wallBlocks_last (v : Vessel) (openings : List Opening) :
    ∀ (l : List (Cubic × Option Side)) (x y : Cubic × Option Side),
      (x :: l).getLast? = some y →
      ∃ z, ((x :: l).flatMap (v.wallBlock openings)).getLast? = some (some z) ∧ z.p3 = y.1.p3
  | [], x, y, h => by
    cases h
    obtain ⟨z, hz, e⟩ := wallBlock_last v openings x
    refine ⟨z, ?_, e⟩
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact hz
  | x' :: l, x, y, h => by
    rw [List.getLast?_cons_cons] at h
    obtain ⟨z, hz, e⟩ := wallBlocks_last v openings l x' y h
    refine ⟨z, ?_, e⟩
    rw [List.flatMap_cons, List.getLast?_append, hz]
    rfl

/-- The segments and gaps of the blocks of a chain are linked. -/
theorem wallBlocks_linked (v : Vessel) (openings : List Opening) :
    ∀ l : List (Cubic × Option Side), Cubic.Chained (l.map fun x => x.1) = true →
      Linked (l.flatMap (v.wallBlock openings)) = true
  | [], _ => rfl
  | [x], _ => by
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact wallBlock_linked v openings x
  | x :: y :: l, h => by
    have h' : Cubic.Chained (x.1 :: y.1 :: l.map fun x => x.1) = true := h
    rw [Cubic.chained_cons, Bool.and_eq_true, decide_eq_true_eq] at h'
    rw [List.flatMap_cons]
    refine linked_append _ _ (wallBlock_linked v openings x)
      (wallBlocks_linked v openings (y :: l) h'.2) ?_
    intro a b ha hb
    obtain ⟨z, hz, ez⟩ := wallBlock_last v openings x
    obtain ⟨hd, hh, eh⟩ := wallBlocks_head v openings y l
    rw [hz] at ha
    rw [hh] at hb
    cases ha
    cases hb
    rw [ez, eh]
    exact h'.1

/-- A closed outline is a chain. -/
theorem _root_.Whatwg.Svg.Value.Cubic.chained_of_closed : ∀ cs : List Cubic,
    Cubic.Closed cs = true → Cubic.Chained cs = true
  | [], _ => rfl
  | c :: rest, h => by
    have h' : (Cubic.Chained (c :: rest) &&
      ((c :: rest).getLast?.map (fun s => s.p3) == some c.p0)) = true := h
    rw [Bool.and_eq_true] at h'
    exact h'.1

/-- The segments and gaps of a vessel are linked. -/
theorem wallItems_linked (v : Vessel) (openings : List Opening) (k : Rat) :
    Linked (v.wallItems openings k) = true :=
  wallBlocks_linked v openings _ (Cubic.chained_of_closed _ (closed_hull v k))

/-- They start with a segment, end with one, and the last ends where the first starts. -/
theorem wallItems_ends (v : Vessel) (openings : List Opening) (k : Rat) :
    ∃ a z, (v.wallItems openings k).head? = some (some a) ∧
      (v.wallItems openings k).getLast? = some (some z) ∧ z.p3 = a.p0 := by
  obtain ⟨a, ha, ea⟩ := wallBlocks_head v openings _ _
  obtain ⟨z, hz, ez⟩ := wallBlocks_last v openings _ _ _ rfl
  exact ⟨a, z, ha, hz, by rw [ez, ea]; rfl⟩

/-- **Every chain of a wall is a chain**, for every vessel, list of openings and roundness: a
writer strokes each as one subpath. -/
theorem wall_chained (v : Vessel) (openings : List Opening) (k : Rat) (c : List Cubic)
    (hc : c ∈ v.wall openings k) : Cubic.Chained c = true := by
  unfold wall at hc
  cases hg : cutAtGap (v.wallItems openings k) with
  | none =>
    rw [hg] at hc
    rw [List.mem_singleton.mp hc]
    exact Cubic.chained_of_closed _ (closed_hull v k)
  | some x =>
    rw [hg] at hc
    have hc' : c ∈ chains (x.2 ++ x.1.map some) := hc
    have hspec := cutAtGap_spec _ x.1 x.2 hg
    have hl := wallItems_linked v openings k
    obtain ⟨a0, z0, h0, hz, ez⟩ := wallItems_ends v openings k
    rw [hspec] at hl h0 hz
    obtain ⟨hbefore, hafter⟩ := linked_split _ _ hl
    refine chained_chains _ (linked_append _ _ hafter hbefore ?_) c hc'
    intro a b ha hb
    have eb : a0 = b := by
      rw [List.head?_append, hb] at h0
      exact (Option.some.inj (Option.some.inj h0)).symm
    have ea : z0 = a := by
      cases hx : x.2 with
      | nil =>
        rw [hx] at ha
        cases ha
      | cons p ps =>
        rw [hx] at ha hz
        rw [List.getLast?_append, List.getLast?_cons_cons, ha] at hz
        exact (Option.some.inj (Option.some.inj hz)).symm
    rw [← ea, ← eb]
    exact ez

/-- **With no opening the wall is the hull.** -/
theorem wall_nil (v : Vessel) (k : Rat) : v.wall [] k = [v.hull k] := by
  have e : cutAtGap (v.wallItems [] k) = none := by
    simp only [wallItems, hull, Cubic.roundRect, hullSides, List.zip_cons_cons, List.zip_nil_right,
      List.flatMap_cons, List.flatMap_nil, wallBlock, openingsOn, List.filter_nil,
      List.mergeSort_nil, List.map_nil, sideWall, List.append_nil, List.cons_append,
      List.nil_append, cutAtGap, Option.map_none]
  rw [wall, e]

/-! ## A vessel as a thing that moves -/

/-- A vessel moved by nothing is the vessel. -/
theorem move_zero (v : Vessel) : v.move Vec.zero = v := by
  obtain ⟨box, radius⟩ := v
  show Vessel.mk (box.move Vec.zero) radius = Vessel.mk box radius
  rw [Box.move_zero]

/-- A vessel moved twice is the vessel moved by the sum. -/
theorem move_move (d e : Vec) (v : Vessel) : (v.move d).move e = v.move (d + e) := by
  obtain ⟨box, radius⟩ := v
  show Vessel.mk ((box.move d).move e) radius = Vessel.mk (box.move (d + e)) radius
  rw [Box.move_move]

/-- A vessel moves with its box. -/
instance : Whatwg.Svg.Scene.Moves Vec Vessel where
  move d v := v.move d
  move_zero := move_zero
  move_move := move_move

/-- **The hull of a vessel commutes with every move**, as `Whatwg/Svg/Scene/Moves.lean` says
it. -/
theorem commutes_hull (k : Rat) : Whatwg.Svg.Scene.Commutes (fun v : Vessel => v.hull k) :=
  fun d v => hull_move d v k

/-- The wall of a vessel commutes with every move. -/
theorem commutes_wall (openings : List Opening) (k : Rat) :
    Whatwg.Svg.Scene.Commutes (fun v : Vessel => v.wall openings k) :=
  fun d v => wall_move d v openings k

/-- The cut of an opening commutes with every move. -/
theorem commutes_outlet (o : Opening) (reach : Rat) :
    Whatwg.Svg.Scene.Commutes (fun v : Vessel => v.outlet o reach) :=
  fun d v => outlet_move d v o reach

end Vessel

end Whatwg.Svg.Value
