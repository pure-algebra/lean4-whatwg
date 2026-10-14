import Whatwg.Svg.Geometry.Ribbon.Split
import Whatwg.Svg.Geometry.Shape.Laws
import Whatwg.Svg.Geometry.Outline.Laws
import Whatwg.Svg.Geometry.Root.Laws
import Whatwg.Svg.Geometry.Noise
import Whatwg.Svg.Geometry.Grid

/-!
# Whatwg.Svg.Geometry.Ribbon.Laws

Owner: the laws of a ribbon (slice S22 of `docs/SVG-PACKAGE-PLAN.md`; ask W17). The
definitions are in `Whatwg/Svg/Geometry/Ribbon.lean`, and the laws of a cut and of a split in
`Whatwg/Svg/Geometry/Ribbon/Split.lean`. Each law here holds for every rational argument that
its statement does not bound.

- **Where an edge is** (`Span.right_pointAt`, `Span.left_pointAt`): at every parameter the
  right edge is the centre and the half, and the left edge the centre less the half. A span
  whose half goes from `a` to `b` has, at `t`, the half that is the step from `a` to `b` at
  `Noise.smooth t` (`Span.eased_half_pointAt`).
- **The band** (`Span.eased_band`): at every parameter from `0` to `1`, an edge of such a span
  is no further from the centre at that parameter than the greater of its two halves is long.
  The law is of the squares of the lengths, so it has no root. For a ribbon, in boxes
  (`outline_within`): where a box holds the centre line and `m` bounds the halves, the box
  wider by `m` holds the outline, its two caps included. More closely
  (`outline_within_edges`): the outline stays in every box that holds its two edges.
- **Closed** (`closed_outline`): the outline of a joined ribbon is a chain that ends where it
  starts. Every constructor gives a joined ribbon from a chain (`joined_eased`,
  `joined_across`, `joined_along`, `joined_link`), and a collar and a turn about keep one
  joined (`joined_flare`, `joined_reverse`, `joined_flareStart`).
- **Moved** (`outline_move`): the outline of a moved ribbon is the outline, moved. Each
  constructor at a moved line is the ribbon, moved (`eased_move`, `across_move`, `along_move`,
  `link_move`, `flare_move`, `flareStart_move`). A cut and a ribbon are instances of `Moves`
  of `Whatwg/Svg/Scene/Moves.lean`, and the outline commutes with every move
  (`commutes_outline`).
- **A collar** (`Span.flare_right`, `Span.flare_left`): the two edges of a flare are the
  rounded corners of `Cubic.corner`, the left the mirror of the right. A ribbon with a collar
  ends at the cut wider by the collar (`finish?_flare`), and one with a collar at its start
  starts at such a cut (`start?_flareStart`).
- **A link** (`start?_link`, `finish?_link`): a link starts at its first cut and ends at its
  second. Each edge of a link along an axis is the link between two lips
  (`link_bumpX_rights`, `link_bumpX_lefts`, and the two along `y`), so the link stays in every
  box that holds its four lips (`link_bumpX_within`, `link_bumpY_within`).
- **Lanes** (`lane_rights`, `Span.part_right_pointAt`, `lanes_finish`, `joined_lane`): two
  lanes of a ribbon that are neighbours share an edge along its whole length, so a trunk drawn
  as its lanes has no gap and no overlap at any parameter; the lanes end at the parts of the
  cut at which the ribbon ends, where its branches start; and a lane of a joined ribbon is
  joined.
- **Controls** (`outline_even_line`, `Span.even_zero`): a ribbon of one half along a straight
  segment is the four straight sides between its four lips, a rectangle where the half is at a
  right angle to the segment; a ribbon of no width has both edges on its centre.
- **A part of a span** (`Span.between_right`, `Span.between_left`): the edges of a part are the
  parts of the edges.

What this module does not claim. These need the real numbers, or a root, and are not here:
the width of a ribbon across its own direction between two joints; that an outline does not
cross itself, which is so where the ribbon is narrower than its line is curved; that two
branches of a split, or two ribbons of a layout, share no area; a bound on the area of a
ribbon by what it carries. A turn or a scaling of the plane is not here either: `Ribbon.along`
rounds a normal.
-/

namespace Whatwg.Svg.Value

/-! ## For the other modules

Each is about a definition of an earlier module, and serves the proofs after it. -/

namespace Cubic

/-- The segments in reverse, each run backwards, of a list with one more at its front. -/
theorem reverseAll_cons (c : Cubic) (cs : List Cubic) :
    reverseAll (c :: cs) = reverseAll cs ++ [c.reverse] := by
  simp only [reverseAll, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]

theorem reverseAll_head? (cs : List Cubic) : (reverseAll cs).head? = cs.getLast?.map reverse := by
  rw [reverseAll, List.head?_map, List.head?_reverse]

theorem reverseAll_getLast? (cs : List Cubic) :
    (reverseAll cs).getLast? = cs.head?.map reverse := by
  rw [reverseAll, List.getLast?_map, List.getLast?_reverse]

/-- A chain drawn the other way is a chain. -/
theorem chained_reverseAll : ∀ cs : List Cubic, Chained cs = true →
    Chained (reverseAll cs) = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    rw [chained_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [reverseAll_cons]
    refine chained_append _ _ (chained_reverseAll (b :: rest) h.2) rfl ?_
    intro x y hx hy
    cases hy
    rw [reverseAll_getLast?] at hx
    cases hx
    exact h.1.symm

/-- A moved list drawn the other way is the list drawn the other way, moved. -/
theorem reverseAll_move (d : Vec) (cs : List Cubic) :
    reverseAll (cs.map (move d)) = (reverseAll cs).map (move d) := by
  simp only [reverseAll, List.map_reverse, List.map_map]
  rfl

/-- A segment before a chain that starts where it ends is a chain. -/
theorem chained_cons_of (x : Cubic) (l : List Cubic) (hl : Chained l = true)
    (h : ∀ y, l.head? = some y → x.p3 = y.p0) : Chained (x :: l) = true := by
  cases l with
  | nil => rfl
  | cons y ys =>
    rw [chained_cons, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h y rfl, hl⟩

end Cubic

namespace Vec

/-- The square of the length of the opposite is that of the vector. -/
theorem normSq_neg (v : Vec) : (-v).normSq = v.normSq := by
  simp only [normSq, dot, neg_def]
  grind

/-- **A step between two vectors is no longer than the longer of them**, in the squares of the
lengths: the disc is convex. -/
theorem normSq_lerp_le (a b : Vec) {s m : Rat} (h0 : 0 ≤ s) (h1 : s ≤ 1) (ha : a.normSq ≤ m)
    (hb : b.normSq ≤ m) : (a.lerp b s).normSq ≤ m := by
  have hd := normSq_nonneg (b - a)
  have e : (a.lerp b s).normSq =
      (1 - s) * a.normSq + s * b.normSq - s * (1 - s) * (b - a).normSq := by
    simp only [normSq, dot, lerp, sub_def]
    grind
  have h1' : 0 ≤ 1 - s := by grind
  have p1 : (1 - s) * a.normSq ≤ (1 - s) * m := Rat.mul_le_mul_of_nonneg_left ha h1'
  have p2 : s * b.normSq ≤ s * m := Rat.mul_le_mul_of_nonneg_left hb h0
  have p3 : 0 ≤ s * (1 - s) * (b - a).normSq := Rat.mul_nonneg (Rat.mul_nonneg h0 h1') hd
  rw [e]
  grind

end Vec

namespace Ribbon

namespace Span

theorem ext {s u : Span} (hc : s.centre = u.centre) (hh : s.half = u.half) : s = u := by
  cases s
  cases u
  cases hc
  cases hh
  rfl

/-! ## Where an edge is -/

/-- Scalar arithmetic for `ofEdges_right`, consumed by the connected-stroke adapter's
recovery of its supplied right edge. -/
private theorem halves_add (a b : Rat) : (a + b) / 2 + (1 / 2) * (a - b) = a := by
  have sum : (a + b) + (a - b) = a + a := by
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_left_comm b a,
      Rat.add_neg_cancel, Rat.add_zero]
  have twice : a + a = a * 2 := by
    have h := Rat.mul_add a 1 1
    simp only [Rat.mul_one, show (1 : Rat) + 1 = 2 by decide +kernel] at h
    exact h.symm
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm (2 : Rat)⁻¹,
    ← Rat.add_mul, sum, twice]
  change a * 2 / 2 = a
  exact Rat.mul_div_cancel (by decide)

/-- Scalar arithmetic for `ofEdges_left`, consumed by the connected-stroke adapter's
recovery of its supplied left edge. -/
private theorem halves_sub (a b : Rat) : (a + b) / 2 - (1 / 2) * (a - b) = b := by
  rw [Rat.sub_eq_add_neg, ← Rat.mul_neg, Rat.neg_sub, Rat.add_comm a b]
  exact halves_add b a

/-- `Span.ofEdges` recovers the complete supplied right cubic, for every pair of edges.
This algebraic law serves the connected-stroke adapter's reconstruction of its open edges. -/
theorem ofEdges_right (right left : Cubic) : (ofEdges right left).right = right := by
  apply Cubic.ext <;> apply Vec.ext <;>
    simp only [Span.right, ofEdges, Vec.add_def, Vec.mid, Vec.scale, Vec.sub_def] <;>
    exact halves_add _ _

/-- `Span.ofEdges` recovers the complete supplied left cubic, for every pair of edges.
This algebraic law serves the connected-stroke adapter's reconstruction of its open edges. -/
theorem ofEdges_left (right left : Cubic) : (ofEdges right left).left = left := by
  apply Cubic.ext <;> apply Vec.ext <;>
    simp only [Span.left, ofEdges, Vec.sub_def, Vec.mid, Vec.scale] <;>
    exact halves_sub _ _

/-- **The right edge at a parameter is the centre and the half at that parameter.** -/
theorem right_pointAt (s : Span) (t : Rat) :
    s.right.pointAt t = s.centre.pointAt t + s.half.pointAt t := by
  apply Vec.ext <;> simp only [right, Cubic.pointAt, Cubic.blossom, Vec.lerp, Vec.add_def] <;> grind

/-- **The left edge at a parameter is the centre less the half at that parameter.** -/
theorem left_pointAt (s : Span) (t : Rat) :
    s.left.pointAt t = s.centre.pointAt t - s.half.pointAt t := by
  apply Vec.ext <;>
    simp only [left, Cubic.pointAt, Cubic.blossom, Vec.lerp, Vec.sub_def] <;> grind

/-- **The half of an eased span, at `t`, is the step from `a` to `b` at `Noise.smooth t`**:
`t * t * (3 - 2 * t)`, which is level at `0` and at `1`. -/
theorem eased_half_pointAt (c : Cubic) (a b : Vec) (t : Rat) :
    (eased c a b).half.pointAt t = a.lerp b (Noise.smooth t) := by
  apply Vec.ext <;>
    simp only [eased, Cubic.pointAt, Cubic.blossom, Vec.lerp, Noise.smooth] <;> grind

/-- The half of an even span is its half, at every parameter. -/
theorem even_half_pointAt (c : Cubic) (h : Vec) (t : Rat) : (even c h).half.pointAt t = h := by
  rw [even, eased_half_pointAt, Vec.lerp_self]

/-- **The band of an eased span.** At every parameter from `0` to `1`, each edge is no further
from the centre at that parameter than the greater of the two halves is long: where `m` is no
less than the square of the length of `a` and of `b`, it is no less than the square of the
distance from the centre to the right edge, and to the left. -/
theorem eased_band (c : Cubic) (a b : Vec) {m t : Rat} (ha : a.normSq ≤ m) (hb : b.normSq ≤ m)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ((eased c a b).right.pointAt t - c.pointAt t).normSq ≤ m ∧
      ((eased c a b).left.pointAt t - c.pointAt t).normSq ≤ m := by
  have hs := Noise.smooth_band h0 h1
  have hb' := Vec.normSq_lerp_le a b hs.1 hs.2 ha hb
  have er : (eased c a b).right.pointAt t - c.pointAt t = a.lerp b (Noise.smooth t) := by
    rw [right_pointAt, eased_half_pointAt]
    show c.pointAt t + a.lerp b (Noise.smooth t) - c.pointAt t = _
    rw [Vec.add_comm, Vec.add_sub_cancel]
  have el : (eased c a b).left.pointAt t - c.pointAt t = -(a.lerp b (Noise.smooth t)) := by
    rw [left_pointAt, eased_half_pointAt]
    show c.pointAt t - a.lerp b (Noise.smooth t) - c.pointAt t = _
    apply Vec.ext <;> simp only [Vec.sub_def, Vec.neg_def] <;> grind
  rw [er, el, Vec.normSq_neg]
  exact ⟨hb', hb'⟩

/-! ## The ends of a span -/

theorem eased_start (c : Cubic) (a b : Vec) : (eased c a b).start = ⟨c.p0, a⟩ := rfl

theorem eased_finish (c : Cubic) (a b : Vec) : (eased c a b).finish = ⟨c.p3, b⟩ := rfl

/-- The right edge starts at the right lip of the cut at which the span starts. -/
theorem right_p0 (s : Span) : s.right.p0 = s.start.right := rfl

theorem right_p3 (s : Span) : s.right.p3 = s.finish.right := rfl

theorem left_p0 (s : Span) : s.left.p0 = s.start.left := rfl

theorem left_p3 (s : Span) : s.left.p3 = s.finish.left := rfl

/-! ## Moved, turned about, and in part -/

/-- The right edge of a moved span is the right edge, moved. -/
theorem right_move (d : Vec) (s : Span) : (s.move d).right = s.right.move d := by
  apply Cubic.ext <;> apply Vec.ext <;>
    simp only [right, move, Cubic.move, Cubic.map, Vec.add_def] <;> grind

/-- The left edge of a moved span is the left edge, moved. -/
theorem left_move (d : Vec) (s : Span) : (s.move d).left = s.left.move d := by
  apply Cubic.ext <;> apply Vec.ext <;>
    simp only [left, move, Cubic.move, Cubic.map, Vec.add_def, Vec.sub_def] <;> grind

/-- The right edge of a span run the other way is its left edge, run the other way. -/
theorem reverse_right (s : Span) : s.reverse.right = s.left.reverse := by
  apply Cubic.ext <;> apply Vec.ext <;>
    simp only [right, left, reverse, Cubic.reverse, Cubic.map, Vec.add_def, Vec.sub_def,
      Vec.neg_def] <;> grind

theorem reverse_left (s : Span) : s.reverse.left = s.right.reverse := by
  apply Cubic.ext <;> apply Vec.ext <;>
    simp only [right, left, reverse, Cubic.reverse, Cubic.map, Vec.add_def, Vec.sub_def,
      Vec.neg_def] <;> grind

/-- A span run the other way starts at the cut at which it ended, its lips on the other
sides. -/
theorem reverse_start (s : Span) : s.reverse.start = s.finish.flip := rfl

theorem reverse_finish (s : Span) : s.reverse.finish = s.start.flip := rfl

theorem reverse_reverse (s : Span) : s.reverse.reverse = s := by
  apply ext
  · rfl
  · apply Cubic.ext <;> apply Vec.ext <;>
      simp only [reverse, Cubic.reverse, Cubic.map, Vec.neg_def] <;> grind

/-- **The right edge of a part of a span is that part of its right edge.** A ribbon drawn bit
by bit is its edges drawn bit by bit. -/
theorem between_right (s : Span) (a b : Rat) : (s.between a b).right = s.right.between a b := by
  apply Cubic.ext <;> apply Vec.ext <;>
    simp only [right, between, Cubic.between, Cubic.blossom, Vec.lerp, Vec.add_def] <;> grind

theorem between_left (s : Span) (a b : Rat) : (s.between a b).left = s.left.between a b := by
  apply Cubic.ext <;> apply Vec.ext <;>
    simp only [left, between, Cubic.between, Cubic.blossom, Vec.lerp, Vec.sub_def] <;> grind

/-! ## A collar -/

/-- **The right edge of a flare is a rounded corner**: from the right lip of its cut, towards
the point `run` on, to the point `spread` out from there. -/
theorem flare_right (c : Cut) (run spread : Vec) (k : Rat) :
    (flare c run spread k).right =
      Cubic.corner c.right (c.right + run) (c.right + run + spread) k := by
  apply Cubic.ext <;> apply Vec.ext <;>
    simp only [right, flare, Cubic.corner, Cut.right, Vec.lerp, Vec.scale, Vec.add_def] <;> grind

/-- **The left edge of a flare is the mirror of it**: from the left lip, towards the point
`run` on, to the point `spread` out the other way. -/
theorem flare_left (c : Cut) (run spread : Vec) (k : Rat) :
    (flare c run spread k).left =
      Cubic.corner c.left (c.left + run) (c.left + run - spread) k := by
  apply Cubic.ext <;> apply Vec.ext <;>
    simp only [left, flare, Cubic.corner, Cut.left, Vec.lerp, Vec.scale, Vec.add_def,
      Vec.sub_def] <;> grind

/-- A flare starts at its cut. -/
theorem flare_start (c : Cut) (run spread : Vec) (k : Rat) : (flare c run spread k).start = c :=
  rfl

/-- A flare ends `run` on, wider by `spread` on each side. -/
theorem flare_finish (c : Cut) (run spread : Vec) (k : Rat) :
    (flare c run spread k).finish = ⟨c.mid + run, c.half + spread⟩ := rfl

/-- A flare from a moved cut is the flare, moved. -/
theorem flare_move (d : Vec) (c : Cut) (run spread : Vec) (k : Rat) :
    flare (c.move d) run spread k = (flare c run spread k).move d := by
  apply ext
  · apply Cubic.ext <;> apply Vec.ext <;>
      simp only [flare, move, Cut.move, Cubic.move, Cubic.map, Vec.add_def] <;> grind
  · rfl

/-! ## Controls -/

/-- **The right edge of an even span along a straight segment is the straight segment between
its two right lips.** -/
theorem even_line_right (a b h : Vec) :
    (even (Cubic.line a b) h).right = Cubic.line (a + h) (b + h) := by
  apply Cubic.ext <;> apply Vec.ext <;>
    simp only [right, even, eased, Cubic.line, Vec.lerp, Vec.add_def] <;> grind

theorem even_line_left (a b h : Vec) :
    (even (Cubic.line a b) h).left = Cubic.line (a - h) (b - h) := by
  apply Cubic.ext <;> apply Vec.ext <;>
    simp only [left, even, eased, Cubic.line, Vec.lerp, Vec.sub_def] <;> grind

/-- **A span of no width has both edges on its centre.** -/
theorem even_zero (c : Cubic) :
    (even c Vec.zero).right = c ∧ (even c Vec.zero).left = c := by
  constructor <;> apply Cubic.ext <;> apply Vec.ext <;>
    simp only [right, left, even, eased, Vec.zero, Vec.add_def, Vec.sub_def] <;> grind

/-! ## In a box -/

/-- A box that holds a point holds, wider by `m`, the point moved by a vector whose two
coordinates `m` bounds. -/
theorem contains_add {B : Box} {m : Rat} {p o : Vec} (hp : B.Contains p)
    (ho : (Box.mk (-m) (-m) m m).Contains o) :
    (B.pad m).Contains (p + o) ∧ (B.pad m).Contains (p - o) := by
  simp only [Box.Contains, Box.pad, Vec.add_def, Vec.sub_def] at *
  grind

/-- **The edges of a span stay in the box of its centre, wider by its half**: where a box
holds the four points of the centre and `m` bounds the two coordinates of the four points of
the half, the box wider by `m` holds the box of each edge. -/
theorem edges_within {B : Box} {m : Rat} {s : Span} (hc : B.Includes s.centre.box)
    (hh : (Box.mk (-m) (-m) m m).Includes s.half.box) :
    (B.pad m).Includes s.right.box ∧ (B.pad m).Includes s.left.box := by
  have c0 := Box.contains_of_includes hc s.centre.contains_p0
  have c1 := Box.contains_of_includes hc s.centre.contains_p1
  have c2 := Box.contains_of_includes hc s.centre.contains_p2
  have c3 := Box.contains_of_includes hc s.centre.contains_p3
  have o0 := Box.contains_of_includes hh s.half.contains_p0
  have o1 := Box.contains_of_includes hh s.half.contains_p1
  have o2 := Box.contains_of_includes hh s.half.contains_p2
  have o3 := Box.contains_of_includes hh s.half.contains_p3
  exact ⟨Cubic.includes_box (contains_add c0 o0).1 (contains_add c1 o1).1 (contains_add c2 o2).1
      (contains_add c3 o3).1,
    Cubic.includes_box (contains_add c0 o0).2 (contains_add c1 o1).2 (contains_add c2 o2).2
      (contains_add c3 o3).2⟩

end Span

/-! ## The outline of a ribbon -/

/-- The outline of a ribbon of one span or more, written out. -/
theorem outline_cons (s0 : Span) (rest : List Span) (sz : Span)
    (hz : (s0 :: rest).getLast? = some sz) :
    (Ribbon.mk (s0 :: rest)).outline =
      (s0 :: rest).map Span.right ++ [Cubic.line sz.finish.right sz.finish.left] ++
        Cubic.reverseAll ((s0 :: rest).map Span.left) ++
        [Cubic.line s0.start.left s0.start.right] := by
  simp only [outline, start?, finish?, rights, lefts, hz, List.head?_cons, Option.map_some]

/-- A ribbon of no span has no outline. -/
theorem outline_nil : (Ribbon.mk []).outline = [] := rfl

/-- The right edges of spans whose centres are a chain and whose halves are a chain are a
chain, and so are the left edges. -/
theorem chained_edges : ∀ ss : List Span,
    Cubic.Chained (ss.map fun s => s.centre) = true →
    Cubic.Chained (ss.map fun s => s.half) = true →
    Cubic.Chained (ss.map Span.right) = true ∧ Cubic.Chained (ss.map Span.left) = true
  | [], _, _ => ⟨rfl, rfl⟩
  | [_], _, _ => ⟨rfl, rfl⟩
  | a :: b :: rest, hc, hh => by
    simp only [List.map_cons] at hc hh
    rw [Cubic.chained_cons, Bool.and_eq_true, decide_eq_true_eq] at hc hh
    have ih := chained_edges (b :: rest) hc.2 hh.2
    simp only [List.map_cons] at ih ⊢
    rw [Cubic.chained_cons, Bool.and_eq_true, decide_eq_true_eq, Cubic.chained_cons,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ih.1⟩, ?_, ih.2⟩
    · show a.centre.p3 + a.half.p3 = b.centre.p0 + b.half.p0
      rw [hc.1, hh.1]
    · show a.centre.p3 - a.half.p3 = b.centre.p0 - b.half.p0
      rw [hc.1, hh.1]

/-- **The outline of a joined ribbon is a chain that ends where it starts**: one closed
outline, for every joined ribbon. -/
theorem closed_outline (r : Ribbon) (h : r.Joined = true) : Cubic.Closed r.outline = true := by
  obtain ⟨spans⟩ := r
  cases spans with
  | nil => rfl
  | cons s0 rest =>
    obtain ⟨sz, hz⟩ := Curve.getLast?_cons_some s0 rest
    rw [outline_cons s0 rest sz hz]
    rw [Joined, Bool.and_eq_true] at h
    have he := chained_edges (s0 :: rest) h.1 h.2
    have hA : Cubic.Chained ((s0 :: rest).map Span.right ++
        [Cubic.line sz.finish.right sz.finish.left]) = true := by
      refine Cubic.chained_append _ _ he.1 rfl ?_
      intro x y hx hy
      cases hy
      rw [List.getLast?_map, hz] at hx
      cases hx
      rfl
    have hB : Cubic.Chained ((s0 :: rest).map Span.right ++
        [Cubic.line sz.finish.right sz.finish.left] ++
        Cubic.reverseAll ((s0 :: rest).map Span.left)) = true := by
      refine Cubic.chained_append _ _ hA (Cubic.chained_reverseAll _ he.2) ?_
      intro x y hx hy
      rw [List.getLast?_concat] at hx
      cases hx
      rw [Cubic.reverseAll_head?, List.getLast?_map, hz] at hy
      cases hy
      rfl
    have hC : Cubic.Chained ((s0 :: rest).map Span.right ++
        [Cubic.line sz.finish.right sz.finish.left] ++
        Cubic.reverseAll ((s0 :: rest).map Span.left) ++
        [Cubic.line s0.start.left s0.start.right]) = true := by
      refine Cubic.chained_append _ _ hB rfl ?_
      intro x y hx hy
      cases hy
      have e : Cubic.reverseAll ((s0 :: rest).map Span.left) =
          Cubic.reverseAll (rest.map Span.left) ++ [s0.left.reverse] := Cubic.reverseAll_cons _ _
      rw [e, ← List.append_assoc, List.getLast?_concat] at hx
      cases hx
      rfl
    refine Curve.closed_of _ hC ?_
    rw [List.getLast?_concat]
    rfl

/-- **The outline of a moved ribbon is the outline, moved.** -/
theorem outline_move (d : Vec) (r : Ribbon) :
    (r.move d).outline = r.outline.map (Cubic.move d) := by
  obtain ⟨spans⟩ := r
  cases spans with
  | nil => rfl
  | cons s0 rest =>
    obtain ⟨sz, hz⟩ := Curve.getLast?_cons_some s0 rest
    have hz' : (s0.move d :: rest.map (Span.move d)).getLast? = some (sz.move d) := by
      have e := List.getLast?_map (f := Span.move d) (l := s0 :: rest)
      rw [hz] at e
      exact e
    show (Ribbon.mk (s0.move d :: rest.map (Span.move d))).outline = _
    rw [outline_cons _ _ _ hz', outline_cons s0 rest sz hz]
    have er : (s0.move d :: rest.map (Span.move d)).map Span.right =
        ((s0 :: rest).map Span.right).map (Cubic.move d) := by
      rw [← List.map_cons (f := Span.move d), List.map_map, List.map_map]
      exact List.map_congr_left fun s _ => Span.right_move d s
    have el : (s0.move d :: rest.map (Span.move d)).map Span.left =
        ((s0 :: rest).map Span.left).map (Cubic.move d) := by
      rw [← List.map_cons (f := Span.move d), List.map_map, List.map_map]
      exact List.map_congr_left fun s _ => Span.left_move d s
    have e1 : Cubic.line (sz.move d).finish.right (sz.move d).finish.left =
        (Cubic.line sz.finish.right sz.finish.left).move d := by
      rw [Cubic.move_line]
      show Cubic.line ((sz.finish.move d).right) ((sz.finish.move d).left) = _
      rw [Cut.move_right, Cut.move_left]
    have e2 : Cubic.line (s0.move d).start.left (s0.move d).start.right =
        (Cubic.line s0.start.left s0.start.right).move d := by
      rw [Cubic.move_line]
      show Cubic.line ((s0.start.move d).left) ((s0.start.move d).right) = _
      rw [Cut.move_right, Cut.move_left]
    rw [er, el, e1, e2, Cubic.reverseAll_move]
    simp only [List.map_append, List.map_cons, List.map_nil]

/-- **The outline of a ribbon stays in every box that holds its two edges**: the box of every
segment of the outline, the two caps included, lies in a box that holds the box of each right
edge and of each left edge. So that box holds every point of the outline
(`Cubic.contains_pointAt`). -/
theorem outline_within_edges (r : Ribbon) (B : Box)
    (hr : ∀ s ∈ r.spans, B.Includes s.right.box) (hl : ∀ s ∈ r.spans, B.Includes s.left.box)
    (c : Cubic) (h : c ∈ r.outline) : B.Includes c.box := by
  obtain ⟨spans⟩ := r
  cases spans with
  | nil =>
    rw [outline_nil] at h
    cases h
  | cons s0 rest =>
    obtain ⟨sz, hz⟩ := Curve.getLast?_cons_some s0 rest
    rw [outline_cons s0 rest sz hz] at h
    have hsz : sz ∈ s0 :: rest := List.mem_of_getLast? hz
    have h0 : s0 ∈ s0 :: rest := List.mem_cons_self
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with ((h | h) | h) | h
    · obtain ⟨s, hs, e⟩ := List.mem_map.mp h
      rw [← e]
      exact hr s hs
    · rw [h]
      exact Cubic.line_within (Box.contains_of_includes (hr sz hsz) sz.right.contains_p3)
        (Box.contains_of_includes (hl sz hsz) sz.left.contains_p3)
    · rw [Cubic.reverseAll, List.mem_map] at h
      obtain ⟨x, hx, e⟩ := h
      rw [List.mem_reverse, List.mem_map] at hx
      obtain ⟨s, hs, e'⟩ := hx
      rw [← e, ← e']
      have w := hl s hs
      exact Cubic.includes_box (Box.contains_of_includes w s.left.contains_p3)
        (Box.contains_of_includes w s.left.contains_p2)
        (Box.contains_of_includes w s.left.contains_p1)
        (Box.contains_of_includes w s.left.contains_p0)
    · rw [h]
      exact Cubic.line_within (Box.contains_of_includes (hl s0 h0) s0.left.contains_p0)
        (Box.contains_of_includes (hr s0 h0) s0.right.contains_p0)

/-- **The outline of a ribbon stays in the box of its centre line, wider by its half**: where a
box holds the four points of each centre and `m` bounds the two coordinates of the four points
of each half, the box wider by `m` holds the box of every segment of the outline. -/
theorem outline_within (r : Ribbon) (B : Box) (m : Rat)
    (hc : ∀ s ∈ r.spans, B.Includes s.centre.box)
    (hh : ∀ s ∈ r.spans, (Box.mk (-m) (-m) m m).Includes s.half.box)
    (c : Cubic) (h : c ∈ r.outline) : (B.pad m).Includes c.box :=
  outline_within_edges r (B.pad m) (fun s hs => (Span.edges_within (hc s hs) (hh s hs)).1)
    (fun s hs => (Span.edges_within (hc s hs) (hh s hs)).2) c h

/-! ## Every constructor gives a joined ribbon -/

/-- The centres of the spans along a chain are a chain, and so are their halves. -/
theorem chained_easedSpans : ∀ (line : List Cubic) (halves : List Vec),
    Cubic.Chained line = true →
    Cubic.Chained ((easedSpans line halves).map fun s => s.centre) = true ∧
      Cubic.Chained ((easedSpans line halves).map fun s => s.half) = true
  | [], _, _ => ⟨rfl, rfl⟩
  | [_], [], _ => ⟨rfl, rfl⟩
  | [_], [_], _ => ⟨rfl, rfl⟩
  | [_], _ :: _ :: _, _ => ⟨rfl, rfl⟩
  | _ :: _ :: _, [], _ => ⟨rfl, rfl⟩
  | _ :: _ :: _, [_], _ => ⟨rfl, rfl⟩
  | _ :: _ :: _, [_, _], _ => ⟨rfl, rfl⟩
  | c :: c' :: cs, a :: b :: b' :: hs, h => by
    rw [Cubic.chained_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := chained_easedSpans (c' :: cs) (b :: b' :: hs) h.2
    constructor
    · show Cubic.Chained (c :: c' :: (easedSpans cs (b' :: hs)).map fun s => s.centre) = true
      rw [Cubic.chained_cons, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h.1, ih.1⟩
    · show Cubic.Chained ((⟨a, a, b, b⟩ : Cubic) :: ⟨b, b, b', b'⟩ ::
        (easedSpans cs (b' :: hs)).map fun s => s.half) = true
      rw [Cubic.chained_cons, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨rfl, ih.2⟩

/-- **A ribbon along a chain is joined**, for every list of halves. -/
theorem joined_eased (line : List Cubic) (halves : List Vec) (h : Cubic.Chained line = true) :
    (eased line halves).Joined = true := by
  rw [Joined, Bool.and_eq_true]
  exact chained_easedSpans line halves h

theorem joined_across (u : Vec) (line : List Cubic) (widths : List Rat)
    (h : Cubic.Chained line = true) : (across u line widths).Joined = true :=
  joined_eased line _ h

theorem joined_along (line : List Cubic) (widths : List Rat) (places : Nat)
    (h : Cubic.Chained line = true) : (along line widths places).Joined = true :=
  joined_eased line _ h

/-- **A link of one segment is joined.** The forms `bumpX`, `bumpY` and `linear` join two
points with one segment. -/
theorem joined_link (form : Curve) (a b : Cut) (h : (form.pair a.mid b.mid).length ≤ 1) :
    (link form a b).Joined = true := by
  unfold link
  generalize form.pair a.mid b.mid = l at h
  match l, h with
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: rest, h => exact absurd h (by simp only [List.length_cons]; omega)

/-- A link along `x` is joined. -/
theorem joined_link_bumpX (reach : Rat) (a b : Cut) : (link (.bumpX reach) a b).Joined = true :=
  rfl

/-- A link along `y` is joined. -/
theorem joined_link_bumpY (reach : Rat) (a b : Cut) : (link (.bumpY reach) a b).Joined = true :=
  rfl

/-- A straight link is joined. -/
theorem joined_link_linear (a b : Cut) : (link .linear a b).Joined = true := rfl

/-- **A link starts at its first cut.** -/
theorem start?_link (form : Curve) (a b : Cut) : (link form a b).start? = some a := by
  obtain ⟨s, rest, e⟩ := Curve.pair_cons form a.mid b.mid
  have h := Curve.pair_head form a.mid b.mid
  rw [e] at h
  have h0 : s.p0 = a.mid := Option.some.inj h
  show ((form.pair a.mid b.mid).map fun c => Span.eased c a.half b.half).head?.map Span.start = _
  rw [e]
  show some (Cut.mk s.p0 a.half) = some a
  rw [h0]

/-- **A link ends at its second cut.** -/
theorem finish?_link (form : Curve) (a b : Cut) : (link form a b).finish? = some b := by
  have h := Curve.pair_last form a.mid b.mid
  show ((form.pair a.mid b.mid).map fun c => Span.eased c a.half b.half).getLast?.map
    Span.finish = _
  rw [List.getLast?_map]
  cases hl : (form.pair a.mid b.mid).getLast? with
  | none =>
    rw [hl] at h
    cases h
  | some s =>
    rw [hl] at h
    have h3 : s.p3 = b.mid := Option.some.inj h
    show some (Cut.mk s.p3 b.half) = some b
    rw [h3]

/-- **A ribbon with a collar at its end is joined**, where the ribbon is. -/
theorem joined_flare (r : Ribbon) (run : Vec) (k wide : Rat) (h : r.Joined = true) :
    (r.flare run k wide).Joined = true := by
  obtain ⟨spans⟩ := r
  cases spans with
  | nil => exact h
  | cons s0 rest =>
    obtain ⟨sz, hz⟩ := Curve.getLast?_cons_some s0 rest
    have e : (Ribbon.mk (s0 :: rest)).flare run k wide =
        ⟨(s0 :: rest) ++ [Span.collar sz.finish run k wide]⟩ := by
      simp only [flare, finish?, hz, Option.map_some]
    rw [Joined, Bool.and_eq_true] at h
    rw [e, Joined, Bool.and_eq_true]
    show
      Cubic.Chained
          (((s0 :: rest) ++ [Span.collar sz.finish run k wide]).map fun s => s.centre) = true ∧
        Cubic.Chained
          (((s0 :: rest) ++ [Span.collar sz.finish run k wide]).map fun s => s.half) = true
    rw [List.map_append, List.map_append]
    constructor
    · refine Cubic.chained_append _ _ h.1 rfl ?_
      intro x y hx hy
      cases hy
      rw [List.getLast?_map, hz] at hx
      cases hx
      rfl
    · refine Cubic.chained_append _ _ h.2 rfl ?_
      intro x y hx hy
      cases hy
      rw [List.getLast?_map, hz] at hx
      cases hx
      rfl

/-- **A ribbon with a collar ends at the cut that is wider by the collar**: `run` on, and
wider by `wide` times the quarter turn of `run` on each side. -/
theorem finish?_flare (r : Ribbon) (run : Vec) (k wide : Rat) (c : Cut) (h : r.finish? = some c) :
    (r.flare run k wide).finish? = some ⟨c.mid + run, c.half + Vec.scale wide run.perp⟩ := by
  have e : r.flare run k wide = ⟨r.spans ++ [Span.collar c run k wide]⟩ := by
    unfold flare
    rw [h]
  rw [e]
  show ((r.spans ++ [Span.collar c run k wide]).getLast?).map Span.finish = _
  rw [List.getLast?_concat]
  rfl

/-- A collar at the end of a ribbon leaves its start. -/
theorem start?_flare (r : Ribbon) (run : Vec) (k wide : Rat) :
    (r.flare run k wide).start? = r.start? := by
  obtain ⟨spans⟩ := r
  cases spans with
  | nil => rfl
  | cons s0 rest =>
    obtain ⟨sz, hz⟩ := Curve.getLast?_cons_some s0 rest
    have e : (Ribbon.mk (s0 :: rest)).flare run k wide =
        ⟨(s0 :: rest) ++ [Span.collar sz.finish run k wide]⟩ := by
      simp only [flare, finish?, hz, Option.map_some]
    rw [e]
    rfl

/-- **A ribbon run the other way is joined**, where the ribbon is. -/
theorem joined_reverse (r : Ribbon) (h : r.Joined = true) : r.reverse.Joined = true := by
  rw [Joined, Bool.and_eq_true] at h
  rw [Joined, Bool.and_eq_true]
  have ec : (r.reverse.spans.map fun s => s.centre) =
      Cubic.reverseAll (r.spans.map fun s => s.centre) := by
    simp only [reverse, Cubic.reverseAll, List.map_reverse, List.map_map]
    rfl
  have eh : (r.reverse.spans.map fun s => s.half) =
      (Cubic.reverseAll (r.spans.map fun s => s.half)).map (Cubic.map fun v => -v) := by
    simp only [reverse, Cubic.reverseAll, List.map_reverse, List.map_map]
    rfl
  rw [ec, eh]
  exact ⟨Cubic.chained_reverseAll _ h.1, Cubic.chained_map _ _ (Cubic.chained_reverseAll _ h.2)⟩

/-- A ribbon with a collar at its start is joined, where the ribbon is. -/
theorem joined_flareStart (r : Ribbon) (run : Vec) (k wide : Rat) (h : r.Joined = true) :
    (r.flareStart run k wide).Joined = true :=
  joined_reverse _ (joined_flare _ run k wide (joined_reverse r h))

/-- A ribbon run the other way starts at the cut at which it ended, its lips on the other
sides. -/
theorem start?_reverse (r : Ribbon) : r.reverse.start? = r.finish?.map Cut.flip := by
  simp only [start?, finish?, reverse, List.head?_map, List.head?_reverse, Option.map_map]
  rfl

theorem finish?_reverse (r : Ribbon) : r.reverse.finish? = r.start?.map Cut.flip := by
  simp only [start?, finish?, reverse, List.getLast?_map, List.getLast?_reverse, Option.map_map]
  rfl

/-- A ribbon run the other way twice is the ribbon. -/
theorem reverse_reverse (r : Ribbon) : r.reverse.reverse = r := by
  obtain ⟨spans⟩ := r
  show Ribbon.mk ((spans.reverse.map Span.reverse).reverse.map Span.reverse) = Ribbon.mk spans
  have e : spans.map (Span.reverse ∘ Span.reverse) = spans := by
    have h : spans.map (Span.reverse ∘ Span.reverse) = spans.map id :=
      List.map_congr_left fun s _ => Span.reverse_reverse s
    rw [h, List.map_id]
  simp only [List.map_reverse, List.reverse_reverse, List.map_map]
  rw [e]

/-- **A ribbon with a collar at its start starts at the cut that is wider by the collar**:
`run` back, and wider by `wide` times the quarter turn of `run` on each side. -/
theorem start?_flareStart (r : Ribbon) (run : Vec) (k wide : Rat) (c : Cut)
    (h : r.start? = some c) :
    (r.flareStart run k wide).start? =
      some ⟨c.mid + run, c.half - Vec.scale wide run.perp⟩ := by
  have h' : r.reverse.finish? = some c.flip := by rw [finish?_reverse, h]; rfl
  rw [flareStart, start?_reverse, finish?_flare _ run k wide _ h']
  show some (Cut.mk (c.mid + run) (-(-c.half + Vec.scale wide run.perp))) = _
  have e : -(-c.half + Vec.scale wide run.perp) = c.half - Vec.scale wide run.perp := by
    apply Vec.ext <;> simp only [Vec.neg_def, Vec.add_def, Vec.sub_def] <;> grind
  rw [e]

/-! ## Every constructor at a moved line is the ribbon, moved -/

theorem easedSpans_move (d : Vec) : ∀ (line : List Cubic) (halves : List Vec),
    easedSpans (line.map (Cubic.move d)) halves = (easedSpans line halves).map (Span.move d)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: _, [_] => rfl
  | c :: cs, a :: b :: hs => by
    show Span.eased (c.move d) a b :: easedSpans (cs.map (Cubic.move d)) (b :: hs) =
      (Span.eased c a b).move d :: (easedSpans cs (b :: hs)).map (Span.move d)
    rw [easedSpans_move d cs (b :: hs)]
    rfl

/-- **A ribbon along a moved line is the ribbon, moved.** -/
theorem eased_move (d : Vec) (line : List Cubic) (halves : List Vec) :
    eased (line.map (Cubic.move d)) halves = (eased line halves).move d := by
  show Ribbon.mk _ = Ribbon.mk _
  rw [easedSpans_move]
  rfl

theorem across_move (d u : Vec) (line : List Cubic) (widths : List Rat) :
    across u (line.map (Cubic.move d)) widths = (across u line widths).move d :=
  eased_move d line _

/-- A moved line has the directions of the line at its joints. -/
theorem headings_move (d : Vec) (line : List Cubic) :
    headings (line.map (Cubic.move d)) = headings line := by
  cases line with
  | nil => rfl
  | cons c rest =>
    simp only [headings, List.map_cons, List.map_map, Function.comp_def, Cubic.move_direction]

theorem along_move (d : Vec) (line : List Cubic) (widths : List Rat) (places : Nat) :
    along (line.map (Cubic.move d)) widths places = (along line widths places).move d := by
  rw [along, headings_move, eased_move]
  rfl

/-- **A link between two moved cuts is the link, moved.** -/
theorem link_move (d : Vec) (form : Curve) (a b : Cut) :
    link form (a.move d) (b.move d) = (link form a b).move d := by
  show Ribbon.mk ((form.pair (a.mid + d) (b.mid + d)).map fun c => Span.eased c a.half b.half) =
    Ribbon.mk (((form.pair a.mid b.mid).map fun c => Span.eased c a.half b.half).map (Span.move d))
  rw [Curve.pair_move, List.map_map, List.map_map]
  rfl

/-- **The collar of a moved ribbon is the collar, moved.** -/
theorem flare_move (d : Vec) (r : Ribbon) (run : Vec) (k wide : Rat) :
    (r.move d).flare run k wide = (r.flare run k wide).move d := by
  obtain ⟨spans⟩ := r
  cases spans with
  | nil => rfl
  | cons s0 rest =>
    obtain ⟨sz, hz⟩ := Curve.getLast?_cons_some s0 rest
    have hz' : ((s0 :: rest).map (Span.move d)).getLast? = some (sz.move d) := by
      rw [List.getLast?_map, hz]
      rfl
    have e : (Ribbon.mk (s0 :: rest)).flare run k wide =
        ⟨(s0 :: rest) ++ [Span.collar sz.finish run k wide]⟩ := by
      simp only [flare, finish?, hz, Option.map_some]
    have e' : ((Ribbon.mk (s0 :: rest)).move d).flare run k wide =
        ⟨(s0 :: rest).map (Span.move d) ++ [Span.collar (sz.move d).finish run k wide]⟩ := by
      simp only [flare, finish?, move, hz', Option.map_some]
    rw [e, e']
    show Ribbon.mk _ =
      Ribbon.mk (((s0 :: rest) ++ [Span.collar sz.finish run k wide]).map (Span.move d))
    rw [List.map_append]
    have ec : Span.collar (sz.move d).finish run k wide =
        (Span.collar sz.finish run k wide).move d :=
      Span.flare_move d sz.finish run (Vec.scale wide run.perp) k
    rw [ec]
    rfl

/-- A moved ribbon run the other way is the ribbon run the other way, moved. -/
theorem reverse_move (d : Vec) (r : Ribbon) : (r.move d).reverse = r.reverse.move d := by
  simp only [reverse, move, List.map_reverse, List.map_map]
  rfl

/-- The collar at the start of a moved ribbon is the collar, moved. -/
theorem flareStart_move (d : Vec) (r : Ribbon) (run : Vec) (k wide : Rat) :
    (r.move d).flareStart run k wide = (r.flareStart run k wide).move d := by
  rw [flareStart, reverse_move, flare_move, reverse_move]
  rfl

/-! ## A link -/

/-- **The right edge of a link along `x` is the link between the two right lips**, where the
two halves are as far along `x`: for two cuts that lie along `y`, both not at all. -/
theorem link_bumpX_rights (reach : Rat) (a b : Cut) (h : a.half.x = b.half.x) :
    (link (.bumpX reach) a b).rights = (Curve.bumpX reach).pair a.right b.right := by
  apply Curve.list_one
  apply Cubic.ext <;> apply Vec.ext <;>
    simp only [Span.right, Span.eased, Cut.right, Vec.add_def] <;> grind

/-- The left edge of a link along `x` is the link between the two left lips. -/
theorem link_bumpX_lefts (reach : Rat) (a b : Cut) (h : a.half.x = b.half.x) :
    (link (.bumpX reach) a b).lefts = (Curve.bumpX reach).pair a.left b.left := by
  apply Curve.list_one
  apply Cubic.ext <;> apply Vec.ext <;>
    simp only [Span.left, Span.eased, Cut.left, Vec.sub_def] <;> grind

/-- **The right edge of a link along `y` is the link between the two right lips**, where the
two halves are as far along `y`. -/
theorem link_bumpY_rights (reach : Rat) (a b : Cut) (h : a.half.y = b.half.y) :
    (link (.bumpY reach) a b).rights = (Curve.bumpY reach).pair a.right b.right := by
  apply Curve.list_one
  apply Cubic.ext <;> apply Vec.ext <;>
    simp only [Span.right, Span.eased, Cut.right, Vec.add_def] <;> grind

/-- The left edge of a link along `y` is the link between the two left lips. -/
theorem link_bumpY_lefts (reach : Rat) (a b : Cut) (h : a.half.y = b.half.y) :
    (link (.bumpY reach) a b).lefts = (Curve.bumpY reach).pair a.left b.left := by
  apply Curve.list_one
  apply Cubic.ext <;> apply Vec.ext <;>
    simp only [Span.left, Span.eased, Cut.left, Vec.sub_def] <;> grind

/-- **A bump along `x` between two points stays in every box that holds them**, for a reach
from `0` to `1`. Its place is beside `Curve.chained_pair` of
`Whatwg/Svg/Geometry/Shape/Laws.lean`. -/
theorem _root_.Whatwg.Svg.Value.Curve.bumpX_within {B : Box} {a b : Vec} {reach : Rat}
    (h0 : 0 ≤ reach) (h1 : reach ≤ 1) (ha : B.Contains a) (hb : B.Contains b) (c : Cubic)
    (hc : c ∈ (Curve.bumpX reach).pair a b) : B.Includes c.box := by
  have e : c = ⟨a, ⟨a.x + reach * (b.x - a.x), a.y⟩, ⟨b.x - reach * (b.x - a.x), b.y⟩, b⟩ :=
    List.mem_singleton.mp hc
  have hx := Box.step_mem ha.1 ha.2.1 hb.1 hb.2.1 h0 h1
  have hx' := Box.step_mem hb.1 hb.2.1 ha.1 ha.2.1 h0 h1
  rw [e]
  refine Cubic.includes_box ha ⟨hx.1, hx.2, ha.2.2.1, ha.2.2.2⟩ ?_ hb
  simp only [Box.Contains] at hb ⊢
  grind

/-- A bump along `y` between two points stays in every box that holds them. -/
theorem _root_.Whatwg.Svg.Value.Curve.bumpY_within {B : Box} {a b : Vec} {reach : Rat}
    (h0 : 0 ≤ reach) (h1 : reach ≤ 1) (ha : B.Contains a) (hb : B.Contains b) (c : Cubic)
    (hc : c ∈ (Curve.bumpY reach).pair a b) : B.Includes c.box := by
  have e : c = ⟨a, ⟨a.x, a.y + reach * (b.y - a.y)⟩, ⟨b.x, b.y - reach * (b.y - a.y)⟩, b⟩ :=
    List.mem_singleton.mp hc
  have hy := Box.step_mem ha.2.2.1 ha.2.2.2 hb.2.2.1 hb.2.2.2 h0 h1
  have hy' := Box.step_mem hb.2.2.1 hb.2.2.2 ha.2.2.1 ha.2.2.2 h0 h1
  rw [e]
  refine Cubic.includes_box ha ⟨ha.1, ha.2.1, hy.1, hy.2⟩ ?_ hb
  simp only [Box.Contains] at hb ⊢
  grind

/-- **A link along `x` stays in every box that holds its four lips**, for a reach from `0` to
`1` and two halves that are as far along `x`: the box of every segment of its outline lies in
that box. A layout that keeps the lips of a link clear of a node keeps the link clear of it. -/
theorem link_bumpX_within (reach : Rat) (a b : Cut) {B : Box} (h : a.half.x = b.half.x)
    (h0 : 0 ≤ reach) (h1 : reach ≤ 1) (hal : B.Contains a.left) (har : B.Contains a.right)
    (hbl : B.Contains b.left) (hbr : B.Contains b.right) (c : Cubic)
    (hc : c ∈ (link (.bumpX reach) a b).outline) : B.Includes c.box := by
  refine outline_within_edges _ B ?_ ?_ c hc
  · intro s hs
    have hm : s.right ∈ (link (.bumpX reach) a b).rights := List.mem_map_of_mem hs
    rw [link_bumpX_rights reach a b h] at hm
    exact Curve.bumpX_within h0 h1 har hbr _ hm
  · intro s hs
    have hm : s.left ∈ (link (.bumpX reach) a b).lefts := List.mem_map_of_mem hs
    rw [link_bumpX_lefts reach a b h] at hm
    exact Curve.bumpX_within h0 h1 hal hbl _ hm

/-- A link along `y` stays in every box that holds its four lips. -/
theorem link_bumpY_within (reach : Rat) (a b : Cut) {B : Box} (h : a.half.y = b.half.y)
    (h0 : 0 ≤ reach) (h1 : reach ≤ 1) (hal : B.Contains a.left) (har : B.Contains a.right)
    (hbl : B.Contains b.left) (hbr : B.Contains b.right) (c : Cubic)
    (hc : c ∈ (link (.bumpY reach) a b).outline) : B.Includes c.box := by
  refine outline_within_edges _ B ?_ ?_ c hc
  · intro s hs
    have hm : s.right ∈ (link (.bumpY reach) a b).rights := List.mem_map_of_mem hs
    rw [link_bumpY_rights reach a b h] at hm
    exact Curve.bumpY_within h0 h1 har hbr _ hm
  · intro s hs
    have hm : s.left ∈ (link (.bumpY reach) a b).lefts := List.mem_map_of_mem hs
    rw [link_bumpY_lefts reach a b h] at hm
    exact Curve.bumpY_within h0 h1 hal hbl _ hm

/-! ## The lanes of a ribbon -/

/-- The right edge of a lane: at each of its four points, the share `g` of the way from the
left edge of the span to its right. -/
theorem Span.part_right (s : Span) (f g : Rat) :
    (s.part f g).right =
      ⟨s.left.p0.lerp s.right.p0 g, s.left.p1.lerp s.right.p1 g, s.left.p2.lerp s.right.p2 g,
        s.left.p3.lerp s.right.p3 g⟩ := by
  apply Cubic.ext <;> apply Vec.ext <;>
    simp only [Span.part, Span.right, Span.left, Cubic.map, Vec.lerp, Vec.scale, Vec.add_def,
      Vec.sub_def] <;> grind

/-- The left edge of a lane: the share `f` of the way. -/
theorem Span.part_left (s : Span) (f g : Rat) :
    (s.part f g).left =
      ⟨s.left.p0.lerp s.right.p0 f, s.left.p1.lerp s.right.p1 f, s.left.p2.lerp s.right.p2 f,
        s.left.p3.lerp s.right.p3 f⟩ := by
  apply Cubic.ext <;> apply Vec.ext <;>
    simp only [Span.part, Span.right, Span.left, Cubic.map, Vec.lerp, Vec.scale, Vec.add_def,
      Vec.sub_def] <;> grind

/-- **Two lanes that are neighbours share an edge**: the right edge of the lane from `f` to
`g` is the left edge of the lane from `g` to `h`, as one cubic. So there is no gap and no
overlap between them at any parameter. -/
theorem Span.part_right_left (s : Span) (f g h : Rat) :
    (s.part f g).right = (s.part g h).left := by
  rw [Span.part_right, Span.part_left]

/-- **At every parameter the right edge of a lane is the share `g` of the way across the
span**, from its left edge to its right. -/
theorem Span.part_right_pointAt (s : Span) (f g t : Rat) :
    (s.part f g).right.pointAt t = (s.left.pointAt t).lerp (s.right.pointAt t) g := by
  rw [Span.part_right]
  apply Vec.ext <;> simp only [Cubic.pointAt, Cubic.blossom, Vec.lerp] <;> grind

/-- The lane from `0` to `1` is the span. -/
theorem Span.part_zero_one (s : Span) : s.part 0 1 = s := by
  apply Span.ext <;> apply Cubic.ext <;> apply Vec.ext <;>
    simp only [Span.part, Cubic.map, Vec.scale, Vec.add_def] <;> grind

/-- A lane starts at that part of the cut at which the span starts. -/
theorem Span.part_start (s : Span) (f g : Rat) : (s.part f g).start = s.start.part f g := rfl

/-- A lane ends at that part of the cut at which the span ends. -/
theorem Span.part_finish (s : Span) (f g : Rat) : (s.part f g).finish = s.finish.part f g := rfl

/-- A lane of a moved span is the lane, moved. -/
theorem Span.part_move (d : Vec) (s : Span) (f g : Rat) :
    (s.move d).part f g = (s.part f g).move d := by
  apply Span.ext
  · apply Cubic.ext <;> apply Vec.ext <;>
      simp only [Span.part, Span.move, Cubic.move, Cubic.map, Vec.add_def] <;> grind
  · rfl

/-- The centres of the lanes of spans whose centres are a chain and whose halves are a chain
are a chain. -/
theorem chained_lane (f g : Rat) : ∀ ss : List Span,
    Cubic.Chained (ss.map fun s => s.centre) = true →
    Cubic.Chained (ss.map fun s => s.half) = true →
    Cubic.Chained (ss.map fun s => (s.part f g).centre) = true
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: rest, hc, hh => by
    simp only [List.map_cons] at hc hh
    rw [Cubic.chained_cons, Bool.and_eq_true, decide_eq_true_eq] at hc hh
    have ih := chained_lane f g (b :: rest) hc.2 hh.2
    simp only [List.map_cons] at ih ⊢
    rw [Cubic.chained_cons, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ih⟩
    show a.centre.p3 + Vec.scale (f + g - 1) a.half.p3 =
      b.centre.p0 + Vec.scale (f + g - 1) b.half.p0
    rw [hc.1, hh.1]

/-- **A lane of a joined ribbon is joined.** -/
theorem joined_lane (r : Ribbon) (f g : Rat) (h : r.Joined = true) :
    (r.lane f g).Joined = true := by
  rw [Joined, Bool.and_eq_true] at h
  rw [Joined, Bool.and_eq_true]
  have eh : ((r.lane f g).spans.map fun s => s.half) =
      (r.spans.map fun s => s.half).map (Cubic.map (Vec.scale (g - f))) := by
    simp only [lane, List.map_map]
    rfl
  have ec : ((r.lane f g).spans.map fun s => s.centre) =
      r.spans.map fun s => (s.part f g).centre := by
    simp only [lane, List.map_map]
    rfl
  rw [ec, eh]
  exact ⟨chained_lane f g r.spans h.1 h.2, Cubic.chained_map _ _ h.2⟩

/-- **Two lanes of a ribbon that are neighbours share an edge along its whole length**: the
right edge of the lane from `f` to `g` is the left edge of the lane from `g` to `h`. A trunk
drawn as its lanes has no gap and no overlap between them. -/
theorem lane_rights (r : Ribbon) (f g h : Rat) : (r.lane f g).rights = (r.lane g h).lefts := by
  simp only [rights, lefts, lane, List.map_map]
  exact List.map_congr_left fun s _ => Span.part_right_left s f g h

/-- The lane from `0` to `1` is the ribbon. -/
theorem lane_zero_one (r : Ribbon) : r.lane 0 1 = r := by
  obtain ⟨spans⟩ := r
  show Ribbon.mk (spans.map fun s => s.part 0 1) = Ribbon.mk spans
  have h : (spans.map fun s => s.part 0 1) = spans.map id :=
    List.map_congr_left fun s _ => Span.part_zero_one s
  rw [h, List.map_id]

/-- A lane starts at that part of the cut at which the ribbon starts. -/
theorem start?_lane (r : Ribbon) (f g : Rat) :
    (r.lane f g).start? = r.start?.map fun c => c.part f g := by
  simp only [start?, lane, List.head?_map, Option.map_map]
  rfl

/-- **A lane ends at that part of the cut at which the ribbon ends**: a branch that starts at
a part of a split (`Cut.parts`) carries on the lane of its trunk. -/
theorem finish?_lane (r : Ribbon) (f g : Rat) :
    (r.lane f g).finish? = r.finish?.map fun c => c.part f g := by
  simp only [finish?, lane, List.getLast?_map, Option.map_map]
  rfl

/-- **The lanes of a ribbon end at the parts of the cut at which it ends**, weight for
weight. -/
theorem lanes_finish (r : Ribbon) (ws : List Rat) (c : Cut) (h : r.finish? = some c) :
    (r.lanes ws).map finish? = (c.parts ws).map some := by
  simp only [lanes, Cut.parts, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  show (r.lane (p.1 / total ws) (p.2 / total ws)).finish? = _
  rw [finish?_lane, h]
  rfl

/-- A lane of a moved ribbon is the lane, moved. -/
theorem lane_move (d : Vec) (r : Ribbon) (f g : Rat) :
    (r.move d).lane f g = (r.lane f g).move d := by
  simp only [lane, move, List.map_map]
  congr 1
  exact List.map_congr_left fun s _ => Span.part_move d s f g

/-! ## A ribbon as a thing that moves

`Whatwg/Svg/Scene/Moves.lean` has the class of things that move, and
`Whatwg/Svg/Geometry/Grid.lean` its instances for a point, a segment and a box. A cut and a
ribbon are instances too, so the laws of that class are laws of them. -/

theorem Span.move_zero (s : Span) : s.move Vec.zero = s := by
  apply Span.ext
  · exact Cubic.move_zero _
  · rfl

theorem Span.move_move (d e : Vec) (s : Span) : (s.move d).move e = s.move (d + e) := by
  apply Span.ext
  · exact Cubic.move_move d e _
  · rfl

/-- A ribbon moved by nothing is the ribbon. -/
theorem move_zero (r : Ribbon) : r.move Vec.zero = r := by
  obtain ⟨spans⟩ := r
  show Ribbon.mk (spans.map (Span.move Vec.zero)) = Ribbon.mk spans
  have h : spans.map (Span.move Vec.zero) = spans.map id :=
    List.map_congr_left fun s _ => Span.move_zero s
  rw [h, List.map_id]

/-- A ribbon moved twice is the ribbon moved by the sum. -/
theorem move_move (d e : Vec) (r : Ribbon) : (r.move d).move e = r.move (d + e) := by
  obtain ⟨spans⟩ := r
  show Ribbon.mk ((spans.map (Span.move d)).map (Span.move e)) =
    Ribbon.mk (spans.map (Span.move (d + e)))
  have h : spans.map (Span.move e ∘ Span.move d) = spans.map (Span.move (d + e)) :=
    List.map_congr_left fun s _ => Span.move_move d e s
  rw [List.map_map, h]

/-- A cut moves by a step. -/
instance : Whatwg.Svg.Scene.Moves Vec Cut where
  move d c := c.move d
  move_zero := Cut.move_zero
  move_move := Cut.move_move

/-- A ribbon moves with its spans. -/
instance : Whatwg.Svg.Scene.Moves Vec Ribbon where
  move d r := r.move d
  move_zero := move_zero
  move_move := move_move

/-- **The outline of a ribbon commutes with every move**, as `Whatwg/Svg/Scene/Moves.lean` says
it: a program that stores the outline of a ribbon and moves it has the outline of the moved
ribbon (`Commutes.stored`). -/
theorem commutes_outline : Whatwg.Svg.Scene.Commutes Ribbon.outline :=
  fun d r => outline_move d r

/-! ## A control -/

/-- **A ribbon of one half along a straight segment is the four straight sides between its
four lips**: a rectangle where the half is at a right angle to the segment, and what one
expects of a ribbon of constant width. -/
theorem outline_even_line (a b h : Vec) :
    (eased [Cubic.line a b] [h, h]).outline =
      [Cubic.line (a + h) (b + h), Cubic.line (b + h) (b - h), Cubic.line (b - h) (a - h),
        Cubic.line (a - h) (a + h)] := by
  have e : (eased [Cubic.line a b] [h, h]).outline =
      [(Span.even (Cubic.line a b) h).right, Cubic.line (b + h) (b - h),
        (Span.even (Cubic.line a b) h).left.reverse, Cubic.line (a - h) (a + h)] := rfl
  rw [e, Span.even_line_right, Span.even_line_left, Cubic.line_reverse]

end Ribbon

end Whatwg.Svg.Value
