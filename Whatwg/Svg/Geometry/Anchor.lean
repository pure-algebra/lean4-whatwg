import Whatwg.Svg.Geometry.Angle
import Whatwg.Svg.Geometry.Root

/-!
# Whatwg.Svg.Geometry.Anchor

Owner: a curve drawn through anchors, and the law that smooth anchors make no kink (slice S23 of
`docs/SVG-PACKAGE-PLAN.md`; ruling SV-117).

A drawing program draws a curve through *anchors*: each a point with a handle behind it and a
handle ahead of it. A cubic segment leaves an anchor towards its point plus its handle ahead, and
arrives at the next towards its point less its handle behind (`Anchor.cubic`). So the segments
of a list of anchors start where the ones before them end (`chained_path`), and a loop of anchors,
which runs on from the last back to the first, ends where it starts (`closed_loop`).

**No kink.** Two segments meet with no kink when the second leaves the joint in the direction in
which the first arrives, at some positive speed (`Cubic.Meets`). That is a tangent that turns
continuously through the joint, the property a drawing program calls a smooth point. A list of
segments is `Cubic.Kinkless` when every two neighbours meet so, and `Cubic.KinklessLoop` when the
last also meets the first. The joint between two segments of anchors is the anchor between them,
so a joint has no kink exactly where its anchor's two handles point one way (`Anchor.Smooth`):
`meets_cubic`, and from it `kinkless_path` and `kinklessLoop_loop`. Every outline of slice S23 is a
list of anchors, so each of its no-kink laws is a fact about each anchor alone.

**Moves and turns of direction.** A moved anchor moves its segments (`path_move`, `loop_move`).
An anchor run the other way, its handles exchanged and reversed (`flip`), is smooth when it was
(`smooth_flip`).

**Through points** (`Anchor.through`): a curve through a list of points, each point an anchor whose
handles lie along the chord from the point before it to the point after it, each handle a third
of the chord of its own segment, and the two ends along given directions. lean4-effect4 draws the
edges of a stretch so (`throughC` of its `tools/Tools/View/Tube/Outline.lean` at `fb74420d0`). It
differs from d3's cardinal spline (`Curve.cardinal` of `Whatwg/Svg/Geometry/Shape.lean`) where the
points are unevenly spaced: a handle is as long as its own segment allows, so a short segment
beside a long one does not overshoot. A direction is a positive multiple of its chord exactly; its
length is one to within the rounding of a square root (`Vec.unit` of
`Whatwg/Svg/Geometry/Root.lean`), which changes no direction and so no kink.

What this module does not claim: that a curve through anchors does not cross itself; how far a
segment stands from any other curve.
-/

namespace Whatwg.Svg.Value

/-- **An anchor**: a point, and its two handles, as vectors from the point. A segment that leaves
the anchor heads for `point + ahead`, and one that arrives comes from `point - back`. -/
structure Anchor where
  point : Vec
  back : Vec
  ahead : Vec
  deriving DecidableEq, Repr, Inhabited

namespace Cubic

/-- **Two segments meet with no kink**: the second starts where the first ends, the first arrives
with a velocity that is not nothing, and the second leaves along it: some positive multiple of
the one velocity is some positive multiple of the other. -/
def Meets (a b : Cubic) : Prop :=
  a.p3 = b.p0 ∧ a.velocity 1 ≠ Vec.zero ∧
    ∃ j k : Rat, 0 < j ∧ 0 < k ∧ Vec.scale j (b.velocity 0) = Vec.scale k (a.velocity 1)

/-- **A list of segments with no kink**: every two neighbours meet with no kink. -/
def Kinkless : List Cubic → Prop
  | a :: b :: rest => Meets a b ∧ Kinkless (b :: rest)
  | _ => True

/-- **A closed outline with no kink**: a list with no kink whose last segment also meets its
first with no kink. -/
def KinklessLoop (cs : List Cubic) : Prop :=
  Kinkless cs ∧ ∀ first last, cs.head? = some first → cs.getLast? = some last → Meets last first

end Cubic

namespace Anchor

/-- **The segment from one anchor to the next**: it leaves `a` towards `a.point + a.ahead` and
arrives at `b` from `b.point - b.back`. -/
def cubic (a b : Anchor) : Cubic := ⟨a.point, a.point + a.ahead, b.point - b.back, b.point⟩

/-- **The segments through a list of anchors**, from each to the next: none for fewer than two. -/
def path : List Anchor → List Cubic
  | a :: b :: rest => cubic a b :: path (b :: rest)
  | _ => []

/-- **The closed outline through a list of anchors**: from each to the next, and from the last
back to the first. One anchor makes one segment from itself to itself. -/
def loop : List Anchor → List Cubic
  | [] => []
  | a :: rest => path (a :: (rest ++ [a]))

/-- The anchor moved by `d`: its point moved, its handles kept. -/
def move (d : Vec) (a : Anchor) : Anchor := { a with point := a.point + d }

/-- **The anchor run the other way**: what arrived now leaves, and what left now arrives. -/
def flip (a : Anchor) : Anchor := ⟨a.point, -a.ahead, -a.back⟩

/-- **A smooth anchor**: its handle behind is not nothing, and a positive multiple of its handle
ahead is a positive multiple of it, so the two point one way. -/
def Smooth (a : Anchor) : Prop :=
  a.back ≠ Vec.zero ∧ ∃ j k : Rat, 0 < j ∧ 0 < k ∧ Vec.scale j a.ahead = Vec.scale k a.back

/-- **An anchor along a direction**: at `p`, with a handle `behind` long back along `d` and one
`ahead` long on along it. -/
def along (p d : Vec) (behind ahead : Rat) : Anchor := ⟨p, Vec.scale behind d, Vec.scale ahead d⟩

/-! ## A curve through points -/

/-- The anchors of a curve through points after the point `prev`: each point's direction is the
chord from the point before it to the point after it, scaled to length one at `places` places,
and the last point's is `last`; each handle is a third of its own segment's length, rounded down at
`places` places. -/
def throughFrom (places : Nat) (last : Vec) : Vec → List Vec → List Anchor
  | _, [] => []
  | prev, [q] => [along q (last.unit places) (prev.dist q places / 3) 0]
  | prev, q :: r :: rest =>
    along q ((r - prev).unit places) (prev.dist q places / 3) (q.dist r places / 3) ::
      throughFrom places last q (r :: rest)

/-- **The anchors of a curve through points**: each point an anchor whose handles lie along its
direction, the one behind a third of the distance to the point before and the one ahead a third
of the distance to the point after. The direction of a point between two others is the chord of
those two; the first point's is `first` and the last's is `last`, each scaled to length one at
`places` places. The first point has no handle behind and the last none ahead. -/
def through (points : List Vec) (first last : Vec) (places : Nat := 9) : List Anchor :=
  match points with
  | [] => []
  | [p] => [along p (first.unit places) 0 0]
  | p :: q :: rest => along p (first.unit places) 0 (p.dist q places / 3) :: throughFrom places last p (q :: rest)

/-! ## Laws -/

theorem cubic_p0 (a b : Anchor) : (cubic a b).p0 = a.point := rfl
theorem cubic_p3 (a b : Anchor) : (cubic a b).p3 = b.point := rfl

/-- **The segments through anchors are a chain.** -/
theorem chained_path : ∀ (l : List Anchor), Cubic.Chained (path l) = true
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
    show Cubic.Chained (cubic a b :: cubic b c :: path (c :: rest)) = true
    rw [Cubic.chained_cons, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨rfl, chained_path (b :: c :: rest)⟩

/-- The segments through two anchors or more start at the first. -/
theorem head?_path (a b : Anchor) (rest : List Anchor) :
    (path (a :: b :: rest)).head? = some (cubic a b) := rfl

/-- The segments through a list that ends in two anchors end with the segment between them. -/
theorem getLast?_path : ∀ (l : List Anchor) (y z : Anchor),
    (path (l ++ [y, z])).getLast? = some (cubic y z)
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | x :: w :: l, y, z => by
    have ih := getLast?_path (w :: l) y z
    show (cubic x w :: path (w :: l ++ [y, z])).getLast? = some (cubic y z)
    rw [List.getLast?_cons, ih, Option.getD_some]

/-- A list and itself again at its end is its front, then its last and its first. -/
theorem ring_split (a : Anchor) (rest : List Anchor) :
    ∃ (front : List Anchor) (z : Anchor), a :: (rest ++ [a]) = front ++ [z, a] ∧ (z = a ∨ z ∈ rest) := by
  rcases List.eq_nil_or_concat rest with h | ⟨rs, z, h⟩
  · subst h
    exact ⟨[], a, rfl, Or.inl rfl⟩
  · rw [List.concat_eq_append] at h
    subst h
    refine ⟨a :: rs, z, ?_, Or.inr List.mem_concat_self⟩
    simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- The closed outline through anchors starts with a segment from the first. -/
theorem loop_head? (a : Anchor) (rest : List Anchor) :
    ∃ b, (loop (a :: rest)).head? = some (cubic a b) := by
  cases rest with
  | nil => exact ⟨a, rfl⟩
  | cons b rest => exact ⟨b, rfl⟩

/-- **The closed outline through anchors ends where it starts.** -/
theorem closed_loop (l : List Anchor) : Cubic.Closed (loop l) = true := by
  cases l with
  | nil => rfl
  | cons a rest =>
    obtain ⟨front, z, hs, _⟩ := ring_split a rest
    obtain ⟨b, hb⟩ := loop_head? a rest
    have hl : (loop (a :: rest)).getLast? = some (cubic z a) := by
      show (path (a :: (rest ++ [a]))).getLast? = _
      rw [hs]
      exact getLast?_path front z a
    cases h : loop (a :: rest) with
    | nil => rw [h] at hb; cases hb
    | cons c cs =>
      rw [h] at hb hl
      have hc : c = cubic a b := Option.some.inj hb
      unfold Cubic.Closed
      rw [Bool.and_eq_true, ← h]
      refine ⟨chained_path _, ?_⟩
      rw [h, hl, hc]
      show (some a.point == some a.point) = true
      exact beq_self_eq_true _

/-- The segment between two moved anchors is the segment, moved. -/
theorem cubic_move (d : Vec) (a b : Anchor) : cubic (a.move d) (b.move d) = (cubic a b).move d := by
  apply Cubic.ext <;>
    simp only [cubic, move, Cubic.move, Cubic.map] <;> apply Vec.ext <;>
    simp only [Vec.add_def, Vec.sub_def] <;> grind

/-- **Moved anchors give the moved segments.** -/
theorem path_move (d : Vec) : ∀ (l : List Anchor), path (l.map (move d)) = (path l).map (Cubic.move d)
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    show cubic (a.move d) (b.move d) :: path ((b :: rest).map (move d)) =
      (cubic a b).move d :: (path (b :: rest)).map (Cubic.move d)
    rw [cubic_move, path_move d (b :: rest)]

/-- **A moved closed outline**: moved anchors give the moved outline. -/
theorem loop_move (d : Vec) (l : List Anchor) : loop (l.map (move d)) = (loop l).map (Cubic.move d) := by
  cases l with
  | nil => rfl
  | cons a rest =>
    show path (a.move d :: (rest.map (move d) ++ [a.move d])) = (path (a :: (rest ++ [a]))).map (Cubic.move d)
    rw [← path_move]
    simp only [List.map_cons, List.map_append, List.map_nil]

/-- The segment between two anchors run the other way is the segment, reversed. -/
theorem cubic_flip (a b : Anchor) : cubic b.flip a.flip = (cubic a b).reverse := by
  apply Cubic.ext <;> simp only [cubic, flip, Cubic.reverse] <;> apply Vec.ext <;>
    simp only [Vec.add_def, Vec.sub_def, Vec.neg_def] <;> grind

/-- **An anchor run the other way is smooth when it was.** -/
theorem smooth_flip {a : Anchor} (h : a.Smooth) : a.flip.Smooth := by
  obtain ⟨hb, j, k, hj, hk, ha⟩ := h
  have ex := congrArg Vec.x ha
  have ey := congrArg Vec.y ha
  simp only [Vec.scale] at ex ey
  refine ⟨?_, k, j, hk, hj, ?_⟩
  · intro e
    apply hb
    have e1 := congrArg Vec.x e
    have e2 := congrArg Vec.y e
    simp only [flip, Vec.neg_def, Vec.zero] at e1 e2
    apply Vec.ext
    · show a.back.x = 0
      grind
    · show a.back.y = 0
      grind
  · apply Vec.ext <;> simp only [flip, Vec.scale, Vec.neg_def] <;> grind

/-- `3 v` is nothing only where `v` is. -/
theorem scale_three_ne {v : Vec} (h : v ≠ Vec.zero) : Vec.scale 3 v ≠ Vec.zero := by
  intro e
  apply h
  apply Vec.ext
  · have := congrArg Vec.x e
    simp only [Vec.scale, Vec.zero] at this ⊢
    grind
  · have := congrArg Vec.y e
    simp only [Vec.scale, Vec.zero] at this ⊢
    grind

/-- **Two segments meet with no kink at a smooth anchor.** -/
theorem meets_cubic (a b c : Anchor) (h : b.Smooth) : Cubic.Meets (cubic a b) (cubic b c) := by
  obtain ⟨hb, j, k, hj, hk, ha⟩ := h
  have v1 : (cubic a b).velocity 1 = Vec.scale 3 b.back := by
    rw [Cubic.velocity_one]
    simp only [cubic]
    apply Vec.ext <;> simp only [Vec.scale, Vec.sub_def] <;> grind
  have v0 : (cubic b c).velocity 0 = Vec.scale 3 b.ahead := by
    rw [Cubic.velocity_zero]
    simp only [cubic]
    apply Vec.ext <;> simp only [Vec.scale, Vec.sub_def, Vec.add_def] <;> grind
  have ex := congrArg Vec.x ha
  have ey := congrArg Vec.y ha
  simp only [Vec.scale] at ex ey
  refine ⟨rfl, ?_, j, k, hj, hk, ?_⟩
  · rw [v1]
    exact scale_three_ne hb
  · rw [v1, v0]
    apply Vec.ext <;> simp only [Vec.scale] <;> grind

/-- **The segments through anchors have no kink** where every anchor between the first and the
last is smooth. -/
theorem kinkless_path : ∀ (l : List Anchor), (∀ b ∈ l.tail.dropLast, b.Smooth) →
    Cubic.Kinkless (path l)
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | a :: b :: c :: rest, h => by
    show Cubic.Meets (cubic a b) (cubic b c) ∧ Cubic.Kinkless (path (b :: c :: rest))
    refine ⟨meets_cubic a b c (h b ?_), kinkless_path (b :: c :: rest) fun x hx => h x ?_⟩
    · show b ∈ (b :: c :: rest).dropLast
      rw [List.dropLast_cons_cons]
      exact List.mem_cons_self
    · show x ∈ (b :: c :: rest).dropLast
      rw [List.dropLast_cons_cons]
      exact List.mem_cons_of_mem _ hx

/-- **A closed outline through smooth anchors has no kink anywhere**, the joint where it closes
included. -/
theorem kinklessLoop_loop (l : List Anchor) (h : ∀ b ∈ l, b.Smooth) : Cubic.KinklessLoop (loop l) := by
  cases l with
  | nil => exact ⟨trivial, fun _ _ h0 _ => by cases h0⟩
  | cons a rest =>
    refine ⟨kinkless_path _ fun x hx => h x ?_, ?_⟩
    · show x ∈ a :: rest
      have : (a :: (rest ++ [a])).tail.dropLast = rest := List.dropLast_concat
      rw [this] at hx
      exact List.mem_cons_of_mem _ hx
    · intro first last h0 h1
      obtain ⟨front, z, hs, _⟩ := ring_split a rest
      obtain ⟨b, hb⟩ := loop_head? a rest
      have hl : (loop (a :: rest)).getLast? = some (cubic z a) := by
        show (path (a :: (rest ++ [a]))).getLast? = _
        rw [hs]
        exact getLast?_path front z a
      rw [hb] at h0
      rw [hl] at h1
      cases h0
      cases h1
      exact meets_cubic z a b (h a List.mem_cons_self)

/-- **An anchor along a direction is smooth** where the direction is not nothing and both of its
handles are longer than nothing. -/
theorem smooth_along {p d : Vec} {behind ahead : Rat} (hd : d ≠ Vec.zero) (h0 : 0 < behind)
    (h1 : 0 < ahead) : (along p d behind ahead).Smooth := by
  refine ⟨?_, behind, ahead, h0, h1, ?_⟩
  · intro e
    apply hd
    have ex := congrArg Vec.x e
    have ey := congrArg Vec.y e
    simp only [along, Vec.scale, Vec.zero] at ex ey
    apply Vec.ext
    · show d.x = 0
      grind
    · show d.y = 0
      grind
  · apply Vec.ext <;> simp only [along, Vec.scale] <;> grind

/-- An anchor along a direction at a moved point is the anchor, moved. -/
theorem along_move (p d v : Vec) (behind ahead : Rat) :
    along (p + v) d behind ahead = (along p d behind ahead).move v := rfl

/-- The anchors through moved points after a moved point are the anchors, moved. -/
theorem throughFrom_move (places : Nat) (last v : Vec) : ∀ (prev : Vec) (ps : List Vec),
    throughFrom places last (prev + v) (ps.map (· + v)) = (throughFrom places last prev ps).map (move v)
  | _, [] => rfl
  | prev, [q] => by
    show [along (q + v) _ ((prev + v).dist (q + v) places / 3) 0] = [(along q _ _ 0).move v]
    rw [Vec.dist_move]
    rfl
  | prev, q :: r :: rest => by
    show along (q + v) (((r + v) - (prev + v)).unit places) ((prev + v).dist (q + v) places / 3)
        ((q + v).dist (r + v) places / 3) :: throughFrom places last (q + v) ((r :: rest).map (· + v)) =
      (along q ((r - prev).unit places) _ _).move v :: (throughFrom places last q (r :: rest)).map (move v)
    have e : (r + v) - (prev + v) = r - prev := by
      apply Vec.ext <;> simp only [Vec.add_def, Vec.sub_def] <;> grind
    rw [e, Vec.dist_move, Vec.dist_move, throughFrom_move places last v q (r :: rest)]
    rfl

/-- **The curve through moved points is the curve, moved.** -/
theorem through_move (first last v : Vec) (places : Nat) (ps : List Vec) :
    through (ps.map (· + v)) first last places = (through ps first last places).map (move v) := by
  match ps with
  | [] => rfl
  | [_] => rfl
  | p :: q :: rest =>
    show along (p + v) _ 0 ((p + v).dist (q + v) places / 3) :: throughFrom places last (p + v) ((q :: rest).map (· + v)) =
      (along p _ 0 _).move v :: (throughFrom places last p (q :: rest)).map (move v)
    rw [Vec.dist_move, throughFrom_move]
    rfl

/-- The curve through points has an anchor for each point. -/
theorem length_through (first last : Vec) (places : Nat) (ps : List Vec) :
    (through ps first last places).length = ps.length := by
  have h : ∀ (prev : Vec) (l : List Vec), (throughFrom places last prev l).length = l.length := by
    intro prev l
    induction l generalizing prev with
    | nil => rfl
    | cons q rest ih =>
      cases rest with
      | nil => rfl
      | cons r rest => exact congrArg Nat.succ (ih q)
  match ps with
  | [] => rfl
  | [_] => rfl
  | p :: q :: rest => exact congrArg Nat.succ (h p (q :: rest))

end Anchor

end Whatwg.Svg.Value
