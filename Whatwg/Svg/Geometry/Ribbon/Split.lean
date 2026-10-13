import Whatwg.Svg.Geometry.Ribbon
import Whatwg.Svg.Geometry.Rational.Laws

/-!
# Whatwg.Svg.Geometry.Ribbon.Split

Owner: the laws of a cut across a ribbon, of a split, and of the width of a channel (slice S22
of `docs/SVG-PACKAGE-PLAN.md`; ask W17). The definitions are in
`Whatwg/Svg/Geometry/Ribbon.lean`.

**Conservation, drawn.** A trunk that carries what its branches carry together is as wide as
they are together, and the picture must show that at the joint: no gap, no overlap. Four laws
say it of `Cut.parts`, for every cut and every list of weights:

- `Cut.parts_tiled`: each part has its left lip where the part before it has its right lip.
- `Cut.parts_head_left`, `Cut.parts_last_right`: the first part starts at the left lip of the
  cut, and the last ends at its right lip, where the weights do not sum to zero.
- `Cut.parts_halves`: the half of a part is the half of the cut, times the share of its weight
  in the sum. **Widths add** (`Cut.parts_sum`): the halves of the parts sum to the half of the
  cut.
- `Cut.parts_within`: with weights that are not negative, each part lies between the two lips
  of the cut, its left lip not after its right. With `parts_tiled` that is no overlap.

A merge is the same list of cuts, where ribbons end.

**The width of a channel** (`Ribbon.widthOf`): never finer than the finest line
(`le_widthOf`); what it carries where that is no finer (`widthOf_of_le`); the finest line when
idle (`widthOf_idle`). With the floor a trunk is no wider than its branches together
(`widthOf_add_le`), and exactly as wide where no branch is at the floor (`widthOf_add`). So a
picture whose branches are all above the finest line shows the sum, and one with an idle
branch shows that branch wider than its share. At the joint itself a split is by weights and
has no floor: the parts tile the trunk whatever the widths further on.

What this module does not claim: a width as a number for a cut that does not lie along an axis,
which is a root; that the parts of a cut are apart for a negative weight.
-/

namespace Whatwg.Svg.Value

namespace Ribbon.Cut

theorem ext {a b : Cut} (hm : a.mid = b.mid) (hh : a.half = b.half) : a = b := by
  cases a
  cases b
  cases hm
  cases hh
  rfl

/-! ## Lips -/

/-- The lips of a cut are its middle, half the cut either way. -/
theorem mid_left_right (c : Cut) : c.left.mid c.right = c.mid := by
  apply Vec.ext <;> simp only [left, right, Vec.mid, Vec.add_def, Vec.sub_def] <;> grind

/-- The cut between two lips has them as its lips. -/
theorem ofLips_left (l r : Vec) : (ofLips l r).left = l := by
  apply Vec.ext <;>
    simp only [ofLips, left, Vec.mid, Vec.scale, Vec.sub_def] <;> grind

theorem ofLips_right (l r : Vec) : (ofLips l r).right = r := by
  apply Vec.ext <;>
    simp only [ofLips, right, Vec.mid, Vec.scale, Vec.sub_def, Vec.add_def] <;> grind

/-- A cut is the cut between its two lips. -/
theorem ofLips_left_right (c : Cut) : ofLips c.left c.right = c := by
  apply ext <;> apply Vec.ext <;>
    simp only [ofLips, left, right, Vec.mid, Vec.scale, Vec.sub_def, Vec.add_def] <;> grind

/-- The cut between two moved lips is the cut, moved. -/
theorem ofLips_move (d l r : Vec) : ofLips (l + d) (r + d) = (ofLips l r).move d := by
  apply ext <;> apply Vec.ext <;>
    simp only [ofLips, move, Vec.mid, Vec.scale, Vec.sub_def, Vec.add_def] <;> grind

/-- The left lip of the cut of a ribbon that travels the other way is the right lip. -/
theorem flip_left (c : Cut) : c.flip.left = c.right := by
  apply Vec.ext <;> simp only [flip, left, right, Vec.add_def, Vec.sub_def, Vec.neg_def] <;> grind

theorem flip_right (c : Cut) : c.flip.right = c.left := by
  apply Vec.ext <;> simp only [flip, left, right, Vec.add_def, Vec.sub_def, Vec.neg_def] <;> grind

theorem flip_flip (c : Cut) : c.flip.flip = c := by
  apply ext
  · rfl
  · apply Vec.ext <;> simp only [flip, Vec.neg_def] <;> grind

theorem move_left (d : Vec) (c : Cut) : (c.move d).left = c.left + d := by
  apply Vec.ext <;> simp only [move, left, Vec.add_def, Vec.sub_def] <;> grind

theorem move_right (d : Vec) (c : Cut) : (c.move d).right = c.right + d := by
  apply Vec.ext <;> simp only [move, right, Vec.add_def] <;> grind

/-- A cut moved by nothing is the cut. -/
theorem move_zero (c : Cut) : c.move Vec.zero = c := by
  apply ext
  · exact Vec.add_zero _
  · rfl

/-- A cut moved twice is the cut moved by the sum. -/
theorem move_move (d e : Vec) (c : Cut) : (c.move d).move e = c.move (d + e) := by
  apply ext
  · exact Vec.add_assoc _ _ _
  · rfl

/-- The cut that faces a direction at a moved point is the cut, moved. -/
theorem facing_move (d p dir : Vec) (w : Rat) : facing (p + d) dir w = (facing p dir w).move d :=
  rfl

/-- **The lips of a cut that faces a direction are its width apart**, along the quarter turn of
the direction: for a direction of length one along an axis, by `w` exactly. -/
theorem facing_span (p dir : Vec) (w : Rat) :
    (facing p dir w).right - (facing p dir w).left = Vec.scale w dir.perp := by
  apply Vec.ext <;>
    simp only [facing, left, right, Vec.scale, Vec.add_def, Vec.sub_def] <;> grind

/-- The lips of the cut of a ribbon that travels along `x` are `w` apart down the screen, the
right lip below. -/
theorem facing_east (p : Vec) (w : Rat) :
    (facing p ⟨1, 0⟩ w).left = ⟨p.x, p.y - w / 2⟩ ∧
      (facing p ⟨1, 0⟩ w).right = ⟨p.x, p.y + w / 2⟩ := by
  constructor <;> apply Vec.ext <;>
    simp only [facing, left, right, Vec.perp, Vec.scale, Vec.add_def, Vec.sub_def] <;> grind

/-- For a ribbon that travels down the screen, the right lip is at the lesser `x`. -/
theorem facing_south (p : Vec) (w : Rat) :
    (facing p ⟨0, 1⟩ w).left = ⟨p.x + w / 2, p.y⟩ ∧
      (facing p ⟨0, 1⟩ w).right = ⟨p.x - w / 2, p.y⟩ := by
  constructor <;> apply Vec.ext <;>
    simp only [facing, left, right, Vec.perp, Vec.scale, Vec.add_def, Vec.sub_def] <;> grind

/-! ## A part of a cut -/

/-- The left lip of a part is the share `f` of the way from the left lip of the cut to its
right. -/
theorem part_left (c : Cut) (f g : Rat) : (c.part f g).left = c.left.lerp c.right f := by
  apply Vec.ext <;>
    simp only [part, left, right, Vec.lerp, Vec.scale, Vec.add_def, Vec.sub_def] <;> grind

/-- The right lip of a part is the share `g` of the way. -/
theorem part_right (c : Cut) (f g : Rat) : (c.part f g).right = c.left.lerp c.right g := by
  apply Vec.ext <;>
    simp only [part, left, right, Vec.lerp, Vec.scale, Vec.add_def, Vec.sub_def] <;> grind

/-- The part from `0` to `1` is the cut. -/
theorem part_zero_one (c : Cut) : c.part 0 1 = c := by
  apply ext <;> apply Vec.ext <;> simp only [part, Vec.scale, Vec.add_def] <;> grind

/-- A part of a moved cut is the part, moved. -/
theorem part_move (d : Vec) (c : Cut) (f g : Rat) : (c.move d).part f g = (c.part f g).move d := by
  apply ext
  · apply Vec.ext <;> simp only [part, move, Vec.add_def] <;> grind
  · rfl

/-- **A part of a cut that faces a direction faces it too**, and is as wide as its share of
the width: the part from `f` to `g` of a ribbon `w` wide is `w * (g - f)` wide. -/
theorem part_facing (p dir : Vec) (w f g : Rat) :
    (facing p dir w).part f g =
      facing (p + Vec.scale (w * (f + g - 1) / 2) dir.perp) dir (w * (g - f)) := by
  apply ext <;> apply Vec.ext <;> simp only [part, facing, Vec.scale, Vec.add_def] <;> grind

/-! ## A split -/

theorem tiled_cons (a b : Cut) (rest : List Cut) :
    Tiled (a :: b :: rest) = (decide (a.right = b.left) && Tiled (b :: rest)) := rfl

/-- The parts of a cut along a row of intervals tile: each interval starts where the one
before it ends. -/
theorem tiled_stack (c : Cut) (W : Rat) : ∀ (s : Rat) (ws : List Rat),
    Tiled ((stack s ws).map fun p => c.part (p.1 / W) (p.2 / W)) = true
  | _, [] => rfl
  | _, [_] => rfl
  | s, w :: v :: ws => by
    have ih := tiled_stack c W (s + w) (v :: ws)
    show Tiled (c.part (s / W) ((s + w) / W) :: c.part ((s + w) / W) ((s + w + v) / W) ::
      (stack (s + w + v) ws).map fun p => c.part (p.1 / W) (p.2 / W)) = true
    rw [tiled_cons, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by rw [part_right, part_left], ih⟩

/-- **The parts of a split tile**: each has its left lip where the part before it has its right
lip, for every cut and every list of weights. -/
theorem parts_tiled (c : Cut) (ws : List Rat) : Tiled (c.parts ws) = true :=
  tiled_stack c (total ws) 0 ws

/-- One part for each weight. -/
theorem length_parts (c : Cut) (ws : List Rat) : (c.parts ws).length = ws.length := by
  rw [parts, List.length_map, length_stack]

/-- **The first part of a split starts at the left lip of the cut.** -/
theorem parts_head_left (c : Cut) (ws : List Rat) (p : Cut) (h : (c.parts ws).head? = some p) :
    p.left = c.left := by
  cases ws with
  | nil => cases h
  | cons w ws =>
    have e : p = c.part (0 / total (w :: ws)) ((0 + w) / total (w :: ws)) :=
      (Option.some.inj h).symm
    have z : (0 : Rat) / total (w :: ws) = 0 := by grind
    rw [e, part_left, z, Vec.lerp_zero]

/-- **The last part of a split ends at the right lip of the cut**, for weights that do not sum
to zero. -/
theorem parts_last_right (c : Cut) (ws : List Rat) (hW : total ws ≠ 0) (p : Cut)
    (h : (c.parts ws).getLast? = some p) : p.right = c.right := by
  rw [parts, List.getLast?_map] at h
  have hend := stack_end 0 ws
  cases hl : (stack 0 ws).getLast? with
  | none =>
    rw [hl] at h
    cases h
  | some q =>
    rw [hl] at h hend
    have e : p = c.part (q.1 / total ws) (q.2 / total ws) := (Option.some.inj h).symm
    have e2 : q.2 = 0 + total ws := hend
    have one : (0 + total ws) / total ws = 1 := by grind
    rw [e, part_right, e2, one, Vec.lerp_one]

/-- The halves of the parts along a row of intervals: each the half of the cut, times its
weight over `W`. -/
theorem halves_stack (c : Cut) (W : Rat) : ∀ (s : Rat) (ws : List Rat),
    ((stack s ws).map fun p => c.part (p.1 / W) (p.2 / W)).map (fun p => p.half) =
      ws.map fun w => Vec.scale (w / W) c.half
  | _, [] => rfl
  | s, w :: ws => by
    have ih := halves_stack c W (s + w) ws
    have e : (s + w) / W - s / W = w / W := by grind
    show Vec.scale ((s + w) / W - s / W) c.half ::
        ((stack (s + w) ws).map fun p => c.part (p.1 / W) (p.2 / W)).map (fun p => p.half) =
      Vec.scale (w / W) c.half :: ws.map fun w => Vec.scale (w / W) c.half
    rw [ih, e]

/-- **The half of a part is its share of the half of the cut**: the weight of the part over
the sum of the weights. A branch is as wide as its share of what the trunk carries. -/
theorem parts_halves (c : Cut) (ws : List Rat) :
    (c.parts ws).map (fun p => p.half) = ws.map fun w => Vec.scale (w / total ws) c.half :=
  halves_stack c (total ws) 0 ws

/-- The sum of the shares of one number is the share of the sum. -/
theorem total_shares (h W : Rat) : ∀ ws : List Rat,
    total (ws.map fun w => w / W * h) = total ws / W * h
  | [] => by
    show (0 : Rat) = 0 / W * h
    grind
  | w :: ws => by
    have ih := total_shares h W ws
    show w / W * h + total (ws.map fun w => w / W * h) = (w + total ws) / W * h
    rw [ih]
    grind

/-- **At a split the widths add**: along each axis, the halves of the parts sum to the half of
the cut, for weights that do not sum to zero. -/
theorem parts_sum (c : Cut) (ws : List Rat) (hW : total ws ≠ 0) :
    total ((c.parts ws).map fun p => p.half.x) = c.half.x ∧
      total ((c.parts ws).map fun p => p.half.y) = c.half.y := by
  have one : total ws / total ws = 1 := by grind
  have ex := congrArg (List.map fun v : Vec => v.x) (parts_halves c ws)
  have ey := congrArg (List.map fun v : Vec => v.y) (parts_halves c ws)
  rw [List.map_map, List.map_map] at ex ey
  have hx : total ((c.parts ws).map fun p => p.half.x) =
      total (ws.map fun w => w / total ws * c.half.x) := congrArg total ex
  have hy : total ((c.parts ws).map fun p => p.half.y) =
      total (ws.map fun w => w / total ws * c.half.y) := congrArg total ey
  rw [hx, hy, total_shares, total_shares, one]
  constructor <;> grind

/-- **With weights that are not negative, each part of a split lies in the cut**: it is the
part from a share `f` to a share `g` with `0 ≤ f ≤ g ≤ 1`. With `parts_tiled`, no two parts
overlap. -/
theorem parts_within (c : Cut) (ws : List Rat) (h : ∀ w ∈ ws, 0 ≤ w) (hW : 0 < total ws)
    (p : Cut) (hp : p ∈ c.parts ws) :
    ∃ f g : Rat, 0 ≤ f ∧ f ≤ g ∧ g ≤ 1 ∧ p = c.part f g := by
  rw [parts, List.mem_map] at hp
  obtain ⟨q, hq, e⟩ := hp
  have hin := stack_within 0 ws h q hq
  have one : (0 + total ws) / total ws = 1 := by grind
  have zero : (0 : Rat) / total ws = 0 := by grind
  refine ⟨q.1 / total ws, q.2 / total ws, ?_, ?_, ?_, e.symm⟩
  · rw [← zero]
    exact Decimal.rat_div_le_div hW hin.1
  · exact Decimal.rat_div_le_div hW hin.2.1
  · rw [← one]
    exact Decimal.rat_div_le_div hW hin.2.2

/-- The parts of a moved cut are the parts, moved. -/
theorem parts_move (d : Vec) (c : Cut) (ws : List Rat) :
    (c.move d).parts ws = (c.parts ws).map (Cut.move d) := by
  simp only [parts, List.map_map, Function.comp_def, part_move]

end Ribbon.Cut

/-! ## The width of a channel -/

namespace Ribbon

/-- A channel is never finer than the finest line. -/
theorem le_widthOf (unit fine q : Rat) : fine ≤ widthOf unit fine q := by
  simp only [widthOf]
  grind

/-- A channel is as wide as what it carries, where that is no finer than the finest line. -/
theorem widthOf_of_le {unit fine q : Rat} (h : fine ≤ unit * q) :
    widthOf unit fine q = unit * q := by
  simp only [widthOf]
  grind

/-- An idle channel is the finest line. -/
theorem widthOf_idle {fine : Rat} (unit : Rat) (h : 0 ≤ fine) : widthOf unit fine 0 = fine := by
  simp only [widthOf]
  grind

/-- **A trunk is no wider than its branches together**, for a finest line that is not
negative. -/
theorem widthOf_add_le {fine : Rat} (unit a b : Rat) (h : 0 ≤ fine) :
    widthOf unit fine (a + b) ≤ widthOf unit fine a + widthOf unit fine b := by
  simp only [widthOf]
  grind

/-- **At a split the widths add**, where no branch is at the finest line: the trunk that
carries `a + b` is as wide as the branch that carries `a` and the one that carries `b`
together. -/
theorem widthOf_add {unit fine a b : Rat} (h : 0 ≤ fine) (ha : fine ≤ unit * a)
    (hb : fine ≤ unit * b) :
    widthOf unit fine (a + b) = widthOf unit fine a + widthOf unit fine b := by
  simp only [widthOf]
  grind

end Ribbon

end Whatwg.Svg.Value
