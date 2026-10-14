import Whatwg.Svg.Scene.Moves

/-!
# Whatwg.Svg.Scene.Ribbon

Owner: paired integer cubic edges and their perimeter, under `SVG-PG-RIBBON`.
The design is `docs/SVG-RIBBON-DAG.md`, with ruling R-S58 of `COORDINATION.md`.
The consumer is Effect4's connected organic body adapter.

Each pair stores the right and left edges of one stretch, both in travel order.
The perimeter goes forward along the right, across the end, back along the left,
and across the start. Every supplied control remains unchanged, except for the
control order on the returning side. Coordinates keep the units the caller supplies.

The first and last points agree. This alone does not establish that neighbouring
supplied edges meet, that tangents agree, or that the perimeter is simple.
No rational arithmetic, sampling or docking policy belongs to this integer stage.
-/

namespace Whatwg.Svg.Scene

/-- Both edges of each stretch, right first and left second, in travel order. -/
structure Ribbon where
  edges : List (ICubic × ICubic)
  deriving DecidableEq, Repr, Inhabited

namespace Ribbon

/-- The right edges, in travel order. -/
def rights (r : Ribbon) : List ICubic := r.edges.map Prod.fst

/-- The left edges, in travel order. -/
def lefts (r : Ribbon) : List ICubic := r.edges.map Prod.snd

/-- A cubic run backwards, with exactly the same integer controls. -/
def reverseEdge (c : ICubic) : ICubic := ⟨c.p3, c.p2, c.p1, c.p0⟩

/-- A straight cap with repeated endpoint controls, without division. -/
def cap (a b : IVec) : ICubic := ⟨a, a, b, b⟩

/-- One perimeter from the paired sides and two caps. No edge pair gives no perimeter. -/
def outline (r : Ribbon) : List ICubic :=
  match r.edges with
  | [] => []
  | first :: rest =>
    let last := rest.getLast?.getD first
    r.rights ++ [cap last.1.p3 last.2.p3] ++ r.lefts.reverse.map reverseEdge ++
      [cap first.2.p0 first.1.p0]

/-- The empty body's perimeter is empty. This observation serves empty-body handling. -/
theorem outline_nil : (Ribbon.mk []).outline = [] := rfl

/-- The perimeter starts on its first right edge. This observation serves the body adapter. -/
theorem outline_head (first : ICubic × ICubic) (rest : List (ICubic × ICubic)) :
    (Ribbon.mk (first :: rest)).outline.head? = some first.1 := rfl

/-- The last cap returns to the first right point. This observation serves the body adapter. -/
theorem outline_last (first : ICubic × ICubic) (rest : List (ICubic × ICubic)) :
    (Ribbon.mk (first :: rest)).outline.getLast? = some (cap first.2.p0 first.1.p0) := by
  simp only [outline, List.getLast?_concat]

/-- First and last points agree, without asserting joins inside the supplied sides.
This endpoint observation serves the connected-body adapter's boundary checks. -/
theorem outline_endpoints (first : ICubic × ICubic) (rest : List (ICubic × ICubic)) :
    ((Ribbon.mk (first :: rest)).outline.head?.map ICubic.p0) =
      ((Ribbon.mk (first :: rest)).outline.getLast?.map ICubic.p3) := by
  rw [outline_head, outline_last]
  rfl

end Ribbon
end Whatwg.Svg.Scene
