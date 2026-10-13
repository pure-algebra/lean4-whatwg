import Whatwg.Svg.Scene.PegFigure

/-! # Integer peg belt readers and controls

The checks observe rounded cubic lists and ordered contour visits.
No real-curve smoothness or browser agreement is claimed.
-/

namespace WhatwgTest.Svg.Pegs
open Whatwg.Svg.Scene

/-- Two equal pegs, in thousandths of a pixel. -/
def pipe : List Peg := [⟨⟨24000, 24000⟩, 10000⟩, ⟨⟨144000, 24000⟩, 10000⟩]

def taper : List Peg := [⟨⟨24000, 24000⟩, 14000⟩, ⟨⟨144000, 24000⟩, 7000⟩]

def bend : List Peg :=
  [⟨⟨18000, 24000⟩, 7000⟩, ⟨⟨60000, 48000⟩, 31000⟩, ⟨⟨84000, 96000⟩, 7000⟩,
   ⟨⟨60000, 48000⟩, -17000⟩]

def rings : List Peg :=
  [⟨⟨36000, 36000⟩, 15000⟩, ⟨⟨120000, 36000⟩, 15000⟩, ⟨⟨120000, 96000⟩, 11000⟩,
   ⟨⟨36000, 96000⟩, 15000⟩]

-- Read exact normal laws at a contained pair and a translated convex-concave pair.
example : Belt.normal ((⟨⟨0, 0⟩, 20000⟩ : Peg).inset 2000)
    ((⟨⟨5000, 0⟩, 5000⟩ : Peg).inset 2000) =
    Belt.normal ⟨⟨0, 0⟩, 20000⟩ ⟨⟨5000, 0⟩, 5000⟩ := normal_inset _ _ _

example : Belt.normal ((⟨⟨60000, 48000⟩, 31000⟩ : Peg).move ⟨12000, -24000⟩)
    ((⟨⟨84000, 96000⟩, 7000⟩ : Peg).move ⟨12000, -24000⟩) =
    Belt.normal ⟨⟨60000, 48000⟩, 31000⟩ ⟨⟨84000, 96000⟩, 7000⟩ := normal_move _ _ _

-- Four rounded contours chain, align their tangent handles, and admit an inset casing.
#guard [pipe, taper, bend, rings].all fun ps =>
  match belt ps, belt (ps.map (Peg.inset 2000)) with
  | some o, some c => o.length == 5 * ps.length && chained o && chained c &&
      smooth 3 o && smooth 3 c && insetBy 2000 2 o c
  | _, _ => false

-- Rounded translation and shared-normal casing agree on these contours.
#guard [pipe, taper, bend, rings].all fun ps =>
  belt (ps.map (Peg.move ⟨12000, -24000⟩)) ==
    (belt ps).map (List.map (Moves.move (⟨12000, -24000⟩ : IVec)))

#guard [pipe, taper, bend, rings].all fun ps =>
  Belt.outlines 2000 ps == do
    let outer ← belt ps
    let inner ← belt (ps.map (Peg.inset 2000))
    pure (outer, inner)

-- A literal normal pins the imported scale independently of Belt.ONE.
#guard Belt.normal ⟨⟨0, 0⟩, 1000⟩ ⟨⟨3000, 4000⟩, 0⟩ == some ⟨903836717, -427877539⟩

-- Containment refuses a tangent; rounded touching still admits one.
#guard belt [⟨⟨0, 0⟩, 20000⟩, ⟨⟨5000, 0⟩, 5000⟩] == none
#guard (Belt.normal ⟨⟨0, 0⟩, 19000⟩ ⟨⟨18248, 14000⟩, -4000⟩).isSome

-- A contour revisits its outer bend after the second branch.
def fork : Skeleton :=
  .run ⟨⟨4, 7⟩, 10⟩
    (.fork ⟨⟨3, 6⟩, -1⟩ [⟨⟨4, 3⟩, -17⟩] [⟨⟨5, 6⟩, -1⟩]
      (.run ⟨⟨4, 3⟩, 31⟩ (.cap ⟨⟨2, 1⟩, 7⟩))
      (.run ⟨⟨6, 1⟩, 7⟩ (.cap ⟨⟨4, 3⟩, 31⟩)))

example : (fork.move ⟨3, -2⟩).tour = fork.tour.map (GridPeg.move ⟨3, -2⟩) :=
  Skeleton.tour_move _ _

example : fork.walk.head? = fork.walk.getLast? := Skeleton.walk_closed _

#guard (fork.tour.map (GridPeg.toPeg 12000)).eraseReps.length == fork.tour.length
#guard (fork.tour.map (GridPeg.toPeg 12000)).eraseDups.length < fork.tour.length
#guard match pegOutlines 12000 2000 fork.tour with
  | some (outer, inner) => outer.length == 5 * fork.tour.length && chained outer && chained inner
  | none => false

-- Adjacent repeats normalize to one full circle, rather than refusing a zero-length tangent.
#guard match pegOutlines 12000 2000 [⟨⟨4, 4⟩, 5⟩, ⟨⟨4, 4⟩, 5⟩] with
  | some (outer, inner) => outer.length == 8 && inner.length == 8 && chained outer && chained inner
  | none => false

#guard pegOutlines 12000 2000 [] == some ([], [])
#guard (pegOutlines 12000 2000 [⟨⟨0, 0⟩, 20⟩, ⟨⟨0, 0⟩, 5⟩]).isNone

end WhatwgTest.Svg.Pegs
