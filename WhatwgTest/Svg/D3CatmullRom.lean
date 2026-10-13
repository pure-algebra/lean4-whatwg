import Whatwg.Svg.Geometry.CatmullRom

/-!
# WhatwgTest.Svg.D3CatmullRom

d3's Catmull-Rom spline beside the kit's (`Whatwg/Svg/Geometry/CatmullRom.lean`): finite evaluations
that no theorem covers.

**Source.** d3-shape 3.2.0 (`src/curve/catmullRom.js`, ISC licence, Copyright 2010-2022 Mike
Bostock), run on 2026-10-13 under Node v22.23.2 on this machine, from its own sources in a
dependency folder of another project, by a scratch script outside the repository:
`line().curve(curveCatmullRom.alpha(a))` of each point set below at `a` a half and one. d3 writes
three places. The strings are its output after the moveto, one `C` for each segment. This is a host
observation of one d3 run, not a theorem.
-/

namespace WhatwgTest.Svg.D3CatmullRom

open Whatwg.Svg.Value

def sets : List (List Vec) :=
  [[⟨0, 1⟩, ⟨1, 3⟩, ⟨2, 1⟩, ⟨3, 3⟩],
   [⟨0, 0⟩, ⟨1, 2⟩, ⟨6, 2⟩, ⟨7, 0⟩, ⟨7.5, 5⟩],
   [⟨10, 10⟩, ⟨20, 30⟩, ⟨21, 31⟩, ⟨60, 20⟩, ⟨80, 80⟩, ⟨81, 82⟩]]

/-- d3's output at `alpha` a half. -/
def d3Half : List String :=
  ["C0,1,0.667,3,1,3C1.333,3,1.667,1,2,1C2.333,1,3,3,3,3",
   "C0,0,0.354,1.6,1,2C1.967,2.597,5.033,2.597,6,2C6.646,1.6,6.756,-0.045,7,0C7.366,0.067,7.5,5,7.5,5",
   "C10,10,18.271,27.601,20,30C20.435,30.603,20.337,30.827,21,31C24.55,31.926,50.407,14.919,60,20" ++
     "C71.984,26.347,77.453,73.85,80,80C80.479,81.156,81,82,81,82"]

/-- d3's output at `alpha` one. -/
def d3One : List String :=
  ["C0,1,0.667,3,1,3C1.333,3,1.667,1,2,1C2.333,1,3,3,3,3",
   "C0,0,0.539,1.539,1,2C2.03,3.03,4.97,3.03,6,2C6.461,1.539,6.746,0.233,7,0C7.57,-0.524,7.5,5,7.5,5",
   "C10,10,14.845,24.646,20,30C20.326,30.339,20.663,30.682,21,31C30.667,40.105,50.409,17.231,60,20" ++
     "C74.97,24.322,70.666,61.105,80,80C80.33,80.668,81,82,81,82"]

/-- A point as d3 writes it: each coordinate at three places, with no zero at the end. -/
def show3 (v : Vec) : String := s!"{(Decimal.ofRat v.x 3).trim},{(Decimal.ofRat v.y 3).trim}"

/-- The kit's spline written as d3 writes it after the moveto. -/
def kit (w : Vec → Rat) (ps : List Vec) : String :=
  String.join ((Curve.catmullRomCubics w ps).map fun c => s!"C{show3 c.p1},{show3 c.p2},{show3 c.p3}")

-- every control point of the six cases is d3's, to d3's three places
#guard sets.map (kit (Curve.centripetal)) = d3Half
#guard sets.map (kit (Curve.chordal)) = d3One
-- control: the uniform spline, d3's `alpha(0)`, is another curve on the uneven set
#guard kit (fun _ => 1) (sets.getD 2 []) ≠ d3Half.getD 2 ""

end WhatwgTest.Svg.D3CatmullRom
