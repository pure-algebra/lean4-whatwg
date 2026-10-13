import Whatwg.Html.Node.SvgSmil
import Whatwg.Html.Node.SvgCasing

/-!
# WhatwgTest.Html.SvgTube

The writers of slice S23 (`Whatwg/Html/Node/SvgSmil.lean`, `Whatwg/Html/Node/SvgCasing.lean`): readers
and finite evaluations. A morph of a body from a straight run to an S, lean4-effect4's bend, as the
values of one `animate`.
-/

namespace WhatwgTest.Html.SvgTube

open Whatwg.Html
open Whatwg.Svg.Value
open Whatwg.Svg.Value.Tube

def pi : Rat := Angle.pi
def a : Tube := ⟨⟨40, 120⟩, 0, 22, [⟨240, 0⟩]⟩
def b : Tube := ⟨⟨40, 120⟩, 0, 22, [⟨60, 0⟩, ⟨24 * pi / 2, -(pi / 2)⟩, ⟨40, 0⟩, ⟨24 * pi / 2, pi / 2⟩, ⟨60, 0⟩]⟩
def bend : Track Nat := ⟨0, .bend a b none, {}⟩
def m : Mark Nat := { key := 0, tube := a, width := 22 }

/-- The command letters of path data. -/
def letters (d : String) : String := String.ofList (d.toList.filter Char.isAlpha)

/-- The body's outline at each of 21 moments of the bend, every segment a `C`. -/
def frames : List String := Smil.under m [bend] (0, 1000) (fun x => Smil.curvesText (x.tube.outline 10)) 20

-- every moment is written with the same commands, a moveto, 24 curvetos and a closepath, so a
-- browser goes from one to the next point by point; the kit's shortest writer, given the same 24
-- segments of the first moment, writes other commands
#guard (frames.map letters).all (· == "M" ++ String.ofList (List.replicate 24 'C') ++ "Z")
#guard letters (String.ofList (Path.grammar.print (Path.ofLoop ((a.mix b 0).outline 10)))) ≠
  letters (frames.headD "")
-- the morph is one `animate` of `d`, begun half a second in and again on a click
#guard (Smil.animate { replay := some "f" } 0 (0, 1000) "d" frames).length = 1

/-- Reader: a stroke that does not change writes no element. -/
example : Smil.animate {} 0 (0, 1000) "d" ["M0,0Z", "M0,0Z"] = [] :=
  Smil.animate_still {} 0 (0, 1000) "d" _ (by decide)

/-- Reader: in a cased union the casings stand first. -/
example (look : Svg.Casing) (xs : List (List Cubic)) :
    (Svg.cased look xs 3).take xs.length = xs.map (fun cs => Svg.loops [cs] (look.casingAttrs 3) 3) :=
  (Svg.cased_order look xs 3).1

end WhatwgTest.Html.SvgTube
