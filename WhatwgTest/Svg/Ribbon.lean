import Whatwg.Svg.Scene.Ribbon

/-! # Integer paired-edge perimeter readers

The readers observe exact integer controls and perimeter endpoints.
The broken-chain control shows why endpoint agreement does not establish C0 continuity.
-/

namespace WhatwgTest.Svg.Ribbon
open Whatwg.Svg
open Whatwg.Svg.Scene

/-- Two asymmetric sides whose controls need no centre or half-width rounding. -/
def first : ICubic × ICubic :=
  (⟨⟨0, 0⟩, ⟨2, 5⟩, ⟨9, 12⟩, ⟨10, 20⟩⟩,
   ⟨⟨4, 0⟩, ⟨5, 8⟩, ⟨14, 13⟩, ⟨14, 20⟩⟩)

-- Reader: the perimeter returns to its first right point at asymmetric integer controls.
example : ((Scene.Ribbon.mk [first]).outline.head?.map ICubic.p0) =
    ((Scene.Ribbon.mk [first]).outline.getLast?.map ICubic.p3) :=
  Scene.Ribbon.outline_endpoints first []

-- Finite control-order observation: no midpoint rounding changes either supplied side.
#guard (Scene.Ribbon.mk [first]).outline =
  [first.1, Scene.Ribbon.cap first.1.p3 first.2.p3, Scene.Ribbon.reverseEdge first.2,
    Scene.Ribbon.cap first.2.p0 first.1.p0]

-- No edges give no perimeter.
example : (Scene.Ribbon.mk []).outline = [] := Scene.Ribbon.outline_nil

/-- A second pair separated from the first, to expose the missing chain premise. -/
def separated : ICubic × ICubic :=
  (⟨⟨100, 100⟩, ⟨101, 102⟩, ⟨109, 118⟩, ⟨110, 120⟩⟩,
   ⟨⟨104, 100⟩, ⟨105, 108⟩, ⟨114, 113⟩, ⟨114, 120⟩⟩)

example : ((Scene.Ribbon.mk [first, separated]).outline.head?.map ICubic.p0) =
    ((Scene.Ribbon.mk [first, separated]).outline.getLast?.map ICubic.p3) :=
  Scene.Ribbon.outline_endpoints first [separated]
#guard first.1.p3 ≠ separated.1.p0
#guard first.2.p3 ≠ separated.2.p0

end WhatwgTest.Svg.Ribbon
