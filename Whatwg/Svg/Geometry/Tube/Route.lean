import Whatwg.Svg.Geometry.Tube.Bulge
import Whatwg.Svg.Geometry.Tube.Coalesce

/-!
# Whatwg.Svg.Geometry.Tube.Route

Owner: graph edges drawn as tubes (slice S24 of `docs/SVG-PACKAGE-PLAN.md`; ruling SV-133). The owner's
words of 2026-10-13: "graph figure need polish to have cleaner joints and splitting behavior, arrow
arrival etc.". lean4-effect4's research note (`docs/research/2026-10-13-tube-language/algorithms.md` at
`d826610a9`) ranks first "stubs and a bend law for graph edges" and recommends, for a fork, "an angled
wye" with "a fork angle near Murray's 75°" and da Vinci's widths, and for an arrival "a straight stub
perpendicular to the frame", joined by G2 corners. Its three questions for the owner are open, and each
recommendation stands here behind a parameter.

**A port** (`Tube.Port`): a point on a box's side and the heading that leaves it, square to the side.

**A route** (`Tube.route`): from one port to another that faces the same way, the tube of a straight
stub, an arc of radius `R` that turns `θ` towards the second port, a straight run, an arc that turns
back, and a straight stub into the second port: an S (`sPieces`). Its pieces are lines and arcs, so its outline is
an exact parallel, and its turns cancel, so it arrives on the heading it left with
(`route_finishHeading`), square to both sides where the far port faces the same way, which it asks and
does not read; every arc keeps the bend law at `R` (`route_bends`), and every piece is longer than
nothing (`route_pos`): ports in line have neither arc nor run, and those pieces are left out. `θ` is the least of `θmax`, a quarter turn and the turn whose two arcs alone make the offset,
`2 atan √(|δ| / (4R - |δ|))`, by the arctangent series of `Whatwg/Svg/Geometry/Tube/Coalesce.lean` and a
root rounded down, so the second stub ends within the rounding of the far port.

**A split** (`Tube.split`): a trunk that ends at a point and two arms that leave it, each on a straight
stub at half the fork's angle (`Tube.Fork.angled`, Murray's 75° by default) or on the trunk's heading
turning away by a sixth of a turn and back, as lean4-effect4's glyph `parallel` does (`Tube.Fork.tangential`), the arms' widths by a rule (`Tube.splitWidth`): da Vinci's,
`w √s` for a share `s`, with the root rounded down, so the arms' squares add to no more than the trunk's
(`splitWidth_square_le`); or their sum, `w s`. Its notches are `Join.fork`'s.

**An arrival** (`Tube.arrival`): the edge's last stub docked on the frame's side, a straight body of no
width, by the blend on both sides (`Join.arrival`), its band a share of the rule's: the note's
recommendation (b) is a smaller flare at the target than at the source. A taper towards the target
(`Tube.taper`), the note's (c) and Holten and van Wijk's tapered edge ("A user study on visualizing
directed edges in graphs", CHI 2009; the note read it by name, its findings through summaries), is a
stretch whose width eases from the edge's to the tip's over its last half.

**The bend guard** (`Tube.bendGuard`): every width of a pen less than twice its least bend, so that no
inner parallel reverses (the note's G2 and G3); with it every body of a guarded width that keeps the bend
law is firm on both edges (`bendGuard_firm`), the premise of slice S23's no-kink law.

What this module does not claim: that a route keeps out of other boxes; a route between ports that do
not face the same way; that a split's arms reach their targets.
-/

namespace Whatwg.Svg.Value

namespace Tube

/-- **A port**: a point on a box's side, and the heading of travel there, square to the side: leaving
the box at a route's first port, arriving at its second. -/
structure Port where
  at_ : Vec
  heading : Rat
  deriving DecidableEq, Repr, Inhabited

/-- The turn of an S whose two arcs of radius `R` alone make the offset `δ`: `2 atan √(|δ| / (4R - |δ|))`,
held to a quarter turn. -/
def sTurn (R δ : Rat) (places : Nat := 12) : Rat :=
  let e := max δ (-δ)
  if 2 * R ≤ e then Angle.pi / 2
  else 2 * Coalesce.atan (sqrtDown (e / (4 * R - e)) places) places

/-- A piece of no length and no turn, which draws nothing. -/
def Piece.isNothing (p : Piece) : Bool := decide (p.len = 0 ∧ p.turn = 0)

/-- **The pieces of an S**: a stub, an arc of radius `R` turning `σ θ`, a run of `m`, the arc back, and a
stub of `rest`, those of no length and no turn left out: ports in line have neither arc nor run. -/
def sPieces (stub R θ σ m rest : Rat) : List Piece :=
  [⟨stub, 0⟩, ⟨R * θ, σ * θ⟩, ⟨m, 0⟩, ⟨R * θ, -(σ * θ)⟩, ⟨rest, 0⟩].filter fun p => !p.isNothing

/-- The route from the port `a` with the S's pieces, none where its last stub would be shorter than
nothing. -/
def routeOf (a : Port) (w stub R θ σ m rest : Rat) : Option Tube :=
  if rest < 0 then none else some ⟨a.at_, a.heading, w, sPieces stub R θ σ m rest⟩

/-- **A route** from the port `a` to a port `b` that faces the same way, `w` wide, its arcs of radius
`R`, turning at most `θmax`, its first stub `stub` long: an S of a stub, an arc, a run, an arc and a
stub; none where `b` is too near ahead for it. -/
def route (a b : Port) (w R θmax stub : Rat) (places : Nat := 12) : Option Tube :=
  let d := Angle.dir a.heading places
  let fwd := (b.at_ - a.at_).dot d
  let δ := (b.at_ - a.at_).dot d.perp
  let σ : Rat := if 0 ≤ δ then 1 else -1
  let e := max δ (-δ)
  let θ := max 0 (min (min θmax (Angle.pi / 2)) (sTurn R δ places))
  let c := Angle.dir θ places
  let m := if c.y = 0 then 0 else max 0 ((e - 2 * R * (1 - c.x)) / c.y)
  routeOf a w stub R θ σ m (fwd - stub - 2 * R * c.y - m * c.x)

/-! ## Splits -/

/-- How the arms of a split leave the trunk: on straight stubs at half of `angle` from its heading, or on
its heading, turning away by a sixth of a turn at the radius of the bend and back. -/
inductive Fork where
  | angled (angle : Rat)
  | tangential
  deriving DecidableEq, Repr, Inhabited

/-- **The width of an arm** that carries the share `s` of a trunk `w` wide: da Vinci's `w √s`, the root
rounded down at `places`, for `area`; the sum's `w s` otherwise. -/
def splitWidth (w s : Rat) (area : Bool := true) (places : Nat := 6) : Rat :=
  if area then w * sqrtDown s places else w * s

/-- **A split**: a trunk `w` wide from `start` on `heading`, `len` long, and two arms that leave its end
for the shares `s` and `1 - s`, each `armLen` past its stub, on either side; and the notches of the fork.
-/
def split (start : Vec) (heading w len : Rat) (s : Rat) (fork : Fork := .angled (75 * Angle.pi / 180))
    (R : Rat := 24) (stub : Rat := 16) (armLen : Rat := 24) (area : Bool := true) (places : Nat := 12) :
    Tube × Tube × Tube × List Notch :=
  let trunk : Tube := ⟨start, heading, w, [⟨len, 0⟩]⟩
  let F := trunk.finish places
  let w₁ := splitWidth w s area
  let w₂ := splitWidth w (1 - s) area
  let (b, c) : Tube × Tube := match fork with
    | .angled angle =>
      (⟨F, heading + angle / 2, w₁, [⟨stub, 0⟩, ⟨R * angle / 2, -(angle / 2)⟩, ⟨armLen, 0⟩]⟩,
       ⟨F, heading - angle / 2, w₂, [⟨stub, 0⟩, ⟨R * angle / 2, angle / 2⟩, ⟨armLen, 0⟩]⟩)
    | .tangential =>
      (⟨F, heading, w₁, [⟨R * Angle.pi / 3, Angle.pi / 3⟩, ⟨R * Angle.pi / 3, -(Angle.pi / 3)⟩, ⟨armLen, 0⟩]⟩,
       ⟨F, heading, w₂, [⟨R * Angle.pi / 3, -(Angle.pi / 3)⟩, ⟨R * Angle.pi / 3, Angle.pi / 3⟩, ⟨armLen, 0⟩]⟩)
  (trunk, b, c, Join.fork trunk b c)

/-! ## Arrival -/

/-- **A taper towards the target**: the stretch of the last `len` of an edge, from its width `w` to the
tip's `tip`, held at `w` over its first half and eased by the profile over its last half. -/
def taper (w tip len : Rat) : Stretch := ⟨len, w, w, tip, len / 2⟩

/-- **The webs of an arrival**: the blend on both sides of the edge's end on the frame's side `frame`, a
straight body of no width, which the edge reaches from its side `side`; the band a `share` of the
rule's, a smaller flare at the target than at the source for a share below one; inset by `grow`. -/
def arrival (frame edge : Tube) (side : Rat) (share : Rat := 1) (grow : Rat := 0) (places : Nat := 12) :
    List (List Cubic) :=
  Join.webs (Join.arrival frame edge side places) grow 2 9 share

/-! ## The bend guard -/

/-- **The bend guard** (the research note's G2 and G3): every width of a pen is less than twice its least
bend, `BEND > body / 2`, so no inner parallel of any of its bodies reverses. -/
def bendGuard (bend : Rat) (widths : List Rat) : Bool := widths.all fun w => decide (w / 2 < bend)

/-! ## Laws -/

/-- **A body of a guarded width is firm on both edges**: where the guard holds for the widths, a tube of
one of them that keeps the bend law at the guard's radius, every piece longer than nothing, is firm at
its half width on both sides, the premise of slice S23's no-kink law of an outline
(`Tube.kinklessLoop_outline`). -/
theorem bendGuard_firm {bend : Rat} {widths : List Rat} {t : Tube} (hg : bendGuard bend widths = true)
    (hw : t.width ∈ widths) (h0 : 0 ≤ t.width) (hpos : ∀ p ∈ t.pieces, 0 < p.len) (hb : t.Bends bend) :
    t.Firm (t.width / 2) ∧ t.Firm (-(t.width / 2)) := by
  have hlt : t.width / 2 < bend := by
    have := List.all_eq_true.mp hg t.width hw
    simpa only [decide_eq_true_eq] using this
  exact firm_of_bends (by grind) hlt hpos hb


/-- Leaving out pieces of no length and no turn keeps the sum of the turns. -/
theorem sum_turns_filter : ∀ (ps : List Piece),
    ((ps.filter fun p => !p.isNothing).map (·.turn)).sum = (ps.map (·.turn)).sum
  | [] => rfl
  | p :: rest => by
    have ih := sum_turns_filter rest
    by_cases h : p.len = 0 ∧ p.turn = 0
    · have hn : p.isNothing = true := decide_eq_true h
      simp only [List.filter_cons, hn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih, List.map_cons,
        List.sum_cons, h.2, Rat.zero_add]
    · have hn : p.isNothing = false := decide_eq_false h
      simp only [List.filter_cons, hn, Bool.not_false, ↓reduceIte, List.map_cons, List.sum_cons, ih]

/-- The turns of an S cancel. -/
theorem sPieces_turns (stub R θ σ m rest : Rat) : ((sPieces stub R θ σ m rest).map (·.turn)).sum = 0 := by
  rw [sPieces, sum_turns_filter]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  grind

/-- **Every piece of an S keeps the bend law at its radius**, where its turn is from nothing to half a
turn, its sign one way or the other, and its straight pieces are no shorter than nothing. -/
theorem sPieces_bends {stub R θ σ m rest : Rat} (hR : 0 ≤ R) (h0 : 0 ≤ θ) (hπ : θ ≤ Angle.pi)
    (hσ : σ = 1 ∨ σ = -1) (hs : 0 ≤ stub) (hm : 0 ≤ m) (hr : 0 ≤ rest) :
    ∀ p ∈ sPieces stub R θ σ m rest, p.Bends R := by
  have hRθ : 0 ≤ R * θ := Rat.mul_nonneg hR h0
  intro p hp
  have hp := (List.mem_filter.mp hp).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  have pi := pi_pos
  rcases hσ with rfl | rfl <;>
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only [Piece.Bends] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- A route of an S arrives on the heading it left with. -/
theorem routeOf_finishHeading {a : Port} {w stub R θ σ m rest : Rat} {t : Tube}
    (h : routeOf a w stub R θ σ m rest = some t) : t.finishHeading = t.heading := by
  unfold routeOf at h
  split at h
  · cases h
  · cases h
    simp only [finishHeading, sPieces_turns, Rat.add_zero]

/-- A route of an S keeps the bend law where its pieces do. -/
theorem routeOf_bends {a : Port} {w stub R θ σ m rest : Rat} {t : Tube} (hR : 0 ≤ R) (h0 : 0 ≤ θ)
    (hπ : θ ≤ Angle.pi) (hσ : σ = 1 ∨ σ = -1) (hs : 0 ≤ stub) (hm : 0 ≤ m)
    (h : routeOf a w stub R θ σ m rest = some t) : t.Bends R := by
  unfold routeOf at h
  split at h
  · cases h
  · next hr =>
    cases h
    exact sPieces_bends hR h0 hπ hσ hs hm (by grind)

/-- **Every piece of an S is longer than nothing**, where its radius and first stub are, its turn and run
are no less than nothing and its last stub no shorter: a piece of no length has no turn, and is left out.
So a route meets the premise of slice S23's no-kink law of a body. -/
theorem sPieces_pos {stub R θ σ m rest : Rat} (hR : 0 < R) (h0 : 0 ≤ θ) (hs : 0 < stub) (hm : 0 ≤ m)
    (hr : 0 ≤ rest) : ∀ p ∈ sPieces stub R θ σ m rest, 0 < p.len := by
  intro p hp
  obtain ⟨hp, hn⟩ := List.mem_filter.mp hp
  have hn' : ¬(p.len = 0 ∧ p.turn = 0) := by
    intro h
    simp only [Piece.isNothing, decide_eq_true h, Bool.not_true, Bool.false_eq_true] at hn
  have hRθ : 0 ≤ R * θ := Rat.mul_nonneg (Rat.le_of_lt hR) h0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact hs
  · by_cases hθ : θ = 0
    · subst hθ
      exact absurd ⟨by grind, by grind⟩ hn'
    · have := Rat.mul_pos hR (Rat.lt_of_le_of_ne h0 (Ne.symm hθ))
      exact this
  · by_cases hm0 : m = 0
    · exact absurd ⟨hm0, rfl⟩ hn'
    · exact Rat.lt_of_le_of_ne hm (Ne.symm hm0)
  · by_cases hθ : θ = 0
    · subst hθ
      exact absurd ⟨by grind, by grind⟩ hn'
    · exact Rat.mul_pos hR (Rat.lt_of_le_of_ne h0 (Ne.symm hθ))
  · by_cases hr0 : rest = 0
    · exact absurd ⟨hr0, rfl⟩ hn'
    · exact Rat.lt_of_le_of_ne hr (Ne.symm hr0)

/-- **A route arrives on the heading it left with**: square to the far side where the far port faces the
way the first does, which `route` asks and does not read. -/
theorem route_finishHeading {a b : Port} {w R θmax stub : Rat} {places : Nat} {t : Tube}
    (h : route a b w R θmax stub places = some t) : t.finishHeading = t.heading :=
  routeOf_finishHeading h

/-- A route of an S has pieces longer than nothing where those of the S are. -/
theorem routeOf_pos {a : Port} {w stub R θ σ m rest : Rat} {t : Tube} (hR : 0 < R) (h0 : 0 ≤ θ)
    (hs : 0 < stub) (hm : 0 ≤ m) (h : routeOf a w stub R θ σ m rest = some t) : ∀ p ∈ t.pieces, 0 < p.len := by
  unfold routeOf at h
  split at h
  · cases h
  · next hr =>
    cases h
    exact sPieces_pos hR h0 hs hm (by grind)

/-- **Every piece of a route is longer than nothing**, for a radius and a first stub above nothing. -/
theorem route_pos {a b : Port} {w R θmax stub : Rat} {places : Nat} {t : Tube} (hR : 0 < R) (hs : 0 < stub)
    (h : route a b w R θmax stub places = some t) : ∀ p ∈ t.pieces, 0 < p.len := by
  have pi := pi_pos
  exact routeOf_pos hR (by grind) hs (by split <;> grind) h

/-- **A route keeps the bend law at its radius**, its first stub no shorter than nothing. -/
theorem route_bends {a b : Port} {w R θmax stub : Rat} {places : Nat} {t : Tube} (hR : 0 ≤ R)
    (hs : 0 ≤ stub) (h : route a b w R θmax stub places = some t) : t.Bends R := by
  have pi := pi_pos
  exact routeOf_bends hR (by grind) (by grind) (by split <;> grind) hs (by split <;> grind) h

/-- **The arms' squares add to no more than the trunk's**, by da Vinci's rule with the root rounded down. -/
theorem splitWidth_square_le (w s : Rat) (places : Nat) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    splitWidth w s true places * splitWidth w s true places +
      splitWidth w (1 - s) true places * splitWidth w (1 - s) true places ≤ w * w := by
  have h1 := sqrtDown_mul_self_le hs places
  have h2 := sqrtDown_mul_self_le (show 0 ≤ 1 - s by grind) places
  have hw := rat_mul_self_nonneg w
  simp only [splitWidth, if_pos]
  have e : w * sqrtDown s places * (w * sqrtDown s places) + w * sqrtDown (1 - s) places * (w * sqrtDown (1 - s) places) =
      w * w * (sqrtDown s places * sqrtDown s places + sqrtDown (1 - s) places * sqrtDown (1 - s) places) := by grind
  rw [e]
  have := Rat.mul_le_mul_of_nonneg_left (show sqrtDown s places * sqrtDown s places +
    sqrtDown (1 - s) places * sqrtDown (1 - s) places ≤ 1 by grind) hw
  grind

end Tube

end Whatwg.Svg.Value
