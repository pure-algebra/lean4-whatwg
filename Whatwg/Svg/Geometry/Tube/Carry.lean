import Whatwg.Svg.Geometry.Tube.Bulge

/-!
# Whatwg.Svg.Geometry.Tube.Carry

Owner: a swell carried along a straight piece by a translation (slice S25 of `docs/SVG-PACKAGE-PLAN.md`;
ruling SV-137; lean4-effect4's ask W36). lean4-effect4's motion plan
(`docs/research/2026-10-13-motion-everywhere/README.md` of that repository, §6.4, rule 3): on its
capacity-13 Queue film 163 of the 194 swells stand on the straight vessel and outlet, and each writes its
outline again at every moment. On a straight piece a swell's outline depends only on its place and its
rise, so a writer draws it once and carries the place by a translation.

- **A stretch on a straight run** (`straightBulge` of `Whatwg/Svg/Geometry/Tube/Bulge.lean`) starting at
  a moved point is the stretch moved (`straightBulge_move`): every point of it is the start, a length
  along the run and a length across it.
- **A bulb on a straight run** (`Join.bulbOn`): S24's `Join.bulb`, built against the part of the pipe
  that holds it, `reach` on each side of its centre, in place of the whole pipe. Moved along the run, its
  disc and its four notches are moved (`Join.bulbOn_move`), and a moved notch has the moved web and
  curve, its band and its radius (`Notch.web_move`, `Notch.webCurve_move`, `Notch.band_move`,
  `Notch.radius_move`, from S24's frame law `Notch.inFrame_similar`). That `Join.pairs` draws the moved
  webs of the moved notches, and that the bulb draws what `Join.bulb` draws on the whole pipe, are finite
  evaluations in the battery: the part holds every element that the blend's nearest corner touches.

What this module does not claim: a law for a stretch on a bent piece, which keeps its sampled outlines;
that the top of a stretch moves its control points linearly, which the battery evaluates.
-/

namespace Whatwg.Svg.Value

namespace Tube

/-! ## A stretch moved along a straight run -/

theorem sub_move (a b v : Vec) : (a + v) - (b + v) = a - b := by
  apply Vec.ext <;> simp only [Vec.add_def, Vec.sub_def] <;> grind

theorem sidePoint_move (o v d : Vec) (σ s h : Rat) :
    sidePoint (o + v) d σ s h = sidePoint o d σ s h + v := by
  simp only [sidePoint]
  apply Vec.ext <;> simp only [Vec.add_def] <;> grind

theorem rampCubics_move (o v d : Vec) (σ s₀ len h₀ h₁ : Rat) (cs : List Cubic) :
    rampCubics (o + v) d σ s₀ len h₀ h₁ cs = (rampCubics o d σ s₀ len h₀ h₁ cs).map (Cubic.move v) := by
  simp only [rampCubics, List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp, Cubic.move, Cubic.map]
  congr 1 <;> apply Vec.ext <;> simp only [Vec.add_def] <;> grind

theorem side_move (o v d : Vec) (σ : Rat) (s : Stretch) (cs : List Cubic) :
    side (o + v) d σ s cs = (side o d σ s cs).map (Cubic.move v) := by
  simp only [side, rampCubics_move, sidePoint_move, List.map_append]
  split
  · simp only [List.map_cons, List.map_nil, Cubic.move_line]
  · rfl

theorem reverseAll_move (cs : List Cubic) (v : Vec) :
    Cubic.reverseAll (cs.map (Cubic.move v)) = (Cubic.reverseAll cs).map (Cubic.move v) := by
  simp only [Cubic.reverseAll, ← List.map_reverse, List.map_map]
  rfl

theorem ring_move (cs : List Cubic) (v : Vec) :
    ring (cs.map (Cubic.move v)) = (ring cs).map (Anchor.move v) := by
  unfold ring
  rw [List.getLast?_map]
  cases cs.getLast? with
  | none => rfl
  | some last =>
    simp only [Option.map_some]
    rw [← List.map_cons, List.zip_map, List.map_map, List.map_map]
    apply List.map_congr_left
    intro pc _
    simp only [Function.comp, Prod.map, Anchor.move, Cubic.move, Cubic.map, sub_move]

/-- **A stretch on a straight run that starts at a moved point is the stretch, moved.** -/
theorem straightBulge_move (o v d : Vec) (s : Stretch) (cs : List Cubic) :
    straightBulge (o + v) d s cs = (straightBulge o d s cs).map (Cubic.move v) := by
  simp only [straightBulge, side_move, sidePoint_move, reverseAll_move]
  rw [← Anchor.loop_move, ← ring_move]
  congr 1
  simp only [List.map_append, List.map_cons, List.map_nil, Cubic.move_line]

/-! ## A bulb moved along a straight run -/

/-- **A bulb on a straight run**: a disc of radius `R` round the point `o` of a run of width `w` that
heads `h`, and the four notches where its circle crosses the run's walls, as `Join.bulb` has them, the
run being the part of the pipe `reach` on each side of `o`. The part must hold every corner the blend
finds: a reach of at least the radius and the band on each side of the disc, as the battery's 60 does for
radii up to 16 on a pipe of 20; a shorter reach can give a ball the part's own round ends to touch. -/
def Join.bulbOn (o : Vec) (h w reach R : Rat) (places : Nat := 12) : Tube × List Notch :=
  let d := Angle.dir h places
  let pipe : Tube := ⟨o + Vec.scale (-reach) d, h, w, [⟨2 * reach, 0⟩]⟩
  let disc : Tube := ⟨o, h, 2 * R, []⟩
  (disc, [-1, 1].flatMap fun (σ : Rat) => [-1, 1].map fun (e : Rat) =>
    { a := pipe, sideA := σ, b := disc, sideB := 1, junction := o + Vec.scale (e * R / 2) d, caps := true
      size := some (2 * (R - w / 2)) })

theorem scale_one (p : Vec) : Vec.scale 1 p = p := by
  apply Vec.ext <;> simp only [Vec.scale, Rat.one_mul]

/-- **A bulb moved along its run is the bulb, moved**: its disc, and each notch with its run, disc and
junction. -/
theorem Join.bulbOn_move (o v : Vec) (h w reach R : Rat) (places : Nat) :
    Join.bulbOn (o + v) h w reach R places =
      ((Join.bulbOn o h w reach R places).1.similar 1 v,
       (Join.bulbOn o h w reach R places).2.map (Notch.similar 1 v)) := by
  simp only [Join.bulbOn, Tube.similar, Notch.similar, scale_one, Rat.one_mul, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, Option.map_some]
  refine Prod.ext rfl ?_
  simp only [Vec.add_right_comm]

/-- **A tube under the similarity of one that moves by `v` is the tube moved.** -/
theorem similar_one (t : Tube) (v : Vec) : t.similar 1 v = { t with start := t.start + v } := by
  simp only [Tube.similar, scale_one, Rat.one_mul]
  congr 1
  conv => rhs; rw [← List.map_id t.pieces]
  apply List.map_congr_left
  intro p _
  rfl

/-- A similarity of one that moves by `v` is the move by `v`. -/
theorem map_scale_one (v : Vec) : Cubic.map (fun p => Vec.scale 1 p + v) = Cubic.move v := by
  funext c
  simp only [Cubic.move, scale_one]

/-- **A moved notch has the moved web.** -/
theorem Notch.web_move (n : Notch) (v : Vec) (k ρ grow deep : Rat) (places : Nat) (g2 : Bool) :
    (n.similar 1 v).web k ρ grow deep places g2 = (n.web k ρ grow deep places g2).map (List.map (Cubic.move v)) := by
  have h := Notch.web_similar n 1 v (by decide) k ρ grow deep places g2
  simp only [Rat.one_mul, map_scale_one] at h
  exact h

/-- A moved notch seen in its own frame is the notch in its own frame. -/
theorem Notch.inFrame_move (n : Notch) (v : Vec) (l : Rat) : (n.similar 1 v).inFrame l = n.inFrame l := by
  have h := Notch.inFrame_similar n 1 l v (by decide)
  simp only [Rat.one_mul] at h
  exact h

/-- **A moved notch has the moved web and curve.** -/
theorem Notch.webCurve_move (n : Notch) (v : Vec) (k ρ grow deep : Rat) (places : Nat) (g2 : Bool) :
    (n.similar 1 v).webCurve k ρ grow deep places g2 =
      (n.webCurve k ρ grow deep places g2).map fun wc => (wc.1.map (Cubic.move v), wc.2.map (Cubic.move v)) := by
  simp only [Notch.webCurve, Notch.inFrame_move, Option.map_map]
  congr 1
  funext b
  simp only [Function.comp, List.map_map, Notch.similar]
  have hp : ∀ p : Vec, Vec.scale k p + (n.junction + v) = Vec.scale k p + n.junction + v := by
    intro p
    apply Vec.ext <;> simp only [Vec.add_def, Vec.scale] <;> grind
  refine Prod.ext ?_ ?_
  · apply List.map_congr_left
    intro c _
    cases c
    simp only [Function.comp, Cubic.map, Cubic.move, fromFrame, scale_one, hp]
  · apply List.map_congr_left
    intro c _
    cases c
    simp only [Function.comp, Cubic.map, Cubic.move, fromFrame, scale_one, hp]

/-- A moved notch has its band and its radius. -/
theorem Notch.band_move (n : Notch) (v : Vec) : (n.similar 1 v).band = n.band := by
  cases hs : n.size with
  | none => simp only [Notch.band, Notch.similar, hs, Option.map_none, Option.getD_none, Tube.similar, Rat.one_mul]
  | some k => simp only [Notch.band, Notch.similar, hs, Option.map_some, Option.getD_some, Rat.one_mul]

theorem Notch.radius_move (n : Notch) (v : Vec) : (n.similar 1 v).radius = n.radius := by
  cases hs : n.size with
  | none => simp only [Notch.radius, Notch.similar, hs, Option.map_none, Tube.similar, Rat.one_mul]
  | some k => simp only [Notch.radius, Notch.similar, hs, Option.map_some, Rat.one_mul]

end Tube

end Whatwg.Svg.Value
