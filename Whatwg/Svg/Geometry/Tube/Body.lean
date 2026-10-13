import Whatwg.Svg.Geometry.Tube.Laws

/-!
# Whatwg.Svg.Geometry.Tube.Body

Owner: a tube as a solid body: its parallels, its caps and its outline (slice S23 of
`docs/SVG-PACKAGE-PLAN.md`; ruling SV-119). d3-shape has no parallel of a curve; the kit follows
lean4-effect4's `bodyCubics` of `tools/Tools/View/Tube/Outline.lean` at its commit `fb74420d0`, on the
anchors of `Whatwg/Svg/Geometry/Anchor.lean`.

**The parallel** (`Piece.parallel`, `Tube.parallel`). The parallel of an arc at the distance `d`
is an arc of the same turn whose radius is less or more by `d`, so the parallel of a piece `ℓ`
long that turns `θ` is `ℓ - d θ` long and turns `θ`, with no rounding; `d` is measured to the
right of the direction of travel, the side a positive turn turns towards. A piece that keeps the
bend law at the radius `r` has parallels at the distance `d ≤ r` either side that keep it at
`r - d` (`Piece.parallel_bends`): the bend law is what keeps the inside of a bend round.

**A body's outline** (`Tube.outline`): one closed loop of anchors. Along the left edge from the
start to the end, the cap at the end, back along the right edge, and the cap at the start. Each
edge is the stations of the centre line on its parallel (`Tube.Station.anchor`): the point moved
half the width along the normal, which has length one exactly, so every anchor of an edge stands
exactly half the width from its station (`anchor_dist`). A cap is `round`, a half circle of two
quarter cubics round the end of the centre line, or `cut`, a straight line across. The handle of
a round cap's quarter circle is the handle of a straight piece `3 κ` times the half width long, so
a round cap is two more anchors and the closing piece of the walk, and the edge meets it with no
kink. A cut is a corner, on purpose: the end of a tube that opens to the world.

The laws: every outline is closed (`closed_outline`); a tube that starts at a moved point has the
moved outline (`outline_move`); and a body thinner than its least bend, every piece of it longer
than nothing, with round caps, has no kink at any joint (`kinklessLoop_outline`, with
`firm_of_bends` for its premise). A piece of no length draws segments of no length, at whose
joints the law says nothing: a padded tube, a tube's root and the outside of a cut have such
pieces, and so has the first moment of a bend between tubes of different counts of pieces. The outline of a
body of `n` pieces with round caps is `4 n + 4` cubics at every moment of a change that keeps `n`
(`length_outline`), so a browser can carry its path from one moment to the next.

**The interior** for the look of lean4-effect4's docs, a ground fill inside a line of ink, is the
outline at the half width less the line: `t.outline (half - line)`.

What this module does not claim: that an outline does not cross itself, which a body does where
it turns back on itself; that the outline of a body wider than its bend has no kink, which it may
have where an edge's parallel is no longer than nothing.
-/

namespace Whatwg.Svg.Value

namespace Tube

/-! ## The parallel -/

/-- **The parallel of a piece at the distance `d`**, to the right of the direction of travel for a
`d` above nothing: `ℓ - d θ` long, turning `θ`. -/
def Piece.parallel (d : Rat) (p : Piece) : Piece := ⟨p.len - d * p.turn, p.turn⟩

/-- **The parallel of a tube at the distance `d`**: its start moved `d` along the normal at its
heading, its heading and its width kept, each piece its parallel. -/
def parallel (t : Tube) (d : Rat) (places : Nat := 12) : Tube :=
  { t with
    start := t.start + Vec.scale d (Angle.dir t.heading places).perp
    pieces := t.pieces.map (Piece.parallel d) }

/-! ## Caps -/

/-- **How a body ends**: round, a half circle round the end of its centre line; or cut, a straight
line across, where a tube opens to the world. -/
inductive Cap where
  | round
  | cut
  deriving DecidableEq, Repr, Inhabited

/-- The piece that the walk of an edge starts or ends with: for a round cap, the straight piece
whose handle is the handle of the cap's quarter circle, `κ` times the half width; for a cut, the
piece of no length. -/
def Cap.piece : Cap → Rat → Piece
  | .round, half => ⟨3 * Cubic.kappa * half, 0⟩
  | .cut, _ => Piece.zero

/-- The anchors of a list with the handle behind the first set to `v`. -/
def setBack (v : Vec) : List Anchor → List Anchor
  | [] => []
  | a :: rest => { a with back := v } :: rest

/-- The anchors of a list with the handle ahead of the last set to `v`. -/
def setAhead (v : Vec) : List Anchor → List Anchor
  | [] => []
  | [a] => [{ a with ahead := v }]
  | a :: b :: rest => a :: setAhead v (b :: rest)

/-- **One edge of a body**: the stations on the parallel at `d`, a cut at either end giving the
first or the last anchor its handle across, a third of the way to the other edge. -/
def edgeOf (ss : List Station) (s0 sE : Station) (d : Rat) (start finish : Cap) (places : Nat) :
    List Anchor :=
  let a := ss.map fun s => s.anchor d places
  let a := match start with
    | .round => a
    | .cut => setBack (Vec.scale (2 * d / 3) s0.dir.perp) a
  match finish with
  | .round => a
  | .cut => setAhead (Vec.scale (-(2 * d / 3)) sE.dir.perp) a

/-- The tip of a round cap at the end: half the width on along the direction, its handles a
quarter circle's along the normal. Nothing for a cut. -/
def tipFinish (cap : Cap) (s : Station) (half : Rat) : List Anchor :=
  match cap with
  | .round =>
    [⟨s.point + Vec.scale half s.dir, Vec.scale (Cubic.kappa * half) s.dir.perp,
      Vec.scale (Cubic.kappa * half) s.dir.perp⟩]
  | .cut => []

/-- The tip of a round cap at the start: half the width back along the direction, its handles a
quarter circle's against the normal. Nothing for a cut. -/
def tipStart (cap : Cap) (s : Station) (half : Rat) : List Anchor :=
  match cap with
  | .round =>
    [⟨s.point - Vec.scale half s.dir, Vec.scale (-(Cubic.kappa * half)) s.dir.perp,
      Vec.scale (-(Cubic.kappa * half)) s.dir.perp⟩]
  | .cut => []

/-- **The anchors of a body's outline** from its stations: the left edge from the start, the tip
of the cap at the end, the right edge back, and the tip of the cap at the start. -/
def outlineAnchors (ss : List Station) (s0 sE : Station) (half : Rat) (start finish : Cap)
    (places : Nat) : List Anchor :=
  edgeOf ss s0 sE (-half) start finish places ++ tipFinish finish sE half ++
    (edgeOf ss s0 sE half start finish places).reverse.map Anchor.flip ++ tipStart start s0 half

/-- The outline through the stations of a walk. -/
def outlineOf (ss : List Station) (half : Rat) (start finish : Cap) (places : Nat) : List Cubic :=
  match ss.head?, ss.getLast? with
  | some s0, some sE => Anchor.loop (outlineAnchors ss s0 sE half start finish places)
  | _, _ => []

/-- **The outline of a body** `2 half` wide, as one closed loop of cubics: along its left edge,
round its end, back along its right edge and round its start, each cap round or cut. A tube of no
piece with two round caps is a disc. -/
def outline (t : Tube) (half : Rat := t.width / 2) (start finish : Cap := .round) (places : Nat := 12) :
    List Cubic :=
  outlineOf (walk places (finish.piece half) t.start t.heading 0 (start.piece half) t.pieces) half
    start finish places

/-! ## Laws of the parallel -/

/-- **The parallel of a piece keeps its turn.** -/
theorem Piece.parallel_turn (d : Rat) (p : Piece) : (p.parallel d).turn = p.turn := rfl

/-- The parallel at `0` is the piece. -/
theorem Piece.parallel_zero (p : Piece) : p.parallel 0 = p := by
  cases p
  simp only [Piece.parallel, Piece.mk.injEq, and_true]
  grind

/-- **A drawn edge has the handles of the parallel**: the handle of a half piece on the parallel at
`d` is the handle of its parallel on the centre line. -/
theorem Piece.handle_parallel (h : Piece) (d : Rat) (places : Nat) :
    h.handle d places = (h.parallel d).handle 0 places := by
  simp only [Piece.handle, Piece.parallel]
  congr 2
  grind

/-- **The parallels of a piece that keeps the bend law at `r` keep it at `r - d`**, either side,
for a distance `d` from nothing to `r`. -/
theorem Piece.parallel_bends {r d : Rat} {p : Piece} (h0 : 0 ≤ d) (h1 : d ≤ r) (hp : p.Bends r) :
    (p.parallel d).Bends (r - d) ∧ (p.parallel (-d)).Bends (r - d) := by
  obtain ⟨a1, a2, a3, a4⟩ := hp
  simp only [Piece.Bends, Piece.parallel]
  rcases Rat.le_total (a := 0) (b := p.turn) with ht | ht
  · have m1 := Rat.mul_nonneg h0 ht
    have m2 := Rat.mul_nonneg (show 0 ≤ r - d by grind) ht
    refine ⟨⟨?_, ?_, a3, a4⟩, ⟨?_, ?_, a3, a4⟩⟩ <;> grind
  · have m1 := Rat.mul_nonneg h0 (show 0 ≤ -p.turn by grind)
    have m2 := Rat.mul_nonneg (show 0 ≤ r - d by grind) (show 0 ≤ -p.turn by grind)
    refine ⟨⟨?_, ?_, a3, a4⟩, ⟨?_, ?_, a3, a4⟩⟩ <;> grind

/-- **A body thinner than its least bend is firm on both of its edges**: where every piece keeps
the bend law at `r`, is longer than nothing, and the half width `d` is less than `r`, the parallels
at `d` and at `-d` are longer than nothing in every piece. -/
theorem firm_of_bends {r d : Rat} {t : Tube} (h0 : 0 ≤ d) (h1 : d < r)
    (hpos : ∀ p ∈ t.pieces, 0 < p.len) (hb : t.Bends r) : t.Firm d ∧ t.Firm (-d) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;>
  · obtain ⟨a1, a2, _, _⟩ := hb p hp
    have hl := hpos p hp
    rcases Rat.le_total (a := 0) (b := p.turn) with ht | ht
    · have m1 := Rat.mul_nonneg h0 ht
      have m2 := Rat.mul_nonneg (show 0 ≤ r - d by grind) ht
      rcases Rat.le_iff_lt_or_eq.mp ht with ht' | ht'
      · have m3 := Rat.mul_pos (show 0 < r - d by grind) ht'
        grind
      · rw [← ht']
        grind
    · have m1 := Rat.mul_nonneg h0 (show 0 ≤ -p.turn by grind)
      have m2 := Rat.mul_nonneg (show 0 ≤ r - d by grind) (show 0 ≤ -p.turn by grind)
      rcases Rat.le_iff_lt_or_eq.mp ht with ht' | ht'
      · have m3 := Rat.mul_pos (show 0 < r - d by grind) (show 0 < -p.turn by grind)
        grind
      · rw [ht']
        grind

/-! ## Laws of an edge -/

/-- **An edge's anchor stands exactly the distance off its station**: its square distance is the
square of `d`, where the station's direction has length one. -/
theorem anchor_dist (s : Station) (d : Rat) (places : Nat) (h : s.dir.normSq = 1) :
    ((s.anchor d places).point - s.point).normSq = d * d := by
  have hp : s.dir.perp.normSq = 1 := by rw [Vec.normSq_perp, h]
  simp only [Station.anchor, Anchor.along, Vec.normSq, Vec.dot, Vec.sub_def, Vec.add_def, Vec.scale]
    at hp ⊢
  grind

/-- Every station of a walk has a direction of length one. -/
theorem walk_normSq (places : Nat) (last : Piece) :
    ∀ (at_ : Vec) (h run : Rat) (b : Piece) (ps : List Piece),
      ∀ s ∈ walk places last at_ h run b ps, s.dir.normSq = 1
  | _, h, _, _, [], s, hs => by
    rw [List.mem_singleton.mp hs]
    exact Angle.dir_normSq h places
  | at_, h, run, b, q :: rest, s, hs => by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact Angle.dir_normSq h places
    rcases List.mem_cons.mp hs with rfl | hs
    · exact Angle.dir_normSq _ places
    · exact walk_normSq places last _ _ _ _ rest s hs

/-! ## Laws of the outline -/

/-- **Every outline of a body is closed.** -/
theorem closed_outline (t : Tube) (half : Rat) (start finish : Cap) (places : Nat) :
    Cubic.Closed (t.outline half start finish places) = true := by
  unfold outline outlineOf
  split
  · exact Anchor.closed_loop _
  · rfl

/-- Setting the first handle behind commutes with a move. -/
theorem setBack_move (v d : Vec) (l : List Anchor) :
    setBack v (l.map (Anchor.move d)) = (setBack v l).map (Anchor.move d) := by
  cases l <;> rfl

/-- Setting the last handle ahead commutes with a move. -/
theorem setAhead_move (v d : Vec) : ∀ (l : List Anchor),
    setAhead v (l.map (Anchor.move d)) = (setAhead v l).map (Anchor.move d)
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    show a.move d :: setAhead v ((b :: rest).map (Anchor.move d)) = a.move d :: (setAhead v (b :: rest)).map (Anchor.move d)
    rw [setAhead_move v d (b :: rest)]

/-- An edge of moved stations is the edge, moved. -/
theorem edgeOf_move (ss : List Station) (s0 sE : Station) (v : Vec) (d : Rat) (start finish : Cap)
    (places : Nat) :
    edgeOf (ss.map (Station.move v)) (s0.move v) (sE.move v) d start finish places =
      (edgeOf ss s0 sE d start finish places).map (Anchor.move v) := by
  have hm : (ss.map (Station.move v)).map (fun s => s.anchor d places) =
      (ss.map fun s => s.anchor d places).map (Anchor.move v) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun s _ => Station.anchor_move v s d places
  cases start <;> cases finish <;> simp only [edgeOf, hm, setBack_move, setAhead_move] <;> rfl

/-- An anchor moved and run the other way is the anchor run the other way, moved. -/
theorem flip_move (v : Vec) (a : Anchor) : (a.move v).flip = a.flip.move v := rfl

/-- The anchors of the outline of moved stations are the anchors, moved. -/
theorem outlineAnchors_move (ss : List Station) (s0 sE : Station) (v : Vec) (half : Rat)
    (start finish : Cap) (places : Nat) :
    outlineAnchors (ss.map (Station.move v)) (s0.move v) (sE.move v) half start finish places =
      (outlineAnchors ss s0 sE half start finish places).map (Anchor.move v) := by
  have t1 : tipFinish finish (sE.move v) half = (tipFinish finish sE half).map (Anchor.move v) := by
    cases finish
    · simp only [tipFinish, Station.move, List.map_cons, List.map_nil, Anchor.move, List.cons.injEq,
        Anchor.mk.injEq, and_true]
      exact Vec.add_right_comm _ _ _
    · rfl
  have t2 : tipStart start (s0.move v) half = (tipStart start s0 half).map (Anchor.move v) := by
    cases start
    · simp only [tipStart, Station.move, List.map_cons, List.map_nil, Anchor.move, List.cons.injEq,
        Anchor.mk.injEq, and_true]
      apply Vec.ext <;> simp only [Vec.sub_def, Vec.add_def] <;> grind
    · rfl
  simp only [outlineAnchors, edgeOf_move, t1, t2, List.map_append, List.map_reverse, List.map_map]
  congr 2

/-- **A tube that starts at a moved point has the moved outline.** -/
theorem outline_move (t : Tube) (v : Vec) (half : Rat) (start finish : Cap) (places : Nat) :
    ({ t with start := t.start + v } : Tube).outline half start finish places =
      (t.outline half start finish places).map (Cubic.move v) := by
  unfold outline outlineOf
  simp only
  rw [walk_move]
  rw [List.head?_map, List.getLast?_map]
  cases h0 : (walk places (finish.piece half) t.start t.heading 0 (start.piece half) t.pieces).head? with
  | none => rfl
  | some s0 =>
    cases hE : (walk places (finish.piece half) t.start t.heading 0 (start.piece half) t.pieces).getLast? with
    | none => rfl
    | some sE =>
      simp only [Option.map_some]
      rw [outlineAnchors_move, Anchor.loop_move]

/-- **A round cap's piece is firm** for a half width above nothing, at every distance. -/
theorem round_piece_firm {half : Rat} (h : 0 < half) (d : Rat) :
    0 < (Cap.piece .round half).len - d * (Cap.piece .round half).turn := by
  simp only [Cap.piece, Cubic.kappa]
  grind

/-- The tip of a round cap is a smooth anchor. -/
theorem smooth_tip (p n : Vec) (k : Rat) (hk : k ≠ 0) (hn : n ≠ Vec.zero) :
    (⟨p, Vec.scale k n, Vec.scale k n⟩ : Anchor).Smooth := by
  refine ⟨?_, 1, 1, by decide, by decide, rfl⟩
  intro e
  apply hn
  have ex := congrArg Vec.x e
  have ey := congrArg Vec.y e
  simp only [Vec.scale, Vec.zero] at ex ey
  apply Vec.ext
  · show n.x = 0
    rcases Rat.mul_eq_zero.mp ex with h | h
    · exact absurd h hk
    · exact h
  · show n.y = 0
    rcases Rat.mul_eq_zero.mp ey with h | h
    · exact absurd h hk
    · exact h

/-- **A body thinner than its least bend, with round caps, has no kink anywhere**: where the half
width is above nothing and the parallels at it either side are firm, every anchor of the outline
is smooth, so the closed outline has no kink, the joints of the caps included. -/
theorem kinklessLoop_outline {t : Tube} {half : Rat} (places : Nat) (h : 0 < half)
    (hr : t.Firm half) (hl : t.Firm (-half)) :
    Cubic.KinklessLoop (t.outline half .round .round places) := by
  unfold outline outlineOf
  split
  · next s0 sE h0 hE =>
    apply Anchor.kinklessLoop_loop
    have hk : Cubic.kappa * half ≠ 0 := by
      simp only [Cubic.kappa]
      grind
    have hss : ∀ s ∈ walk places (Cap.piece .round half) t.start t.heading 0 (Cap.piece .round half)
        t.pieces, s.dir ≠ Vec.zero := walk_dir places _ _ _ _ _ _
    have hn : ∀ s ∈ walk places (Cap.piece .round half) t.start t.heading 0 (Cap.piece .round half)
        t.pieces, s.dir.perp ≠ Vec.zero := fun s hs =>
      Vec.ne_zero_of_normSq (by rw [Vec.normSq_perp]; exact walk_normSq places _ _ _ _ _ _ s hs)
    have hs0 : s0 ∈ walk places (Cap.piece .round half) t.start t.heading 0 (Cap.piece .round half)
        t.pieces := List.mem_of_mem_head? h0
    have hsE : sE ∈ walk places (Cap.piece .round half) t.start t.heading 0 (Cap.piece .round half)
        t.pieces := List.mem_of_getLast? hE
    have firm : ∀ (d : Rat), t.Firm d → ∀ s ∈ walk places (Cap.piece .round half) t.start t.heading 0
        (Cap.piece .round half) t.pieces, s.Firm d := fun d hd =>
      walk_firm_all places _ d (round_piece_firm h d) _ _ _ _ _ (round_piece_firm h d) hd
    intro a ha
    simp only [outlineAnchors, edgeOf, tipFinish, tipStart, List.mem_append, List.mem_map,
      List.mem_reverse, List.mem_singleton] at ha
    rcases ha with ((⟨s, hs, rfl⟩ | rfl) | ⟨b, ⟨s, hs, rfl⟩, rfl⟩) | rfl
    · exact Station.smooth_anchor places (hss s hs) (firm _ hl s hs)
    · exact smooth_tip _ _ _ hk (hn sE hsE)
    · exact Anchor.smooth_flip (Station.smooth_anchor places (hss s hs) (firm _ hr s hs))
    · exact smooth_tip _ _ _ (by grind) (hn s0 hs0)
  · exact ⟨trivial, fun _ _ h0 _ => by cases h0⟩

/-- A closed loop through `n` anchors is `n` cubics. -/
theorem length_loop (l : List Anchor) : (Anchor.loop l).length = l.length := by
  have hp : ∀ (m : List Anchor), (Anchor.path m).length = m.length - 1 := by
    intro m
    induction m with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b rest =>
        show (Anchor.path (b :: rest)).length + 1 = _
        rw [ih]
        simp only [List.length_cons]
        omega
  cases l with
  | nil => rfl
  | cons a rest =>
    show (Anchor.path (a :: (rest ++ [a]))).length = _
    rw [hp]
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega

/-- A walk over `n` pieces has `2 n + 1` stations. -/
theorem length_walk (places : Nat) (last : Piece) : ∀ (at_ : Vec) (h run : Rat) (b : Piece)
    (ps : List Piece), (walk places last at_ h run b ps).length = 2 * ps.length + 1
  | _, _, _, _, [] => rfl
  | at_, h, run, b, q :: rest => by
    show (walk places last _ _ _ q.half rest).length + 2 = _
    rw [length_walk places last _ _ _ _ rest]
    simp only [List.length_cons]
    omega

/-- **The outline of a body of `n` pieces with round caps is `4 n + 4` cubics**, whatever its
lengths and turns, so a browser carries its path from one moment of a change to the next. -/
theorem length_outline (t : Tube) (half : Rat) (places : Nat) :
    (t.outline half .round .round places).length = 4 * t.pieces.length + 4 := by
  unfold outline outlineOf
  split
  · rw [length_loop]
    simp only [outlineAnchors, edgeOf, tipFinish, tipStart, List.length_append, List.length_map,
      List.length_reverse, List.length_singleton, length_walk]
    omega
  · next h =>
    exfalso
    obtain ⟨w, ws, hw⟩ := List.exists_cons_of_ne_nil
      (walk_ne_nil places (Cap.piece .round half) t.start t.heading 0 (Cap.piece .round half) t.pieces)
    rw [hw] at h
    exact h w (ws.getLast?.getD w) rfl (by rw [List.getLast?_cons])

end Tube

end Whatwg.Svg.Value
