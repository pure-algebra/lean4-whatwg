import Whatwg.Svg.Geometry.Tube

/-!
# Whatwg.Svg.Geometry.Tube.Laws

Owner: the laws of the tube of `Whatwg/Svg/Geometry/Tube.lean` (slice S23 of
`docs/SVG-PACKAGE-PLAN.md`; ruling SV-118).

- **The mix keeps the bend law** (`Piece.mix_bends`, `Tube.mix_bends`): every moment of a morph
  between two tubes that keep the law at the radius `r` keeps it, at every share from nothing to
  the whole. The law is four linear inequalities of a piece's length and turn, so its pieces form a
  convex cone, and a mix is a sum of the two pieces with weights that are not negative. The piece of
  no length keeps the law at every radius (`Piece.zero_bends`), so padding keeps it.
- **A mix starts and ends at its two tubes** (`Piece.mix_zero`, `Piece.mix_one`,
  `Tube.mix_zero`, `Tube.mix_one`), the shorter one padded with pieces of no length.
- **Reverse** (`Tube.reverse_reverse_pieces`, `Tube.reverse_bends`, `Tube.length_reverse`): a tube
  reversed twice has its pieces back, a reversed tube keeps the law, and it is as long.
- **Cut** (`Tube.length_cutPieces`, `Tube.cut_bends`): a part of a tube has as many pieces as the
  tube, and keeps its law, since the part of a piece is a mix of the piece of no length and the
  piece.
- **Drawing** (`Tube.stations_move`, `Tube.cubics_move`, `Tube.chained_cubics`,
  `Tube.kinkless_cubics`): a tube that starts at a moved point is drawn moved; its centre line is a
  chain; and where every piece is longer than nothing it has no kink. The last is a fact of each
  station alone (`Tube.Station.smooth_anchor`): a station's two handles lie along one direction of
  length one, and each is longer than nothing where its half piece is. The edges of a body are the
  same stations on a parallel (`Whatwg/Svg/Geometry/Tube/Body.lean`), so these laws are stated at
  every distance `d` from the centre line, the centre line at `0` (`Tube.Firm`).

What this module does not claim: that the cubics of a piece are within some distance of its arc;
that a reversed tube ends where the tube starts, which rests on the rounded directions.
-/

namespace Whatwg.Svg.Value

namespace Tube

/-! ## The bend law and the mix -/

/-- `Angle.pi` is above nothing. -/
theorem pi_pos : 0 < Angle.pi := by
  unfold Angle.pi
  grind

/-- **The piece of no length keeps the bend law** at every radius. -/
theorem Piece.zero_bends (r : Rat) : Piece.zero.Bends r := by
  have h := pi_pos
  simp only [Piece.Bends, Piece.zero]
  grind

/-- **Every moment of a mix of two pieces that keep the bend law keeps it**: the law's pieces
form a convex cone. -/
theorem Piece.mix_bends {r t : Rat} {p q : Piece} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hp : p.Bends r)
    (hq : q.Bends r) : (p.mix q t).Bends r := by
  obtain ⟨a1, a2, a3, a4⟩ := hp
  obtain ⟨b1, b2, b3, b4⟩ := hq
  have u : 0 ≤ 1 - t := by grind
  have c1 := Rat.mul_nonneg u (show 0 ≤ p.len + r * p.turn by grind)
  have c2 := Rat.mul_nonneg h0 (show 0 ≤ q.len + r * q.turn by grind)
  have c3 := Rat.mul_nonneg u (show 0 ≤ p.len - r * p.turn by grind)
  have c4 := Rat.mul_nonneg h0 (show 0 ≤ q.len - r * q.turn by grind)
  have c5 := Rat.mul_nonneg u (show 0 ≤ p.turn + Angle.pi by grind)
  have c6 := Rat.mul_nonneg h0 (show 0 ≤ q.turn + Angle.pi by grind)
  have c7 := Rat.mul_nonneg u (show 0 ≤ Angle.pi - p.turn by grind)
  have c8 := Rat.mul_nonneg h0 (show 0 ≤ Angle.pi - q.turn by grind)
  simp only [Piece.Bends, Piece.mix]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **A mix starts at its first piece.** -/
theorem Piece.mix_zero (p q : Piece) : p.mix q 0 = p := by
  cases p
  simp only [Piece.mix, Piece.mk.injEq]
  constructor <;> grind

/-- **A mix ends at its second piece.** -/
theorem Piece.mix_one (p q : Piece) : p.mix q 1 = q := by
  cases q
  simp only [Piece.mix, Piece.mk.injEq]
  constructor <;> grind

/-- A share held between nothing and the whole is no less than nothing. -/
theorem Piece.clampShare_nonneg (s : Rat) : 0 ≤ Piece.clampShare s := by
  simp only [Piece.clampShare]
  grind

/-- A share held between nothing and the whole is no more than the whole. -/
theorem Piece.clampShare_le_one (s : Rat) : Piece.clampShare s ≤ 1 := by
  simp only [Piece.clampShare]
  grind

/-- **A part of a piece keeps the bend law**: it is a mix of the piece of no length and the
piece. -/
theorem Piece.part_bends {r : Rat} {p : Piece} (s : Rat) (hp : p.Bends r) : (p.part s).Bends r :=
  Piece.mix_bends (Piece.clampShare_nonneg s) (Piece.clampShare_le_one s) (Piece.zero_bends r) hp

/-- **A piece run the other way keeps the bend law.** -/
theorem Piece.reverse_bends {r : Rat} {p : Piece} (hp : p.Bends r) : p.reverse.Bends r := by
  obtain ⟨a1, a2, a3, a4⟩ := hp
  simp only [Piece.Bends, Piece.reverse]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- A piece run the other way twice is the piece. -/
theorem Piece.reverse_reverse (p : Piece) : p.reverse.reverse = p := by
  cases p
  simp only [Piece.reverse, Rat.neg_neg]

/-- Padding keeps the bend law. -/
theorem pad_bends {r : Rat} {n : Nat} {ps : List Piece} (h : ∀ p ∈ ps, p.Bends r) :
    ∀ p ∈ pad n ps, p.Bends r := by
  intro p hp
  rcases List.mem_append.mp hp with h1 | h2
  · exact h p h1
  · rw [List.eq_of_mem_replicate h2]
    exact Piece.zero_bends r

/-- Pieces mixed one by one keep the bend law. -/
theorem zipWith_mix_bends {r t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∀ (ps qs : List Piece), (∀ p ∈ ps, p.Bends r) → (∀ q ∈ qs, q.Bends r) →
      ∀ x ∈ List.zipWith (fun p q => p.mix q t) ps qs, x.Bends r
  | [], _, _, _, x, hx => by
    rw [List.zipWith_nil_left] at hx
    cases hx
  | _ :: _, [], _, _, x, hx => by
    rw [List.zipWith_nil_right] at hx
    cases hx
  | p :: ps, q :: qs, hp, hq, x, hx => by
    rw [List.zipWith_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Piece.mix_bends h0 h1 (hp p List.mem_cons_self) (hq q List.mem_cons_self)
    · exact zipWith_mix_bends h0 h1 ps qs (fun y hy => hp y (List.mem_cons_of_mem _ hy))
        (fun y hy => hq y (List.mem_cons_of_mem _ hy)) x hx

/-- **Every moment of a mix of two tubes that keep the bend law keeps it.** -/
theorem mix_bends {r t : Rat} {a b : Tube} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ha : a.Bends r)
    (hb : b.Bends r) : (a.mix b t).Bends r :=
  zipWith_mix_bends h0 h1 _ _ (pad_bends ha) (pad_bends hb)

/-- The root of a tube keeps the bend law at every radius. -/
theorem root_bends (r : Rat) (t : Tube) : t.root.Bends r := by
  intro p hp
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
  exact Piece.zero_bends r

/-- Pieces mixed one by one with a function that keeps its first argument are the first list,
where the two lists are as long. -/
theorem zipWith_keeps_left {f : Piece → Piece → Piece} (hf : ∀ p q, f p q = p) :
    ∀ (ps qs : List Piece), ps.length = qs.length → List.zipWith f ps qs = ps
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | p :: ps, q :: qs, h => by
    rw [List.zipWith_cons_cons, hf, zipWith_keeps_left hf ps qs (Nat.succ.inj h)]

/-- Pieces mixed one by one with a function that keeps its second argument are the second list,
where the two lists are as long. -/
theorem zipWith_keeps_right {f : Piece → Piece → Piece} (hf : ∀ p q, f p q = q) :
    ∀ (ps qs : List Piece), ps.length = qs.length → List.zipWith f ps qs = qs
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | p :: ps, q :: qs, h => by
    rw [List.zipWith_cons_cons, hf, zipWith_keeps_right hf ps qs (Nat.succ.inj h)]

/-- A list padded to a length no less than its own has that length. -/
theorem length_pad {n : Nat} {ps : List Piece} (h : ps.length ≤ n) : (pad n ps).length = n := by
  simp only [pad, List.length_append, List.length_replicate]
  omega

/-- **A mix of two tubes starts at the first**, its pieces padded. -/
theorem mix_zero (a b : Tube) :
    a.mix b 0 = { a with pieces := pad (max a.pieces.length b.pieces.length) a.pieces } := by
  have hl : (pad (max a.pieces.length b.pieces.length) a.pieces).length =
      (pad (max a.pieces.length b.pieces.length) b.pieces).length := by
    rw [length_pad (Nat.le_max_left _ _), length_pad (Nat.le_max_right _ _)]
  simp only [mix, zipWith_keeps_left (fun p q => Piece.mix_zero p q) _ _ hl]
  congr 1
  · apply Vec.ext <;> simp only [Vec.lerp] <;> grind
  · grind
  · grind

/-- **A mix of two tubes ends at the second**, its pieces padded. -/
theorem mix_one (a b : Tube) :
    a.mix b 1 = { b with pieces := pad (max a.pieces.length b.pieces.length) b.pieces } := by
  have hl : (pad (max a.pieces.length b.pieces.length) a.pieces).length =
      (pad (max a.pieces.length b.pieces.length) b.pieces).length := by
    rw [length_pad (Nat.le_max_left _ _), length_pad (Nat.le_max_right _ _)]
  simp only [mix, zipWith_keeps_right (fun p q => Piece.mix_one p q) _ _ hl]
  congr 1
  · apply Vec.ext <;> simp only [Vec.lerp] <;> grind
  · grind
  · grind

/-! ## Reverse and cut -/

/-- **A tube reversed twice has its pieces back.** -/
theorem reverse_reverse_pieces (t : Tube) (places : Nat) :
    ((t.reverse places).reverse places).pieces = t.pieces := by
  simp only [reverse, List.map_reverse, List.reverse_reverse, List.map_map]
  conv => rhs; rw [← List.map_id t.pieces]
  exact List.map_congr_left fun p _ => Piece.reverse_reverse p

/-- **A reversed tube keeps the bend law.** -/
theorem reverse_bends {r : Rat} {t : Tube} (places : Nat) (h : t.Bends r) : (t.reverse places).Bends r := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact Piece.reverse_bends (h q (List.mem_reverse.mp hq))

/-- **A reversed tube is as long.** -/
theorem length_reverse (t : Tube) (places : Nat) : (t.reverse places).length = t.length := by
  simp only [length, reverse, List.map_map]
  have : (fun p : Piece => p.len) ∘ Piece.reverse = fun p => p.len := rfl
  rw [this, List.map_reverse, List.sum_reverse]

/-- **A part of a tube has as many pieces as the tube.** -/
theorem length_cutPieces (s0 s1 : Rat) : ∀ (c : Rat) (ps : List Piece),
    (cutPieces s0 s1 c ps).length = ps.length
  | _, [] => rfl
  | _, _ :: rest => congrArg Nat.succ (length_cutPieces s0 s1 _ rest)

/-- The parts of pieces that keep the bend law keep it. -/
theorem cutPieces_bends {r : Rat} (s0 s1 : Rat) : ∀ (c : Rat) (ps : List Piece),
    (∀ p ∈ ps, p.Bends r) → ∀ p ∈ cutPieces s0 s1 c ps, p.Bends r
  | _, [], _, _, hp => by cases hp
  | _, q :: rest, h, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Piece.part_bends _ (h q List.mem_cons_self)
    · exact cutPieces_bends s0 s1 _ rest (fun x hx => h x (List.mem_cons_of_mem _ hx)) p hp

/-- **A part of a tube keeps the bend law.** -/
theorem cut_bends {r : Rat} {t : Tube} (s0 s1 : Rat) (places : Nat) (h : t.Bends r) :
    (t.cut s0 s1 places).Bends r :=
  cutPieces_bends s0 s1 0 t.pieces h

/-! ## Drawing -/

/-- The middle of a piece drawn from a moved point is the middle, moved. -/
theorem Piece.middle_move (q : Piece) (at_ v : Vec) (h : Rat) (places : Nat) :
    q.middle (at_ + v) h places = q.middle at_ h places + v := by
  simp only [Piece.middle]
  exact Vec.add_right_comm _ _ _

/-- The end of a piece drawn from a moved point is the end, moved. -/
theorem Piece.finish_move (q : Piece) (at_ v : Vec) (h : Rat) (places : Nat) :
    q.finish (at_ + v) h places = q.finish at_ h places + v := by
  simp only [Piece.finish]
  rw [Piece.middle_move]
  exact Vec.add_right_comm _ _ _

/-- The stations of pieces drawn from a moved point are the stations, moved. -/
theorem walk_move (places : Nat) (last : Piece) (v : Vec) :
    ∀ (at_ : Vec) (h run : Rat) (b : Piece) (ps : List Piece),
      walk places last (at_ + v) h run b ps = (walk places last at_ h run b ps).map (Station.move v)
  | _, _, _, _, [] => rfl
  | at_, h, run, b, q :: rest => by
    simp only [walk, List.map_cons, Station.move]
    rw [Piece.middle_move, Piece.finish_move, walk_move places last v _ _ _ _ rest]

/-- **A tube that starts at a moved point has the stations, moved.** -/
theorem stations_move (t : Tube) (v : Vec) (places : Nat) :
    ({ t with start := t.start + v } : Tube).stations places = (t.stations places).map (Station.move v) :=
  walk_move places _ v _ _ _ _ _

/-- The anchor of a moved station is the anchor, moved. -/
theorem Station.anchor_move (v : Vec) (s : Station) (d : Rat) (places : Nat) :
    (s.move v).anchor d places = (s.anchor d places).move v := by
  simp only [Station.move, Station.anchor, Anchor.along, Anchor.move, Anchor.mk.injEq, and_true]
  exact Vec.add_right_comm _ _ _

/-- **A tube that starts at a moved point is drawn moved.** -/
theorem cubics_move (t : Tube) (v : Vec) (places : Nat) :
    ({ t with start := t.start + v } : Tube).cubics places = (t.cubics places).map (Cubic.move v) := by
  simp only [cubics]
  rw [stations_move, List.map_map, ← Anchor.path_move, List.map_map]
  congr 1
  exact List.map_congr_left fun s _ => Station.anchor_move v s 0 places

/-- **The centre line of a tube is a chain.** -/
theorem chained_cubics (t : Tube) (places : Nat) : Cubic.Chained (t.cubics places) = true :=
  Anchor.chained_path _

/-- **The parallel at the distance `d` is longer than nothing in every piece**: the premise of the
no-kink laws of a centre line (`d = 0`) and of an edge. -/
def Firm (d : Rat) (t : Tube) : Prop := ∀ p ∈ t.pieces, 0 < p.len - d * p.turn

/-- **A station is firm on the parallel at `d`**: the parallels of its two half pieces are longer
than nothing. -/
def Station.Firm (d : Rat) (s : Station) : Prop :=
  0 < s.behind.len - d * s.behind.turn ∧ 0 < s.ahead.len - d * s.ahead.turn

/-- The handle of a half piece whose parallel is longer than nothing is longer than nothing. -/
theorem Piece.handle_pos {h : Piece} {d : Rat} (places : Nat) (hp : 0 < h.len - d * h.turn) :
    0 < h.handle d places := by
  have ht := Angle.tanc_pos (h.turn / 4) places
  have h3 : 0 < (h.len - d * h.turn) / 3 := by grind
  exact Rat.mul_pos h3 ht

/-- **A firm station has a smooth anchor** on its parallel, where its direction is not nothing. -/
theorem Station.smooth_anchor {d : Rat} {s : Station} (places : Nat) (hd : s.dir ≠ Vec.zero)
    (h : s.Firm d) : (s.anchor d places).Smooth :=
  Anchor.smooth_along hd (Piece.handle_pos places h.1) (Piece.handle_pos places h.2)

/-- Half of a piece whose parallel is longer than nothing has such a parallel. -/
theorem Piece.half_firm {q : Piece} {d : Rat} (h : 0 < q.len - d * q.turn) :
    0 < q.half.len - d * q.half.turn := by
  simp only [Piece.half]
  grind

/-- The stations of pieces drawn on are never none. -/
theorem walk_ne_nil (places : Nat) (last : Piece) (at_ : Vec) (h run : Rat) (b : Piece)
    (ps : List Piece) : walk places last at_ h run b ps ≠ [] := by
  cases ps <;> simp only [walk, ne_eq, reduceCtorEq, not_false_eq_true]

/-- Every station of pieces drawn on has a direction of length one. -/
theorem walk_dir (places : Nat) (last : Piece) :
    ∀ (at_ : Vec) (h run : Rat) (b : Piece) (ps : List Piece),
      ∀ s ∈ walk places last at_ h run b ps, s.dir ≠ Vec.zero
  | _, h, _, _, [], s, hs => by
    rw [List.mem_singleton.mp hs]
    exact Angle.dir_ne_zero h places
  | at_, h, run, b, q :: rest, s, hs => by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact Angle.dir_ne_zero h places
    rcases List.mem_cons.mp hs with rfl | hs
    · exact Angle.dir_ne_zero _ places
    · exact walk_dir places last _ _ _ _ rest s hs

/-- Every station of pieces drawn on but the last is firm, where the half piece that arrives at
the first and every piece is. -/
theorem walk_firm (places : Nat) (last : Piece) (d : Rat) :
    ∀ (at_ : Vec) (h run : Rat) (b : Piece) (ps : List Piece),
      0 < b.len - d * b.turn → (∀ q ∈ ps, 0 < q.len - d * q.turn) →
        ∀ s ∈ (walk places last at_ h run b ps).dropLast, s.Firm d
  | _, _, _, _, [], _, _, s, hs => by
    simp only [walk, List.dropLast_singleton, List.not_mem_nil] at hs
  | at_, h, run, b, q :: rest, hb, hq, s, hs => by
    have hq0 := Piece.half_firm (hq q List.mem_cons_self)
    obtain ⟨w, ws, hw⟩ := List.exists_cons_of_ne_nil
      (walk_ne_nil places last (q.finish at_ h places) (h + q.turn) (run + q.len) q.half rest)
    simp only [walk] at hs
    rw [hw, List.dropLast_cons_cons, List.dropLast_cons_cons, ← hw] at hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨hb, hq0⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨hq0, hq0⟩
    · exact walk_firm places last d _ _ _ _ rest hq0 (fun x hx => hq x (List.mem_cons_of_mem _ hx)) s hs

/-- **Every station of pieces drawn on is firm**, where the half piece that arrives at the first,
every piece and the piece that leaves the last are. -/
theorem walk_firm_all (places : Nat) (last : Piece) (d : Rat) (hl : 0 < last.len - d * last.turn) :
    ∀ (at_ : Vec) (h run : Rat) (b : Piece) (ps : List Piece),
      0 < b.len - d * b.turn → (∀ q ∈ ps, 0 < q.len - d * q.turn) →
        ∀ s ∈ walk places last at_ h run b ps, s.Firm d
  | _, _, _, _, [], hb, _, s, hs => by
    rw [List.mem_singleton.mp hs]
    exact ⟨hb, hl⟩
  | at_, h, run, b, q :: rest, hb, hq, s, hs => by
    have hq0 := Piece.half_firm (hq q List.mem_cons_self)
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨hb, hq0⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨hq0, hq0⟩
    · exact walk_firm_all places last d hl _ _ _ _ rest hq0
        (fun x hx => hq x (List.mem_cons_of_mem _ hx)) s hs

/-- **Every station of a firm tube between its first and its last is firm.** -/
theorem stations_firm {d : Rat} {t : Tube} (places : Nat) (h : t.Firm d) :
    ∀ s ∈ (t.stations places).tail.dropLast, s.Firm d := by
  intro s hs
  simp only [stations] at hs
  cases hp : t.pieces with
  | nil =>
    rw [hp] at hs
    simp only [walk, List.tail_cons, List.dropLast_nil, List.not_mem_nil] at hs
  | cons q rest =>
    rw [hp] at hs
    have hq0 := Piece.half_firm (h q (by rw [hp]; exact List.mem_cons_self))
    obtain ⟨w, ws, hw⟩ := List.exists_cons_of_ne_nil
      (walk_ne_nil places Piece.zero (q.finish t.start t.heading places) (t.heading + q.turn) (0 + q.len)
        q.half rest)
    simp only [walk, List.tail_cons] at hs
    rw [hw, List.dropLast_cons_cons, ← hw] at hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨hq0, hq0⟩
    · exact walk_firm places Piece.zero d _ _ _ _ rest hq0
        (fun x hx => h x (by rw [hp]; exact List.mem_cons_of_mem _ hx)) s hs

/-- **The anchors of a firm tube's parallel between its first and its last are smooth.** -/
theorem smooth_anchors {d : Rat} {t : Tube} (places : Nat) (h : t.Firm d) :
    ∀ a ∈ ((t.stations places).map fun s => s.anchor d places).tail.dropLast, a.Smooth := by
  intro a ha
  rw [← List.map_tail, ← List.map_dropLast] at ha
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
  have hd : s.dir ≠ Vec.zero :=
    walk_dir places _ _ _ _ _ _ s (List.mem_of_mem_tail (List.dropLast_subset _ hs))
  exact Station.smooth_anchor places hd (stations_firm places h s hs)

/-- **A tube whose pieces are longer than nothing draws its centre line with no kink.** -/
theorem kinkless_cubics {t : Tube} (places : Nat) (h : ∀ p ∈ t.pieces, 0 < p.len) :
    Cubic.Kinkless (t.cubics places) := by
  have hf : t.Firm 0 := fun p hp => by
    have := h p hp
    grind
  exact Anchor.kinkless_path _ (smooth_anchors places hf)

/-! ## The frame at a length -/

/-- **At the length nothing, the frame is the start and its heading.** -/
theorem frameAt_zero (t : Tube) (places : Nat) : t.frameAt 0 places = (t.start, t.heading) := by
  cases h : t.pieces with
  | nil => simp only [frameAt, h, frameFrom]
  | cons q rest => simp only [frameAt, h, frameFrom, Rat.le_refl, ↓reduceIte]

end Tube

end Whatwg.Svg.Value
