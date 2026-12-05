module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Abreu, Javier Bracho, "Harmonic
   curves and the beauty of Projective Geometry", arXiv:2410.16667 (v1),
   https://arxiv.org/abs/2410.16667. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16667.KleinsTriangle

/-!
# Harmonic Curves, Tangent Bundles, and the HC-Construction

Formalizes the dual harmonic fourth, harmonic curves, harmonic bundles, vertex tangents, tangent
bundles, and the HC-construction (`Eq. 1`) from Section 2 (`line 138`) and Section 3 (`lines
171–196`) of Abreu and Bracho (`arXiv:2410.16667v1`,
`HarmonicCurves.tex`), proved under standard Lean axioms (the
Duality Lemma `Lemma_Dualidad`, A-construction `Eq. 2`, and projection invariance follow in
`HarmonicCurveDuality.lean`):

- `harmonicPencil_unique`, `isHarmonicPencil_swap_first_pair`, `isHarmonicPencil_swap_second_pair`,
  `isHarmonicPencil_swap_pairs`, `harmonicFourthLine`: dual harmonic fourth and pencil symmetries.
- `harmonicCurve`, `harmonicBundle`, `Quadrangle.tangentA`, `Quadrangle.tangentC`,
  `Quadrangle.tangentB`, `Quadrangle.tangentD`, `Quadrangle.tangentQuadrilateral`,
  `tangentBundle`: harmonic curve of a quadrangle, harmonic bundle of a quadrilateral, vertex
  tangents, and the tangent quadrilateral.
- `hcPoint`, `hcPointEquiv`, `eq_vA_of_mem_harmonicCurve_mem_tangentA`..`tangentD`:
  HC-construction (`Eq. 1`) parametrizing `harmonicCurve π Q` by `Q.diagAB`, together with
  vertex-tangent incidence uniqueness.

## Main declarations

- `Papers.«arxiv-2410.16667».harmonicFourthLine`, `harmonicPencil_unique`
- `Papers.«arxiv-2410.16667».harmonicCurve`, `harmonicBundle`, `tangentBundle`
- `Papers.«arxiv-2410.16667».hcPoint`, `hcPointEquiv`
- `Papers.«arxiv-2410.16667».eq_vA_of_mem_harmonicCurve_mem_tangentA`

## Source correspondence

- Section 2, line 138 (`HarmonicCurves.tex`):
  `harmonicPencil_unique`, `isHarmonicPencil_swap_first_pair`,
  `isHarmonicPencil_swap_second_pair`, `isHarmonicPencil_swap_pairs`, `harmonicFourthLine`.
- Section 3, lines 173–196 (`HarmonicCurves.tex`):
  `harmonicCurve`, `harmonicBundle`, `Quadrangle.tangentA`..`tangentD`,
  `Quadrangle.tangentQuadrilateral`, `tangentBundle`, `hcPoint`, `hcPointEquiv`.
- Vertex-tangent incidence uniqueness (part of `Lemma_Dualidad` / `teo:Polaridad2D` (i)):
  `eq_vA_of_mem_harmonicCurve_mem_tangentA`..`eq_vD_of_mem_harmonicCurve_mem_tangentD`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_16667

section DualHarmonicFourth

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

lemma exists_lineInPlane_not_mem (π : Plane P L) (O : P) :
    ∃ l : L, LineInPlane l π ∧ O ∉ l := by
  obtain ⟨m, p, hp, hπ⟩ := π.isPlane
  have hmπ : LineInPlane m π := fun x hx ↦ by
    rw [mem_plane_iff, hπ]; exact mem_planeCarrier_of_mem p hx
  by_cases hOm : O ∈ m
  · have hpπ : p ∈ π := by rw [mem_plane_iff, hπ]; exact mem_planeCarrier_self hp
    obtain ⟨q, hqm, hqO⟩ := exists_point_on_line_ne (P := P) m O
    have hqp : q ≠ p := fun h ↦ hp (h ▸ hqm)
    refine ⟨join (L := L) hqp, Plane.join_mem (hmπ q hqm) hpπ hqp, fun hOl ↦ ?_⟩
    have hm_eq : m = join (L := L) hqp :=
      line_eq_of_two_mem hqO hqm hOm (mem_join_left hqp) hOl
    exact hp (hm_eq ▸ mem_join_right hqp)
  · exact ⟨m, hmπ, hOm⟩

lemma meet_cutting_line_ne {a b l : L} {O : P}
    (hOa : O ∈ a) (hOb : O ∈ b) (hab : a ≠ b) (hOl : O ∉ l)
    (hla : l ≠ a) (hma : LinesMeet (P := P) l a)
    (hlb : l ≠ b) (hmb : LinesMeet (P := P) l b) :
    meetPoint hla hma ≠ meetPoint hlb hmb := by
  intro h
  have hOA : O ≠ meetPoint hla hma := fun hO ↦ hOl (hO ▸ meetPoint_mem_left hla hma)
  exact hab (line_eq_of_two_mem hOA hOa (meetPoint_mem_right hla hma)
    hOb (h ▸ meetPoint_mem_right hlb hmb))

/-- Uniqueness of the harmonic fourth line in a harmonic pencil
(`HarmonicCurves.tex`, Section 2, line 138). -/
theorem harmonicPencil_unique [NonFano P L] {π : Plane P L} {a c b d₁ d₂ : L}
    (h₁ : IsHarmonicPencil π a c b d₁) (h₂ : IsHarmonicPencil π a c b d₂) :
    d₁ = d₂ := by
  have ⟨_, _, _, hd₁π, hab, ⟨O, hOa, hOc, hOb, hOd₁⟩, _⟩ := h₁
  have ⟨_, _, _, _, _, ⟨O₂, hO₂a, _, hO₂b, hO₂d₂⟩, _⟩ := h₂
  have hO₂_eq : O₂ = O :=
    Configuration.PartialLinear.eq_of_ne_line hab hO₂a hOa hO₂b hOb
  have hOd₂ : O ∈ d₂ := hO₂_eq ▸ hO₂d₂
  obtain ⟨l, hlπ, hOl⟩ := exists_lineInPlane_not_mem π O
  have hcut₁ := cut_harmonicPencil h₁ hlπ hOa hOc hOb hOd₁ hOl
  have hcut₂ := cut_harmonicPencil h₂ hlπ hOa hOc hOb hOd₂ hOl
  have hD_eq := harmonicSet_unique hcut₁ hcut₂
  have hOD₁ : O ≠ meetPoint (fun h : l = d₁ ↦ hOl (by rw [h]; exact hOd₁))
      (Plane.lines_meet hlπ hd₁π) := fun h ↦ hOl (h ▸ meetPoint_mem_left _ _)
  exact line_eq_of_two_mem hOD₁ hOd₁ (meetPoint_mem_right _ _)
    hOd₂ (hD_eq ▸ meetPoint_mem_right _ _)

private lemma project_harmonicSet_to_pencil [NonFano P L] {π : Plane P L} {a c b d l : L}
    {O A C B D : P} (hlπ : LineInPlane l π) (hOl : O ∉ l) (hOπ : O ∈ π)
    (hOa : O ∈ a) (hOc : O ∈ c) (hOb : O ∈ b) (hOd : O ∈ d)
    (hAl : A ∈ l) (hBl : B ∈ l) (hAa : A ∈ a) (hCc : C ∈ c) (hBb : B ∈ b) (hDd : D ∈ d)
    (hharm : IsHarmonicSet (L := L) A C B D) :
    IsHarmonicPencil π a c b d := by
  have hl_eq : l = join (L := L) hharm.ne := (join_eq_of_mem hharm.ne hAl hBl).symm
  have hproj := project_harmonicSet hharm hharm.ne (hl_eq ▸ hlπ) hOπ (hl_eq ▸ hOl)
  have ha_eq : join (L := L) (fun h1 : O = A ↦ (hl_eq ▸ hOl) (by rw [h1]; exact mem_join_left _)) =
      a := join_eq_of_mem _ hOa hAa
  have hc_eq : join (L := L) (fun h1 : O = C ↦ (hl_eq ▸ hOl) (by rw [h1]; exact hharm.mem_join.1)) =
      c := join_eq_of_mem _ hOc hCc
  have hb_eq : join (L := L) (fun h1 : O = B ↦ (hl_eq ▸ hOl) (by rw [h1]; exact mem_join_right _)) =
      b := join_eq_of_mem _ hOb hBb
  have hd_eq : join (L := L) (fun h1 : O = D ↦ (hl_eq ▸ hOl) (by rw [h1]; exact hharm.mem_join.2)) =
      d := join_eq_of_mem _ hOd hDd
  rwa [ha_eq, hc_eq, hb_eq, hd_eq] at hproj

private lemma isHarmonicPencil_swap_first_pair_aux [NonFano P L] {π : Plane P L} {a c b d : L}
    (h : IsHarmonicPencil π a c b d) : IsHarmonicPencil π b c a d := by
  have ⟨haπ, _, _, _, _, ⟨O, hOa, hOc, hOb, hOd⟩, _⟩ := h
  obtain ⟨l, hlπ, hOl⟩ := exists_lineInPlane_not_mem π O
  exact project_harmonicSet_to_pencil hlπ hOl (haπ O hOa) hOb hOc hOa hOd
    (meetPoint_mem_left _ _) (meetPoint_mem_left _ _) (meetPoint_mem_right _ _)
    (meetPoint_mem_right _ _) (meetPoint_mem_right _ _) (meetPoint_mem_right _ _)
    (isHarmonicSet_swap_first_pair.mp (cut_harmonicPencil h hlπ hOa hOc hOb hOd hOl))

/-- Swapping the first pair `(a, b)` preserves `IsHarmonicPencil π a c b d`. -/
theorem isHarmonicPencil_swap_first_pair [NonFano P L] {π : Plane P L} {a c b d : L} :
    IsHarmonicPencil π a c b d ↔ IsHarmonicPencil π b c a d :=
  ⟨isHarmonicPencil_swap_first_pair_aux, isHarmonicPencil_swap_first_pair_aux⟩

private lemma isHarmonicPencil_swap_second_pair_aux [NonFano P L] {π : Plane P L} {a c b d : L}
    (h : IsHarmonicPencil π a c b d) : IsHarmonicPencil π a d b c := by
  have ⟨haπ, _, _, _, _, ⟨O, hOa, hOc, hOb, hOd⟩, _⟩ := h
  obtain ⟨l, hlπ, hOl⟩ := exists_lineInPlane_not_mem π O
  exact project_harmonicSet_to_pencil hlπ hOl (haπ O hOa) hOa hOd hOb hOc
    (meetPoint_mem_left _ _) (meetPoint_mem_left _ _) (meetPoint_mem_right _ _)
    (meetPoint_mem_right _ _) (meetPoint_mem_right _ _) (meetPoint_mem_right _ _)
    (isHarmonicSet_swap_second_pair.mp (cut_harmonicPencil h hlπ hOa hOc hOb hOd hOl))

/-- Swapping the second pair `(c, d)` preserves `IsHarmonicPencil π a c b d`. -/
theorem isHarmonicPencil_swap_second_pair [NonFano P L] {π : Plane P L} {a c b d : L} :
    IsHarmonicPencil π a c b d ↔ IsHarmonicPencil π a d b c :=
  ⟨isHarmonicPencil_swap_second_pair_aux, isHarmonicPencil_swap_second_pair_aux⟩

private lemma isHarmonicPencil_swap_pairs_aux [NonFano P L] {π : Plane P L} {a c b d : L}
    (hca : c ≠ a) (hcb : c ≠ b) (h : IsHarmonicPencil π a c b d) :
    IsHarmonicPencil π c a d b := by
  have ⟨haπ, _, _, _, _, ⟨O, hOa, hOc, hOb, hOd⟩, _⟩ := h
  obtain ⟨l, hlπ, hOl⟩ := exists_lineInPlane_not_mem π O
  have hcut := cut_harmonicPencil h hlπ hOa hOc hOb hOd hOl
  exact project_harmonicSet_to_pencil hlπ hOl (haπ O hOa) hOc hOa hOd hOb
    (meetPoint_mem_left _ _) (meetPoint_mem_left _ _) (meetPoint_mem_right _ _)
    (meetPoint_mem_right _ _) (meetPoint_mem_right _ _) (meetPoint_mem_right _ _)
    ((isHarmonicSet_swap_pairs hcut.ne (meet_cutting_line_ne hOc hOa hca hOl _ _ _ _)
      (meet_cutting_line_ne hOc hOb hcb hOl _ _ _ _)).mp hcut)

/-- Swapping the two pairs in a harmonic pencil (`HarmonicCurves.tex`, Section 2, line 138). -/
theorem isHarmonicPencil_swap_pairs [NonFano P L] {π : Plane P L} {a c b d : L}
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    IsHarmonicPencil π a c b d ↔ IsHarmonicPencil π c a d b := by
  refine ⟨isHarmonicPencil_swap_pairs_aux hca hcb, fun h2 ↦ ?_⟩
  have hda : d ≠ a := by
    rintro rfl
    obtain ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨_, h2'⟩ | ⟨_, h3, _⟩⟩ := h2
    exacts [hca h1.symm, hab h2'.symm, h3 rfl]
  have hdb : d ≠ b := by
    rintro rfl
    obtain ⟨_, _, _, _, _, _, ⟨_, hbc⟩ | ⟨hab', _⟩ | ⟨_, _, _, hbb, _⟩⟩ := h2
    exacts [hcb hbc.symm, hab hab', hbb rfl]
  exact isHarmonicPencil_swap_pairs_aux hca.symm hda.symm h2

/-- **Harmonic fourth line** (`HarmonicCurves.tex`, Section 2, line 138): given three concurrent
lines `a, c, b` in `π` with `a ≠ b`, constructs the fourth line through their common center `O`
by cutting with a line in `π` not through `O`, taking `harmonicFourth`, and joining with `O`. -/
noncomputable def harmonicFourthLine {π : Plane P L} {a c b : L}
    (haπ : LineInPlane a π) (hcπ : LineInPlane c π) (hbπ : LineInPlane b π)
    (hab : a ≠ b) (hconc : ∃ O : P, O ∈ a ∧ O ∈ c ∧ O ∈ b) : L :=
  let O := meetPoint hab (Plane.lines_meet haπ hbπ)
  have hOa : O ∈ a := meetPoint_mem_left _ _; have hOb : O ∈ b := meetPoint_mem_right _ _
  have hOc : O ∈ c := Configuration.PartialLinear.eq_of_ne_line hab hOa hconc.choose_spec.1
    hOb hconc.choose_spec.2.2 ▸ hconc.choose_spec.2.1
  let hl_ex := exists_lineInPlane_not_mem π O
  let l := hl_ex.choose
  have hlπ : LineInPlane l π := hl_ex.choose_spec.1
  have hOl : O ∉ l := hl_ex.choose_spec.2
  let A := meetPoint (fun h : l = a ↦ hOl (by rw [h]; exact hOa)) (Plane.lines_meet hlπ haπ)
  let C := meetPoint (fun h : l = c ↦ hOl (by rw [h]; exact hOc)) (Plane.lines_meet hlπ hcπ)
  let B := meetPoint (fun h : l = b ↦ hOl (by rw [h]; exact hOb)) (Plane.lines_meet hlπ hbπ)
  have hAB : A ≠ B := meet_cutting_line_ne hOa hOb hab hOl _ _ _ _
  have hC_join : C ∈ join (L := L) hAB :=
    mem_join_of_mem hAB (meetPoint_mem_left _ _) (meetPoint_mem_left _ _) (meetPoint_mem_left _ _)
  let D := harmonicFourth hAB hC_join
  have hOD : O ≠ D := fun h ↦ hOl (by
    rw [h, ← join_eq_of_mem hAB (meetPoint_mem_left _ _) (meetPoint_mem_left _ _)]
    exact harmonicFourth_mem_join hAB hC_join)
  join (L := L) hOD

lemma harmonicFourthLine_def {π : Plane P L} {a c b : L}
    (haπ : LineInPlane a π) (hcπ : LineInPlane c π) (hbπ : LineInPlane b π)
    (hab : a ≠ b) (hconc : ∃ O : P, O ∈ a ∧ O ∈ c ∧ O ∈ b) :
    harmonicFourthLine haπ hcπ hbπ hab hconc =
      let O := meetPoint hab (Plane.lines_meet haπ hbπ)
      have hOa : O ∈ a := meetPoint_mem_left _ _; have hOb : O ∈ b := meetPoint_mem_right _ _
      have hOc : O ∈ c := Configuration.PartialLinear.eq_of_ne_line hab hOa hconc.choose_spec.1
        hOb hconc.choose_spec.2.2 ▸ hconc.choose_spec.2.1
      let hl_ex := exists_lineInPlane_not_mem π O
      let l := hl_ex.choose
      have hlπ : LineInPlane l π := hl_ex.choose_spec.1
      have hOl : O ∉ l := hl_ex.choose_spec.2
      let A := meetPoint (fun h : l = a ↦ hOl (by rw [h]; exact hOa)) (Plane.lines_meet hlπ haπ)
      let C := meetPoint (fun h : l = c ↦ hOl (by rw [h]; exact hOc)) (Plane.lines_meet hlπ hcπ)
      let B := meetPoint (fun h : l = b ↦ hOl (by rw [h]; exact hOb)) (Plane.lines_meet hlπ hbπ)
      have hAB : A ≠ B := meet_cutting_line_ne hOa hOb hab hOl _ _ _ _
      have hC_join : C ∈ join (L := L) hAB := mem_join_of_mem hAB
        (meetPoint_mem_left _ _) (meetPoint_mem_left _ _) (meetPoint_mem_left _ _)
      let D := harmonicFourth hAB hC_join
      have hOD : O ≠ D := fun h ↦ hOl (by
        rw [h, ← join_eq_of_mem hAB (meetPoint_mem_left _ _) (meetPoint_mem_left _ _)]
        exact harmonicFourth_mem_join hAB hC_join)
      join (L := L) hOD := by
  unfold harmonicFourthLine; rfl

@[simp] lemma harmonicFourthLine_left {π : Plane P L} {a b : L}
    (haπ : LineInPlane a π) (hbπ : LineInPlane b π) (hab : a ≠ b)
    (hconc : ∃ O : P, O ∈ a ∧ O ∈ a ∧ O ∈ b) :
    harmonicFourthLine haπ haπ hbπ hab hconc = a := by
  unfold harmonicFourthLine; refine join_eq_of_mem _ (meetPoint_mem_left _ _) ?_
  rw [harmonicFourth_eq_of_isHarmonicSet _ _ (isHarmonicSet_left (meet_cutting_line_ne
    (meetPoint_mem_left _ _) (meetPoint_mem_right _ _) hab
    (exists_lineInPlane_not_mem π _).choose_spec.2 _ _ _ _))]
  exact meetPoint_mem_right _ _

@[simp] lemma harmonicFourthLine_right {π : Plane P L} {a b : L}
    (haπ : LineInPlane a π) (hbπ : LineInPlane b π) (hab : a ≠ b)
    (hconc : ∃ O : P, O ∈ a ∧ O ∈ b ∧ O ∈ b) :
    harmonicFourthLine haπ hbπ hbπ hab hconc = b := by
  unfold harmonicFourthLine; refine join_eq_of_mem _ (meetPoint_mem_right _ _) ?_
  rw [harmonicFourth_eq_of_isHarmonicSet _ _ (isHarmonicSet_right (meet_cutting_line_ne
    (meetPoint_mem_left _ _) (meetPoint_mem_right _ _) hab
    (exists_lineInPlane_not_mem π _).choose_spec.2 _ _ _ _))]
  exact meetPoint_mem_right _ _

lemma harmonicFourthLine_in_plane {π : Plane P L} {a c b : L}
    (haπ : LineInPlane a π) (hcπ : LineInPlane c π) (hbπ : LineInPlane b π)
    (hab : a ≠ b) (hconc : ∃ O : P, O ∈ a ∧ O ∈ c ∧ O ∈ b) :
    LineInPlane (harmonicFourthLine haπ hcπ hbπ hab hconc) π := by
  unfold harmonicFourthLine
  let O := meetPoint hab (Plane.lines_meet haπ hbπ)
  have hOa : O ∈ a := meetPoint_mem_left _ _; have hOb : O ∈ b := meetPoint_mem_right _ _
  have hOc : O ∈ c := Configuration.PartialLinear.eq_of_ne_line hab hOa hconc.choose_spec.1 hOb
    hconc.choose_spec.2.2 ▸ hconc.choose_spec.2.1
  let hl_ex := exists_lineInPlane_not_mem π O
  let l := hl_ex.choose; have hlπ : LineInPlane l π := hl_ex.choose_spec.1
  have hOl : O ∉ l := hl_ex.choose_spec.2
  have hAB := meet_cutting_line_ne hOa hOb hab hOl
    (fun h : l = a ↦ hOl (by rw [h]; exact hOa)) (Plane.lines_meet hlπ haπ)
    (fun h : l = b ↦ hOl (by rw [h]; exact hOb)) (Plane.lines_meet hlπ hbπ)
  have hC_join : meetPoint (fun h : l = c ↦ hOl (by rw [h]; exact hOc))
      (Plane.lines_meet hlπ hcπ) ∈ join (L := L) hAB :=
    mem_join_of_mem hAB (meetPoint_mem_left _ _) (meetPoint_mem_left _ _) (meetPoint_mem_left _ _)
  have hl_eq : join (L := L) hAB = l :=
    join_eq_of_mem hAB (meetPoint_mem_left _ _) (meetPoint_mem_left _ _)
  exact Plane.join_mem (haπ O hOa) (hlπ _ (hl_eq ▸ harmonicFourth_mem_join hAB hC_join)) _

lemma mem_harmonicFourthLine_center {π : Plane P L} {a c b : L}
    (haπ : LineInPlane a π) (hcπ : LineInPlane c π) (hbπ : LineInPlane b π)
    (hab : a ≠ b) (hconc : ∃ O : P, O ∈ a ∧ O ∈ c ∧ O ∈ b)
    {O : P} (hOa : O ∈ a) (hOb : O ∈ b) :
    O ∈ harmonicFourthLine haπ hcπ hbπ hab hconc := by
  unfold harmonicFourthLine
  rw [(eq_meetPoint_iff hab _).mpr ⟨hOa, hOb⟩]; exact mem_join_left _

lemma isHarmonicPencil_harmonicFourthLine [NonFano P L] {π : Plane P L} {a c b : L}
    (haπ : LineInPlane a π) (hcπ : LineInPlane c π) (hbπ : LineInPlane b π)
    (hab : a ≠ b) (hconc : ∃ O : P, O ∈ a ∧ O ∈ c ∧ O ∈ b) :
    IsHarmonicPencil π a c b (harmonicFourthLine haπ hcπ hbπ hab hconc) := by
  let O := meetPoint hab (Plane.lines_meet haπ hbπ)
  have hOa : O ∈ a := meetPoint_mem_left _ _; have hOb : O ∈ b := meetPoint_mem_right _ _
  have hOc : O ∈ c := Configuration.PartialLinear.eq_of_ne_line hab hOa hconc.choose_spec.1 hOb
    hconc.choose_spec.2.2 ▸ hconc.choose_spec.2.1
  let hl_ex := exists_lineInPlane_not_mem π O
  let l := hl_ex.choose; have hlπ : LineInPlane l π := hl_ex.choose_spec.1
  have hOl : O ∉ l := hl_ex.choose_spec.2
  have hAB := meet_cutting_line_ne hOa hOb hab hOl
    (fun h : l = a ↦ hOl (by rw [h]; exact hOa)) (Plane.lines_meet hlπ haπ)
    (fun h : l = b ↦ hOl (by rw [h]; exact hOb)) (Plane.lines_meet hlπ hbπ)
  have hC_join : meetPoint (fun h : l = c ↦ hOl (by rw [h]; exact hOc))
      (Plane.lines_meet hlπ hcπ) ∈ join (L := L) hAB :=
    mem_join_of_mem hAB (meetPoint_mem_left _ _) (meetPoint_mem_left _ _) (meetPoint_mem_left _ _)
  exact project_harmonicSet_to_pencil hlπ hOl (haπ O hOa) hOa hOc hOb
    (mem_harmonicFourthLine_center haπ hcπ hbπ hab hconc hOa hOb)
    (meetPoint_mem_left _ _) (meetPoint_mem_left _ _) (meetPoint_mem_right _ _)
    (meetPoint_mem_right _ _) (meetPoint_mem_right _ _) (mem_join_right _)
    (isHarmonicSet_harmonicFourth hAB hC_join)

lemma eq_harmonicFourthLine_iff [NonFano P L] {π : Plane P L} {a c b d : L}
    (haπ : LineInPlane a π) (hcπ : LineInPlane c π) (hbπ : LineInPlane b π)
    (hab : a ≠ b) (hconc : ∃ O : P, O ∈ a ∧ O ∈ c ∧ O ∈ b) :
    d = harmonicFourthLine haπ hcπ hbπ hab hconc ↔ IsHarmonicPencil π a c b d :=
  ⟨fun h ↦ h ▸ isHarmonicPencil_harmonicFourthLine haπ hcπ hbπ hab hconc,
    fun h ↦ harmonicPencil_unique h (isHarmonicPencil_harmonicFourthLine haπ hcπ hbπ hab hconc)⟩

lemma harmonicFourthLine_ne_left [NonFano P L] {π : Plane P L} {a c b : L}
    (haπ : LineInPlane a π) (hcπ : LineInPlane c π) (hbπ : LineInPlane b π)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hconc : ∃ O : P, O ∈ a ∧ O ∈ c ∧ O ∈ b) :
    harmonicFourthLine haπ hcπ hbπ hab hconc ≠ a := by
  rcases (isHarmonicPencil_harmonicFourthLine haπ hcπ hbπ hab hconc).2.2.2.2.2.2 with
    ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, _, hda, _, _⟩
  exacts [absurd h1 hca, absurd h2 hcb, hda]

lemma harmonicFourthLine_ne_right [NonFano P L] {π : Plane P L} {a c b : L}
    (haπ : LineInPlane a π) (hcπ : LineInPlane c π) (hbπ : LineInPlane b π)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hconc : ∃ O : P, O ∈ a ∧ O ∈ c ∧ O ∈ b) :
    harmonicFourthLine haπ hcπ hbπ hab hconc ≠ b := by
  rcases (isHarmonicPencil_harmonicFourthLine haπ hcπ hbπ hab hconc).2.2.2.2.2.2 with
    ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, _, _, hdb, _⟩
  exacts [absurd h1 hca, absurd h2 hcb, hdb]

lemma harmonicFourthLine_ne_mid [NonFano P L] {π : Plane P L} {a c b : L}
    (haπ : LineInPlane a π) (hcπ : LineInPlane c π) (hbπ : LineInPlane b π)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hconc : ∃ O : P, O ∈ a ∧ O ∈ c ∧ O ∈ b) :
    harmonicFourthLine haπ hcπ hbπ hab hconc ≠ c := by
  intro h
  have hp := isHarmonicPencil_harmonicFourthLine haπ hcπ hbπ hab hconc
  obtain ⟨O, hOa, hOc, hOb, hOd⟩ := hp.2.2.2.2.2.1
  obtain ⟨l, hlπ, hOl⟩ := exists_lineInPlane_not_mem π O
  have hDC : meetPoint (fun h1 : l = harmonicFourthLine haπ hcπ hbπ hab hconc ↦
        hOl (by rw [h1]; exact hOd))
      (Plane.lines_meet hlπ (harmonicFourthLine_in_plane haπ hcπ hbπ hab hconc)) =
      meetPoint (fun h1 : l = c ↦ hOl (by rw [h1]; exact hOc)) (Plane.lines_meet hlπ hcπ) :=
    meetPoint_eq_of_mem _ _ (meetPoint_mem_left _ _) (by rw [h]; exact meetPoint_mem_right _ _)
  exact (cut_harmonicPencil hp hlπ hOa hOc hOb hOd hOl).ne_of_ne_endpoints
    (meet_cutting_line_ne hOc hOa hca hOl _ _ _ _)
    (meet_cutting_line_ne hOc hOb hcb hOl _ _ _ _) hDC

end DualHarmonicFourth

section HarmonicCurveAndBundle

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

/-- **Harmonic curve** $\mathcal{C}_{\mathcal{Q}}$ of a quadrangle `Q` in `π`
(`HarmonicCurves.tex`, Section 3, line 173): the locus of points `Z ∈ π` that are either vertices
of `Q` or centers of a harmonic pencil transversal to `(Q.vA, Q.vC, Q.vB, Q.vD)`. -/
def harmonicCurve (π : Plane P L) (Q : Quadrangle π) : Set P :=
  {Z : P | Z ∈ π ∧ (Z = Q.vA ∨ Z = Q.vC ∨ Z = Q.vB ∨ Z = Q.vD ∨
    ∀ (hZA : Z ≠ Q.vA) (hZC : Z ≠ Q.vC) (hZB : Z ≠ Q.vB) (hZD : Z ≠ Q.vD),
      IsHarmonicPencil π (join (L := L) hZA) (join (L := L) hZC)
        (join (L := L) hZB) (join (L := L) hZD))}

lemma harmonicCurve_def (π : Plane P L) (Q : Quadrangle π) :
    harmonicCurve π Q =
      {Z : P | Z ∈ π ∧ (Z = Q.vA ∨ Z = Q.vC ∨ Z = Q.vB ∨ Z = Q.vD ∨
        ∀ (hZA : Z ≠ Q.vA) (hZC : Z ≠ Q.vC) (hZB : Z ≠ Q.vB) (hZD : Z ≠ Q.vD),
          IsHarmonicPencil π (join (L := L) hZA) (join (L := L) hZC)
            (join (L := L) hZB) (join (L := L) hZD))} := by
  unfold harmonicCurve; rfl

@[simp] lemma mem_harmonicCurve_iff {π : Plane P L} {Q : Quadrangle π} {Z : P} :
    Z ∈ harmonicCurve π Q ↔
      Z ∈ π ∧ (Z = Q.vA ∨ Z = Q.vC ∨ Z = Q.vB ∨ Z = Q.vD ∨
        ∀ (hZA : Z ≠ Q.vA) (hZC : Z ≠ Q.vC) (hZB : Z ≠ Q.vB) (hZD : Z ≠ Q.vD),
          IsHarmonicPencil π (join (L := L) hZA) (join (L := L) hZC)
            (join (L := L) hZB) (join (L := L) hZD)) := by
  unfold harmonicCurve; rfl

lemma vA_mem_harmonicCurve {π : Plane P L} (Q : Quadrangle π) : Q.vA ∈ harmonicCurve π Q :=
  (mem_harmonicCurve_iff).mpr ⟨Q.vA_mem, Or.inl rfl⟩

lemma vC_mem_harmonicCurve {π : Plane P L} (Q : Quadrangle π) : Q.vC ∈ harmonicCurve π Q :=
  (mem_harmonicCurve_iff).mpr ⟨Q.vC_mem, Or.inr (Or.inl rfl)⟩

lemma vB_mem_harmonicCurve {π : Plane P L} (Q : Quadrangle π) : Q.vB ∈ harmonicCurve π Q :=
  (mem_harmonicCurve_iff).mpr ⟨Q.vB_mem, Or.inr (Or.inr (Or.inl rfl))⟩

lemma vD_mem_harmonicCurve {π : Plane P L} (Q : Quadrangle π) : Q.vD ∈ harmonicCurve π Q :=
  (mem_harmonicCurve_iff).mpr ⟨Q.vD_mem, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩

lemma harmonicCurve_subset_plane {π : Plane P L} {Q : Quadrangle π} {Z : P}
    (hZ : Z ∈ harmonicCurve π Q) : Z ∈ π :=
  ((mem_harmonicCurve_iff).mp hZ).1

/-- **Harmonic bundle** of a quadrilateral `W` in `π` (`HarmonicCurves.tex`, Section 3,
line 173): lines `l ⊂ π` that are either sides of `W` or cut `(W.sA, W.sC, W.sB, W.sD)` in a
harmonic set. -/
def harmonicBundle (π : Plane P L) (W : Quadrilateral π) : Set L :=
  {l : L | ∃ hlπ : LineInPlane l π,
    l = W.sA ∨ l = W.sC ∨ l = W.sB ∨ l = W.sD ∨
    ∀ (hlA : l ≠ W.sA) (hlC : l ≠ W.sC) (hlB : l ≠ W.sB) (hlD : l ≠ W.sD),
      IsHarmonicSet (L := L)
        (meetPoint hlA (Plane.lines_meet hlπ W.sA_in_plane))
        (meetPoint hlC (Plane.lines_meet hlπ W.sC_in_plane))
        (meetPoint hlB (Plane.lines_meet hlπ W.sB_in_plane))
        (meetPoint hlD (Plane.lines_meet hlπ W.sD_in_plane))}

lemma harmonicBundle_def (π : Plane P L) (W : Quadrilateral π) :
    harmonicBundle π W =
      {l : L | ∃ hlπ : LineInPlane l π,
        l = W.sA ∨ l = W.sC ∨ l = W.sB ∨ l = W.sD ∨
        ∀ (hlA : l ≠ W.sA) (hlC : l ≠ W.sC) (hlB : l ≠ W.sB) (hlD : l ≠ W.sD),
          IsHarmonicSet (L := L)
            (meetPoint hlA (Plane.lines_meet hlπ W.sA_in_plane))
            (meetPoint hlC (Plane.lines_meet hlπ W.sC_in_plane))
            (meetPoint hlB (Plane.lines_meet hlπ W.sB_in_plane))
            (meetPoint hlD (Plane.lines_meet hlπ W.sD_in_plane))} := by
  unfold harmonicBundle; rfl

@[simp] lemma mem_harmonicBundle_iff {π : Plane P L} {W : Quadrilateral π} {l : L} :
    l ∈ harmonicBundle π W ↔
      ∃ hlπ : LineInPlane l π,
        l = W.sA ∨ l = W.sC ∨ l = W.sB ∨ l = W.sD ∨
        ∀ (hlA : l ≠ W.sA) (hlC : l ≠ W.sC) (hlB : l ≠ W.sB) (hlD : l ≠ W.sD),
          IsHarmonicSet (L := L)
            (meetPoint hlA (Plane.lines_meet hlπ W.sA_in_plane))
            (meetPoint hlC (Plane.lines_meet hlπ W.sC_in_plane))
            (meetPoint hlB (Plane.lines_meet hlπ W.sB_in_plane))
            (meetPoint hlD (Plane.lines_meet hlπ W.sD_in_plane)) := by
  unfold harmonicBundle; rfl

lemma sA_mem_harmonicBundle {π : Plane P L} (W : Quadrilateral π) : W.sA ∈ harmonicBundle π W :=
  (mem_harmonicBundle_iff).mpr ⟨W.sA_in_plane, Or.inl rfl⟩

lemma sC_mem_harmonicBundle {π : Plane P L} (W : Quadrilateral π) : W.sC ∈ harmonicBundle π W :=
  (mem_harmonicBundle_iff).mpr ⟨W.sC_in_plane, Or.inr (Or.inl rfl)⟩

lemma sB_mem_harmonicBundle {π : Plane P L} (W : Quadrilateral π) : W.sB ∈ harmonicBundle π W :=
  (mem_harmonicBundle_iff).mpr ⟨W.sB_in_plane, Or.inr (Or.inr (Or.inl rfl))⟩

lemma sD_mem_harmonicBundle {π : Plane P L} (W : Quadrilateral π) : W.sD ∈ harmonicBundle π W :=
  (mem_harmonicBundle_iff).mpr ⟨W.sD_in_plane, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩

lemma harmonicBundle_in_plane {π : Plane P L} {W : Quadrilateral π} {l : L}
    (hl : l ∈ harmonicBundle π W) : LineInPlane l π :=
  ((mem_harmonicBundle_iff).mp hl).1

end HarmonicCurveAndBundle

section QuadrangleTangents

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

lemma Quadrangle.vA_not_mem_diagCD {π : Plane P L} (Q : Quadrangle π) : Q.vA ∉ Q.diagCD :=
  fun h ↦ Q.generalPosition.2.1 ⟨Q.diagCD, h, mem_join_left _, mem_join_right _⟩
lemma Quadrangle.vB_not_mem_diagCD {π : Plane P L} (Q : Quadrangle π) : Q.vB ∉ Q.diagCD :=
  fun h ↦ Q.generalPosition.2.2.2 ⟨Q.diagCD, mem_join_left _, h, mem_join_right _⟩
lemma Quadrangle.vC_not_mem_diagAB {π : Plane P L} (Q : Quadrangle π) : Q.vC ∉ Q.diagAB :=
  fun h ↦ Q.generalPosition.1 ⟨Q.diagAB, mem_join_left _, h, mem_join_right _⟩
lemma Quadrangle.vD_not_mem_diagAB {π : Plane P L} (Q : Quadrangle π) : Q.vD ∉ Q.diagAB :=
  fun h ↦ Q.generalPosition.2.2.1 ⟨Q.diagAB, mem_join_left _, mem_join_right _, h⟩

lemma Quadrangle.center_ne_vA {π : Plane P L} (Q : Quadrangle π) : Q.center ≠ Q.vA :=
  fun h ↦ Q.vA_not_mem_diagCD (h ▸ Q.center_mem_diagCD)
lemma Quadrangle.center_ne_vB {π : Plane P L} (Q : Quadrangle π) : Q.center ≠ Q.vB :=
  fun h ↦ Q.vB_not_mem_diagCD (h ▸ Q.center_mem_diagCD)
lemma Quadrangle.center_ne_vC {π : Plane P L} (Q : Quadrangle π) : Q.center ≠ Q.vC :=
  fun h ↦ Q.vC_not_mem_diagAB (h ▸ Q.center_mem_diagAB)
lemma Quadrangle.center_ne_vD {π : Plane P L} (Q : Quadrangle π) : Q.center ≠ Q.vD :=
  fun h ↦ Q.vD_not_mem_diagAB (h ▸ Q.center_mem_diagAB)

lemma Quadrangle.sideAC_ne_sideDA {π : Plane P L} (Q : Quadrangle π) : Q.sideAC ≠ Q.sideDA :=
  fun h ↦ Q.generalPosition.2.1 ⟨Q.sideAC, mem_join_left _, mem_join_right _, h ▸ mem_join_left _⟩
lemma Quadrangle.sideAC_ne_sideCB {π : Plane P L} (Q : Quadrangle π) : Q.sideAC ≠ Q.sideCB :=
  fun h ↦ Q.generalPosition.1 ⟨Q.sideAC, mem_join_left _, mem_join_right _, h ▸ mem_join_right _⟩
lemma Quadrangle.sideCB_ne_sideBD {π : Plane P L} (Q : Quadrangle π) : Q.sideCB ≠ Q.sideBD :=
  fun h ↦ Q.generalPosition.2.2.2
    ⟨Q.sideCB, mem_join_left _, mem_join_right _, h ▸ mem_join_right _⟩
lemma Quadrangle.sideBD_ne_sideDA {π : Plane P L} (Q : Quadrangle π) : Q.sideBD ≠ Q.sideDA :=
  fun h ↦ Q.generalPosition.2.2.1
    ⟨Q.sideBD, h ▸ mem_join_right _, mem_join_left _, mem_join_right _⟩

lemma Quadrangle.diagAB_ne_sideAC {π : Plane P L} (Q : Quadrangle π) : Q.diagAB ≠ Q.sideAC :=
  fun h ↦ Q.vC_not_mem_diagAB (h ▸ mem_join_right _)
lemma Quadrangle.diagAB_ne_sideDA {π : Plane P L} (Q : Quadrangle π) : Q.diagAB ≠ Q.sideDA :=
  fun h ↦ Q.vD_not_mem_diagAB (h ▸ mem_join_left _)
lemma Quadrangle.diagAB_ne_sideCB {π : Plane P L} (Q : Quadrangle π) : Q.diagAB ≠ Q.sideCB :=
  fun h ↦ Q.vC_not_mem_diagAB (h ▸ mem_join_left _)
lemma Quadrangle.diagAB_ne_sideBD {π : Plane P L} (Q : Quadrangle π) : Q.diagAB ≠ Q.sideBD :=
  fun h ↦ Q.vD_not_mem_diagAB (h ▸ mem_join_right _)
lemma Quadrangle.diagCD_ne_sideAC {π : Plane P L} (Q : Quadrangle π) : Q.diagCD ≠ Q.sideAC :=
  fun h ↦ Q.vA_not_mem_diagCD (h ▸ mem_join_left _)
lemma Quadrangle.diagCD_ne_sideCB {π : Plane P L} (Q : Quadrangle π) : Q.diagCD ≠ Q.sideCB :=
  fun h ↦ Q.vB_not_mem_diagCD (h ▸ mem_join_right _)
lemma Quadrangle.diagCD_ne_sideBD {π : Plane P L} (Q : Quadrangle π) : Q.diagCD ≠ Q.sideBD :=
  fun h ↦ Q.vB_not_mem_diagCD (h ▸ mem_join_left _)
lemma Quadrangle.diagCD_ne_sideDA {π : Plane P L} (Q : Quadrangle π) : Q.diagCD ≠ Q.sideDA :=
  fun h ↦ Q.vA_not_mem_diagCD (h ▸ mem_join_right _)

/-- Tangent line to the harmonic curve of `Q` at vertex `Q.vA`
(`HarmonicCurves.tex`, Section 3, line 189). -/
noncomputable def Quadrangle.tangentA {π : Plane P L} (Q : Quadrangle π) : L :=
  harmonicFourthLine Q.sideAC_in_plane Q.diagAB_in_plane Q.sideDA_in_plane Q.sideAC_ne_sideDA
    ⟨Q.vA, mem_join_left _, Q.vA_mem_diagAB, mem_join_right _⟩

lemma Quadrangle.tangentA_def {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentA = harmonicFourthLine Q.sideAC_in_plane Q.diagAB_in_plane Q.sideDA_in_plane
      Q.sideAC_ne_sideDA ⟨Q.vA, mem_join_left _, Q.vA_mem_diagAB, mem_join_right _⟩ := by
  unfold Quadrangle.tangentA; rfl

/-- Tangent line to the harmonic curve of `Q` at vertex `Q.vC`
(`HarmonicCurves.tex`, Section 3, line 189). -/
noncomputable def Quadrangle.tangentC {π : Plane P L} (Q : Quadrangle π) : L :=
  harmonicFourthLine Q.sideAC_in_plane Q.diagCD_in_plane Q.sideCB_in_plane Q.sideAC_ne_sideCB
    ⟨Q.vC, mem_join_right _, Q.vC_mem_diagCD, mem_join_left _⟩

lemma Quadrangle.tangentC_def {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentC = harmonicFourthLine Q.sideAC_in_plane Q.diagCD_in_plane Q.sideCB_in_plane
      Q.sideAC_ne_sideCB ⟨Q.vC, mem_join_right _, Q.vC_mem_diagCD, mem_join_left _⟩ := by
  unfold Quadrangle.tangentC; rfl

/-- Tangent line to the harmonic curve of `Q` at vertex `Q.vB`
(`HarmonicCurves.tex`, Section 3, line 189). -/
noncomputable def Quadrangle.tangentB {π : Plane P L} (Q : Quadrangle π) : L :=
  harmonicFourthLine Q.sideCB_in_plane Q.diagAB_in_plane Q.sideBD_in_plane Q.sideCB_ne_sideBD
    ⟨Q.vB, mem_join_right _, Q.vB_mem_diagAB, mem_join_left _⟩

lemma Quadrangle.tangentB_def {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentB = harmonicFourthLine Q.sideCB_in_plane Q.diagAB_in_plane Q.sideBD_in_plane
      Q.sideCB_ne_sideBD ⟨Q.vB, mem_join_right _, Q.vB_mem_diagAB, mem_join_left _⟩ := by
  unfold Quadrangle.tangentB; rfl

/-- Tangent line to the harmonic curve of `Q` at vertex `Q.vD`
(`HarmonicCurves.tex`, Section 3, line 189). -/
noncomputable def Quadrangle.tangentD {π : Plane P L} (Q : Quadrangle π) : L :=
  harmonicFourthLine Q.sideBD_in_plane Q.diagCD_in_plane Q.sideDA_in_plane Q.sideBD_ne_sideDA
    ⟨Q.vD, mem_join_right _, Q.vD_mem_diagCD, mem_join_left _⟩

lemma Quadrangle.tangentD_def {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentD = harmonicFourthLine Q.sideBD_in_plane Q.diagCD_in_plane Q.sideDA_in_plane
      Q.sideBD_ne_sideDA ⟨Q.vD, mem_join_right _, Q.vD_mem_diagCD, mem_join_left _⟩ := by
  unfold Quadrangle.tangentD; rfl

lemma Quadrangle.tangentA_in_plane {π : Plane P L} (Q : Quadrangle π) : LineInPlane Q.tangentA π :=
  Q.tangentA_def ▸ harmonicFourthLine_in_plane _ _ _ _ _
lemma Quadrangle.tangentC_in_plane {π : Plane P L} (Q : Quadrangle π) : LineInPlane Q.tangentC π :=
  Q.tangentC_def ▸ harmonicFourthLine_in_plane _ _ _ _ _
lemma Quadrangle.tangentB_in_plane {π : Plane P L} (Q : Quadrangle π) : LineInPlane Q.tangentB π :=
  Q.tangentB_def ▸ harmonicFourthLine_in_plane _ _ _ _ _
lemma Quadrangle.tangentD_in_plane {π : Plane P L} (Q : Quadrangle π) : LineInPlane Q.tangentD π :=
  Q.tangentD_def ▸ harmonicFourthLine_in_plane _ _ _ _ _

@[simp] lemma Quadrangle.vA_mem_tangentA {π : Plane P L} (Q : Quadrangle π) : Q.vA ∈ Q.tangentA :=
  Q.tangentA_def ▸ mem_harmonicFourthLine_center _ _ _ _ _ (mem_join_left _) (mem_join_right _)
@[simp] lemma Quadrangle.vC_mem_tangentC {π : Plane P L} (Q : Quadrangle π) : Q.vC ∈ Q.tangentC :=
  Q.tangentC_def ▸ mem_harmonicFourthLine_center _ _ _ _ _ (mem_join_right _) (mem_join_left _)
@[simp] lemma Quadrangle.vB_mem_tangentB {π : Plane P L} (Q : Quadrangle π) : Q.vB ∈ Q.tangentB :=
  Q.tangentB_def ▸ mem_harmonicFourthLine_center _ _ _ _ _ (mem_join_right _) (mem_join_left _)
@[simp] lemma Quadrangle.vD_mem_tangentD {π : Plane P L} (Q : Quadrangle π) : Q.vD ∈ Q.tangentD :=
  Q.tangentD_def ▸ mem_harmonicFourthLine_center _ _ _ _ _ (mem_join_right _) (mem_join_left _)

lemma Quadrangle.isHarmonicPencil_tangentA [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    IsHarmonicPencil π Q.sideAC Q.diagAB Q.sideDA Q.tangentA :=
  Q.tangentA_def ▸ isHarmonicPencil_harmonicFourthLine _ _ _ _ _
lemma Quadrangle.isHarmonicPencil_tangentC [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    IsHarmonicPencil π Q.sideAC Q.diagCD Q.sideCB Q.tangentC :=
  Q.tangentC_def ▸ isHarmonicPencil_harmonicFourthLine _ _ _ _ _
lemma Quadrangle.isHarmonicPencil_tangentB [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    IsHarmonicPencil π Q.sideCB Q.diagAB Q.sideBD Q.tangentB :=
  Q.tangentB_def ▸ isHarmonicPencil_harmonicFourthLine _ _ _ _ _
lemma Quadrangle.isHarmonicPencil_tangentD [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    IsHarmonicPencil π Q.sideBD Q.diagCD Q.sideDA Q.tangentD :=
  Q.tangentD_def ▸ isHarmonicPencil_harmonicFourthLine _ _ _ _ _

lemma Quadrangle.tangentA_ne_sideAC [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentA ≠ Q.sideAC :=
  Q.tangentA_def ▸ harmonicFourthLine_ne_left _ _ _ _ Q.diagAB_ne_sideAC Q.diagAB_ne_sideDA _
lemma Quadrangle.tangentA_ne_sideDA [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentA ≠ Q.sideDA :=
  Q.tangentA_def ▸ harmonicFourthLine_ne_right _ _ _ _ Q.diagAB_ne_sideAC Q.diagAB_ne_sideDA _
lemma Quadrangle.tangentA_ne_diagAB [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentA ≠ Q.diagAB :=
  Q.tangentA_def ▸ harmonicFourthLine_ne_mid _ _ _ _ Q.diagAB_ne_sideAC Q.diagAB_ne_sideDA _
lemma Quadrangle.tangentC_ne_sideAC [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentC ≠ Q.sideAC :=
  Q.tangentC_def ▸ harmonicFourthLine_ne_left _ _ _ _ Q.diagCD_ne_sideAC Q.diagCD_ne_sideCB _
lemma Quadrangle.tangentC_ne_sideCB [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentC ≠ Q.sideCB :=
  Q.tangentC_def ▸ harmonicFourthLine_ne_right _ _ _ _ Q.diagCD_ne_sideAC Q.diagCD_ne_sideCB _
lemma Quadrangle.tangentC_ne_diagCD [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentC ≠ Q.diagCD :=
  Q.tangentC_def ▸ harmonicFourthLine_ne_mid _ _ _ _ Q.diagCD_ne_sideAC Q.diagCD_ne_sideCB _
lemma Quadrangle.tangentB_ne_sideCB [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentB ≠ Q.sideCB :=
  Q.tangentB_def ▸ harmonicFourthLine_ne_left _ _ _ _ Q.diagAB_ne_sideCB Q.diagAB_ne_sideBD _
lemma Quadrangle.tangentB_ne_sideBD [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentB ≠ Q.sideBD :=
  Q.tangentB_def ▸ harmonicFourthLine_ne_right _ _ _ _ Q.diagAB_ne_sideCB Q.diagAB_ne_sideBD _
lemma Quadrangle.tangentB_ne_diagAB [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentB ≠ Q.diagAB :=
  Q.tangentB_def ▸ harmonicFourthLine_ne_mid _ _ _ _ Q.diagAB_ne_sideCB Q.diagAB_ne_sideBD _
lemma Quadrangle.tangentD_ne_sideBD [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentD ≠ Q.sideBD :=
  Q.tangentD_def ▸ harmonicFourthLine_ne_left _ _ _ _ Q.diagCD_ne_sideBD Q.diagCD_ne_sideDA _
lemma Quadrangle.tangentD_ne_sideDA [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentD ≠ Q.sideDA :=
  Q.tangentD_def ▸ harmonicFourthLine_ne_right _ _ _ _ Q.diagCD_ne_sideBD Q.diagCD_ne_sideDA _
lemma Quadrangle.tangentD_ne_diagCD [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentD ≠ Q.diagCD :=
  Q.tangentD_def ▸ harmonicFourthLine_ne_mid _ _ _ _ Q.diagCD_ne_sideBD Q.diagCD_ne_sideDA _

private lemma Quadrangle.tangentA_swapFirstPair [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.swapFirstPair.tangentA = Q.tangentB := by
  have hp := Q.swapFirstPair.isHarmonicPencil_tangentA
  rw [show Q.swapFirstPair.sideAC = Q.sideCB from join_comm _,
    show Q.swapFirstPair.diagAB = Q.diagAB from join_comm _,
    show Q.swapFirstPair.sideDA = Q.sideBD from join_comm _] at hp
  exact harmonicPencil_unique hp Q.isHarmonicPencil_tangentB

private lemma Quadrangle.tangentA_rotateDihedral [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.rotateDihedral.tangentA = Q.tangentC := by
  have hp := Q.rotateDihedral.isHarmonicPencil_tangentA
  rw [show Q.rotateDihedral.sideAC = Q.sideAC from join_comm _,
    show Q.rotateDihedral.diagAB = Q.diagCD from rfl,
    show Q.rotateDihedral.sideDA = Q.sideCB from join_comm _] at hp
  exact harmonicPencil_unique hp Q.isHarmonicPencil_tangentC

private lemma Quadrangle.tangentB_rotateDihedral [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.rotateDihedral.tangentB = Q.tangentD := by
  have hp := Q.rotateDihedral.isHarmonicPencil_tangentB
  rw [show Q.rotateDihedral.sideCB = Q.sideDA from join_comm _,
    show Q.rotateDihedral.diagAB = Q.diagCD from rfl,
    show Q.rotateDihedral.sideBD = Q.sideBD from join_comm _] at hp
  exact harmonicPencil_unique hp (isHarmonicPencil_swap_first_pair.mp Q.isHarmonicPencil_tangentD)

private lemma Quadrangle.tangentC_rotateDihedral [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.rotateDihedral.tangentC = Q.tangentA := by
  have hp := Q.rotateDihedral.isHarmonicPencil_tangentC
  rw [show Q.rotateDihedral.sideAC = Q.sideAC from join_comm _,
    show Q.rotateDihedral.diagCD = Q.diagAB from rfl,
    show Q.rotateDihedral.sideCB = Q.sideDA from join_comm _] at hp
  exact harmonicPencil_unique hp Q.isHarmonicPencil_tangentA

lemma Quadrangle.tangentA_ne_tangentB [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentA ≠ Q.tangentB := fun h ↦
  Q.tangentA_ne_diagAB (join_eq_of_mem Q.vA_ne_vB Q.vA_mem_tangentA (h ▸ Q.vB_mem_tangentB)).symm

lemma Quadrangle.tangentC_ne_tangentD [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentC ≠ Q.tangentD := by
  rw [← Q.tangentA_rotateDihedral, ← Q.tangentB_rotateDihedral]
  exact Q.rotateDihedral.tangentA_ne_tangentB

/-- Intersection point `Q_ab = a ∧ b` of the tangents at `Q.vA` and `Q.vB`. -/
noncomputable def Quadrangle.tangentMeetAB [NonFano P L] {π : Plane P L} (Q : Quadrangle π) : P :=
  meetPoint Q.tangentA_ne_tangentB (Plane.lines_meet Q.tangentA_in_plane Q.tangentB_in_plane)

lemma Quadrangle.tangentMeetAB_def [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentMeetAB = meetPoint Q.tangentA_ne_tangentB
      (Plane.lines_meet Q.tangentA_in_plane Q.tangentB_in_plane) := by
  unfold Quadrangle.tangentMeetAB; rfl

@[simp] lemma Quadrangle.tangentMeetAB_mem_tangentA [NonFano P L] {π : Plane P L}
    (Q : Quadrangle π) : Q.tangentMeetAB ∈ Q.tangentA :=
  Q.tangentMeetAB_def ▸ meetPoint_mem_left _ _
@[simp] lemma Quadrangle.tangentMeetAB_mem_tangentB [NonFano P L] {π : Plane P L}
    (Q : Quadrangle π) : Q.tangentMeetAB ∈ Q.tangentB :=
  Q.tangentMeetAB_def ▸ meetPoint_mem_right _ _
lemma Quadrangle.tangentMeetAB_mem_plane [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentMeetAB ∈ π := Q.tangentA_in_plane _ Q.tangentMeetAB_mem_tangentA

private lemma cut_tangentA_by_diagCD [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    let hne : Q.diagCD ≠ Q.tangentA := fun h ↦ Q.vA_not_mem_diagCD (h ▸ Q.vA_mem_tangentA)
    IsHarmonicSet (L := L) Q.vC Q.center Q.vD
      (meetPoint hne (Plane.lines_meet Q.diagCD_in_plane Q.tangentA_in_plane)) := by
  intro hne
  have hcut := cut_harmonicPencil Q.isHarmonicPencil_tangentA Q.diagCD_in_plane
    (mem_join_left Q.vA_ne_vC) Q.vA_mem_diagAB (mem_join_right Q.vD_ne_vA)
    Q.vA_mem_tangentA Q.vA_not_mem_diagCD
  have h1 : meetPoint (fun h : Q.diagCD = Q.sideAC ↦ Q.vA_not_mem_diagCD (h ▸ mem_join_left _))
      (Plane.lines_meet Q.diagCD_in_plane Q.sideAC_in_plane) = Q.vC :=
    meetPoint_eq_of_mem _ _ Q.vC_mem_diagCD (mem_join_right _)
  have h2 : meetPoint (fun h : Q.diagCD = Q.diagAB ↦ Q.vA_not_mem_diagCD (h ▸ Q.vA_mem_diagAB))
      (Plane.lines_meet Q.diagCD_in_plane Q.diagAB_in_plane) = Q.center :=
    meetPoint_eq_of_mem _ _ Q.center_mem_diagCD Q.center_mem_diagAB
  have h3 : meetPoint (fun h : Q.diagCD = Q.sideDA ↦ Q.vA_not_mem_diagCD (h ▸ mem_join_right _))
      (Plane.lines_meet Q.diagCD_in_plane Q.sideDA_in_plane) = Q.vD :=
    meetPoint_eq_of_mem _ _ Q.vD_mem_diagCD (mem_join_left _)
  rwa [h1, h2, h3] at hcut

lemma Quadrangle.tangentMeetAB_mem_diagCD [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentMeetAB ∈ Q.diagCD := by
  have hb := cut_tangentA_by_diagCD Q.swapFirstPair
  have hcen : Q.swapFirstPair.center = Q.center := meetPoint_eq_of_mem _ _
    (Q.diagAB_swapFirstPair ▸ Q.center_mem_diagAB) Q.center_mem_diagCD
  change IsHarmonicSet (L := L) Q.vC Q.swapFirstPair.center Q.vD _ at hb; rw [hcen] at hb
  have heq := harmonicSet_unique (cut_tangentA_by_diagCD Q) hb
  have hPa_eq : meetPoint (fun h : Q.diagCD = Q.tangentA ↦
        Q.vA_not_mem_diagCD (h ▸ Q.vA_mem_tangentA))
      (Plane.lines_meet Q.diagCD_in_plane Q.tangentA_in_plane) = Q.tangentMeetAB :=
    (meetPoint_eq_of_mem Q.tangentA_ne_tangentB _ (meetPoint_mem_right _ _)
      (heq ▸ Q.tangentA_swapFirstPair ▸ meetPoint_mem_right _ _)).symm
  exact hPa_eq ▸ meetPoint_mem_left _ _

lemma Quadrangle.isHarmonicSet_tangentMeetAB [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    IsHarmonicSet (L := L) Q.vC Q.center Q.vD Q.tangentMeetAB := by
  have hPa_eq : meetPoint (fun h : Q.diagCD = Q.tangentA ↦
        Q.vA_not_mem_diagCD (h ▸ Q.vA_mem_tangentA))
      (Plane.lines_meet Q.diagCD_in_plane Q.tangentA_in_plane) = Q.tangentMeetAB :=
    meetPoint_eq_of_mem _ _ Q.tangentMeetAB_mem_diagCD Q.tangentMeetAB_mem_tangentA
  exact hPa_eq ▸ cut_tangentA_by_diagCD Q

lemma Quadrangle.tangentMeetAB_not_mem_diagAB [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentMeetAB ∉ Q.diagAB := fun h ↦
  Q.isHarmonicSet_tangentMeetAB.ne_of_ne_endpoints Q.center_ne_vC Q.center_ne_vD
    (meetPoint_eq_of_mem Q.diagAB_ne_diagCD (Plane.lines_meet Q.diagAB_in_plane Q.diagCD_in_plane)
      h Q.tangentMeetAB_mem_diagCD).symm

lemma Quadrangle.vD_eq_planeHarmonicReflection_vC [NonFano P L] {π : Plane P L}
    (Q : Quadrangle π) :
    Q.vD = planeHarmonicReflection Q.tangentMeetAB_mem_plane Q.diagAB_in_plane
      Q.tangentMeetAB_not_mem_diagAB Q.vC := by
  have hQab_C : Q.tangentMeetAB ≠ Q.vC := fun h ↦ Q.tangentA_ne_sideAC
    (line_eq_of_two_mem Q.vA_ne_vC Q.vA_mem_tangentA (h ▸ Q.tangentMeetAB_mem_tangentA)
      (mem_join_left _) (mem_join_right _))
  have hQab_cen : Q.center ≠ Q.tangentMeetAB :=
    fun h ↦ Q.tangentMeetAB_not_mem_diagAB (h ▸ Q.center_mem_diagAB)
  have hcen_join : Q.center ∈ join (L := L) hQab_C.symm :=
    mem_join_of_mem hQab_C.symm Q.vC_mem_diagCD Q.tangentMeetAB_mem_diagCD Q.center_mem_diagCD
  exact (planeHarmonicReflection_eq_iff Q.tangentMeetAB_mem_plane Q.diagAB_in_plane
    Q.tangentMeetAB_not_mem_diagAB Q.vC_mem hQab_C.symm hcen_join Q.center_mem_diagAB).mpr
    (isHarmonicSet_swap_first_pair.mp (Q.isHarmonicSet_tangentMeetAB.swap_pairs hQab_cen))

/-- Intersection point `Q_cd = c ∧ d` of the tangents at `Q.vC` and `Q.vD`. -/
noncomputable def Quadrangle.tangentMeetCD [NonFano P L] {π : Plane P L} (Q : Quadrangle π) : P :=
  meetPoint Q.tangentC_ne_tangentD (Plane.lines_meet Q.tangentC_in_plane Q.tangentD_in_plane)

lemma Quadrangle.tangentMeetCD_def [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentMeetCD = meetPoint Q.tangentC_ne_tangentD
      (Plane.lines_meet Q.tangentC_in_plane Q.tangentD_in_plane) := by
  unfold Quadrangle.tangentMeetCD; rfl

@[simp] lemma Quadrangle.tangentMeetCD_mem_tangentC [NonFano P L] {π : Plane P L}
    (Q : Quadrangle π) : Q.tangentMeetCD ∈ Q.tangentC :=
  Q.tangentMeetCD_def ▸ meetPoint_mem_left _ _
@[simp] lemma Quadrangle.tangentMeetCD_mem_tangentD [NonFano P L] {π : Plane P L}
    (Q : Quadrangle π) : Q.tangentMeetCD ∈ Q.tangentD :=
  Q.tangentMeetCD_def ▸ meetPoint_mem_right _ _
lemma Quadrangle.tangentMeetCD_mem_plane [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentMeetCD ∈ π := Q.tangentC_in_plane _ Q.tangentMeetCD_mem_tangentC

private lemma tangentMeetCD_eq_rotateDihedral [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentMeetCD = Q.rotateDihedral.tangentMeetAB :=
  (meetPoint_eq_of_mem Q.rotateDihedral.tangentA_ne_tangentB _
    (Q.tangentA_rotateDihedral.symm ▸ Q.tangentMeetCD_mem_tangentC)
    (Q.tangentB_rotateDihedral.symm ▸ Q.tangentMeetCD_mem_tangentD)).symm

lemma Quadrangle.tangentMeetCD_mem_diagAB [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentMeetCD ∈ Q.diagAB :=
  tangentMeetCD_eq_rotateDihedral Q ▸ Q.rotateDihedral.tangentMeetAB_mem_diagCD

lemma Quadrangle.tangentMeetCD_not_mem_diagCD [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentMeetCD ∉ Q.diagCD :=
  tangentMeetCD_eq_rotateDihedral Q ▸ Q.rotateDihedral.tangentMeetAB_not_mem_diagAB

lemma Quadrangle.isHarmonicSet_tangentMeetCD [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    IsHarmonicSet (L := L) Q.vA Q.center Q.vB Q.tangentMeetCD := by
  rw [tangentMeetCD_eq_rotateDihedral]
  have h := Q.rotateDihedral.isHarmonicSet_tangentMeetAB
  have hcen : Q.rotateDihedral.center = Q.center := meetPoint_eq_of_mem _ _
    Q.center_mem_diagCD Q.center_mem_diagAB
  rwa [hcen] at h

lemma Quadrangle.tangentD_eq_planeHarmonicReflectionLine_tangentC [NonFano P L] {π : Plane P L}
    (Q : Quadrangle π) :
    Q.tangentD = planeHarmonicReflectionLine Q.tangentMeetAB_mem_plane Q.diagAB_in_plane
      Q.tangentMeetAB_not_mem_diagAB Q.tangentC_in_plane := by
  let c' := planeHarmonicReflectionLine Q.tangentMeetAB_mem_plane Q.diagAB_in_plane
    Q.tangentMeetAB_not_mem_diagAB Q.tangentC_in_plane
  have hvD_in : Q.vD ∈ c' := Q.vD_eq_planeHarmonicReflection_vC ▸
    (mem_planeHarmonicReflectionLine_iff _ _ _ _ Q.vC_mem).mpr Q.vC_mem_tangentC
  have hQcd_in : Q.tangentMeetCD ∈ c' := by
    have hfix := planeHarmonicReflection_of_mem_mirror Q.tangentMeetAB_mem_plane Q.diagAB_in_plane
      Q.tangentMeetAB_not_mem_diagAB Q.tangentMeetCD_mem_diagAB
    change Q.tangentMeetCD ∈ c'; rw [← hfix]
    exact (mem_planeHarmonicReflectionLine_iff _ _ _ _ Q.tangentMeetCD_mem_plane).mpr
      Q.tangentMeetCD_mem_tangentC
  have hvD_ne : Q.vD ≠ Q.tangentMeetCD :=
    fun h ↦ Q.vD_not_mem_diagAB (h ▸ Q.tangentMeetCD_mem_diagAB)
  exact line_eq_of_two_mem hvD_ne Q.vD_mem_tangentD Q.tangentMeetCD_mem_tangentD hvD_in hQcd_in

lemma Quadrangle.tangentMeetAB_not_mem_tangentC [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentMeetAB ∉ Q.tangentC := fun h1 ↦ by
  have hQab_C : Q.tangentMeetAB ≠ Q.vC := fun h ↦ Q.tangentA_ne_sideAC
    (line_eq_of_two_mem Q.vA_ne_vC Q.vA_mem_tangentA (h ▸ Q.tangentMeetAB_mem_tangentA)
      (mem_join_left _) (mem_join_right _))
  exact Q.tangentC_ne_diagCD (line_eq_of_two_mem hQab_C h1 Q.vC_mem_tangentC
    Q.tangentMeetAB_mem_diagCD Q.vC_mem_diagCD)

lemma Quadrangle.tangentMeetAB_not_mem_tangentD [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentMeetAB ∉ Q.tangentD := fun h1 ↦ by
  have hQab_D : Q.tangentMeetAB ≠ Q.vD := fun h ↦ Q.tangentA_ne_sideDA
    (line_eq_of_two_mem Q.vD_ne_vA (h ▸ Q.tangentMeetAB_mem_tangentA) Q.vA_mem_tangentA
      (mem_join_left _) (mem_join_right _))
  exact Q.tangentD_ne_diagCD (line_eq_of_two_mem hQab_D h1 Q.vD_mem_tangentD
    Q.tangentMeetAB_mem_diagCD Q.vD_mem_diagCD)

lemma Quadrangle.linesGeneralPosition_tangents [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    LinesGeneralPosition (P := P) Q.tangentA Q.tangentC Q.tangentB Q.tangentD := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨p, ha, hc, hb⟩
    have hp : p = Q.tangentMeetAB := (meetPoint_eq_of_mem Q.tangentA_ne_tangentB _ ha hb).symm
    exact Q.tangentMeetAB_not_mem_tangentC (hp ▸ hc)
  · rintro ⟨p, ha, hc, hd⟩
    have hp : p = Q.tangentMeetCD := (meetPoint_eq_of_mem Q.tangentC_ne_tangentD _ hc hd).symm
    rw [tangentMeetCD_eq_rotateDihedral] at hp
    exact Q.rotateDihedral.tangentMeetAB_not_mem_tangentC (hp ▸ Q.tangentC_rotateDihedral ▸ ha)
  · rintro ⟨p, ha, hb, hd⟩
    have hp : p = Q.tangentMeetAB := (meetPoint_eq_of_mem Q.tangentA_ne_tangentB _ ha hb).symm
    exact Q.tangentMeetAB_not_mem_tangentD (hp ▸ hd)
  · rintro ⟨p, hc, hb, hd⟩
    have hp : p = Q.tangentMeetCD := (meetPoint_eq_of_mem Q.tangentC_ne_tangentD _ hc hd).symm
    have hQcd_B : Q.tangentMeetCD ≠ Q.vB := fun h ↦ Q.tangentC_ne_sideCB
      (line_eq_of_two_mem Q.vC_ne_vB Q.vC_mem_tangentC (h ▸ Q.tangentMeetCD_mem_tangentC)
        (mem_join_left _) (mem_join_right _))
    exact Q.tangentB_ne_diagAB (line_eq_of_two_mem hQcd_B (hp ▸ hb)
      Q.vB_mem_tangentB Q.tangentMeetCD_mem_diagAB Q.vB_mem_diagAB)

/-- The **tangent quadrilateral** formed by the four vertex tangents `(a, c, b, d)` of `Q`
(`HarmonicCurves.tex`, Section 3, line 189). -/
noncomputable def Quadrangle.tangentQuadrilateral [NonFano P L] {π : Plane P L}
    (Q : Quadrangle π) : Quadrilateral π :=
  ⟨Q.tangentA, Q.tangentC, Q.tangentB, Q.tangentD,
    Q.tangentA_in_plane, Q.tangentC_in_plane, Q.tangentB_in_plane, Q.tangentD_in_plane,
    Q.linesGeneralPosition_tangents⟩

lemma Quadrangle.tangentQuadrilateral_def [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentQuadrilateral = ⟨Q.tangentA, Q.tangentC, Q.tangentB, Q.tangentD,
      Q.tangentA_in_plane, Q.tangentC_in_plane, Q.tangentB_in_plane, Q.tangentD_in_plane,
      Q.linesGeneralPosition_tangents⟩ := by
  unfold Quadrangle.tangentQuadrilateral; rfl

@[simp] lemma Quadrangle.tangentQuadrilateral_sA [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentQuadrilateral.sA = Q.tangentA := by unfold Quadrangle.tangentQuadrilateral; rfl
@[simp] lemma Quadrangle.tangentQuadrilateral_sC [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentQuadrilateral.sC = Q.tangentC := by unfold Quadrangle.tangentQuadrilateral; rfl
@[simp] lemma Quadrangle.tangentQuadrilateral_sB [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentQuadrilateral.sB = Q.tangentB := by unfold Quadrangle.tangentQuadrilateral; rfl
@[simp] lemma Quadrangle.tangentQuadrilateral_sD [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentQuadrilateral.sD = Q.tangentD := by unfold Quadrangle.tangentQuadrilateral; rfl

/-- **Tangent bundle** $\mathcal{C}_{\mathcal{Q}}^*$ of a harmonic curve
(`HarmonicCurves.tex`, Section 3, line 189): the harmonic bundle of `Q.tangentQuadrilateral`. -/
noncomputable def tangentBundle (π : Plane P L) [NonFano P L] (Q : Quadrangle π) : Set L :=
  harmonicBundle π Q.tangentQuadrilateral

lemma tangentBundle_def (π : Plane P L) [NonFano P L] (Q : Quadrangle π) :
    tangentBundle π Q = harmonicBundle π Q.tangentQuadrilateral := by
  unfold tangentBundle; rfl

@[simp] lemma mem_tangentBundle_iff {π : Plane P L} [NonFano P L] {Q : Quadrangle π} {l : L} :
    l ∈ tangentBundle π Q ↔ l ∈ harmonicBundle π Q.tangentQuadrilateral := by
  unfold tangentBundle; rfl

end QuadrangleTangents

section HCConstruction

variable {P L : Type*} [Membership P L] [ProjectiveSpace3D P L]

private lemma harmonicCurve_swapFirstPair_subset [NonFano P L] {π : Plane P L}
    (Q : Quadrangle π) : harmonicCurve π Q.swapFirstPair ⊆ harmonicCurve π Q := by
  intro Z hZ; rw [mem_harmonicCurve_iff] at hZ ⊢; refine ⟨hZ.1, ?_⟩
  rcases hZ.2 with rfl | rfl | rfl | rfl | hp
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr fun hZA hZC hZB hZD ↦
      isHarmonicPencil_swap_first_pair.mp (hp hZB hZC hZA hZD))))

private lemma harmonicCurve_swapFirstPair [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    harmonicCurve π Q.swapFirstPair = harmonicCurve π Q :=
  Set.Subset.antisymm (harmonicCurve_swapFirstPair_subset Q)
    (harmonicCurve_swapFirstPair_subset Q.swapFirstPair)

private lemma harmonicCurve_rotateDihedral_subset [NonFano P L] {π : Plane P L}
    (Q : Quadrangle π) : harmonicCurve π Q.rotateDihedral ⊆ harmonicCurve π Q := by
  intro Z hZ; rw [mem_harmonicCurve_iff] at hZ ⊢; refine ⟨hZ.1, ?_⟩
  rcases hZ.2 with rfl | rfl | rfl | rfl | hp
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · refine Or.inr (Or.inr (Or.inr (Or.inr fun hZA hZC hZB hZD ↦ ?_)))
    have hp' : IsHarmonicPencil π (join (L := L) hZC) (join (L := L) hZA)
        (join (L := L) hZD) (join (L := L) hZB) := hp hZC hZA hZD hZB
    have h3 : join (L := L) hZA ≠ join (L := L) hZC ∧ join (L := L) hZA ≠ join (L := L) hZD := by
      rcases hp'.2.2.2.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, _⟩
      · exact absurd ⟨_, h1 ▸ mem_join_right hZA, mem_join_right hZC, h2 ▸ mem_join_right hZB⟩
          Q.generalPosition.1
      · exact absurd ⟨_, h1 ▸ mem_join_right hZA, h2 ▸ mem_join_right hZB, mem_join_right hZD⟩
          Q.generalPosition.2.2.1
      · exact ⟨h1, h2⟩
    exact (isHarmonicPencil_swap_pairs hp'.2.2.2.2.1 h3.1 h3.2).mp hp'

private lemma harmonicCurve_rotateDihedral [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    harmonicCurve π Q.rotateDihedral = harmonicCurve π Q :=
  Set.Subset.antisymm (harmonicCurve_rotateDihedral_subset Q)
    (harmonicCurve_rotateDihedral_subset Q.rotateDihedral)

private lemma harmonicCurve_not_mem_diagAB {π : Plane P L} {Q : Quadrangle π} {Z : P}
    (hZ : Z ∈ harmonicCurve π Q) (hZA : Z ≠ Q.vA) (hZB : Z ≠ Q.vB) : Z ∉ Q.diagAB := by
  intro h
  have hZC : Z ≠ Q.vC := fun h' ↦ Q.vC_not_mem_diagAB (h' ▸ h)
  have hZD : Z ≠ Q.vD := fun h' ↦ Q.vD_not_mem_diagAB (h' ▸ h)
  rcases ((mem_harmonicCurve_iff).mp hZ).2 with rfl | rfl | rfl | rfl | hp
  exacts [hZA rfl, hZC rfl, hZB rfl, hZD rfl, (hp hZA hZC hZB hZD).2.2.2.2.1
    ((join_eq_of_mem hZA h Q.vA_mem_diagAB).trans (join_eq_of_mem hZB h Q.vB_mem_diagAB).symm)]

private lemma harmonicCurve_not_mem_diagCD [NonFano P L] {π : Plane P L} {Q : Quadrangle π}
    {Z : P} (hZ : Z ∈ harmonicCurve π Q) (hZC : Z ≠ Q.vC) (hZD : Z ≠ Q.vD) : Z ∉ Q.diagCD :=
  harmonicCurve_not_mem_diagAB (Q := Q.rotateDihedral) (harmonicCurve_rotateDihedral Q ▸ hZ) hZC hZD

private lemma harmonicCurve_not_mem_sideAC {π : Plane P L} {Q : Quadrangle π} {Z : P}
    (hZ : Z ∈ harmonicCurve π Q) (hZA : Z ≠ Q.vA) (hZC : Z ≠ Q.vC) : Z ∉ Q.sideAC := by
  intro h
  have hZB : Z ≠ Q.vB := fun h' ↦ Q.generalPosition.1
    ⟨Q.sideAC, mem_join_left _, mem_join_right _, h' ▸ h⟩
  have hZD : Z ≠ Q.vD := fun h' ↦ Q.generalPosition.2.1
    ⟨Q.sideAC, mem_join_left _, mem_join_right _, h' ▸ h⟩
  rcases ((mem_harmonicCurve_iff).mp hZ).2 with rfl | rfl | rfl | rfl | hp
  exacts [hZA rfl, hZC rfl, hZB rfl, hZD rfl, by
    have hac : join (L := L) hZA = join (L := L) hZC :=
      (join_eq_of_mem hZA h (mem_join_left _)).trans (join_eq_of_mem hZC h (mem_join_right _)).symm
    rcases (hp hZA hZC hZB hZD).2.2.2.2.2.2 with ⟨_, hda⟩ | ⟨hcb, _⟩ | ⟨hca, _⟩
    · exact Q.generalPosition.2.1 ⟨join (L := L) hZA, mem_join_right hZA,
        hac ▸ mem_join_right hZC, hda ▸ mem_join_right hZD⟩
    · exact Q.generalPosition.1 ⟨join (L := L) hZA, mem_join_right hZA,
        hac ▸ mem_join_right hZC, hac ▸ hcb ▸ mem_join_right hZB⟩
    · exact hca hac.symm]

private lemma harmonicCurve_not_mem_sideCB [NonFano P L] {π : Plane P L} {Q : Quadrangle π}
    {Z : P} (hZ : Z ∈ harmonicCurve π Q) (hZC : Z ≠ Q.vC) (hZB : Z ≠ Q.vB) : Z ∉ Q.sideCB :=
  fun h ↦ harmonicCurve_not_mem_sideAC (Q := Q.swapFirstPair)
    (harmonicCurve_swapFirstPair Q ▸ hZ) hZB hZC
    (mem_join_of_mem Q.swapFirstPair.vA_ne_vC (mem_join_right Q.vC_ne_vB)
      (mem_join_left Q.vC_ne_vB) h)

private lemma harmonicCurve_not_mem_sideDA [NonFano P L] {π : Plane P L} {Q : Quadrangle π}
    {Z : P} (hZ : Z ∈ harmonicCurve π Q) (hZD : Z ≠ Q.vD) (hZA : Z ≠ Q.vA) : Z ∉ Q.sideDA :=
  harmonicCurve_not_mem_sideAC (Q := Q.rotateDihedral.swapFirstPair)
    (harmonicCurve_swapFirstPair Q.rotateDihedral ▸ harmonicCurve_rotateDihedral Q ▸ hZ) hZD hZA

/-- Distinctness of the constructing lines `(Q.vC ∨ X) ≠ (Q.vD ∨ Y)` in the HC-construction. -/
lemma Quadrangle.join_vC_ne_join_vD_reflection [NonFano P L] {π : Plane P L} (Q : Quadrangle π)
    {X : P} (hX : X ∈ Q.diagAB) (hXA : X ≠ Q.vA) (hXB : X ≠ Q.vB) :
    let Y := lineHarmonicReflection (L := L) Q.vA_ne_vB X
    let hCX : Q.vC ≠ X := fun h ↦ Q.vC_not_mem_diagAB (h ▸ hX)
    let hDY : Q.vD ≠ Y :=
      fun h ↦ Q.vD_not_mem_diagAB (h ▸ lineHarmonicReflection_mem Q.vA_ne_vB hX)
    join (L := L) hCX ≠ join (L := L) hDY := by
  intro Y hCX hDY h
  have hCD : Q.diagCD = join (L := L) hDY := join_eq_of_mem Q.vC_ne_vD
    (by rw [← h]; exact mem_join_left hCX) (mem_join_left hDY)
  have hX_c : X = Q.center := (meetPoint_eq_of_mem Q.diagAB_ne_diagCD _ hX
    (by rw [hCD, ← h]; exact mem_join_right hCX)).symm
  have hY_c : Y = Q.center := (meetPoint_eq_of_mem Q.diagAB_ne_diagCD _
    (lineHarmonicReflection_mem _ hX) (by rw [hCD]; exact mem_join_right hDY)).symm
  exact lineHarmonicReflection_ne_self Q.vA_ne_vB hX hXA hXB (hY_c.trans hX_c.symm)

/-- **HC-construction** (`HarmonicCurves.tex`, Section 3, Eq. (1), lines 191–195): maps
`X ∈ Q.diagAB` to `Q.vA` if `X = Q.vA`, `Q.vB` if `X = Q.vB`, and `(Q.vC ∨ X) ∧ (Q.vD ∨ Y)`
otherwise, where `Y = X · ρ_{Q.vA, Q.vB}`. -/
noncomputable def hcPoint (π : Plane P L) [NonFano P L] (Q : Quadrangle π)
    (X : {X : P // X ∈ Q.diagAB}) : P := by
  classical
  exact if hXA : X.1 = Q.vA then Q.vA
  else if hXB : X.1 = Q.vB then Q.vB
  else
    let Y := lineHarmonicReflection (L := L) Q.vA_ne_vB X.1
    let hCX : Q.vC ≠ X.1 := fun h ↦ Q.vC_not_mem_diagAB (h ▸ X.2)
    let hDY : Q.vD ≠ Y :=
      fun h ↦ Q.vD_not_mem_diagAB (h ▸ lineHarmonicReflection_mem Q.vA_ne_vB X.2)
    meetPoint (Q.join_vC_ne_join_vD_reflection X.2 hXA hXB) (Plane.lines_meet
      (Plane.join_mem Q.vC_mem (Q.diagAB_in_plane _ X.2) hCX)
      (Plane.join_mem Q.vD_mem (Q.diagAB_in_plane _ (lineHarmonicReflection_mem _ X.2)) hDY))

lemma hcPoint_def (π : Plane P L) [NonFano P L] (Q : Quadrangle π)
    (X : {X : P // X ∈ Q.diagAB}) :
    hcPoint π Q X =
      @dite _ (X.1 = Q.vA) (Classical.propDecidable _) (fun _ ↦ Q.vA) (fun hXA ↦
        @dite _ (X.1 = Q.vB) (Classical.propDecidable _) (fun _ ↦ Q.vB) (fun hXB ↦
          let Y := lineHarmonicReflection (L := L) Q.vA_ne_vB X.1
          let hCX : Q.vC ≠ X.1 := fun h ↦ Q.vC_not_mem_diagAB (h ▸ X.2)
          let hDY : Q.vD ≠ Y :=
            fun h ↦ Q.vD_not_mem_diagAB (h ▸ lineHarmonicReflection_mem Q.vA_ne_vB X.2)
          meetPoint (Q.join_vC_ne_join_vD_reflection X.2 hXA hXB) (Plane.lines_meet
            (Plane.join_mem Q.vC_mem (Q.diagAB_in_plane _ X.2) hCX)
            (Plane.join_mem Q.vD_mem
              (Q.diagAB_in_plane _ (lineHarmonicReflection_mem _ X.2)) hDY)))) := by
  unfold hcPoint; congr

@[simp] lemma hcPoint_vA {π : Plane P L} [NonFano P L] (Q : Quadrangle π) :
    hcPoint π Q ⟨Q.vA, Q.vA_mem_diagAB⟩ = Q.vA := by
  rw [hcPoint_def, dite_eq_left rfl]

@[simp] lemma hcPoint_vB {π : Plane P L} [NonFano P L] (Q : Quadrangle π) :
    hcPoint π Q ⟨Q.vB, Q.vB_mem_diagAB⟩ = Q.vB := by
  rw [hcPoint_def, dite_eq_right Q.vA_ne_vB.symm, dite_eq_left rfl]

lemma hcPoint_apply_of_ne {π : Plane P L} [NonFano P L] (Q : Quadrangle π)
    {X : {X : P // X ∈ Q.diagAB}} (hXA : X.1 ≠ Q.vA) (hXB : X.1 ≠ Q.vB) :
    let Y := lineHarmonicReflection (L := L) Q.vA_ne_vB X.1
    let hCX : Q.vC ≠ X.1 := fun h ↦ Q.vC_not_mem_diagAB (h ▸ X.2)
    let hDY : Q.vD ≠ Y :=
      fun h ↦ Q.vD_not_mem_diagAB (h ▸ lineHarmonicReflection_mem Q.vA_ne_vB X.2)
    hcPoint π Q X = meetPoint (Q.join_vC_ne_join_vD_reflection X.2 hXA hXB) (Plane.lines_meet
      (Plane.join_mem Q.vC_mem (Q.diagAB_in_plane _ X.2) hCX)
      (Plane.join_mem Q.vD_mem (Q.diagAB_in_plane _ (lineHarmonicReflection_mem _ X.2)) hDY)) := by
  rw [hcPoint_def, dite_eq_right hXA, dite_eq_right hXB]

lemma hcPoint_mem_join_left {π : Plane P L} [NonFano P L] (Q : Quadrangle π)
    {X : {X : P // X ∈ Q.diagAB}} (hXA : X.1 ≠ Q.vA) (hXB : X.1 ≠ Q.vB) :
    hcPoint π Q X ∈ join (L := L) (fun h : Q.vC = X.1 ↦ Q.vC_not_mem_diagAB (h ▸ X.2)) := by
  rw [hcPoint_apply_of_ne Q hXA hXB]; exact meetPoint_mem_left _ _

lemma hcPoint_mem_join_right {π : Plane P L} [NonFano P L] (Q : Quadrangle π)
    {X : {X : P // X ∈ Q.diagAB}} (hXA : X.1 ≠ Q.vA) (hXB : X.1 ≠ Q.vB) :
    hcPoint π Q X ∈ join (L := L) (fun h : Q.vD = lineHarmonicReflection (L := L) Q.vA_ne_vB X.1 ↦
      Q.vD_not_mem_diagAB (h ▸ lineHarmonicReflection_mem Q.vA_ne_vB X.2)) := by
  rw [hcPoint_apply_of_ne Q hXA hXB]; exact meetPoint_mem_right _ _

lemma hcPoint_mem_plane {π : Plane P L} [NonFano P L] (Q : Quadrangle π)
    (X : {X : P // X ∈ Q.diagAB}) : hcPoint π Q X ∈ π := by
  by_cases hXA : X.1 = Q.vA
  · rw [show X = ⟨Q.vA, Q.vA_mem_diagAB⟩ from Subtype.ext hXA, hcPoint_vA]; exact Q.vA_mem
  · by_cases hXB : X.1 = Q.vB
    · rw [show X = ⟨Q.vB, Q.vB_mem_diagAB⟩ from Subtype.ext hXB, hcPoint_vB]; exact Q.vB_mem
    · exact Plane.join_mem Q.vC_mem (Q.diagAB_in_plane _ X.2)
        (fun h ↦ Q.vC_not_mem_diagAB (h ▸ X.2)) _ (hcPoint_mem_join_left Q hXA hXB)

lemma hcPoint_not_mem_diagAB_of_ne {π : Plane P L} [NonFano P L] (Q : Quadrangle π)
    {X : {X : P // X ∈ Q.diagAB}} (hXA : X.1 ≠ Q.vA) (hXB : X.1 ≠ Q.vB) :
    hcPoint π Q X ∉ Q.diagAB := by
  intro hZ
  by_cases hZX : hcPoint π Q X = X.1
  · exact Q.vD_not_mem_diagAB (line_eq_of_two_mem
      (lineHarmonicReflection_ne_self Q.vA_ne_vB X.2 hXA hXB).symm
      (hZX ▸ hcPoint_mem_join_right Q hXA hXB) (mem_join_right _) X.2
      (lineHarmonicReflection_mem Q.vA_ne_vB X.2) ▸ mem_join_left _)
  · exact Q.vC_not_mem_diagAB (line_eq_of_two_mem hZX (hcPoint_mem_join_left Q hXA hXB)
      (mem_join_right _) hZ X.2 ▸ mem_join_left _)

@[simp] lemma hcPoint_center {π : Plane P L} [NonFano P L] (Q : Quadrangle π) :
    hcPoint π Q ⟨Q.center, Q.center_mem_diagAB⟩ = Q.vD := by
  rw [hcPoint_apply_of_ne Q Q.center_ne_vA Q.center_ne_vB]
  refine meetPoint_eq_of_mem _ _ ?_ (mem_join_left _)
  rw [join_eq_of_mem Q.center_ne_vC.symm Q.vC_mem_diagCD Q.center_mem_diagCD]
  exact Q.vD_mem_diagCD

lemma Quadrangle.tangentMeetCD_ne_vA [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentMeetCD ≠ Q.vA := fun h ↦ Q.tangentC_ne_sideAC
  (line_eq_of_two_mem Q.vA_ne_vC (h ▸ Q.tangentMeetCD_mem_tangentC) Q.vC_mem_tangentC
    (mem_join_left _) (mem_join_right _))

lemma Quadrangle.tangentMeetCD_ne_vB [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    Q.tangentMeetCD ≠ Q.vB := fun h ↦ Q.tangentC_ne_sideCB
  (line_eq_of_two_mem Q.vC_ne_vB Q.vC_mem_tangentC (h ▸ Q.tangentMeetCD_mem_tangentC)
    (mem_join_left _) (mem_join_right _))

lemma lineHarmonicReflection_tangentMeetCD [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    lineHarmonicReflection (L := L) Q.vA_ne_vB Q.tangentMeetCD = Q.center :=
  ((eq_lineHarmonicReflection_iff Q.vA_ne_vB Q.tangentMeetCD_mem_diagAB).mpr
    (isHarmonicSet_swap_second_pair.mp Q.isHarmonicSet_tangentMeetCD)).symm

@[simp] lemma hcPoint_tangentMeetCD [NonFano P L] {π : Plane P L} (Q : Quadrangle π) :
    hcPoint π Q ⟨Q.tangentMeetCD, Q.tangentMeetCD_mem_diagAB⟩ = Q.vC := by
  rw [hcPoint_apply_of_ne Q Q.tangentMeetCD_ne_vA Q.tangentMeetCD_ne_vB]
  refine meetPoint_eq_of_mem _ _ (mem_join_left _) ?_
  have hY := lineHarmonicReflection_tangentMeetCD Q
  have hD_cen : Q.vD ≠ lineHarmonicReflection (L := L) Q.vA_ne_vB Q.tangentMeetCD := fun h ↦
    Q.vD_not_mem_diagAB (h ▸ lineHarmonicReflection_mem Q.vA_ne_vB Q.tangentMeetCD_mem_diagAB)
  rw [join_eq_of_mem hD_cen Q.vD_mem_diagCD (hY ▸ Q.center_mem_diagCD)]
  exact Q.vC_mem_diagCD

/-- Every point produced by the HC-construction lies on the harmonic curve `harmonicCurve π Q`. -/
theorem hcPoint_mem_harmonicCurve [NonFano P L] {π : Plane P L} (Q : Quadrangle π)
    (X : {X : P // X ∈ Q.diagAB}) : hcPoint π Q X ∈ harmonicCurve π Q := by
  by_cases hXA : X.1 = Q.vA
  · rw [show X = ⟨Q.vA, Q.vA_mem_diagAB⟩ from Subtype.ext hXA, hcPoint_vA]
    exact vA_mem_harmonicCurve Q
  · by_cases hXB : X.1 = Q.vB
    · rw [show X = ⟨Q.vB, Q.vB_mem_diagAB⟩ from Subtype.ext hXB, hcPoint_vB]
      exact vB_mem_harmonicCurve Q
    · let Z := hcPoint π Q X
      have hZπ : Z ∈ π := hcPoint_mem_plane Q X
      have hZ_not : Z ∉ Q.diagAB := hcPoint_not_mem_diagAB_of_ne Q hXA hXB
      refine (mem_harmonicCurve_iff).mpr ⟨hZπ, Or.inr (Or.inr (Or.inr (Or.inr fun hZA hZC hZB hZD ↦
        ?_)))⟩
      have hharm := isHarmonicSet_lineHarmonicReflection Q.vA_ne_vB X.2
      have hproj := project_harmonicSet hharm Q.vA_ne_vB Q.diagAB_in_plane hZπ hZ_not
      have hZX : Z ≠ X.1 := fun h ↦ hZ_not (h ▸ X.2)
      have hZY : Z ≠ lineHarmonicReflection (L := L) Q.vA_ne_vB X.1 :=
        fun h ↦ hZ_not (h ▸ lineHarmonicReflection_mem Q.vA_ne_vB X.2)
      have hZC_eq : join (L := L) (fun h : Z = X.1 ↦ hZ_not (by rw [h]; exact hharm.mem_join.1)) =
          join (L := L) hZC :=
        (line_eq_of_two_mem hZX (mem_join_left _) (mem_join_right _)
          (hcPoint_mem_join_left Q hXA hXB) (mem_join_right _)).trans
          (line_eq_of_two_mem hZC (hcPoint_mem_join_left Q hXA hXB) (mem_join_left _)
            (mem_join_left _) (mem_join_right _))
      have hZD_eq : join (L := L) (fun h : Z = lineHarmonicReflection (L := L) Q.vA_ne_vB X.1 ↦
            hZ_not (by rw [h]; exact hharm.mem_join.2)) = join (L := L) hZD :=
        (line_eq_of_two_mem hZY (mem_join_left _) (mem_join_right _)
          (hcPoint_mem_join_right Q hXA hXB) (mem_join_right _)).trans
          (line_eq_of_two_mem hZD (hcPoint_mem_join_right Q hXA hXB) (mem_join_left _)
            (mem_join_left _) (mem_join_right _))
      rwa [hZC_eq, hZD_eq] at hproj

private lemma tangentMeetAB_not_collinear [NonFano P L] {π : Plane P L} (Q : Quadrangle π)
    {X Y : P} (hX : X ∈ Q.diagAB) (hY : Y ∈ Q.diagAB) (hXY : X ≠ Y) :
    ¬ Collinear (L := L) Q.tangentMeetAB X Y := by
  rintro ⟨l, h1, h2, h3⟩
  exact Q.tangentMeetAB_not_mem_diagAB
    ((join_eq_of_mem hXY h2 h3).symm.trans (join_eq_of_mem hXY hX hY) ▸ h1)

lemma Quadrangle.reflection_ne_tangentMeetAB [NonFano P L] {π : Plane P L} (Q : Quadrangle π)
    {X : P} (hX : X ∈ Q.diagAB) :
    Q.tangentMeetAB ≠ lineHarmonicReflection (L := L) Q.vA_ne_vB X :=
  fun h ↦ Q.tangentMeetAB_not_mem_diagAB (h ▸ lineHarmonicReflection_mem Q.vA_ne_vB hX)

lemma Quadrangle.not_mem_join_tangentMeetAB_reflection [NonFano P L] {π : Plane P L}
    (Q : Quadrangle π) {X : P} (hX : X ∈ Q.diagAB) (hXA : X ≠ Q.vA) (hXB : X ≠ Q.vB) :
    X ∉ join (L := L) (Q.reflection_ne_tangentMeetAB hX) := fun h ↦
  Q.tangentMeetAB_not_mem_diagAB <| by
    have hline : join (L := L) (Q.reflection_ne_tangentMeetAB hX) = Q.diagAB :=
      (join_eq_of_mem (lineHarmonicReflection_ne_self Q.vA_ne_vB hX hXA hXB)
        (mem_join_right _) h).symm.trans
        (join_eq_of_mem _ (lineHarmonicReflection_mem Q.vA_ne_vB hX) hX)
    exact hline ▸ mem_join_left _

/-- **A-construction formula** (`HarmonicCurves.tex`, Section 3, proof of `Lemma_Dualidad` and
Eq. (2), lines 209–215): for `X ∈ Q.diagAB \ {Q.vA, Q.vB}`, letting
`x = Q.tangentMeetAB ∨ (X · ρ_{Q.vA, Q.vB})`, we have `hcPoint π Q X = Q.vC · ρ_{X, x}`. -/
theorem hcPoint_eq_planeHarmonicReflection [NonFano P L] {π : Plane P L} (Q : Quadrangle π)
    {X : {X : P // X ∈ Q.diagAB}} (hXA : X.1 ≠ Q.vA) (hXB : X.1 ≠ Q.vB) :
    hcPoint π Q X = planeHarmonicReflection (Q.diagAB_in_plane _ X.2)
      (Plane.join_mem Q.tangentMeetAB_mem_plane
        (Q.diagAB_in_plane _ (lineHarmonicReflection_mem Q.vA_ne_vB X.2))
        (Q.reflection_ne_tangentMeetAB X.2))
      (Q.not_mem_join_tangentMeetAB_reflection X.2 hXA hXB) Q.vC := by
  let Y := lineHarmonicReflection (L := L) Q.vA_ne_vB X.1
  have hY : Y ∈ Q.diagAB := lineHarmonicReflection_mem Q.vA_ne_vB X.2
  have hXY : X.1 ≠ Y := (lineHarmonicReflection_ne_self Q.vA_ne_vB X.2 hXA hXB).symm
  have hnc := tangentMeetAB_not_collinear Q X.2 hY hXY
  have hcomp := kleinsTriangle_comp_ca Q.tangentMeetAB_mem_plane
    (Q.diagAB_in_plane _ X.2) (Q.diagAB_in_plane _ hY) hnc Q.vC
  have hinner : planeHarmonicReflection Q.tangentMeetAB_mem_plane
      (Plane.join_mem (Q.diagAB_in_plane _ X.2) (Q.diagAB_in_plane _ hY)
        (ne_of_not_collinear hnc).2.2)
      (not_mem_join_BC_of_not_collinear hnc) Q.vC = Q.vD :=
    (planeHarmonicReflection_mirror_congr Q.tangentMeetAB_mem_plane _ _ Q.diagAB_in_plane
      Q.tangentMeetAB_not_mem_diagAB (join_eq_of_mem _ X.2 hY) Q.vC).trans
      Q.vD_eq_planeHarmonicReflection_vC.symm
  rw [hinner] at hcomp
  let Z₀ := planeHarmonicReflection (Q.diagAB_in_plane _ X.2)
    (Plane.join_mem Q.tangentMeetAB_mem_plane (Q.diagAB_in_plane _ hY)
      (Q.reflection_ne_tangentMeetAB X.2))
    (Q.not_mem_join_tangentMeetAB_reflection X.2 hXA hXB) Q.vC
  have hCX : Q.vC ≠ X.1 := fun h ↦ Q.vC_not_mem_diagAB (h ▸ X.2)
  have hDY : Q.vD ≠ Y := fun h ↦ Q.vD_not_mem_diagAB (h ▸ hY)
  have hZ₀_dy : Z₀ ∈ join (L := L) hDY := by
    have hcomp' : Z₀ = planeHarmonicReflection (Q.diagAB_in_plane _ hY)
        (Plane.join_mem Q.tangentMeetAB_mem_plane (Q.diagAB_in_plane _ X.2)
          (ne_of_not_collinear hnc).1)
        (not_mem_join_AB_of_not_collinear hnc) Q.vD := hcomp.symm
    rw [hcomp']; exact planeHarmonicReflection_mem_join _ _ _ Q.vD_mem hDY
  rw [hcPoint_apply_of_ne Q hXA hXB]
  exact meetPoint_eq_of_mem _ _ (planeHarmonicReflection_mem_join _ _ _ Q.vC_mem hCX) hZ₀_dy

/-- **HC-parametrization bijection** (`HarmonicCurves.tex`, Section 3, lines 191–196):
the HC-construction gives `{X : P // X ∈ Q.diagAB} ≃ {Z : P // Z ∈ harmonicCurve π Q}`. -/
noncomputable def hcPointEquiv (π : Plane P L) [NonFano P L] (Q : Quadrangle π) :
    {X : P // X ∈ Q.diagAB} ≃ {Z : P // Z ∈ harmonicCurve π Q} := by
  classical
  refine
    { toFun := fun X ↦ ⟨hcPoint π Q X, hcPoint_mem_harmonicCurve Q X⟩
      invFun := fun Z ↦
        if hZC : Z.1 = Q.vC then ⟨Q.tangentMeetCD, Q.tangentMeetCD_mem_diagAB⟩
        else
          have hne : Q.diagAB ≠ join (L := L) (Ne.symm hZC) :=
            fun h ↦ Q.vC_not_mem_diagAB (h ▸ mem_join_left (Ne.symm hZC))
          ⟨meetPoint hne (Plane.lines_meet Q.diagAB_in_plane
              (Plane.join_mem Q.vC_mem (harmonicCurve_subset_plane Z.2) (Ne.symm hZC))),
            meetPoint_mem_left _ _⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro ⟨x, hx⟩; apply Subtype.ext; dsimp only
    by_cases hXQcd : x = Q.tangentMeetCD
    · subst hXQcd; rw [dite_eq_left (hcPoint_tangentMeetCD Q)]
    · by_cases hXA : x = Q.vA
      · subst hXA
        have hpt : hcPoint π Q ⟨Q.vA, hx⟩ = Q.vA := hcPoint_vA Q
        have hne : hcPoint π Q ⟨Q.vA, hx⟩ ≠ Q.vC := ne_of_eq_of_ne hpt Q.vA_ne_vC
        rw [dite_eq_right hne]; dsimp only
        exact meetPoint_eq_of_mem
          (fun h : Q.diagAB = join (L := L) (Ne.symm hne) ↦
            Q.vC_not_mem_diagAB (h ▸ mem_join_left (Ne.symm hne)))
          (Plane.lines_meet Q.diagAB_in_plane (Plane.join_mem Q.vC_mem
            (harmonicCurve_subset_plane (hcPoint_mem_harmonicCurve Q ⟨Q.vA, hx⟩))
            (Ne.symm hne)))
          hx ((congrArg (· ∈ join (L := L) (Ne.symm hne)) hpt).mp (mem_join_right (Ne.symm hne)))
      · by_cases hXB : x = Q.vB
        · subst hXB
          have hpt : hcPoint π Q ⟨Q.vB, hx⟩ = Q.vB := hcPoint_vB Q
          have hne : hcPoint π Q ⟨Q.vB, hx⟩ ≠ Q.vC := ne_of_eq_of_ne hpt Q.vC_ne_vB.symm
          rw [dite_eq_right hne]; dsimp only
          exact meetPoint_eq_of_mem
            (fun h : Q.diagAB = join (L := L) (Ne.symm hne) ↦
              Q.vC_not_mem_diagAB (h ▸ mem_join_left (Ne.symm hne)))
            (Plane.lines_meet Q.diagAB_in_plane (Plane.join_mem Q.vC_mem
              (harmonicCurve_subset_plane (hcPoint_mem_harmonicCurve Q ⟨Q.vB, hx⟩))
              (Ne.symm hne)))
            hx ((congrArg (· ∈ join (L := L) (Ne.symm hne)) hpt).mp (mem_join_right (Ne.symm hne)))
        · have hZC : hcPoint π Q ⟨x, hx⟩ ≠ Q.vC := fun h ↦ by
            have h2 := hcPoint_mem_join_right Q (X := ⟨x, hx⟩) hXA hXB
            have hl : join (L := L) (fun h' : Q.vD = lineHarmonicReflection (L := L)
                  Q.vA_ne_vB x ↦ Q.vD_not_mem_diagAB (h' ▸ lineHarmonicReflection_mem _ hx)) =
                Q.diagCD := (join_eq_of_mem Q.vC_ne_vD (h ▸ h2) (mem_join_left _)).symm
            have hY_cen : lineHarmonicReflection (L := L) Q.vA_ne_vB x = Q.center :=
              Configuration.PartialLinear.eq_of_ne_line Q.diagAB_ne_diagCD
                (lineHarmonicReflection_mem _ hx) Q.center_mem_diagAB
                (hl ▸ mem_join_right _) Q.center_mem_diagCD
            exact hXQcd (by
              rw [← lineHarmonicReflection_involutive (L := L) Q.vA_ne_vB x, hY_cen,
                ← lineHarmonicReflection_tangentMeetCD Q,
                lineHarmonicReflection_involutive (L := L) Q.vA_ne_vB])
          rw [dite_eq_right hZC]; dsimp only
          exact meetPoint_eq_of_mem
            (fun h : Q.diagAB = join (L := L) (Ne.symm hZC) ↦
              Q.vC_not_mem_diagAB (h ▸ mem_join_left (Ne.symm hZC)))
            (Plane.lines_meet Q.diagAB_in_plane (Plane.join_mem Q.vC_mem
              (harmonicCurve_subset_plane (hcPoint_mem_harmonicCurve Q ⟨x, hx⟩)) (Ne.symm hZC)))
            hx (mem_join_of_mem (Ne.symm hZC) (mem_join_left _)
              (hcPoint_mem_join_left Q (X := ⟨x, hx⟩) hXA hXB) (mem_join_right _))
  · intro ⟨Z, hZ⟩; apply Subtype.ext; dsimp only
    by_cases hZC : Z = Q.vC
    · subst hZC; rw [dite_eq_left rfl, hcPoint_tangentMeetCD]
    · rw [dite_eq_right hZC]
      have hne : Q.diagAB ≠ join (L := L) (Ne.symm hZC) :=
        fun h ↦ Q.vC_not_mem_diagAB (h ▸ mem_join_left _)
      let lCZ := join (L := L) (Ne.symm hZC)
      have hlCZ_π : LineInPlane lCZ π :=
        Plane.join_mem Q.vC_mem (harmonicCurve_subset_plane hZ) (Ne.symm hZC)
      let X := meetPoint hne (Plane.lines_meet Q.diagAB_in_plane hlCZ_π)
      have hX_diag : X ∈ Q.diagAB := meetPoint_mem_left _ _
      have hX_lCZ : X ∈ lCZ := meetPoint_mem_right _ _
      by_cases hZA : Z = Q.vA
      · have hXA : X = Q.vA := meetPoint_eq_of_mem _ _ Q.vA_mem_diagAB (hZA ▸ mem_join_right _)
        rw [show (⟨X, hX_diag⟩ : {X : P // X ∈ Q.diagAB}) = ⟨Q.vA, Q.vA_mem_diagAB⟩ from
          Subtype.ext hXA, hcPoint_vA, hZA]
      · by_cases hZB : Z = Q.vB
        · have hXB : X = Q.vB := meetPoint_eq_of_mem _ _ Q.vB_mem_diagAB (hZB ▸ mem_join_right _)
          rw [show (⟨X, hX_diag⟩ : {X : P // X ∈ Q.diagAB}) = ⟨Q.vB, Q.vB_mem_diagAB⟩ from
            Subtype.ext hXB, hcPoint_vB, hZB]
        · by_cases hZD : Z = Q.vD
          · have hXc : X = Q.center := meetPoint_eq_of_mem hne
              (Plane.lines_meet Q.diagAB_in_plane hlCZ_π) Q.center_mem_diagAB
              (mem_join_of_mem (Ne.symm hZC) Q.vC_mem_diagCD (hZD ▸ Q.vD_mem_diagCD)
                Q.center_mem_diagCD)
            rw [show (⟨X, hX_diag⟩ : {X : P // X ∈ Q.diagAB}) = ⟨Q.center, Q.center_mem_diagAB⟩
              from Subtype.ext hXc, hcPoint_center, hZD]
          · have hXA : X ≠ Q.vA := fun h ↦ harmonicCurve_not_mem_sideAC hZ hZA hZC
              (mem_join_of_mem Q.vA_ne_vC (h ▸ hX_lCZ) (mem_join_left _) (mem_join_right _))
            have hXB : X ≠ Q.vB := fun h ↦ harmonicCurve_not_mem_sideCB hZ hZC hZB
              (mem_join_of_mem Q.vC_ne_vB (mem_join_left _) (h ▸ hX_lCZ) (mem_join_right _))
            have hZ_not : Z ∉ Q.diagAB := harmonicCurve_not_mem_diagAB hZ hZA hZB
            have hp : IsHarmonicPencil π (join (L := L) hZA) (join (L := L) hZC)
                (join (L := L) hZB) (join (L := L) hZD) := by
              rcases ((mem_harmonicCurve_iff).mp hZ).2 with h | h | h | h | hp
              exacts [absurd h hZA, absurd h hZC, absurd h hZB, absurd h hZD, hp hZA hZC hZB hZD]
            have hcut := cut_harmonicPencil hp Q.diagAB_in_plane (mem_join_left hZA)
              (mem_join_left hZC) (mem_join_left hZB) (mem_join_left hZD) hZ_not
            have hmA : meetPoint (fun h : Q.diagAB = join (L := L) hZA ↦
                hZ_not (by rw [h]; exact mem_join_left _))
                (Plane.lines_meet Q.diagAB_in_plane hp.1) = Q.vA :=
              meetPoint_eq_of_mem _ _ Q.vA_mem_diagAB (mem_join_right hZA)
            have hmC : meetPoint (fun h : Q.diagAB = join (L := L) hZC ↦
                hZ_not (by rw [h]; exact mem_join_left _))
                (Plane.lines_meet Q.diagAB_in_plane hp.2.1) = X :=
              meetPoint_eq_of_mem _ _ hX_diag (join_comm (L := L) hZC ▸ hX_lCZ)
            have hmB : meetPoint (fun h : Q.diagAB = join (L := L) hZB ↦
                hZ_not (by rw [h]; exact mem_join_left _))
                (Plane.lines_meet Q.diagAB_in_plane hp.2.2.1) = Q.vB :=
              meetPoint_eq_of_mem _ _ Q.vB_mem_diagAB (mem_join_right hZB)
            rw [hmA, hmC, hmB] at hcut
            have hY'_eq : meetPoint (fun h : Q.diagAB = join (L := L) hZD ↦
                hZ_not (by rw [h]; exact mem_join_left _))
                (Plane.lines_meet Q.diagAB_in_plane hp.2.2.2.1) =
                lineHarmonicReflection (L := L) Q.vA_ne_vB X :=
              (eq_lineHarmonicReflection_iff Q.vA_ne_vB hX_diag).mpr hcut
            rw [hcPoint_apply_of_ne Q (X := ⟨X, hX_diag⟩) hXA hXB]
            exact meetPoint_eq_of_mem _ _
              (mem_join_of_mem _ (mem_join_left _) hX_lCZ (mem_join_right _))
              (mem_join_of_mem _ (mem_join_right hZD) (hY'_eq ▸ meetPoint_mem_right _ _)
                (mem_join_left hZD))

@[simp] lemma hcPointEquiv_apply {π : Plane P L} [NonFano P L] (Q : Quadrangle π)
    (X : {X : P // X ∈ Q.diagAB}) : (hcPointEquiv π Q X : P) = hcPoint π Q X := by
  unfold hcPointEquiv; rfl

@[simp] lemma hcPointEquiv_symm_vA {π : Plane P L} [NonFano P L] (Q : Quadrangle π) :
    (hcPointEquiv π Q).symm ⟨Q.vA, vA_mem_harmonicCurve Q⟩ = ⟨Q.vA, Q.vA_mem_diagAB⟩ :=
  (Equiv.symm_apply_eq _).mpr (Subtype.ext (hcPoint_vA Q).symm)

@[simp] lemma hcPointEquiv_symm_vB {π : Plane P L} [NonFano P L] (Q : Quadrangle π) :
    (hcPointEquiv π Q).symm ⟨Q.vB, vB_mem_harmonicCurve Q⟩ = ⟨Q.vB, Q.vB_mem_diagAB⟩ :=
  (Equiv.symm_apply_eq _).mpr (Subtype.ext (hcPoint_vB Q).symm)

@[simp] lemma hcPointEquiv_symm_vC {π : Plane P L} [NonFano P L] (Q : Quadrangle π) :
    (hcPointEquiv π Q).symm ⟨Q.vC, vC_mem_harmonicCurve Q⟩ =
      ⟨Q.tangentMeetCD, Q.tangentMeetCD_mem_diagAB⟩ :=
  (Equiv.symm_apply_eq _).mpr (Subtype.ext (hcPoint_tangentMeetCD Q).symm)

@[simp] lemma hcPointEquiv_symm_vD {π : Plane P L} [NonFano P L] (Q : Quadrangle π) :
    (hcPointEquiv π Q).symm ⟨Q.vD, vD_mem_harmonicCurve Q⟩ = ⟨Q.center, Q.center_mem_diagAB⟩ :=
  (Equiv.symm_apply_eq _).mpr (Subtype.ext (hcPoint_center Q).symm)

/-- Vertex-tangent incidence uniqueness at `Q.vA`: the only point of `harmonicCurve π Q` lying
on `Q.tangentA` is `Q.vA`. -/
theorem eq_vA_of_mem_harmonicCurve_mem_tangentA [NonFano P L] {π : Plane P L} {Q : Quadrangle π}
    {Z : P} (hZ : Z ∈ harmonicCurve π Q) (hZa : Z ∈ Q.tangentA) : Z = Q.vA := by
  by_contra hZA
  have hZC : Z ≠ Q.vC := fun h ↦ Q.tangentA_ne_sideAC
    (line_eq_of_two_mem Q.vA_ne_vC Q.vA_mem_tangentA (h ▸ hZa) (mem_join_left _) (mem_join_right _))
  have hZB : Z ≠ Q.vB := fun h ↦ Q.tangentA_ne_diagAB
    (line_eq_of_two_mem Q.vA_ne_vB Q.vA_mem_tangentA (h ▸ hZa) (mem_join_left _) (mem_join_right _))
  have hZD : Z ≠ Q.vD := fun h ↦ Q.tangentA_ne_sideDA
    (line_eq_of_two_mem Q.vD_ne_vA (h ▸ hZa) Q.vA_mem_tangentA (mem_join_left _) (mem_join_right _))
  have hZ_ac := harmonicCurve_not_mem_sideAC hZ hZA hZC
  have hZ_ab := harmonicCurve_not_mem_diagAB hZ hZA hZB
  have hZ_cd := harmonicCurve_not_mem_diagCD hZ hZC hZD
  have hpZ : IsHarmonicPencil π (join (L := L) hZA) (join (L := L) hZC)
      (join (L := L) hZB) (join (L := L) hZD) := by
    rcases ((mem_harmonicCurve_iff).mp hZ).2 with h | h | h | h | hp
    exacts [absurd h hZA, absurd h hZC, absurd h hZB, absurd h hZD, hp hZA hZC hZB hZD]
  let lCZ := join (L := L) hZC
  let X := meetPoint (fun h : Q.diagAB = lCZ ↦ hZ_ab (by rw [h]; exact mem_join_left _))
    (Plane.lines_meet Q.diagAB_in_plane hpZ.2.1)
  let Y := meetPoint
    (fun h : Q.diagAB = join (L := L) hZD ↦ hZ_ab (by rw [h]; exact mem_join_left _))
    (Plane.lines_meet Q.diagAB_in_plane hpZ.2.2.2.1)
  have hcutZ : IsHarmonicSet (L := L) Q.vA X Q.vB Y := by
    have hcut := cut_harmonicPencil hpZ Q.diagAB_in_plane (mem_join_left hZA)
      (mem_join_left hZC) (mem_join_left hZB) (mem_join_left hZD) hZ_ab
    have hmA : meetPoint (fun h : Q.diagAB = join (L := L) hZA ↦
        hZ_ab (by rw [h]; exact mem_join_left _)) (Plane.lines_meet Q.diagAB_in_plane hpZ.1) =
        Q.vA := meetPoint_eq_of_mem _ _ Q.vA_mem_diagAB (mem_join_right hZA)
    have hmB : meetPoint (fun h : Q.diagAB = join (L := L) hZB ↦
        hZ_ab (by rw [h]; exact mem_join_left _)) (Plane.lines_meet Q.diagAB_in_plane hpZ.2.2.1) =
        Q.vB := meetPoint_eq_of_mem _ _ Q.vB_mem_diagAB (mem_join_right hZB)
    rwa [hmA, hmB] at hcut
  have hvA_not_lCZ : Q.vA ∉ lCZ := fun h ↦ hZ_ac
    (mem_join_of_mem Q.vA_ne_vC h (mem_join_right hZC) (mem_join_left hZC))
  let Pda := meetPoint (fun h : lCZ = Q.sideDA ↦ hvA_not_lCZ (by rw [h]; exact mem_join_right _))
    (Plane.lines_meet hpZ.2.1 Q.sideDA_in_plane)
  have hcutA : IsHarmonicSet (L := L) Q.vC X Pda Z := by
    have hcut := cut_harmonicPencil Q.isHarmonicPencil_tangentA hpZ.2.1
      (mem_join_left Q.vA_ne_vC) Q.vA_mem_diagAB (mem_join_right Q.vD_ne_vA)
      Q.vA_mem_tangentA hvA_not_lCZ
    have hc1 : meetPoint (fun h : lCZ = Q.sideAC ↦ hvA_not_lCZ
        (by rw [h]; exact mem_join_left Q.vA_ne_vC))
        (Plane.lines_meet hpZ.2.1 Q.sideAC_in_plane) = Q.vC :=
      meetPoint_eq_of_mem _ _ (mem_join_right hZC) (mem_join_right Q.vA_ne_vC)
    have hc2 : meetPoint (fun h : lCZ = Q.diagAB ↦ hvA_not_lCZ (by rw [h]; exact Q.vA_mem_diagAB))
        (Plane.lines_meet hpZ.2.1 Q.diagAB_in_plane) = X :=
      meetPoint_eq_of_mem _ _ (meetPoint_mem_right _ _) (meetPoint_mem_left _ _)
    have hc4 : meetPoint (fun h : lCZ = Q.tangentA ↦
        hvA_not_lCZ (by rw [h]; exact Q.vA_mem_tangentA))
        (Plane.lines_meet hpZ.2.1 Q.tangentA_in_plane) = Z :=
      meetPoint_eq_of_mem _ _ (mem_join_left hZC) hZa
    rwa [hc1, hc2, hc4] at hcut
  have hvD_not_lCZ : Q.vD ∉ lCZ := fun h ↦ hZ_cd
    (mem_join_of_mem Q.vC_ne_vD (mem_join_right hZC) h (mem_join_left hZC))
  have hprojD : IsHarmonicSet (L := L) Q.center X Q.vA Y :=
    centralProj_preserves_harmonicSet (D₂ := Y) hpZ.2.1 Q.diagAB_in_plane Q.vD_mem
      hvD_not_lCZ Q.vD_not_mem_diagAB (mem_join_right hZC) (meetPoint_mem_right _ _)
      (meetPoint_mem_left _ _) (mem_join_left hZC) Q.center_mem_diagAB (meetPoint_mem_left _ _)
      Q.vA_mem_diagAB (meetPoint_mem_left _ _)
      (mem_join_of_mem (fun h : Q.vD = Q.vC ↦ hvD_not_lCZ (by rw [h]; exact mem_join_right hZC))
        Q.vD_mem_diagCD Q.vC_mem_diagCD Q.center_mem_diagCD)
      (mem_join_right _)
      (mem_join_of_mem (fun h : Q.vD = Pda ↦ hvD_not_lCZ (by rw [h]; exact meetPoint_mem_left _ _))
        (mem_join_left Q.vD_ne_vA) (meetPoint_mem_right _ _) (mem_join_right Q.vD_ne_vA))
      (mem_join_of_mem (fun h : Q.vD = Z ↦ hvD_not_lCZ (by rw [h]; exact mem_join_left hZC))
        (mem_join_right hZD) (mem_join_left hZD) (meetPoint_mem_right _ _))
      hcutA
  have hXA : X ≠ Q.vA := fun h ↦ hvA_not_lCZ (h ▸ meetPoint_mem_right _ _)
  have hXB : X ≠ Q.vB := fun h ↦ by
    have hY_B := harmonicSet_unique (h ▸ hcutZ) (isHarmonicSet_right Q.vA_ne_vB)
    exact (hY_B ▸ hprojD).ne_of_ne_endpoints (h ▸ Q.center_ne_vB.symm)
      (h ▸ Q.vA_ne_vB.symm) h.symm
  have hXcen : X ≠ Q.center := fun h ↦ by
    have hY_cen := harmonicSet_unique (h ▸ hprojD) (isHarmonicSet_left Q.center_ne_vA)
    exact (hY_cen ▸ hcutZ).ne_of_ne_endpoints (h ▸ Q.center_ne_vA) (h ▸ Q.center_ne_vB) h.symm
  have hXY : X ≠ Y := (hcutZ.ne_of_ne_endpoints hXA hXB).symm
  have h1 := (isHarmonicSet_swap_pairs Q.vA_ne_vB hXA hXB).mp hcutZ
  have h2 := (isHarmonicSet_swap_pairs Q.center_ne_vA hXcen hXA).mp hprojD
  have hB_eq : Q.vB = lineHarmonicReflection (L := L) hXY Q.vA :=
    (eq_lineHarmonicReflection_iff hXY h1.mem_join.1).mpr h1
  have hA_eq : Q.vA = lineHarmonicReflection (L := L) hXY Q.center :=
    (eq_lineHarmonicReflection_iff hXY h2.mem_join.1).mpr h2
  rw [hA_eq, lineHarmonicReflection_involutive (L := L) hXY Q.center] at hB_eq
  exact Q.center_ne_vB hB_eq.symm

/-- Vertex-tangent incidence uniqueness at `Q.vB`. -/
theorem eq_vB_of_mem_harmonicCurve_mem_tangentB [NonFano P L] {π : Plane P L} {Q : Quadrangle π}
    {Z : P} (hZ : Z ∈ harmonicCurve π Q) (hZb : Z ∈ Q.tangentB) : Z = Q.vB :=
  eq_vA_of_mem_harmonicCurve_mem_tangentA (harmonicCurve_swapFirstPair Q ▸ hZ)
    (Q.tangentA_swapFirstPair ▸ hZb)

/-- Vertex-tangent incidence uniqueness at `Q.vC`. -/
theorem eq_vC_of_mem_harmonicCurve_mem_tangentC [NonFano P L] {π : Plane P L} {Q : Quadrangle π}
    {Z : P} (hZ : Z ∈ harmonicCurve π Q) (hZc : Z ∈ Q.tangentC) : Z = Q.vC :=
  eq_vA_of_mem_harmonicCurve_mem_tangentA (harmonicCurve_rotateDihedral Q ▸ hZ)
    (Q.tangentA_rotateDihedral ▸ hZc)

/-- Vertex-tangent incidence uniqueness at `Q.vD`. -/
theorem eq_vD_of_mem_harmonicCurve_mem_tangentD [NonFano P L] {π : Plane P L} {Q : Quadrangle π}
    {Z : P} (hZ : Z ∈ harmonicCurve π Q) (hZd : Z ∈ Q.tangentD) : Z = Q.vD :=
  eq_vB_of_mem_harmonicCurve_mem_tangentB (harmonicCurve_rotateDihedral Q ▸ hZ)
    (Q.tangentB_rotateDihedral ▸ hZd)

end HCConstruction

end Papers.arxiv_2410_16667
