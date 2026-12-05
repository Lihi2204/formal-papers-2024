module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Lydia Mirabel
   Mendoza-Cadena, "On the Complexity of Inverse Bivariate Multi-unit Assignment Valuation
   Problems", arXiv:2406.06152, https://arxiv.org/abs/2406.06152. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06152.AssignmentCharacterization

/-!
# Hexagonalizations and Linear Programming for `Inverse-Hexagon`

Formalizes Section 4 of Bérczi and Mendoza-Cadena, *On the Complexity of Inverse Bivariate
Multi-unit Assignment Valuation Problems*:

- **Hexagonalizations and feasibility**: `IsHexagonalization`, `IsFeasibleHexagonalization`,
  `IsTileUnionOf`, `hexUnionClosure`, covering of $T_\Phi$, equivalence between pairwise
  unit-triangle disjointness and disjointness of convex-hull interiors
  `interior (convexHull ℝ (intProdToReal '' _))`, and the fact that the two-dimensional maximizer
  sets of any assignment valuation form a feasible hexagonalization
  (`isFeasibleHexagonalization_twoDimMaximizers`).
- **Union-closure type preservation** (`lem:closure`): `lemma_closure_typeIndex`,
  `lemma_closure_lenLV_sub_lenRV`, and `lemma_closure`.
- **Point-containment bound**: every lattice point belongs to at most six tiles of a
  hexagonalization (`card_hexagons_containing_le_six`), the origin $(0, 0)$ belongs to at most
  one (`card_hexagons_containing_zero_le_one`), and hence
  $(\sum_{i} |H_i|) + 1 \le 6 |T_\Phi|$ (`sum_card_hexagons_add_one_le`).
- **`Inverse-Hexagon` and its LP formulations**: `IsInverseHexagonFeasible`,
  `IsInverseHexagonOptimalL1`, `IsInverseHexagonOptimalLinf`, LP feasibility equivalence
  (`isInverseHexagonFeasible_iff_exists_dp`), and the polynomial-size mixed-form linear
  programming formulations under the $\ell_1$- and $\ell_\infty$-norms (`inverseHexagon_lp_l1`,
  `inverseHexagon_lp_linf`).

All proofs use standard Lean axioms.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2406_06152

/-! ### Part 1: Hexagonalizations, Interior Disjointness, and Maximizer Families -/

/-- A hexagonalization of the triangular grid $T_\Phi$ ($\Phi > 0$) is a finite family
$\mathcal{H} = \{H_i\}_{i=1}^q$ of two-dimensional $M^\natural$-convex subsets of $T_\Phi$
that are internally disjoint (pairwise disjoint elementary unit triangles) and cover every
elementary unit triangle of $T_\Phi$. -/
def IsHexagonalization (Φ : ℤ) {q : ℕ} (H : Fin q → Finset (ℤ × ℤ)) : Prop :=
  (∀ i : Fin q,
    H i ⊆ triangleGrid Φ ∧
    IsMNaturalConvexSet2D (H i : Set (ℤ × ℤ)) ∧
    IsTwoDimensional (H i)) ∧
  (∀ i j : Fin q, i ≠ j →
    Disjoint (lowerTriAnchors (H i)) (lowerTriAnchors (H j)) ∧
    Disjoint (upperTriAnchors (H i)) (upperTriAnchors (H j))) ∧
  (∀ a b : ℤ, 0 ≤ a → 0 ≤ b → a + b ≤ Φ - 1 →
    ∃ i : Fin q, (a, b) ∈ lowerTriAnchors (H i)) ∧
  (∀ a b : ℤ, 0 ≤ a → 0 ≤ b → a + b ≤ Φ - 2 →
    ∃ i : Fin q, (a, b) ∈ upperTriAnchors (H i))

lemma isHexagonalization_def (Φ : ℤ) {q : ℕ} (H : Fin q → Finset (ℤ × ℤ)) :
    IsHexagonalization Φ H =
      ((∀ i : Fin q,
        H i ⊆ triangleGrid Φ ∧
        IsMNaturalConvexSet2D (H i : Set (ℤ × ℤ)) ∧
        IsTwoDimensional (H i)) ∧
      (∀ i j : Fin q, i ≠ j →
        Disjoint (lowerTriAnchors (H i)) (lowerTriAnchors (H j)) ∧
        Disjoint (upperTriAnchors (H i)) (upperTriAnchors (H j))) ∧
      (∀ a b : ℤ, 0 ≤ a → 0 ≤ b → a + b ≤ Φ - 1 →
        ∃ i : Fin q, (a, b) ∈ lowerTriAnchors (H i)) ∧
      (∀ a b : ℤ, 0 ≤ a → 0 ≤ b → a + b ≤ Φ - 2 →
        ∃ i : Fin q, (a, b) ∈ upperTriAnchors (H i))) := by rfl

/-- A hexagonalization $\mathcal{H}$ is feasible if every tile is of nonnegative type
(positive- or zero-type) and at least one tile is of positive type. -/
def IsFeasibleHexagonalization (Φ : ℤ) {q : ℕ} (H : Fin q → Finset (ℤ × ℤ)) : Prop :=
  IsHexagonalization Φ H ∧
  (∀ i : Fin q, IsNonnegTypeSet (H i)) ∧
  (∃ i : Fin q, IsPositiveTypeSet (H i))

lemma isFeasibleHexagonalization_def (Φ : ℤ) {q : ℕ} (H : Fin q → Finset (ℤ × ℤ)) :
    IsFeasibleHexagonalization Φ H =
      (IsHexagonalization Φ H ∧
      (∀ i : Fin q, IsNonnegTypeSet (H i)) ∧
      (∃ i : Fin q, IsPositiveTypeSet (H i))) := by rfl

/-- Every lattice point $x$ of a two-dimensional $M^\natural$-convex finite set $S$ lies in at
least one of the six elementary unit triangles incident to $x$ contained in $S$. -/
theorem exists_incident_triAnchor_of_mem {S : Finset (ℤ × ℤ)}
    (hm : IsMNaturalConvexSet2D (S : Set (ℤ × ℤ))) (h2d : IsTwoDimensional S)
    {x : ℤ × ℤ} (hx : x ∈ S) :
    (x.1, x.2) ∈ lowerTriAnchors S ∨
    (x.1 - 1, x.2) ∈ lowerTriAnchors S ∨
    (x.1, x.2 - 1) ∈ lowerTriAnchors S ∨
    (x.1 - 1, x.2 - 1) ∈ upperTriAnchors S ∨
    (x.1 - 1, x.2) ∈ upperTriAnchors S ∨
    (x.1, x.2 - 1) ∈ upperTriAnchors S := by
  have hne : S.Nonempty := h2d.nonempty
  have hS_eq : S = hexagonFinset (tightBounds S hne) := eq_hexagonFinset_tightBounds hne hm
  have htight := isTightHexagonBounds_tightBounds hne
  obtain ⟨h1, h2, h0⟩ := (isTwoDimensional_hexagonFinset_iff htight).mp (hS_eq ▸ h2d)
  rw [isTightHexagonBounds_def] at htight
  rw [hS_eq] at hx ⊢
  rw [mem_hexagonFinset_iff] at hx
  simp only [mem_lowerTriAnchors_iff, mem_upperTriAnchors_iff,
    lowerTri_subset_hexagonFinset_iff, upperTri_subset_hexagonFinset_iff]
  by_contra hnone
  push Not at hnone
  omega

/-- Every point of a two-dimensional $M^\natural$-convex finite set $S$ belongs to some
elementary unit triangle contained in $S$. -/
theorem exists_triAnchor_of_mem_of_isTwoDimensional {S : Finset (ℤ × ℤ)}
    (hm : IsMNaturalConvexSet2D (S : Set (ℤ × ℤ))) (h2d : IsTwoDimensional S)
    {x : ℤ × ℤ} (hx : x ∈ S) :
    (∃ p ∈ lowerTriAnchors S, x ∈ lowerTri p.1 p.2) ∨
    (∃ p ∈ upperTriAnchors S, x ∈ upperTri p.1 p.2) := by
  rcases exists_incident_triAnchor_of_mem hm h2d hx with h | h | h | h | h | h
  · left; exact ⟨(x.1, x.2), h, (lowerTri_subset_iff.mp Finset.Subset.rfl).1⟩
  · left; exact ⟨(x.1 - 1, x.2), h, by
      simpa [sub_add_cancel] using
        (lowerTri_subset_iff.mp (Finset.Subset.rfl : lowerTri (x.1 - 1) x.2 ⊆ _)).2.1⟩
  · left; exact ⟨(x.1, x.2 - 1), h, by
      simpa [sub_add_cancel] using
        (lowerTri_subset_iff.mp (Finset.Subset.rfl : lowerTri x.1 (x.2 - 1) ⊆ _)).2.2⟩
  · right; exact ⟨(x.1 - 1, x.2 - 1), h, by
      simpa [sub_add_cancel] using
        (upperTri_subset_iff.mp (Finset.Subset.rfl : upperTri (x.1 - 1) (x.2 - 1) ⊆ _)).1⟩
  · right; exact ⟨(x.1 - 1, x.2), h, by
      simpa [sub_add_cancel] using
        (upperTri_subset_iff.mp (Finset.Subset.rfl : upperTri (x.1 - 1) x.2 ⊆ _)).2.1⟩
  · right; exact ⟨(x.1, x.2 - 1), h, by
      simpa [sub_add_cancel] using
        (upperTri_subset_iff.mp (Finset.Subset.rfl : upperTri x.1 (x.2 - 1) ⊆ _)).2.2⟩

/-- Every point of $T_\Phi$ ($\Phi > 0$) belongs to at least one tile of any hexagonalization. -/
theorem exists_mem_of_isHexagonalization {Φ : ℤ} (hΦ : 0 < Φ) {q : ℕ}
    {H : Fin q → Finset (ℤ × ℤ)} (hH : IsHexagonalization Φ H)
    {x : ℤ × ℤ} (hx : x ∈ triangleGrid Φ) :
    ∃ i : Fin q, x ∈ H i := by
  have hxg := mem_triangleGrid_iff.mp hx
  by_cases hsum : x.1 + x.2 ≤ Φ - 1
  · obtain ⟨i, hi⟩ := hH.2.2.1 x.1 x.2 hxg.1 hxg.2.1 hsum
    exact ⟨i, (lowerTri_subset_iff.mp (mem_lowerTriAnchors_iff.mp hi)).1⟩
  · by_cases hx1 : 1 ≤ x.1
    · obtain ⟨i, hi⟩ := hH.2.2.1 (x.1 - 1) x.2 (by omega) hxg.2.1 (by omega)
      have hmem := (lowerTri_subset_iff.mp (mem_lowerTriAnchors_iff.mp hi)).2.1
      rw [sub_add_cancel] at hmem
      exact ⟨i, hmem⟩
    · obtain ⟨i, hi⟩ := hH.2.2.1 x.1 (x.2 - 1) hxg.1 (by omega) (by omega)
      have hmem := (lowerTri_subset_iff.mp (mem_lowerTriAnchors_iff.mp hi)).2.2
      rw [sub_add_cancel] at hmem
      exact ⟨i, hmem⟩

/-- The union of all tiles of a hexagonalization of $T_\Phi$ ($\Phi > 0$) equals $T_\Phi$. -/
theorem biUnion_eq_triangleGrid_of_isHexagonalization {Φ : ℤ} (hΦ : 0 < Φ) {q : ℕ}
    {H : Fin q → Finset (ℤ × ℤ)} (hH : IsHexagonalization Φ H) :
    Finset.univ.biUnion H = triangleGrid Φ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ (hH.1 i).1 hi, exists_mem_of_isHexagonalization hΦ hH⟩

private lemma mem_convex_comb3 {C : Set (ℝ × ℝ)} (hC : Convex ℝ C)
    {p₀ p₁ p₂ : ℝ × ℝ} (h0 : p₀ ∈ C) (h1 : p₁ ∈ C) (h2 : p₂ ∈ C)
    {w₀ w₁ w₂ : ℝ} (hw0 : 0 ≤ w₀) (hw1 : 0 ≤ w₁) (hw2 : 0 ≤ w₂)
    (hsum : w₀ + w₁ + w₂ = 1) :
    w₀ • p₀ + w₁ • p₁ + w₂ • p₂ ∈ C := by
  by_cases hs : w₁ + w₂ = 0
  · have hw1' : w₁ = 0 := by linarith
    have hw2' : w₂ = 0 := by linarith
    have hw0' : w₀ = 1 := by linarith
    simpa [hw0', hw1', hw2'] using h0
  · have hs_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm hs)
    have hq : (w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂ ∈ C :=
      hC h1 h2 (div_nonneg hw1 hs_pos.le) (div_nonneg hw2 hs_pos.le)
        (by rw [← add_div, div_self hs])
    have hcomb := hC h0 hq hw0 hs_pos.le (by linarith)
    have heq : w₀ • p₀ + (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂) =
        w₀ • p₀ + w₁ • p₁ + w₂ • p₂ := by
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
        field_simp <;> ring
    rwa [heq] at hcomb

private lemma floor_tri_of_strict_hexagon {b : HexagonBounds} {x : ℝ × ℝ}
    (hx : (b.lam1 : ℝ) < x.1 ∧ x.1 < (b.mu1 : ℝ) ∧
      (b.lam2 : ℝ) < x.2 ∧ x.2 < (b.mu2 : ℝ) ∧
      (b.lam0 : ℝ) < x.1 + x.2 ∧ x.1 + x.2 < (b.mu0 : ℝ)) :
    (x.1 + x.2 < (⌊x.1⌋ : ℝ) + (⌊x.2⌋ : ℝ) + 1 →
      (⌊x.1⌋, ⌊x.2⌋) ∈ lowerTriAnchors (hexagonFinset b)) ∧
    ((⌊x.1⌋ : ℝ) + (⌊x.2⌋ : ℝ) + 1 ≤ x.1 + x.2 →
      (⌊x.1⌋, ⌊x.2⌋) ∈ upperTriAnchors (hexagonFinset b)) := by
  have ha_le : (⌊x.1⌋ : ℝ) ≤ x.1 := Int.floor_le x.1
  have ha_lt : x.1 < (⌊x.1⌋ : ℝ) + 1 := Int.lt_floor_add_one x.1
  have hb_le : (⌊x.2⌋ : ℝ) ≤ x.2 := Int.floor_le x.2
  have hb_lt : x.2 < (⌊x.2⌋ : ℝ) + 1 := Int.lt_floor_add_one x.2
  have h1 : b.lam1 < ⌊x.1⌋ + 1 := by exact_mod_cast (hx.1.trans ha_lt)
  have h2 : ⌊x.1⌋ < b.mu1 := by exact_mod_cast (ha_le.trans_lt hx.2.1)
  have h3 : b.lam2 < ⌊x.2⌋ + 1 := by exact_mod_cast (hx.2.2.1.trans hb_lt)
  have h4 : ⌊x.2⌋ < b.mu2 := by exact_mod_cast (hb_le.trans_lt hx.2.2.2.1)
  refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · have h5 : b.lam0 < ⌊x.1⌋ + ⌊x.2⌋ + 1 := by
      exact_mod_cast (show (b.lam0 : ℝ) < ((⌊x.1⌋ + ⌊x.2⌋ + 1 : ℤ) : ℝ) by push_cast; linarith)
    have h6 : ⌊x.1⌋ + ⌊x.2⌋ < b.mu0 := by
      exact_mod_cast (show ((⌊x.1⌋ + ⌊x.2⌋ : ℤ) : ℝ) < (b.mu0 : ℝ) by push_cast; linarith)
    exact mem_lowerTriAnchors_iff.mpr (lowerTri_subset_hexagonFinset_iff.mpr
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)
  · have h5 : b.lam0 < ⌊x.1⌋ + ⌊x.2⌋ + 2 := by
      exact_mod_cast (show (b.lam0 : ℝ) < ((⌊x.1⌋ + ⌊x.2⌋ + 2 : ℤ) : ℝ) by push_cast; linarith)
    have h6 : ⌊x.1⌋ + ⌊x.2⌋ + 1 < b.mu0 := by
      exact_mod_cast (show ((⌊x.1⌋ + ⌊x.2⌋ + 1 : ℤ) : ℝ) < (b.mu0 : ℝ) by push_cast; linarith)
    exact mem_upperTriAnchors_iff.mpr (upperTri_subset_hexagonFinset_iff.mpr
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)

/-- The topological interior of the convex hull of a hexagon lattice set `hexagonFinset b` in
$\mathbb{R}^2$ is cut out by the six strict hexagon inequalities. -/
theorem interior_convexHull_hexagonFinset_eq (b : HexagonBounds) :
    interior (convexHull ℝ (intProdToReal '' (hexagonFinset b : Set (ℤ × ℤ)))) =
      {x : ℝ × ℝ |
        (b.lam1 : ℝ) < x.1 ∧ x.1 < (b.mu1 : ℝ) ∧
        (b.lam2 : ℝ) < x.2 ∧ x.2 < (b.mu2 : ℝ) ∧
        (b.lam0 : ℝ) < x.1 + x.2 ∧ x.1 + x.2 < (b.mu0 : ℝ)} := by
  let C : Set (ℝ × ℝ) := convexHull ℝ (intProdToReal '' (hexagonFinset b : Set (ℤ × ℤ)))
  let P : Set (ℝ × ℝ) :=
    {x : ℝ × ℝ |
      (b.lam1 : ℝ) ≤ x.1 ∧ x.1 ≤ (b.mu1 : ℝ) ∧
      (b.lam2 : ℝ) ≤ x.2 ∧ x.2 ≤ (b.mu2 : ℝ) ∧
      (b.lam0 : ℝ) ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ (b.mu0 : ℝ)}
  let U : Set (ℝ × ℝ) :=
    {x : ℝ × ℝ |
      (b.lam1 : ℝ) < x.1 ∧ x.1 < (b.mu1 : ℝ) ∧
      (b.lam2 : ℝ) < x.2 ∧ x.2 < (b.mu2 : ℝ) ∧
      (b.lam0 : ℝ) < x.1 + x.2 ∧ x.1 + x.2 < (b.mu0 : ℝ)}
  have hP_conv : Convex ℝ P := by
    rintro x ⟨x1, x2, x3, x4, x5, x6⟩ y ⟨y1, y2, y3, y4, y5, y6⟩ t s ht hs hts
    have heq (v : ℝ) : t * v + s * v = v := by rw [← add_mul, hts, one_mul]
    change (b.lam1 : ℝ) ≤ (t • x + s • y).1 ∧ (t • x + s • y).1 ≤ (b.mu1 : ℝ) ∧
      (b.lam2 : ℝ) ≤ (t • x + s • y).2 ∧ (t • x + s • y).2 ≤ (b.mu2 : ℝ) ∧
      (b.lam0 : ℝ) ≤ (t • x + s • y).1 + (t • x + s • y).2 ∧
      (t • x + s • y).1 + (t • x + s • y).2 ≤ (b.mu0 : ℝ)
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    exact ⟨by nlinarith [heq b.lam1], by nlinarith [heq b.mu1],
      by nlinarith [heq b.lam2], by nlinarith [heq b.mu2],
      by nlinarith [heq b.lam0], by nlinarith [heq b.mu0]⟩
  have hC_sub_P : C ⊆ P := by
    refine convexHull_min ?_ hP_conv
    rintro _ ⟨z, hz, rfl⟩
    rw [Finset.mem_coe, mem_hexagonFinset_iff] at hz
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [intProdToReal_fst, intProdToReal_snd] <;> exact_mod_cast (by omega)
  have hU_open : IsOpen U := by
    have hU_eq : U =
        {x : ℝ × ℝ | (b.lam1 : ℝ) < x.1} ∩ {x : ℝ × ℝ | x.1 < (b.mu1 : ℝ)} ∩
        {x : ℝ × ℝ | (b.lam2 : ℝ) < x.2} ∩ {x : ℝ × ℝ | x.2 < (b.mu2 : ℝ)} ∩
        {x : ℝ × ℝ | (b.lam0 : ℝ) < x.1 + x.2} ∩ {x : ℝ × ℝ | x.1 + x.2 < (b.mu0 : ℝ)} := by
      ext x; simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [hU_eq]
    exact (((((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).inter
      (isOpen_lt continuous_const continuous_snd)).inter
      (isOpen_lt continuous_snd continuous_const)).inter
      (isOpen_lt continuous_const (continuous_fst.add continuous_snd))).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const)
  have hU_sub_C : U ⊆ C := fun x hx ↦ by
    let a : ℤ := ⌊x.1⌋
    let c : ℤ := ⌊x.2⌋
    let u : ℝ := x.1 - (a : ℝ)
    let v : ℝ := x.2 - (c : ℝ)
    have hu0 : 0 ≤ u := sub_nonneg.mpr (Int.floor_le x.1)
    have hu1 : u < 1 := by linarith [Int.lt_floor_add_one x.1]
    have hv0 : 0 ≤ v := sub_nonneg.mpr (Int.floor_le x.2)
    have hv1 : v < 1 := by linarith [Int.lt_floor_add_one x.2]
    have hmemC : ∀ z ∈ hexagonFinset b, intProdToReal z ∈ C := fun z hz ↦
      subset_convexHull ℝ _ ⟨z, hz, rfl⟩
    by_cases hsum : x.1 + x.2 < (a : ℝ) + (c : ℝ) + 1
    · have htri := lowerTri_subset_iff.mp
        (mem_lowerTriAnchors_iff.mp ((floor_tri_of_strict_hexagon hx).1 hsum))
      have hcomb := mem_convex_comb3 (convex_convexHull ℝ _)
        (hmemC _ htri.1) (hmemC _ htri.2.1) (hmemC _ htri.2.2)
        (w₀ := 1 - u - v) (w₁ := u) (w₂ := v) (by linarith) hu0 hv0 (by ring)
      have hx_eq : (1 - u - v) • intProdToReal (a, c) + u • intProdToReal (a + 1, c) +
          v • intProdToReal (a, c + 1) = x := by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
          intProdToReal_fst, intProdToReal_snd] <;> push_cast <;> ring
      rwa [hx_eq] at hcomb
    · push Not at hsum
      have htri := upperTri_subset_iff.mp
        (mem_upperTriAnchors_iff.mp ((floor_tri_of_strict_hexagon hx).2 hsum))
      have hcomb := mem_convex_comb3 (convex_convexHull ℝ _)
        (hmemC _ htri.1) (hmemC _ htri.2.1) (hmemC _ htri.2.2)
        (w₀ := u + v - 1) (w₁ := 1 - v) (w₂ := 1 - u) (by linarith) (by linarith) (by linarith)
        (by ring)
      have hx_eq : (u + v - 1) • intProdToReal (a + 1, c + 1) +
          (1 - v) • intProdToReal (a + 1, c) + (1 - u) • intProdToReal (a, c + 1) = x := by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
          intProdToReal_fst, intProdToReal_snd] <;> push_cast <;> ring
      rwa [hx_eq] at hcomb
  refine Set.Subset.antisymm ?_ (interior_maximal hU_sub_C hU_open)
  intro x hx
  have hxP : x ∈ interior P := interior_mono hC_sub_P hx
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hxP
  obtain ⟨ε, hε, hball⟩ := hxP
  have hmem : ∀ dx dy : ℝ, |dx| < ε → |dy| < ε → (x.1 + dx, x.2 + dy) ∈ P := fun dx dy hdx hdy ↦ by
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq] using hdx, by simpa [Real.dist_eq] using hdy⟩
  have hhalf : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; linarith
  have hnhalf : |-(ε / 2)| < ε := by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith
  have hzero : |(0 : ℝ)| < ε := by simpa using hε
  have hm1 := hmem (-(ε / 2)) 0 hnhalf hzero
  have hp1 := hmem (ε / 2) 0 hhalf hzero
  have hm2 := hmem 0 (-(ε / 2)) hzero hnhalf
  have hp2 := hmem 0 (ε / 2) hzero hhalf
  exact ⟨by linarith [hm1.1], by linarith [hp1.2.1], by linarith [hm2.2.2.1],
    by linarith [hp2.2.2.2.1], by linarith [hm1.2.2.2.2.1], by linarith [hp1.2.2.2.2.2]⟩

/-- Two hexagon sets have disjoint convex-hull interiors in $\mathbb{R}^2$ if and only if they
share no elementary unit triangle. -/
theorem disjoint_triAnchors_iff_disjoint_interior_convexHull (b₁ b₂ : HexagonBounds) :
    (Disjoint (lowerTriAnchors (hexagonFinset b₁)) (lowerTriAnchors (hexagonFinset b₂)) ∧
     Disjoint (upperTriAnchors (hexagonFinset b₁)) (upperTriAnchors (hexagonFinset b₂))) ↔
    Disjoint
      (interior (convexHull ℝ (intProdToReal '' (hexagonFinset b₁ : Set (ℤ × ℤ)))))
      (interior (convexHull ℝ (intProdToReal '' (hexagonFinset b₂ : Set (ℤ × ℤ))))) := by
  rw [interior_convexHull_hexagonFinset_eq, interior_convexHull_hexagonFinset_eq,
    Finset.disjoint_left, Finset.disjoint_left, Set.disjoint_left]
  constructor
  · rintro ⟨hL, hU⟩ x hx1 hx2
    by_cases hsum : x.1 + x.2 < (⌊x.1⌋ : ℝ) + (⌊x.2⌋ : ℝ) + 1
    · exact hL ((floor_tri_of_strict_hexagon hx1).1 hsum)
        ((floor_tri_of_strict_hexagon hx2).1 hsum)
    · push Not at hsum
      exact hU ((floor_tri_of_strict_hexagon hx1).2 hsum)
        ((floor_tri_of_strict_hexagon hx2).2 hsum)
  · intro hdisj
    refine ⟨fun ⟨a, b⟩ h1 h2 ↦ ?_, fun ⟨a, b⟩ h1 h2 ↦ ?_⟩
    · rw [mem_lowerTriAnchors_iff, lowerTri_subset_hexagonFinset_iff] at h1 h2
      have hmem : ∀ c : HexagonBounds,
          (c.lam1 ≤ a ∧ a ≤ c.mu1 - 1 ∧ c.lam2 ≤ b ∧ b ≤ c.mu2 - 1 ∧
            c.lam0 ≤ a + b ∧ a + b ≤ c.mu0 - 1) →
          ((a : ℝ) + 1 / 3, (b : ℝ) + 1 / 3) ∈
            {p : ℝ × ℝ | (c.lam1 : ℝ) < p.1 ∧ p.1 < (c.mu1 : ℝ) ∧
              (c.lam2 : ℝ) < p.2 ∧ p.2 < (c.mu2 : ℝ) ∧
              (c.lam0 : ℝ) < p.1 + p.2 ∧ p.1 + p.2 < (c.mu0 : ℝ)} := fun c hc ↦ by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
        · have : (c.lam1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hc.1
          linarith
        · have : (a : ℝ) ≤ (c.mu1 : ℝ) - 1 := by exact_mod_cast hc.2.1
          linarith
        · have : (c.lam2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hc.2.2.1
          linarith
        · have : (b : ℝ) ≤ (c.mu2 : ℝ) - 1 := by exact_mod_cast hc.2.2.2.1
          linarith
        · have : (c.lam0 : ℝ) ≤ (a : ℝ) + (b : ℝ) := by exact_mod_cast hc.2.2.2.2.1
          linarith
        · have : (a : ℝ) + (b : ℝ) ≤ (c.mu0 : ℝ) - 1 := by exact_mod_cast hc.2.2.2.2.2
          linarith
      exact hdisj (hmem b₁ h1) (hmem b₂ h2)
    · rw [mem_upperTriAnchors_iff, upperTri_subset_hexagonFinset_iff] at h1 h2
      have hmem : ∀ c : HexagonBounds,
          (c.lam1 ≤ a ∧ a ≤ c.mu1 - 1 ∧ c.lam2 ≤ b ∧ b ≤ c.mu2 - 1 ∧
            c.lam0 - 1 ≤ a + b ∧ a + b ≤ c.mu0 - 2) →
          ((a : ℝ) + 2 / 3, (b : ℝ) + 2 / 3) ∈
            {p : ℝ × ℝ | (c.lam1 : ℝ) < p.1 ∧ p.1 < (c.mu1 : ℝ) ∧
              (c.lam2 : ℝ) < p.2 ∧ p.2 < (c.mu2 : ℝ) ∧
              (c.lam0 : ℝ) < p.1 + p.2 ∧ p.1 + p.2 < (c.mu0 : ℝ)} := fun c hc ↦ by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
        · have : (c.lam1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hc.1
          linarith
        · have : (a : ℝ) ≤ (c.mu1 : ℝ) - 1 := by exact_mod_cast hc.2.1
          linarith
        · have : (c.lam2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hc.2.2.1
          linarith
        · have : (b : ℝ) ≤ (c.mu2 : ℝ) - 1 := by exact_mod_cast hc.2.2.2.1
          linarith
        · have : (c.lam0 : ℝ) - 1 ≤ (a : ℝ) + (b : ℝ) := by exact_mod_cast hc.2.2.2.2.1
          linarith
        · have : (a : ℝ) + (b : ℝ) ≤ (c.mu0 : ℝ) - 2 := by exact_mod_cast hc.2.2.2.2.2
          linarith
      exact hdisj (hmem b₁ h1) (hmem b₂ h2)

/-- Distinct tiles of a hexagonalization have disjoint convex-hull interiors in $\mathbb{R}^2$. -/
theorem IsHexagonalization.disjoint_interior_convexHull {Φ : ℤ} {q : ℕ}
    {H : Fin q → Finset (ℤ × ℤ)} (hH : IsHexagonalization Φ H) {i j : Fin q} (hij : i ≠ j) :
    Disjoint
      (interior (convexHull ℝ (intProdToReal '' (H i : Set (ℤ × ℤ)))))
      (interior (convexHull ℝ (intProdToReal '' (H j : Set (ℤ × ℤ))))) := by
  have hi := eq_hexagonFinset_tightBounds (hH.1 i).2.2.nonempty (hH.1 i).2.1
  have hj := eq_hexagonFinset_tightBounds (hH.1 j).2.2.nonempty (hH.1 j).2.1
  rw [hi, hj, ← disjoint_triAnchors_iff_disjoint_interior_convexHull, ← hi, ← hj]
  exact hH.2.1 i j hij

/-- Any enumeration of the two-dimensional maximizer family $\mathcal{D}_f$ of an
$M^\natural$-concave function $f : T_\Phi \to \mathbb{R}$ forms a hexagonalization of $T_\Phi$. -/
theorem isHexagonalization_of_equiv_twoDimMaximizerFamily {Φ : ℤ} {f : ℤ × ℤ → ℝ}
    (hf : IsMNaturalConcave Φ f) {q : ℕ}
    (e : Fin q ≃ twoDimMaximizerFamily Φ f) :
    IsHexagonalization Φ (fun i : Fin q ↦ (e i).1) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun a b ha hb hab ↦ ?_, fun a b ha hb hab ↦ ?_⟩
  · dsimp only
    obtain ⟨h2d, p, hp⟩ := (mem_twoDimMaximizerFamily_iff hf).mp (e i).2
    refine ⟨hp ▸ maximizerFinset_subset_triangleGrid Φ f p, ?_, h2d⟩
    rw [hp, coe_maximizerFinset]
    exact hf.isMNaturalConvexSet2D_maximizerSet p
  · dsimp only
    have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij (e.injective (Subtype.ext h))
    obtain ⟨_, p₁, hp₁⟩ := (mem_twoDimMaximizerFamily_iff hf).mp (e i).2
    obtain ⟨_, p₂, hp₂⟩ := (mem_twoDimMaximizerFamily_iff hf).mp (e j).2
    refine ⟨Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 ↦ ?_,
      Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 ↦ ?_⟩
    · rw [mem_lowerTriAnchors_iff, hp₁] at h1
      rw [mem_lowerTriAnchors_iff, hp₂] at h2
      have hg := h1.trans (maximizerFinset_subset_triangleGrid Φ f p₁)
      rw [lowerTri_subset_iff, mem_triangleGrid_iff, mem_triangleGrid_iff,
        mem_triangleGrid_iff] at hg
      have e1 := (lowerTri_subset_maximizerFinset_iff hf (by omega) (by omega) (by omega) p₁).mp h1
      have e2 := (lowerTri_subset_maximizerFinset_iff hf (by omega) (by omega) (by omega) p₂).mp h2
      exact hne (by rw [hp₁, hp₂, e1, e2])
    · rw [mem_upperTriAnchors_iff, hp₁] at h1
      rw [mem_upperTriAnchors_iff, hp₂] at h2
      have hg := h1.trans (maximizerFinset_subset_triangleGrid Φ f p₁)
      rw [upperTri_subset_iff, mem_triangleGrid_iff, mem_triangleGrid_iff,
        mem_triangleGrid_iff] at hg
      have e1 := (upperTri_subset_maximizerFinset_iff hf (by omega) (by omega) (by omega) p₁).mp h1
      have e2 := (upperTri_subset_maximizerFinset_iff hf (by omega) (by omega) (by omega) p₂).mp h2
      exact hne (by rw [hp₁, hp₂, e1, e2])
  · let p := lowerTriSlope f a b
    have hsub : lowerTri a b ⊆ maximizerFinset Φ f p :=
      (lowerTri_subset_maximizerFinset_iff hf ha hb hab p).mpr rfl
    have hD : maximizerFinset Φ f p ∈ twoDimMaximizerFamily Φ f :=
      (mem_twoDimMaximizerFamily_iff hf).mpr
        ⟨by rw [isTwoDimensional_def]; exact ⟨a, b, Or.inl hsub⟩, p, rfl⟩
    refine ⟨e.symm ⟨maximizerFinset Φ f p, hD⟩, ?_⟩
    simpa [mem_lowerTriAnchors_iff] using hsub
  · let p := upperTriSlope f a b
    have hsub : upperTri a b ⊆ maximizerFinset Φ f p :=
      (upperTri_subset_maximizerFinset_iff hf ha hb hab p).mpr rfl
    have hD : maximizerFinset Φ f p ∈ twoDimMaximizerFamily Φ f :=
      (mem_twoDimMaximizerFamily_iff hf).mpr
        ⟨by rw [isTwoDimensional_def]; exact ⟨a, b, Or.inr hsub⟩, p, rfl⟩
    refine ⟨e.symm ⟨maximizerFinset Φ f p, hD⟩, ?_⟩
    simpa [mem_upperTriAnchors_iff] using hsub

/-- The family of two-dimensional maximizer sets $\mathcal{D}_f$ of any bivariate multi-unit
assignment valuation $f : T_\Phi \to \mathbb{R}$ ($\Phi > 0$) forms a feasible hexagonalization
of $T_\Phi$. -/
theorem isFeasibleHexagonalization_twoDimMaximizers {Φ : ℤ} (hΦ : 0 < Φ)
    {f : ℤ × ℤ → ℝ} (hf : IsAssignmentValuation Φ f) :
    IsFeasibleHexagonalization Φ
      (fun i : Fin (twoDimMaximizerFamily Φ f).card ↦
        ((twoDimMaximizerFamily Φ f).equivFin.symm i).1) := by
  have hf_mc : IsMNaturalConcave Φ f := hf.isMNaturalConcave
  have hchar := (isAssignmentValuation_iff_twoDimMaximizers hΦ hf_mc hf.val_zero).mp hf
  refine ⟨isHexagonalization_of_equiv_twoDimMaximizerFamily hf_mc
      (twoDimMaximizerFamily Φ f).equivFin.symm,
    fun i ↦ hchar.1 _ ((twoDimMaximizerFamily Φ f).equivFin.symm i).2, ?_⟩
  obtain ⟨D, hD, hpos⟩ := hchar.2
  refine ⟨(twoDimMaximizerFamily Φ f).equivFin ⟨D, hD⟩, ?_⟩
  simpa using hpos

/-- Geometric tile union: $S$ is the union of $\{H_i \mid i \in I\}$ both as a lattice point set
and at the level of elementary unit triangles. -/
def IsTileUnionOf {q : ℕ} (H : Fin q → Finset (ℤ × ℤ)) (I : Finset (Fin q))
    (S : Finset (ℤ × ℤ)) : Prop :=
  S = I.biUnion H ∧
  lowerTriAnchors S = I.biUnion (fun i ↦ lowerTriAnchors (H i)) ∧
  upperTriAnchors S = I.biUnion (fun i ↦ upperTriAnchors (H i))

lemma isTileUnionOf_def {q : ℕ} (H : Fin q → Finset (ℤ × ℤ)) (I : Finset (Fin q))
    (S : Finset (ℤ × ℤ)) :
    IsTileUnionOf H I S =
      (S = I.biUnion H ∧
      lowerTriAnchors S = I.biUnion (fun i ↦ lowerTriAnchors (H i)) ∧
      upperTriAnchors S = I.biUnion (fun i ↦ upperTriAnchors (H i))) := by rfl

/-- Geometric union closure $\mathcal{H}^\cup$ of a hexagonalization $\mathcal{H}$. -/
def hexUnionClosure {q : ℕ} (H : Fin q → Finset (ℤ × ℤ)) : Set (Finset (ℤ × ℤ)) :=
  {S : Finset (ℤ × ℤ) | ∃ I : Finset (Fin q), IsTileUnionOf H I S}

lemma hexUnionClosure_def {q : ℕ} (H : Fin q → Finset (ℤ × ℤ)) :
    hexUnionClosure H = {S : Finset (ℤ × ℤ) | ∃ I : Finset (Fin q), IsTileUnionOf H I S} := by
  rfl

@[simp] lemma mem_hexUnionClosure_iff {q : ℕ} {H : Fin q → Finset (ℤ × ℤ)}
    {S : Finset (ℤ × ℤ)} :
    S ∈ hexUnionClosure H ↔ ∃ I : Finset (Fin q), IsTileUnionOf H I S := by rfl

/-- Every element of `hexUnionClosure H` lies in `finsetUnionClosure (Finset.univ.image H)`. -/
lemma mem_finsetUnionClosure_of_mem_hexUnionClosure {q : ℕ} {H : Fin q → Finset (ℤ × ℤ)}
    {S : Finset (ℤ × ℤ)} (hS : S ∈ hexUnionClosure H) :
    S ∈ finsetUnionClosure (Finset.univ.image H) := by
  obtain ⟨I, hU⟩ := hS
  rw [mem_finsetUnionClosure_iff]
  refine ⟨I.image H, Finset.image_subset_image (Finset.subset_univ I), ?_⟩
  rw [hU.1]; ext x; simp

/-! ### Part 2: Union-Closure Type Preservation (`lem:closure`) -/

/-- Additivity of the integer type index over a nonempty geometric tile union of tiles in a
hexagonalization (`lem:closure`). -/
theorem lemma_closure_typeIndex {Φ : ℤ} {q : ℕ} {H : Fin q → Finset (ℤ × ℤ)}
    (hH : IsHexagonalization Φ H) {I : Finset (Fin q)} {S : Finset (ℤ × ℤ)}
    (hI : I.Nonempty) (hS_mc : IsMNaturalConvexSet2D (S : Set (ℤ × ℤ)))
    (hU : IsTileUnionOf H I S) :
    setTypeIndex S = ∑ i ∈ I, setTypeIndex (H i) := by
  obtain ⟨i₀, hi₀⟩ := hI
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hx⟩ := (hH.1 i₀).2.2.nonempty
    exact ⟨x, hU.1 ▸ Finset.mem_biUnion.mpr ⟨i₀, hi₀, hx⟩⟩
  rw [← card_lowerTriAnchors_sub_upperTriAnchors_eq_setTypeIndex hS_ne hS_mc, hU.2.1, hU.2.2]
  have hdisjL : (I : Set (Fin q)).PairwiseDisjoint (fun i ↦ lowerTriAnchors (H i)) :=
    fun i _ j _ hij ↦ (hH.2.1 i j hij).1
  have hdisjU : (I : Set (Fin q)).PairwiseDisjoint (fun i ↦ upperTriAnchors (H i)) :=
    fun i _ j _ hij ↦ (hH.2.1 i j hij).2
  rw [Finset.card_biUnion hdisjL, Finset.card_biUnion hdisjU,
    Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    card_lowerTriAnchors_sub_upperTriAnchors_eq_setTypeIndex (hH.1 i).2.2.nonempty (hH.1 i).2.1

/-- Edge-length form of `lemma_closure_typeIndex`:
$\ell_{\mathrm{LV}}(S) - \ell_{\mathrm{RV}}(S) =
\sum_{i \in I} (\ell_{\mathrm{LV}}(H_i) - \ell_{\mathrm{RV}}(H_i))$. -/
theorem lemma_closure_lenLV_sub_lenRV {Φ : ℤ} {q : ℕ} {H : Fin q → Finset (ℤ × ℤ)}
    (hH : IsHexagonalization Φ H) {I : Finset (Fin q)} {S : Finset (ℤ × ℤ)}
    (hI : I.Nonempty) (hS_mc : IsMNaturalConvexSet2D (S : Set (ℤ × ℤ)))
    (hU : IsTileUnionOf H I S) :
    setLenLV S - setLenRV S = ∑ i ∈ I, (setLenLV (H i) - setLenRV (H i)) := by
  simp only [setLenLV_sub_setLenRV, ← Int.cast_sum]
  exact_mod_cast lemma_closure_typeIndex hH hI hS_mc hU

/-- **Lemma 4.1** (`lem:closure`): If $\mathcal{H}$ is a feasible hexagonalization and
$S \in \mathcal{H}^\cup$ is a nonempty $M^\natural$-convex tile union of $\{H_i \mid i \in I\}$,
then $S$ is of nonnegative type; moreover, if some $H_i$ ($i \in I$) is of positive type, then
$S$ is of positive type. -/
theorem lemma_closure {Φ : ℤ} {q : ℕ} {H : Fin q → Finset (ℤ × ℤ)}
    (hH : IsFeasibleHexagonalization Φ H) {I : Finset (Fin q)} {S : Finset (ℤ × ℤ)}
    (hI : I.Nonempty) (hS_mc : IsMNaturalConvexSet2D (S : Set (ℤ × ℤ)))
    (hU : IsTileUnionOf H I S) :
    IsNonnegTypeSet S ∧ ((∃ i ∈ I, IsPositiveTypeSet (H i)) → IsPositiveTypeSet S) := by
  have htype := lemma_closure_typeIndex hH.1 hI hS_mc hU
  have hnn : ∀ i ∈ I, 0 ≤ setTypeIndex (H i) := fun i _ ↦ (isNonnegTypeSet_iff _).mp (hH.2.1 i)
  refine ⟨(isNonnegTypeSet_iff _).mpr (htype ▸ Finset.sum_nonneg hnn), ?_⟩
  rintro ⟨i₀, hi₀, hpos⟩
  rw [isPositiveTypeSet_iff, htype]
  exact lt_of_lt_of_le ((isPositiveTypeSet_iff _).mp hpos) (Finset.single_le_sum hnn hi₀)

/-! ### Part 3: Point-Containment Bound -/

private def incidentTris (x : ℤ × ℤ) : Finset (Bool × (ℤ × ℤ)) :=
  {(false, (x.1, x.2)), (false, (x.1 - 1, x.2)), (false, (x.1, x.2 - 1)),
   (true, (x.1 - 1, x.2 - 1)), (true, (x.1 - 1, x.2)), (true, (x.1, x.2 - 1))}

private lemma card_incidentTris_le (x : ℤ × ℤ) : (incidentTris x).card ≤ 6 := by
  unfold incidentTris
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  simp

private def triAnchorMem (S : Finset (ℤ × ℤ)) (t : Bool × (ℤ × ℤ)) : Prop :=
  match t.1 with
  | false => t.2 ∈ lowerTriAnchors S
  | true => t.2 ∈ upperTriAnchors S

/-- Every lattice point $x \in \mathbb{Z}^2$ is contained in at most six tiles of any
hexagonalization $\mathcal{H}$ of $T_\Phi$. -/
theorem card_hexagons_containing_le_six {Φ : ℤ} {q : ℕ} {H : Fin q → Finset (ℤ × ℤ)}
    (hH : IsHexagonalization Φ H) (x : ℤ × ℤ) :
    (Finset.univ.filter fun i : Fin q ↦ x ∈ H i).card ≤ 6 := by
  classical
  have hex : ∀ i : Fin q, x ∈ H i → ∃ t ∈ incidentTris x, triAnchorMem (H i) t := fun i hx ↦ by
    rcases exists_incident_triAnchor_of_mem (hH.1 i).2.1 (hH.1 i).2.2 hx with
      h | h | h | h | h | h
    · exact ⟨(false, (x.1, x.2)), by simp [incidentTris], h⟩
    · exact ⟨(false, (x.1 - 1, x.2)), by simp [incidentTris], h⟩
    · exact ⟨(false, (x.1, x.2 - 1)), by simp [incidentTris], h⟩
    · exact ⟨(true, (x.1 - 1, x.2 - 1)), by simp [incidentTris], h⟩
    · exact ⟨(true, (x.1 - 1, x.2)), by simp [incidentTris], h⟩
    · exact ⟨(true, (x.1, x.2 - 1)), by simp [incidentTris], h⟩
  let f : Fin q → Bool × (ℤ × ℤ) := fun i ↦
    if h : x ∈ H i then (hex i h).choose else (false, (0, 0))
  have hf_maps : Set.MapsTo f (Finset.univ.filter fun i : Fin q ↦ x ∈ H i) (incidentTris x) :=
    fun i hi ↦ by
      have hxi : x ∈ H i := (Finset.mem_filter.mp hi).2
      simpa [f, hxi] using (hex i hxi).choose_spec.1
  have hf_inj : Set.InjOn f (Finset.univ.filter fun i : Fin q ↦ x ∈ H i) := fun i hi j hj heq ↦ by
    by_contra hij
    have hxi : x ∈ H i := (Finset.mem_filter.mp hi).2
    have hxj : x ∈ H j := (Finset.mem_filter.mp hj).2
    have hmi : triAnchorMem (H i) (f i) := by simpa [f, hxi] using (hex i hxi).choose_spec.2
    have hmj : triAnchorMem (H j) (f i) := by
      rw [heq]; simpa [f, hxj] using (hex j hxj).choose_spec.2
    cases hb : (f i).1
    · rw [triAnchorMem, hb] at hmi hmj
      exact Finset.disjoint_left.mp (hH.2.1 i j hij).1 hmi hmj
    · rw [triAnchorMem, hb] at hmi hmj
      exact Finset.disjoint_left.mp (hH.2.1 i j hij).2 hmi hmj
  exact (Finset.card_le_card_of_injOn f hf_maps hf_inj).trans (card_incidentTris_le x)

/-- The origin $(0, 0)$ is contained in at most one tile of any hexagonalization of $T_\Phi$. -/
theorem card_hexagons_containing_zero_le_one {Φ : ℤ} {q : ℕ} {H : Fin q → Finset (ℤ × ℤ)}
    (hH : IsHexagonalization Φ H) :
    (Finset.univ.filter fun i : Fin q ↦ (0, 0) ∈ H i).card ≤ 1 := by
  have hzero_tri : ∀ i : Fin q, (0, 0) ∈ H i → (0, 0) ∈ lowerTriAnchors (H i) := fun i hi ↦ by
    have hsub := (hH.1 i).1
    rcases exists_incident_triAnchor_of_mem (hH.1 i).2.1 (hH.1 i).2.2 hi with
      h | h | h | h | h | h
    · exact h
    · have hm := mem_triangleGrid_iff.mp (hsub (lowerTri_subset_iff.mp
        (mem_lowerTriAnchors_iff.mp h)).1); dsimp only at hm; omega
    · have hm := mem_triangleGrid_iff.mp (hsub (lowerTri_subset_iff.mp
        (mem_lowerTriAnchors_iff.mp h)).1); dsimp only at hm; omega
    · have hm := mem_triangleGrid_iff.mp (hsub (upperTri_subset_iff.mp
        (mem_upperTriAnchors_iff.mp h)).2.1); dsimp only at hm; omega
    · have hm := mem_triangleGrid_iff.mp (hsub (upperTri_subset_iff.mp
        (mem_upperTriAnchors_iff.mp h)).2.2); dsimp only at hm; omega
    · have hm := mem_triangleGrid_iff.mp (hsub (upperTri_subset_iff.mp
        (mem_upperTriAnchors_iff.mp h)).2.1); dsimp only at hm; omega
  rw [Finset.card_le_one]
  intro i hi j hj
  by_contra hij
  exact Finset.disjoint_left.mp (hH.2.1 i j hij).1
    (hzero_tri i (Finset.mem_filter.mp hi).2) (hzero_tri j (Finset.mem_filter.mp hj).2)

/-- Double-counting bound on the equality constraints of `Inverse-Hexagon`:
$(\sum_{i=1}^q |H_i|) + 1 \le 6 |T_\Phi|$ for any hexagonalization of $T_\Phi$ ($\Phi > 0$). -/
theorem sum_card_hexagons_add_one_le {Φ : ℤ} (hΦ : 0 < Φ) {q : ℕ}
    {H : Fin q → Finset (ℤ × ℤ)} (hH : IsHexagonalization Φ H) :
    (∑ i : Fin q, (H i).card) + 1 ≤ 6 * (triangleGrid Φ).card := by
  have hdouble : (∑ i : Fin q, (H i).card) =
      ∑ x ∈ triangleGrid Φ, (Finset.univ.filter fun i : Fin q ↦ x ∈ H i).card := by
    have h1 : ∀ i : Fin q, (H i).card =
        ∑ x ∈ triangleGrid Φ, if x ∈ H i then 1 else 0 := fun i ↦ by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext x; simp only [Finset.mem_filter]
      exact ⟨fun hx ↦ ⟨(hH.1 i).1 hx, hx⟩, fun hx ↦ hx.2⟩
    calc (∑ i : Fin q, (H i).card)
        = ∑ i : Fin q, ∑ x ∈ triangleGrid Φ, if x ∈ H i then 1 else 0 :=
          Finset.sum_congr rfl fun i _ ↦ h1 i
      _ = ∑ x ∈ triangleGrid Φ, ∑ i : Fin q, if x ∈ H i then 1 else 0 := Finset.sum_comm
      _ = ∑ x ∈ triangleGrid Φ, (Finset.univ.filter fun i : Fin q ↦ x ∈ H i).card :=
          Finset.sum_congr rfl fun x _ ↦ by rw [Finset.sum_boole, Nat.cast_id]
  have h0 : (0, 0) ∈ triangleGrid Φ := zero_mem_triangleGrid hΦ.le
  rw [hdouble, ← Finset.add_sum_erase _ _ h0]
  have hzero := card_hexagons_containing_zero_le_one hH
  have hrest : (∑ x ∈ (triangleGrid Φ).erase (0, 0),
      (Finset.univ.filter fun i : Fin q ↦ x ∈ H i).card) ≤
      ∑ _x ∈ (triangleGrid Φ).erase (0, 0), 6 :=
    Finset.sum_le_sum fun x _ ↦ card_hexagons_containing_le_six hH x
  rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0] at hrest
  have hpos : 1 ≤ (triangleGrid Φ).card := Finset.card_pos.mpr ⟨(0, 0), h0⟩
  omega

/-! ### Part 4: `Inverse-Hexagon` and Linear Programming Formulation (Theorem 4.2) -/

/-- Feasibility predicate for `Inverse-Hexagon`: $f : T_\Phi \to \mathbb{R}$ is an assignment
valuation whose two-dimensional maximizer family is a coarsening of $\mathcal{H}$, i.e.,
$\mathcal{D}_f \subseteq \mathcal{H}^\cup$. -/
def IsInverseHexagonFeasible (Φ : ℤ) {q : ℕ} (H : Fin q → Finset (ℤ × ℤ))
    (f : ℤ × ℤ → ℝ) : Prop :=
  IsAssignmentValuation Φ f ∧ ∀ D ∈ twoDimMaximizerFamily Φ f, D ∈ hexUnionClosure H

lemma isInverseHexagonFeasible_def (Φ : ℤ) {q : ℕ} (H : Fin q → Finset (ℤ × ℤ))
    (f : ℤ × ℤ → ℝ) :
    IsInverseHexagonFeasible Φ H f =
      (IsAssignmentValuation Φ f ∧
        ∀ D ∈ twoDimMaximizerFamily Φ f, D ∈ hexUnionClosure H) := by rfl

/-- Optimality predicate for `Inverse-Hexagon` under the $\ell_1$-norm. -/
def IsInverseHexagonOptimalL1 (Φ : ℤ) {q : ℕ} (H : Fin q → Finset (ℤ × ℤ))
    (g f : ℤ × ℤ → ℝ) : Prop :=
  IsInverseHexagonFeasible Φ H f ∧
    ∀ f' : ℤ × ℤ → ℝ, IsInverseHexagonFeasible Φ H f' → l1Dist Φ f g ≤ l1Dist Φ f' g

lemma isInverseHexagonOptimalL1_def (Φ : ℤ) {q : ℕ} (H : Fin q → Finset (ℤ × ℤ))
    (g f : ℤ × ℤ → ℝ) :
    IsInverseHexagonOptimalL1 Φ H g f =
      (IsInverseHexagonFeasible Φ H f ∧
        ∀ f' : ℤ × ℤ → ℝ, IsInverseHexagonFeasible Φ H f' → l1Dist Φ f g ≤ l1Dist Φ f' g) := by
  rfl

/-- Optimality predicate for `Inverse-Hexagon` under the $\ell_\infty$-norm. -/
def IsInverseHexagonOptimalLinf (Φ : ℤ) {q : ℕ} (H : Fin q → Finset (ℤ × ℤ))
    (g f : ℤ × ℤ → ℝ) : Prop :=
  IsInverseHexagonFeasible Φ H f ∧
    ∀ f' : ℤ × ℤ → ℝ, IsInverseHexagonFeasible Φ H f' → linfDist Φ f g ≤ linfDist Φ f' g

lemma isInverseHexagonOptimalLinf_def (Φ : ℤ) {q : ℕ} (H : Fin q → Finset (ℤ × ℤ))
    (g f : ℤ × ℤ → ℝ) :
    IsInverseHexagonOptimalLinf Φ H g f =
      (IsInverseHexagonFeasible Φ H f ∧
        ∀ f' : ℤ × ℤ → ℝ, IsInverseHexagonFeasible Φ H f' → linfDist Φ f g ≤ linfDist Φ f' g) := by
  rfl

private lemma exists_dp_of_subset_maximizerFinset {Φ : ℤ} {f : ℤ × ℤ → ℝ} {S : Finset (ℤ × ℤ)}
    (hS : S.Nonempty) {p : ℝ × ℝ} (hsub : S ⊆ maximizerFinset Φ f p) :
    ∃ (di : ℝ) (pi : ℝ × ℝ),
      (∀ x ∈ S, tiltedVal f pi x = di) ∧
      (∀ x ∈ triangleGrid Φ, tiltedVal f pi x ≤ di) := by
  obtain ⟨x₀, hx₀⟩ := hS
  have hx₀D := mem_maximizerFinset_iff.mp (hsub hx₀)
  refine ⟨tiltedVal f p x₀, p, fun x hx ↦ ?_, fun x hx ↦ hx₀D.2 x hx⟩
  have hxD := mem_maximizerFinset_iff.mp (hsub hx)
  exact le_antisymm (hx₀D.2 x hxD.1) (hxD.2 x₀ hx₀D.1)

/-- Characterization of `Inverse-Hexagon` feasibility by the linear constraint system
of local $M^\natural$-concavity inequalities, tile-wise supporting affine hyperplanes
$(p_i, d_i)$, and normalization $f(0, 0) = 0$. -/
theorem isInverseHexagonFeasible_iff_exists_dp {Φ : ℤ} (hΦ : 0 < Φ) {q : ℕ}
    {H : Fin q → Finset (ℤ × ℤ)} (hH : IsFeasibleHexagonalization Φ H) (f : ℤ × ℤ → ℝ) :
    IsInverseHexagonFeasible Φ H f ↔
      ∃ (d : Fin q → ℝ) (p : Fin q → ℝ × ℝ),
        SatisfiesLocalMNaturalIneq Φ f ∧
        (∀ i : Fin q, ∀ x ∈ H i, tiltedVal f (p i) x = d i) ∧
        (∀ i : Fin q, ∀ x ∈ triangleGrid Φ, tiltedVal f (p i) x ≤ d i) ∧
        f (0, 0) = 0 := by
  classical
  constructor
  · rintro ⟨hf_assign, hf_sub⟩
    have hf_mc : IsMNaturalConcave Φ f := hf_assign.isMNaturalConcave
    have htile : ∀ i : Fin q, ∃ (di : ℝ) (pi : ℝ × ℝ),
        (∀ x ∈ H i, tiltedVal f pi x = di) ∧
        (∀ x ∈ triangleGrid Φ, tiltedVal f pi x ≤ di) := fun i ↦ by
      have h2d := (hH.1.1 i).2.2
      rw [isTwoDimensional_def] at h2d
      obtain ⟨a, b, htri | htri⟩ := h2d
      · have hg := htri.trans (hH.1.1 i).1
        rw [lowerTri_subset_iff, mem_triangleGrid_iff, mem_triangleGrid_iff,
          mem_triangleGrid_iff] at hg
        let pi := lowerTriSlope f a b
        have hsubD : lowerTri a b ⊆ maximizerFinset Φ f pi :=
          (lowerTri_subset_maximizerFinset_iff hf_mc (by omega) (by omega) (by omega) pi).mpr rfl
        have hD_mem : maximizerFinset Φ f pi ∈ twoDimMaximizerFamily Φ f :=
          (mem_twoDimMaximizerFamily_iff hf_mc).mpr
            ⟨by rw [isTwoDimensional_def]; exact ⟨a, b, Or.inl hsubD⟩, pi, rfl⟩
        obtain ⟨I, hU⟩ := hf_sub _ hD_mem
        have hab_D : (a, b) ∈ lowerTriAnchors (maximizerFinset Φ f pi) :=
          mem_lowerTriAnchors_iff.mpr hsubD
        rw [hU.2.1, Finset.mem_biUnion] at hab_D
        obtain ⟨j, hjI, hjab⟩ := hab_D
        have hji : j = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hH.1.2.1 j i hne).1 hjab (mem_lowerTriAnchors_iff.mpr htri)
        exact exists_dp_of_subset_maximizerFinset (hH.1.1 i).2.2.nonempty
          (fun x hx ↦ hU.1 ▸ Finset.mem_biUnion.mpr ⟨i, hji ▸ hjI, hx⟩)
      · have hg := htri.trans (hH.1.1 i).1
        rw [upperTri_subset_iff, mem_triangleGrid_iff, mem_triangleGrid_iff,
          mem_triangleGrid_iff] at hg
        let pi := upperTriSlope f a b
        have hsubD : upperTri a b ⊆ maximizerFinset Φ f pi :=
          (upperTri_subset_maximizerFinset_iff hf_mc (by omega) (by omega) (by omega) pi).mpr rfl
        have hD_mem : maximizerFinset Φ f pi ∈ twoDimMaximizerFamily Φ f :=
          (mem_twoDimMaximizerFamily_iff hf_mc).mpr
            ⟨by rw [isTwoDimensional_def]; exact ⟨a, b, Or.inr hsubD⟩, pi, rfl⟩
        obtain ⟨I, hU⟩ := hf_sub _ hD_mem
        have hab_D : (a, b) ∈ upperTriAnchors (maximizerFinset Φ f pi) :=
          mem_upperTriAnchors_iff.mpr hsubD
        rw [hU.2.2, Finset.mem_biUnion] at hab_D
        obtain ⟨j, hjI, hjab⟩ := hab_D
        have hji : j = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hH.1.2.1 j i hne).2 hjab (mem_upperTriAnchors_iff.mpr htri)
        exact exists_dp_of_subset_maximizerFinset (hH.1.1 i).2.2.nonempty
          (fun x hx ↦ hU.1 ▸ Finset.mem_biUnion.mpr ⟨i, hji ▸ hjI, hx⟩)
    refine ⟨fun i ↦ (htile i).choose, fun i ↦ (htile i).choose_spec.choose,
      (isMNaturalConcave_iff_satisfiesLocalMNaturalIneq Φ f).mp hf_mc,
      fun i ↦ (htile i).choose_spec.choose_spec.1,
      fun i ↦ (htile i).choose_spec.choose_spec.2, hf_assign.val_zero⟩
  · rintro ⟨d, p, hloc, heq, hle, hf0⟩
    have hf_mc : IsMNaturalConcave Φ f :=
      (isMNaturalConcave_iff_satisfiesLocalMNaturalIneq Φ f).mpr hloc
    have hHi_sub : ∀ i : Fin q, H i ⊆ maximizerFinset Φ f (p i) := fun i x hx ↦
      mem_maximizerFinset_iff.mpr
        ⟨(hH.1.1 i).1 hx, fun y hy ↦ (hle i y hy).trans_eq (heq i x hx).symm⟩
    have htile_union : ∀ (r : ℝ × ℝ), IsTwoDimensional (maximizerFinset Φ f r) →
        IsTileUnionOf H (Finset.univ.filter fun i : Fin q ↦ p i = r) (maximizerFinset Φ f r) ∧
        (Finset.univ.filter fun i : Fin q ↦ p i = r).Nonempty := fun r h2d ↦ by
      let D := maximizerFinset Φ f r
      let I := Finset.univ.filter fun i : Fin q ↦ p i = r
      have hL : lowerTriAnchors D = I.biUnion (fun i ↦ lowerTriAnchors (H i)) := by
        ext ⟨a, b⟩
        simp only [mem_lowerTriAnchors_iff, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, I, D]
        refine ⟨fun hsub ↦ ?_, fun ⟨i, hpi, hsub⟩ ↦ hsub.trans (hpi ▸ hHi_sub i)⟩
        have hg := hsub.trans (maximizerFinset_subset_triangleGrid Φ f r)
        rw [lowerTri_subset_iff, mem_triangleGrid_iff, mem_triangleGrid_iff,
          mem_triangleGrid_iff] at hg
        obtain ⟨i, hi⟩ := hH.1.2.2.1 a b (by omega) (by omega) (by omega)
        have hr := (lowerTri_subset_maximizerFinset_iff hf_mc (by omega) (by omega) (by omega)
          r).mp hsub
        have hpi := (lowerTri_subset_maximizerFinset_iff hf_mc (by omega) (by omega) (by omega)
          (p i)).mp ((mem_lowerTriAnchors_iff.mp hi).trans (hHi_sub i))
        exact ⟨i, hpi.trans hr.symm, mem_lowerTriAnchors_iff.mp hi⟩
      have hU : upperTriAnchors D = I.biUnion (fun i ↦ upperTriAnchors (H i)) := by
        ext ⟨a, b⟩
        simp only [mem_upperTriAnchors_iff, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, I, D]
        refine ⟨fun hsub ↦ ?_, fun ⟨i, hpi, hsub⟩ ↦ hsub.trans (hpi ▸ hHi_sub i)⟩
        have hg := hsub.trans (maximizerFinset_subset_triangleGrid Φ f r)
        rw [upperTri_subset_iff, mem_triangleGrid_iff, mem_triangleGrid_iff,
          mem_triangleGrid_iff] at hg
        obtain ⟨i, hi⟩ := hH.1.2.2.2 a b (by omega) (by omega) (by omega)
        have hr := (upperTri_subset_maximizerFinset_iff hf_mc (by omega) (by omega) (by omega)
          r).mp hsub
        have hpi := (upperTri_subset_maximizerFinset_iff hf_mc (by omega) (by omega) (by omega)
          (p i)).mp ((mem_upperTriAnchors_iff.mp hi).trans (hHi_sub i))
        exact ⟨i, hpi.trans hr.symm, mem_upperTriAnchors_iff.mp hi⟩
      have hS_eq : D = I.biUnion H := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, I, D]
        refine ⟨fun hx ↦ ?_, fun ⟨i, hpi, hxi⟩ ↦ (hpi ▸ hHi_sub i) hxi⟩
        have hD_mc : IsMNaturalConvexSet2D (D : Set (ℤ × ℤ)) :=
          (coe_maximizerFinset Φ f r).symm ▸ hf_mc.isMNaturalConvexSet2D_maximizerSet r
        rcases exists_triAnchor_of_mem_of_isTwoDimensional hD_mc h2d hx with
          ⟨t, ht, hxt⟩ | ⟨t, ht, hxt⟩
        · rw [hL, Finset.mem_biUnion] at ht
          obtain ⟨i, hiI, hit⟩ := ht
          exact ⟨i, (Finset.mem_filter.mp hiI).2, (mem_lowerTriAnchors_iff.mp hit) hxt⟩
        · rw [hU, Finset.mem_biUnion] at ht
          obtain ⟨i, hiI, hit⟩ := ht
          exact ⟨i, (Finset.mem_filter.mp hiI).2, (mem_upperTriAnchors_iff.mp hit) hxt⟩
      have hI_ne : I.Nonempty := by
        rw [isTwoDimensional_def] at h2d
        obtain ⟨a, b, h | h⟩ := h2d
        · have hm : (a, b) ∈ lowerTriAnchors D := mem_lowerTriAnchors_iff.mpr h
          rw [hL, Finset.mem_biUnion] at hm; obtain ⟨i, hi, _⟩ := hm; exact ⟨i, hi⟩
        · have hm : (a, b) ∈ upperTriAnchors D := mem_upperTriAnchors_iff.mpr h
          rw [hU, Finset.mem_biUnion] at hm; obtain ⟨i, hi, _⟩ := hm; exact ⟨i, hi⟩
      exact ⟨⟨hS_eq, hL, hU⟩, hI_ne⟩
    have hD_sub : ∀ D ∈ twoDimMaximizerFamily Φ f, D ∈ hexUnionClosure H := fun D hD ↦ by
      obtain ⟨h2d, r, rfl⟩ := (mem_twoDimMaximizerFamily_iff hf_mc).mp hD
      exact ⟨Finset.univ.filter fun i : Fin q ↦ p i = r, (htile_union r h2d).1⟩
    have hassign : IsAssignmentValuation Φ f := by
      rw [isAssignmentValuation_iff_twoDimMaximizers hΦ hf_mc hf0]
      refine ⟨fun D hD ↦ ?_, ?_⟩
      · obtain ⟨h2d, r, rfl⟩ := (mem_twoDimMaximizerFamily_iff hf_mc).mp hD
        obtain ⟨hU, hI_ne⟩ := htile_union r h2d
        have hD_mc : IsMNaturalConvexSet2D
            ((maximizerFinset Φ f r : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) :=
          (coe_maximizerFinset Φ f r).symm ▸ hf_mc.isMNaturalConvexSet2D_maximizerSet r
        exact (lemma_closure hH hI_ne hD_mc hU).1
      · obtain ⟨i₀, hi₀_pos⟩ := hH.2.2
        let D₀ := maximizerFinset Φ f (p i₀)
        have h2d₀ : IsTwoDimensional D₀ := by
          have h2di := (hH.1.1 i₀).2.2
          rw [isTwoDimensional_def] at h2di ⊢
          obtain ⟨a, b, h | h⟩ := h2di
          · exact ⟨a, b, Or.inl (h.trans (hHi_sub i₀))⟩
          · exact ⟨a, b, Or.inr (h.trans (hHi_sub i₀))⟩
        have hD₀_mem : D₀ ∈ twoDimMaximizerFamily Φ f :=
          (mem_twoDimMaximizerFamily_iff hf_mc).mpr ⟨h2d₀, p i₀, rfl⟩
        obtain ⟨hU₀, hI₀_ne⟩ := htile_union (p i₀) h2d₀
        have hD₀_mc : IsMNaturalConvexSet2D (D₀ : Set (ℤ × ℤ)) :=
          (coe_maximizerFinset Φ f (p i₀)).symm ▸ hf_mc.isMNaturalConvexSet2D_maximizerSet (p i₀)
        exact ⟨D₀, hD₀_mem, (lemma_closure hH hI₀_ne hD₀_mc hU₀).2 ⟨i₀, by simp, hi₀_pos⟩⟩
    exact ⟨hassign, hD_sub⟩

/-! #### Explicit Mixed-Form LP Matrices for `Inverse-Hexagon` -/

/-- Base variable index type for `Inverse-Hexagon`: $|T_\Phi|$ values $f(x)$, $q$ intercepts $d_i$,
and $2q$ slope coordinates $p_i = (p_i^1, p_i^2)$ (total $|T_\Phi| + 3q$). -/
abbrev HexBaseVar (Φ : ℤ) (q : ℕ) : Type :=
  triangleGrid Φ ⊕ Fin q ⊕ (Fin q × Fin 2)

theorem card_hexBaseVar (Φ : ℤ) (q : ℕ) :
    Fintype.card (HexBaseVar Φ q) = (triangleGrid Φ).card + 3 * q := by
  simp only [HexBaseVar, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, Fintype.card_prod]
  omega

/-- Equality constraint index type for `Inverse-Hexagon`: $\sum_{i=1}^q |H_i|$ tile-constancy
equations plus the single normalization equation $f(0, 0) = 0$. -/
abbrev HexEqIdx {q : ℕ} (H : Fin q → Finset (ℤ × ℤ)) : Type :=
  (Σ i : Fin q, H i) ⊕ Unit

theorem card_hexEqIdx {q : ℕ} (H : Fin q → Finset (ℤ × ℤ)) :
    Fintype.card (HexEqIdx H) = (∑ i : Fin q, (H i).card) + 1 := by
  simp [HexEqIdx]

/-- Base inequality constraint index type for `Inverse-Hexagon`: $3|T_{\Phi - 2}|$ local
$M^\natural$-concavity inequalities plus $q|T_\Phi|$ global maximality inequalities. -/
abbrev HexBaseIneqIdx (Φ : ℤ) (q : ℕ) : Type :=
  MNaturalIneqIdx Φ ⊕ (Fin q × triangleGrid Φ)

theorem card_hexBaseIneqIdx (Φ : ℤ) (q : ℕ) :
    Fintype.card (HexBaseIneqIdx Φ q) =
      3 * (triangleGrid (Φ - 2)).card + q * (triangleGrid Φ).card := by
  simp [HexBaseIneqIdx]

/-- Total base constraint count bound $3|T_{\Phi - 2}| + 6|T_\Phi| + q|T_\Phi|$. -/
theorem card_hexBaseConstraints_le {Φ : ℤ} (hΦ : 0 < Φ) {q : ℕ}
    {H : Fin q → Finset (ℤ × ℤ)} (hH : IsHexagonalization Φ H) :
    Fintype.card (HexEqIdx H) + Fintype.card (HexBaseIneqIdx Φ q) ≤
      3 * (triangleGrid (Φ - 2)).card + 6 * (triangleGrid Φ).card + q * (triangleGrid Φ).card := by
  rw [card_hexEqIdx, card_hexBaseIneqIdx]
  have hsum := sum_card_hexagons_add_one_le hΦ hH
  omega

/-- Packing `(f, d, p)` into a base LP variable vector `HexBaseVar Φ q → ℝ`. -/
def packHexBaseVar (Φ : ℤ) {q : ℕ} (f : ℤ × ℤ → ℝ) (d : Fin q → ℝ)
    (p : Fin q → ℝ × ℝ) : HexBaseVar Φ q → ℝ
  | Sum.inl x => f x.1
  | Sum.inr (Sum.inl i) => d i
  | Sum.inr (Sum.inr (i, 0)) => (p i).1
  | Sum.inr (Sum.inr (i, 1)) => (p i).2

/-- Base equality constraint matrix $A_{\mathrm{eq}}$ encoding $f(x) - \langle p_i, x \rangle
- d_i = 0$ for all $i \in [q], x \in H_i$, and $f(0, 0) = 0$. -/
def hexBaseEqMatrix (Φ : ℤ) {q : ℕ} (H : Fin q → Finset (ℤ × ℤ)) :
    Matrix (HexEqIdx H) (HexBaseVar Φ q) ℝ
  | Sum.inl ⟨_, x⟩, Sum.inl y => if y.1 = x.1 then 1 else 0
  | Sum.inl ⟨i, _⟩, Sum.inr (Sum.inl j) => if j = i then -1 else 0
  | Sum.inl ⟨i, x⟩, Sum.inr (Sum.inr (j, r)) =>
      if j = i then (match r with | 0 => -(x.1.1 : ℝ) | 1 => -(x.1.2 : ℝ)) else 0
  | Sum.inr (), Sum.inl y => if y.1 = (0, 0) then 1 else 0
  | Sum.inr (), Sum.inr _ => 0

/-- Base inequality constraint matrix $A_{\mathrm{ineq}}$ encoding $A_{\mathrm{MN}} f \ge 0$ and
$d_i - (f(x) - \langle p_i, x \rangle) \ge 0$ for all $i \in [q], x \in T_\Phi$. -/
def hexBaseIneqMatrix (Φ : ℤ) (q : ℕ) :
    Matrix (HexBaseIneqIdx Φ q) (HexBaseVar Φ q) ℝ
  | Sum.inl r, Sum.inl y => mNaturalIneqMatrix Φ r y
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr (_, x), Sum.inl y => if y = x then -1 else 0
  | Sum.inr (i, _), Sum.inr (Sum.inl j) => if j = i then 1 else 0
  | Sum.inr (i, x), Sum.inr (Sum.inr (j, r)) =>
      if j = i then (match r with | 0 => (x.1.1 : ℝ) | 1 => (x.1.2 : ℝ)) else 0

private lemma sum_ite_val_eq_triangleGrid {Φ : ℤ} (f : ℤ × ℤ → ℝ) {x : ℤ × ℤ}
    (hx : x ∈ triangleGrid Φ) :
    (∑ y : triangleGrid Φ, (if y.1 = x then (1 : ℝ) else 0) * f y.1) = f x := by
  have h : (∑ y : triangleGrid Φ, (if y.1 = x then (1 : ℝ) else 0) * f y.1) =
      ∑ y : triangleGrid Φ, if y = ⟨x, hx⟩ then f x else 0 := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y.1 = x
    · have hye : y = ⟨x, hx⟩ := Subtype.ext hy; simp [hye]
    · have hye : y ≠ ⟨x, hx⟩ := fun h' ↦ hy (congrArg Subtype.val h'); simp [hy, hye]
  rw [h]; simp

private lemma sum_slope_coords {Φ : ℤ} {q : ℕ} (f : ℤ × ℤ → ℝ) (d : Fin q → ℝ)
    (p : Fin q → ℝ × ℝ) (i : Fin q) (c₀ c₁ : ℝ) :
    (∑ jr : Fin q × Fin 2,
      (if jr.1 = i then (match jr.2 with | 0 => c₀ | 1 => c₁) else 0) *
        packHexBaseVar Φ f d p (Sum.inr (Sum.inr jr))) =
      c₀ * (p i).1 + c₁ * (p i).2 := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, packHexBaseVar]
  have ha : ∀ j : Fin q,
      (if j = i then c₀ else 0) * (p j).1 + (if j = i then c₁ else 0) * (p j).2 =
      if j = i then c₀ * (p i).1 + c₁ * (p i).2 else 0 := fun j ↦ by
    split_ifs with h
    · subst h; ring
    · simp
  rw [Finset.sum_congr rfl fun j _ ↦ ha j]
  simp

private lemma hexBaseEqMatrix_mulVec_pack {Φ : ℤ} (hΦ : 0 ≤ Φ) {q : ℕ}
    {H : Fin q → Finset (ℤ × ℤ)} (hHsub : ∀ i : Fin q, H i ⊆ triangleGrid Φ)
    (f : ℤ × ℤ → ℝ) (d : Fin q → ℝ) (p : Fin q → ℝ × ℝ) :
    hexBaseEqMatrix Φ H *ᵥ packHexBaseVar Φ f d p = 0 ↔
      (∀ i : Fin q, ∀ x ∈ H i, tiltedVal f (p i) x = d i) ∧ f (0, 0) = 0 := by
  have hrow1 : ∀ (i : Fin q) (x : H i),
      (hexBaseEqMatrix Φ H *ᵥ packHexBaseVar Φ f d p) (Sum.inl ⟨i, x⟩) =
        tiltedVal f (p i) x.1 - d i := fun i x ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : (∑ y : triangleGrid Φ,
        hexBaseEqMatrix Φ H (Sum.inl ⟨i, x⟩) (Sum.inl y) *
          packHexBaseVar Φ f d p (Sum.inl y)) = f x.1 :=
      sum_ite_val_eq_triangleGrid f (hHsub i x.2)
    have h2 : (∑ j : Fin q,
        hexBaseEqMatrix Φ H (Sum.inl ⟨i, x⟩) (Sum.inr (Sum.inl j)) *
          packHexBaseVar Φ f d p (Sum.inr (Sum.inl j))) = -d i := by
      simp [hexBaseEqMatrix, packHexBaseVar]
    have h3 : (∑ jr : Fin q × Fin 2,
        hexBaseEqMatrix Φ H (Sum.inl ⟨i, x⟩) (Sum.inr (Sum.inr jr)) *
          packHexBaseVar Φ f d p (Sum.inr (Sum.inr jr))) =
        -(x.1.1 : ℝ) * (p i).1 + -(x.1.2 : ℝ) * (p i).2 :=
      sum_slope_coords f d p i (-(x.1.1 : ℝ)) (-(x.1.2 : ℝ))
    rw [h1, h2, h3, tiltedVal_def, slopePair_def]; ring
  have hrow2 : (hexBaseEqMatrix Φ H *ᵥ packHexBaseVar Φ f d p) (Sum.inr ()) = f (0, 0) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hexBaseEqMatrix, packHexBaseVar,
      zero_mul, Finset.sum_const_zero, add_zero]
    exact sum_ite_val_eq_triangleGrid f (zero_mem_triangleGrid hΦ)
  rw [funext_iff]
  simp only [Pi.zero_apply, Sum.forall, Sigma.forall]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i x hx ↦ ?_, by simpa [hrow2] using h2 ()⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i x ↦ by rw [hrow1 i x, h1 i x.1 x.2, sub_self],
      fun ⟨⟩ ↦ by rw [hrow2, h2]⟩⟩
  have := h1 i ⟨x, hx⟩; rw [hrow1 i ⟨x, hx⟩] at this; linarith

private lemma hexBaseIneqMatrix_mulVec_pack {Φ : ℤ} {q : ℕ}
    (f : ℤ × ℤ → ℝ) (d : Fin q → ℝ) (p : Fin q → ℝ × ℝ) :
    (∀ r : HexBaseIneqIdx Φ q,
      0 ≤ (hexBaseIneqMatrix Φ q *ᵥ packHexBaseVar Φ f d p) r) ↔
      SatisfiesLocalMNaturalIneq Φ f ∧
      (∀ i : Fin q, ∀ x ∈ triangleGrid Φ, tiltedVal f (p i) x ≤ d i) := by
  rw [Sum.forall]
  have hMN : (∀ r : MNaturalIneqIdx Φ,
      0 ≤ (hexBaseIneqMatrix Φ q *ᵥ packHexBaseVar Φ f d p) (Sum.inl r)) ↔
      SatisfiesLocalMNaturalIneq Φ f := by
    rw [← isMNaturalConcave_iff_satisfiesLocalMNaturalIneq, ← mulVec_mNaturalIneqMatrix_nonneg_iff]
    refine forall_congr' fun r ↦ ?_
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hexBaseIneqMatrix, packHexBaseVar]
  rw [hMN]
  refine and_congr_right fun _ ↦ ?_
  rw [Prod.forall]
  have hrow : ∀ (i : Fin q) (x : triangleGrid Φ),
      (hexBaseIneqMatrix Φ q *ᵥ packHexBaseVar Φ f d p) (Sum.inr (i, x)) =
        d i - tiltedVal f (p i) x.1 := fun i x ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : (∑ y : triangleGrid Φ,
        hexBaseIneqMatrix Φ q (Sum.inr (i, x)) (Sum.inl y) *
          packHexBaseVar Φ f d p (Sum.inl y)) = -f x.1 := by
      simp [hexBaseIneqMatrix, packHexBaseVar]
    have h2 : (∑ j : Fin q,
        hexBaseIneqMatrix Φ q (Sum.inr (i, x)) (Sum.inr (Sum.inl j)) *
          packHexBaseVar Φ f d p (Sum.inr (Sum.inl j))) = d i := by
      simp [hexBaseIneqMatrix, packHexBaseVar]
    have h3 : (∑ jr : Fin q × Fin 2,
        hexBaseIneqMatrix Φ q (Sum.inr (i, x)) (Sum.inr (Sum.inr jr)) *
          packHexBaseVar Φ f d p (Sum.inr (Sum.inr jr))) =
        (x.1.1 : ℝ) * (p i).1 + (x.1.2 : ℝ) * (p i).2 :=
      sum_slope_coords f d p i (x.1.1 : ℝ) (x.1.2 : ℝ)
    rw [h1, h2, h3, tiltedVal_def, slopePair_def]; ring
  refine ⟨fun h i x hx ↦ ?_, fun h i x ↦ ?_⟩
  · have hi := h i ⟨x, hx⟩; rw [hrow i ⟨x, hx⟩] at hi; linarith
  · rw [hrow i x]; linarith [h i x.1 x.2]

private lemma unpack_hexBaseVar {Φ : ℤ} {q : ℕ} (v : HexBaseVar Φ q → ℝ) :
    v = packHexBaseVar Φ
      (fun x ↦ if hx : x ∈ triangleGrid Φ then v (Sum.inl ⟨x, hx⟩) else 0)
      (fun i ↦ v (Sum.inr (Sum.inl i)))
      (fun i ↦ (v (Sum.inr (Sum.inr (i, 0))), v (Sum.inr (Sum.inr (i, 1))))) := by
  ext x
  rcases x with x | i | ⟨i, r⟩
  · simp [packHexBaseVar, x.2]
  · rfl
  · fin_cases r <;> rfl

/-- Variable index type for the linearized $\ell_1$-norm LP of `Inverse-Hexagon`:
base variables `HexBaseVar Φ q` ($|T_\Phi| + 3q$) plus $|T_\Phi|$ auxiliary deviation
variables $z(x)$. -/
abbrev InverseHexL1Var (Φ : ℤ) (q : ℕ) : Type :=
  HexBaseVar Φ q ⊕ triangleGrid Φ

/-- Variable index type for the linearized $\ell_\infty$-norm LP of `Inverse-Hexagon`:
base variables `HexBaseVar Φ q` ($|T_\Phi| + 3q$) plus $1$ auxiliary bound variable $t$. -/
abbrev InverseHexLinfVar (Φ : ℤ) (q : ℕ) : Type :=
  HexBaseVar Φ q ⊕ Unit

/-- Inequality constraint index type for the linearized $\ell_1$- and $\ell_\infty$-norm LPs of
`Inverse-Hexagon`: base inequalities `HexBaseIneqIdx Φ q` plus $2|T_\Phi|$ norm linearization
inequalities. -/
abbrev InverseHexLPIneq (Φ : ℤ) (q : ℕ) : Type :=
  HexBaseIneqIdx Φ q ⊕ (Bool × triangleGrid Φ)

theorem card_inverseHexL1Var (Φ : ℤ) (q : ℕ) :
    Fintype.card (InverseHexL1Var Φ q) =
      (triangleGrid Φ).card + 3 * q + (triangleGrid Φ).card := by
  change Fintype.card (HexBaseVar Φ q ⊕ triangleGrid Φ) = _
  rw [Fintype.card_sum, card_hexBaseVar, Fintype.card_coe]

theorem card_inverseHexLinfVar (Φ : ℤ) (q : ℕ) :
    Fintype.card (InverseHexLinfVar Φ q) = (triangleGrid Φ).card + 3 * q + 1 := by
  change Fintype.card (HexBaseVar Φ q ⊕ Unit) = _
  rw [Fintype.card_sum, card_hexBaseVar, Fintype.card_unit]

theorem card_inverseHexLPIneq (Φ : ℤ) (q : ℕ) :
    Fintype.card (InverseHexLPIneq Φ q) =
      3 * (triangleGrid (Φ - 2)).card + q * (triangleGrid Φ).card +
        2 * (triangleGrid Φ).card := by
  change Fintype.card (HexBaseIneqIdx Φ q ⊕ (Bool × triangleGrid Φ)) = _
  rw [Fintype.card_sum, card_hexBaseIneqIdx, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_coe]

/-- Equality matrix for the $\ell_1$-norm LP of `Inverse-Hexagon`. -/
def inverseHexL1EqMatrix (Φ : ℤ) {q : ℕ} (H : Fin q → Finset (ℤ × ℤ)) :
    Matrix (HexEqIdx H) (InverseHexL1Var Φ q) ℝ
  | r, Sum.inl v => hexBaseEqMatrix Φ H r v
  | _, Sum.inr _ => 0

/-- Inequality matrix for the $\ell_1$-norm LP of `Inverse-Hexagon`. -/
def inverseHexL1IneqMatrix (Φ : ℤ) (q : ℕ) :
    Matrix (InverseHexLPIneq Φ q) (InverseHexL1Var Φ q) ℝ
  | Sum.inl r, Sum.inl v => hexBaseIneqMatrix Φ q r v
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr (false, y), Sum.inl (Sum.inl x) => if x = y then -1 else 0
  | Sum.inr (false, _), Sum.inl (Sum.inr _) => 0
  | Sum.inr (false, y), Sum.inr x => if x = y then 1 else 0
  | Sum.inr (true, y), Sum.inl (Sum.inl x) => if x = y then 1 else 0
  | Sum.inr (true, _), Sum.inl (Sum.inr _) => 0
  | Sum.inr (true, y), Sum.inr x => if x = y then 1 else 0

/-- Inequality right-hand side vector for both the $\ell_1$- and $\ell_\infty$-norm LPs of
`Inverse-Hexagon`. -/
def inverseHexLPRhs (Φ : ℤ) (q : ℕ) (g : ℤ × ℤ → ℝ) : InverseHexLPIneq Φ q → ℝ
  | Sum.inl _ => 0
  | Sum.inr (false, y) => -g y.1
  | Sum.inr (true, y) => g y.1

/-- Objective vector for the $\ell_1$-norm LP of `Inverse-Hexagon`: $\sum_{x \in T_\Phi} z(x)$. -/
def inverseHexL1Obj (Φ : ℤ) (q : ℕ) : InverseHexL1Var Φ q → ℝ
  | Sum.inl _ => 0
  | Sum.inr _ => 1

/-- Equality matrix for the $\ell_\infty$-norm LP of `Inverse-Hexagon`. -/
def inverseHexLinfEqMatrix (Φ : ℤ) {q : ℕ} (H : Fin q → Finset (ℤ × ℤ)) :
    Matrix (HexEqIdx H) (InverseHexLinfVar Φ q) ℝ
  | r, Sum.inl v => hexBaseEqMatrix Φ H r v
  | _, Sum.inr _ => 0

/-- Inequality matrix for the $\ell_\infty$-norm LP of `Inverse-Hexagon`. -/
def inverseHexLinfIneqMatrix (Φ : ℤ) (q : ℕ) :
    Matrix (InverseHexLPIneq Φ q) (InverseHexLinfVar Φ q) ℝ
  | Sum.inl r, Sum.inl v => hexBaseIneqMatrix Φ q r v
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr (false, y), Sum.inl (Sum.inl x) => if x = y then -1 else 0
  | Sum.inr (false, _), Sum.inl (Sum.inr _) => 0
  | Sum.inr (false, _), Sum.inr () => 1
  | Sum.inr (true, y), Sum.inl (Sum.inl x) => if x = y then 1 else 0
  | Sum.inr (true, _), Sum.inl (Sum.inr _) => 0
  | Sum.inr (true, _), Sum.inr () => 1

/-- Objective vector for the $\ell_\infty$-norm LP of `Inverse-Hexagon`: $t$. -/
def inverseHexLinfObj (Φ : ℤ) (q : ℕ) : InverseHexLinfVar Φ q → ℝ
  | Sum.inl _ => 0
  | Sum.inr () => 1

private lemma abs_sub_le_iff_bool_ineq {Φ : ℤ} {q : ℕ} {g f bnd : ℤ × ℤ → ℝ}
    {val : Bool × triangleGrid Φ → ℝ}
    (hfalse : ∀ y : triangleGrid Φ, val (false, y) = -f y.1 + bnd y.1)
    (htrue : ∀ y : triangleGrid Φ, val (true, y) = f y.1 + bnd y.1) :
    (∀ by_ : Bool × triangleGrid Φ, inverseHexLPRhs Φ q g (Sum.inr by_) ≤ val by_) ↔
      ∀ x ∈ triangleGrid Φ, |f x - g x| ≤ bnd x := by
  constructor
  · intro h x hx
    have h1 := h (false, ⟨x, hx⟩); rw [hfalse, inverseHexLPRhs] at h1
    have h2 := h (true, ⟨x, hx⟩); rw [htrue, inverseHexLPRhs] at h2
    rw [abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩
  · rintro h ⟨b, y⟩
    cases b
    · rw [hfalse, inverseHexLPRhs]; linarith [(abs_sub_le_iff.mp (h y.1 y.2)).1]
    · rw [htrue, inverseHexLPRhs]; linarith [(abs_sub_le_iff.mp (h y.1 y.2)).2]

/-- Primal feasibility characterization for the $\ell_1$-norm LP of `Inverse-Hexagon`. -/
theorem isMixedLPPrimalFeasible_inverseHexL1_iff {Φ : ℤ} (hΦ : 0 ≤ Φ) {q : ℕ}
    {H : Fin q → Finset (ℤ × ℤ)} (hHsub : ∀ i : Fin q, H i ⊆ triangleGrid Φ)
    (g f z : ℤ × ℤ → ℝ) (d : Fin q → ℝ) (p : Fin q → ℝ × ℝ) :
    LinearProgramming.IsMixedLPPrimalFeasible
      (inverseHexL1EqMatrix Φ H) 0
      (inverseHexL1IneqMatrix Φ q) (inverseHexLPRhs Φ q g)
      (Sum.elim (packHexBaseVar Φ f d p) (fun x : triangleGrid Φ ↦ z x.1)) ↔
    (SatisfiesLocalMNaturalIneq Φ f ∧
     (∀ i : Fin q, ∀ x ∈ H i, tiltedVal f (p i) x = d i) ∧
     (∀ i : Fin q, ∀ x ∈ triangleGrid Φ, tiltedVal f (p i) x ≤ d i) ∧
     f (0, 0) = 0) ∧
    (∀ x ∈ triangleGrid Φ, |f x - g x| ≤ z x) := by
  rw [LinearProgramming.isMixedLPPrimalFeasible_iff, Sum.forall]
  have hEq : inverseHexL1EqMatrix Φ H *ᵥ
      Sum.elim (packHexBaseVar Φ f d p) (fun x : triangleGrid Φ ↦ z x.1) =
      hexBaseEqMatrix Φ H *ᵥ packHexBaseVar Φ f d p := by
    ext r; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, inverseHexL1EqMatrix]
  have hIneq_base : (∀ r : HexBaseIneqIdx Φ q,
      inverseHexLPRhs Φ q g (Sum.inl r) ≤
        (inverseHexL1IneqMatrix Φ q *ᵥ
          Sum.elim (packHexBaseVar Φ f d p) (fun x : triangleGrid Φ ↦ z x.1)) (Sum.inl r)) ↔
      ∀ r : HexBaseIneqIdx Φ q, 0 ≤ (hexBaseIneqMatrix Φ q *ᵥ packHexBaseVar Φ f d p) r :=
    forall_congr' fun r ↦ by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, inverseHexL1IneqMatrix,
        inverseHexLPRhs]
  have habs := abs_sub_le_iff_bool_ineq (Φ := Φ) (q := q) (g := g) (f := f) (bnd := z)
    (val := fun by_ ↦ (inverseHexL1IneqMatrix Φ q *ᵥ
      Sum.elim (packHexBaseVar Φ f d p) (fun x : triangleGrid Φ ↦ z x.1)) (Sum.inr by_))
    (fun y ↦ by simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, inverseHexL1IneqMatrix,
      packHexBaseVar])
    (fun y ↦ by simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, inverseHexL1IneqMatrix,
      packHexBaseVar])
  rw [hEq, hexBaseEqMatrix_mulVec_pack hΦ hHsub, hIneq_base, hexBaseIneqMatrix_mulVec_pack, habs]
  tauto

/-- Primal feasibility characterization for the $\ell_\infty$-norm LP of `Inverse-Hexagon`. -/
theorem isMixedLPPrimalFeasible_inverseHexLinf_iff {Φ : ℤ} (hΦ : 0 ≤ Φ) {q : ℕ}
    {H : Fin q → Finset (ℤ × ℤ)} (hHsub : ∀ i : Fin q, H i ⊆ triangleGrid Φ)
    (g f : ℤ × ℤ → ℝ) (d : Fin q → ℝ) (p : Fin q → ℝ × ℝ) (t : ℝ) :
    LinearProgramming.IsMixedLPPrimalFeasible
      (inverseHexLinfEqMatrix Φ H) 0
      (inverseHexLinfIneqMatrix Φ q) (inverseHexLPRhs Φ q g)
      (Sum.elim (packHexBaseVar Φ f d p) (fun _ : Unit ↦ t)) ↔
    (SatisfiesLocalMNaturalIneq Φ f ∧
     (∀ i : Fin q, ∀ x ∈ H i, tiltedVal f (p i) x = d i) ∧
     (∀ i : Fin q, ∀ x ∈ triangleGrid Φ, tiltedVal f (p i) x ≤ d i) ∧
     f (0, 0) = 0) ∧
    linfDist Φ f g ≤ t := by
  rw [LinearProgramming.isMixedLPPrimalFeasible_iff, linfDist_le_iff hΦ, Sum.forall]
  have hEq : inverseHexLinfEqMatrix Φ H *ᵥ
      Sum.elim (packHexBaseVar Φ f d p) (fun _ : Unit ↦ t) =
      hexBaseEqMatrix Φ H *ᵥ packHexBaseVar Φ f d p := by
    ext r; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, inverseHexLinfEqMatrix]
  have hIneq_base : (∀ r : HexBaseIneqIdx Φ q,
      inverseHexLPRhs Φ q g (Sum.inl r) ≤
        (inverseHexLinfIneqMatrix Φ q *ᵥ
          Sum.elim (packHexBaseVar Φ f d p) (fun _ : Unit ↦ t)) (Sum.inl r)) ↔
      ∀ r : HexBaseIneqIdx Φ q, 0 ≤ (hexBaseIneqMatrix Φ q *ᵥ packHexBaseVar Φ f d p) r :=
    forall_congr' fun r ↦ by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, inverseHexLinfIneqMatrix,
        inverseHexLPRhs]
  have habs := abs_sub_le_iff_bool_ineq (Φ := Φ) (q := q) (g := g) (f := f) (bnd := fun _ ↦ t)
    (val := fun by_ ↦ (inverseHexLinfIneqMatrix Φ q *ᵥ
      Sum.elim (packHexBaseVar Φ f d p) (fun _ : Unit ↦ t)) (Sum.inr by_))
    (fun y ↦ by simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, inverseHexLinfIneqMatrix,
      packHexBaseVar])
    (fun y ↦ by simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, inverseHexLinfIneqMatrix,
      packHexBaseVar])
  rw [hEq, hexBaseEqMatrix_mulVec_pack hΦ hHsub, hIneq_base, hexBaseIneqMatrix_mulVec_pack, habs]
  tauto

private lemma zero_hexBase_constraints (Φ : ℤ) {q : ℕ} (H : Fin q → Finset (ℤ × ℤ)) :
    SatisfiesLocalMNaturalIneq Φ (fun _ ↦ 0) ∧
    (∀ i : Fin q, ∀ x ∈ H i, tiltedVal (fun _ ↦ 0) (0, 0) x = 0) ∧
    (∀ _ : Fin q, ∀ x ∈ triangleGrid Φ, tiltedVal (fun _ ↦ 0) (0, 0) x ≤ 0) ∧
    (fun _ : ℤ × ℤ ↦ (0 : ℝ)) (0, 0) = 0 := by
  refine ⟨?_, fun _ _ _ ↦ by simp [tiltedVal_def],
    fun _ _ _ ↦ by simp [tiltedVal_def], rfl⟩
  rw [satisfiesLocalMNaturalIneq_def]
  intro _ _ _ _ _; simp

/-- **Theorem 4.2 ($\ell_1$-norm)**: For a feasible hexagonalization
$\mathcal{H} = \{H_i\}_{i=1}^q$ of $T_\Phi$ ($\Phi > 0$), `Inverse-Hexagon` under the
$\ell_1$-norm is equivalent to a mixed-form linear program with at most $|T_\Phi|$ auxiliary
variables beyond the $|T_\Phi| + 3q$ base variables and at most
$3|T_{\Phi - 2}| + 6|T_\Phi| + q|T_\Phi| + 2|T_\Phi|$ total constraints, and admits an optimal
solution. -/
theorem inverseHexagon_lp_l1 {Φ : ℤ} (hΦ : 0 < Φ) {q : ℕ}
    {H : Fin q → Finset (ℤ × ℤ)} (hH : IsFeasibleHexagonalization Φ H) (g : ℤ × ℤ → ℝ) :
    (Fintype.card (InverseHexL1Var Φ q) - ((triangleGrid Φ).card + 3 * q) ≤
      (triangleGrid Φ).card) ∧
    (Fintype.card (HexEqIdx H) + Fintype.card (InverseHexLPIneq Φ q) ≤
      3 * (triangleGrid (Φ - 2)).card + 6 * (triangleGrid Φ).card +
        q * (triangleGrid Φ).card + 2 * (triangleGrid Φ).card) ∧
    (∀ f : ℤ × ℤ → ℝ,
      IsInverseHexagonOptimalL1 Φ H g f ↔
        ∃ (d : Fin q → ℝ) (p : Fin q → ℝ × ℝ),
          LinearProgramming.IsMixedLPPrimalOptimal
            (inverseHexL1EqMatrix Φ H) 0
            (inverseHexL1IneqMatrix Φ q) (inverseHexLPRhs Φ q g) (inverseHexL1Obj Φ q)
            (Sum.elim (packHexBaseVar Φ f d p)
              (fun x : triangleGrid Φ ↦ |f x.1 - g x.1|))) ∧
    (∃ f : ℤ × ℤ → ℝ, IsInverseHexagonOptimalL1 Φ H g f) := by
  have hHsub : ∀ i : Fin q, H i ⊆ triangleGrid Φ := fun i ↦ (hH.1.1 i).1
  have hobj : ∀ (f z : ℤ × ℤ → ℝ) (d : Fin q → ℝ) (p : Fin q → ℝ × ℝ),
      inverseHexL1Obj Φ q ⬝ᵥ
        Sum.elim (packHexBaseVar Φ f d p) (fun x : triangleGrid Φ ↦ z x.1) =
      ∑ x ∈ triangleGrid Φ, z x := fun f z d p ↦ by
    simp only [dotProduct, Fintype.sum_sum_type, inverseHexL1Obj, Sum.elim_inl, Sum.elim_inr,
      zero_mul, one_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.univ_eq_attach, Finset.sum_attach]
  have hunpack : ∀ w : InverseHexL1Var Φ q → ℝ,
      ∃ (f' z' : ℤ × ℤ → ℝ) (d' : Fin q → ℝ) (p' : Fin q → ℝ × ℝ),
        w = Sum.elim (packHexBaseVar Φ f' d' p') (fun x : triangleGrid Φ ↦ z' x.1) := fun w ↦ by
    let f' : ℤ × ℤ → ℝ := fun x ↦ if hx : x ∈ triangleGrid Φ then w (Sum.inl (Sum.inl ⟨x, hx⟩))
      else 0
    let z' : ℤ × ℤ → ℝ := fun x ↦ if hx : x ∈ triangleGrid Φ then w (Sum.inr ⟨x, hx⟩) else 0
    let d' : Fin q → ℝ := fun i ↦ w (Sum.inl (Sum.inr (Sum.inl i)))
    let p' : Fin q → ℝ × ℝ := fun i ↦
      (w (Sum.inl (Sum.inr (Sum.inr (i, 0)))), w (Sum.inl (Sum.inr (Sum.inr (i, 1)))))
    refine ⟨f', z', d', p', ?_⟩
    ext (v | x)
    · exact congrFun (unpack_hexBaseVar (fun u : HexBaseVar Φ q ↦ w (Sum.inl u))) v
    · simp only [Sum.elim_inr, z', x.2, ↓reduceDIte]
  have hfeas_of : ∀ {f' : ℤ × ℤ → ℝ} {d' : Fin q → ℝ} {p' : Fin q → ℝ × ℝ},
      (SatisfiesLocalMNaturalIneq Φ f' ∧
       (∀ i : Fin q, ∀ x ∈ H i, tiltedVal f' (p' i) x = d' i) ∧
       (∀ i : Fin q, ∀ x ∈ triangleGrid Φ, tiltedVal f' (p' i) x ≤ d' i) ∧
       f' (0, 0) = 0) →
      LinearProgramming.IsMixedLPPrimalFeasible
        (inverseHexL1EqMatrix Φ H) 0
        (inverseHexL1IneqMatrix Φ q) (inverseHexLPRhs Φ q g)
        (Sum.elim (packHexBaseVar Φ f' d' p') (fun x : triangleGrid Φ ↦ |f' x.1 - g x.1|)) :=
    fun {f' d' p'} hdp' ↦
      (isMixedLPPrimalFeasible_inverseHexL1_iff hΦ.le hHsub g f'
        (fun x ↦ |f' x - g x|) d' p').mpr ⟨hdp', fun _ _ ↦ le_rfl⟩
  have hopt_iff : ∀ f : ℤ × ℤ → ℝ,
      IsInverseHexagonOptimalL1 Φ H g f ↔
        ∃ (d : Fin q → ℝ) (p : Fin q → ℝ × ℝ),
          LinearProgramming.IsMixedLPPrimalOptimal
            (inverseHexL1EqMatrix Φ H) 0
            (inverseHexL1IneqMatrix Φ q) (inverseHexLPRhs Φ q g) (inverseHexL1Obj Φ q)
            (Sum.elim (packHexBaseVar Φ f d p)
              (fun x : triangleGrid Φ ↦ |f x.1 - g x.1|)) := fun f ↦ by
    constructor
    · rintro ⟨hf_feas, hmin⟩
      obtain ⟨d, p, hdp⟩ := (isInverseHexagonFeasible_iff_exists_dp hΦ hH f).mp hf_feas
      refine ⟨d, p, LinearProgramming.isMixedLPPrimalOptimal_iff.mpr ⟨hfeas_of hdp, fun w hw ↦ ?_⟩⟩
      obtain ⟨f', z', d', p', rfl⟩ := hunpack w
      rw [isMixedLPPrimalFeasible_inverseHexL1_iff hΦ.le hHsub] at hw
      have hf'_feas := (isInverseHexagonFeasible_iff_exists_dp hΦ hH f').mpr ⟨d', p', hw.1⟩
      rw [hobj f (fun x ↦ |f x - g x|) d p, hobj f' z' d' p']
      calc (∑ x ∈ triangleGrid Φ, |f x - g x|)
          = l1Dist Φ f g := (l1Dist_def Φ f g).symm
        _ ≤ l1Dist Φ f' g := hmin f' hf'_feas
        _ = ∑ x ∈ triangleGrid Φ, |f' x - g x| := l1Dist_def Φ f' g
        _ ≤ ∑ x ∈ triangleGrid Φ, z' x := Finset.sum_le_sum fun x hx ↦ hw.2 x hx
    · rintro ⟨d, p, hopt⟩
      rw [LinearProgramming.isMixedLPPrimalOptimal_iff] at hopt
      obtain ⟨hfeas, hmin⟩ := hopt
      rw [isMixedLPPrimalFeasible_inverseHexL1_iff hΦ.le hHsub g f (fun x ↦ |f x - g x|) d p]
        at hfeas
      refine ⟨(isInverseHexagonFeasible_iff_exists_dp hΦ hH f).mpr ⟨d, p, hfeas.1⟩,
        fun f' hf'_feas ↦ ?_⟩
      obtain ⟨d', p', hdp'⟩ := (isInverseHexagonFeasible_iff_exists_dp hΦ hH f').mp hf'_feas
      have hle := hmin _ (hfeas_of hdp')
      rw [hobj f (fun x ↦ |f x - g x|) d p, hobj f' (fun x ↦ |f' x - g x|) d' p'] at hle
      rw [l1Dist_def, l1Dist_def]; exact hle
  refine ⟨by rw [card_inverseHexL1Var]; omega,
    by rw [card_hexEqIdx, card_inverseHexLPIneq]
       have := sum_card_hexagons_add_one_le hΦ hH.1; omega, hopt_iff, ?_⟩
  have hfeas0 : ∃ w : InverseHexL1Var Φ q → ℝ,
      LinearProgramming.IsMixedLPPrimalFeasible
        (inverseHexL1EqMatrix Φ H) 0
        (inverseHexL1IneqMatrix Φ q) (inverseHexLPRhs Φ q g) w :=
    ⟨_, hfeas_of (zero_hexBase_constraints Φ H)⟩
  have hbdd : BddBelow ((inverseHexL1Obj Φ q ⬝ᵥ ·) ''
      {w | LinearProgramming.IsMixedLPPrimalFeasible
        (inverseHexL1EqMatrix Φ H) 0
        (inverseHexL1IneqMatrix Φ q) (inverseHexLPRhs Φ q g) w}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨f', z', d', p', rfl⟩ := hunpack w
    have hw' := (isMixedLPPrimalFeasible_inverseHexL1_iff hΦ.le hHsub g f' z' d' p').mp hw
    dsimp only; rw [hobj f' z' d' p']
    exact Finset.sum_nonneg fun x hx ↦ (abs_nonneg _).trans (hw'.2 x hx)
  obtain ⟨w, _, _, hw_opt, _⟩ :=
    LinearProgramming.exists_isMixedLPPrimalOptimal_and_dualOptimal_of_bddBelow hfeas0 hbdd
  obtain ⟨f, z, d, p, hw_eq⟩ := hunpack w
  rw [hw_eq] at hw_opt
  have hw_feas := (isMixedLPPrimalFeasible_inverseHexL1_iff hΦ.le hHsub g f z d p).mp
    hw_opt.isMixedLPPrimalFeasible
  refine ⟨f, (isInverseHexagonFeasible_iff_exists_dp hΦ hH f).mpr ⟨d, p, hw_feas.1⟩,
    fun f' hf'_feas ↦ ?_⟩
  obtain ⟨d', p', hdp'⟩ := (isInverseHexagonFeasible_iff_exists_dp hΦ hH f').mp hf'_feas
  have hle := hw_opt.le_dotProduct (hfeas_of hdp')
  rw [hobj f z d p, hobj f' (fun x ↦ |f' x - g x|) d' p'] at hle
  rw [l1Dist_def, l1Dist_def]
  exact (Finset.sum_le_sum fun x hx ↦ hw_feas.2 x hx).trans hle

/-- **Theorem 4.2 ($\ell_\infty$-norm)**: For a feasible hexagonalization
$\mathcal{H} = \{H_i\}_{i=1}^q$ of $T_\Phi$ ($\Phi > 0$), `Inverse-Hexagon` under the
$\ell_\infty$-norm is equivalent to a mixed-form linear program with $1 \le |T_\Phi|$ auxiliary
variable beyond the $|T_\Phi| + 3q$ base variables and at most
$3|T_{\Phi - 2}| + 6|T_\Phi| + q|T_\Phi| + 2|T_\Phi|$ total constraints, and admits an optimal
solution. -/
theorem inverseHexagon_lp_linf {Φ : ℤ} (hΦ : 0 < Φ) {q : ℕ}
    {H : Fin q → Finset (ℤ × ℤ)} (hH : IsFeasibleHexagonalization Φ H) (g : ℤ × ℤ → ℝ) :
    (Fintype.card (InverseHexLinfVar Φ q) - ((triangleGrid Φ).card + 3 * q) ≤
      (triangleGrid Φ).card) ∧
    (Fintype.card (HexEqIdx H) + Fintype.card (InverseHexLPIneq Φ q) ≤
      3 * (triangleGrid (Φ - 2)).card + 6 * (triangleGrid Φ).card +
        q * (triangleGrid Φ).card + 2 * (triangleGrid Φ).card) ∧
    (∀ f : ℤ × ℤ → ℝ,
      IsInverseHexagonOptimalLinf Φ H g f ↔
        ∃ (d : Fin q → ℝ) (p : Fin q → ℝ × ℝ),
          LinearProgramming.IsMixedLPPrimalOptimal
            (inverseHexLinfEqMatrix Φ H) 0
            (inverseHexLinfIneqMatrix Φ q) (inverseHexLPRhs Φ q g) (inverseHexLinfObj Φ q)
            (Sum.elim (packHexBaseVar Φ f d p) (fun _ : Unit ↦ linfDist Φ f g))) ∧
    (∃ f : ℤ × ℤ → ℝ, IsInverseHexagonOptimalLinf Φ H g f) := by
  have hHsub : ∀ i : Fin q, H i ⊆ triangleGrid Φ := fun i ↦ (hH.1.1 i).1
  have hcard_pos : 1 ≤ (triangleGrid Φ).card :=
    Finset.card_pos.mpr (triangleGrid_nonempty hΦ.le)
  have hobj : ∀ (f : ℤ × ℤ → ℝ) (d : Fin q → ℝ) (p : Fin q → ℝ × ℝ) (t : ℝ),
      inverseHexLinfObj Φ q ⬝ᵥ
        Sum.elim (packHexBaseVar Φ f d p) (fun _ : Unit ↦ t) = t := fun f d p t ↦ by
    simp [dotProduct, Fintype.sum_sum_type, inverseHexLinfObj]
  have hunpack : ∀ w : InverseHexLinfVar Φ q → ℝ,
      ∃ (f' : ℤ × ℤ → ℝ) (d' : Fin q → ℝ) (p' : Fin q → ℝ × ℝ) (t' : ℝ),
        w = Sum.elim (packHexBaseVar Φ f' d' p') (fun _ : Unit ↦ t') := fun w ↦ by
    let f' : ℤ × ℤ → ℝ := fun x ↦ if hx : x ∈ triangleGrid Φ then w (Sum.inl (Sum.inl ⟨x, hx⟩))
      else 0
    let d' : Fin q → ℝ := fun i ↦ w (Sum.inl (Sum.inr (Sum.inl i)))
    let p' : Fin q → ℝ × ℝ := fun i ↦
      (w (Sum.inl (Sum.inr (Sum.inr (i, 0)))), w (Sum.inl (Sum.inr (Sum.inr (i, 1)))))
    refine ⟨f', d', p', w (Sum.inr ()), ?_⟩
    ext (v | ⟨⟩)
    · exact congrFun (unpack_hexBaseVar (fun u : HexBaseVar Φ q ↦ w (Sum.inl u))) v
    · rfl
  have hfeas_of : ∀ {f' : ℤ × ℤ → ℝ} {d' : Fin q → ℝ} {p' : Fin q → ℝ × ℝ},
      (SatisfiesLocalMNaturalIneq Φ f' ∧
       (∀ i : Fin q, ∀ x ∈ H i, tiltedVal f' (p' i) x = d' i) ∧
       (∀ i : Fin q, ∀ x ∈ triangleGrid Φ, tiltedVal f' (p' i) x ≤ d' i) ∧
       f' (0, 0) = 0) →
      LinearProgramming.IsMixedLPPrimalFeasible
        (inverseHexLinfEqMatrix Φ H) 0
        (inverseHexLinfIneqMatrix Φ q) (inverseHexLPRhs Φ q g)
        (Sum.elim (packHexBaseVar Φ f' d' p') (fun _ : Unit ↦ linfDist Φ f' g)) :=
    fun {f' d' p'} hdp' ↦
      (isMixedLPPrimalFeasible_inverseHexLinf_iff hΦ.le hHsub g f' d' p' (linfDist Φ f' g)).mpr
        ⟨hdp', le_rfl⟩
  have hopt_iff : ∀ f : ℤ × ℤ → ℝ,
      IsInverseHexagonOptimalLinf Φ H g f ↔
        ∃ (d : Fin q → ℝ) (p : Fin q → ℝ × ℝ),
          LinearProgramming.IsMixedLPPrimalOptimal
            (inverseHexLinfEqMatrix Φ H) 0
            (inverseHexLinfIneqMatrix Φ q) (inverseHexLPRhs Φ q g) (inverseHexLinfObj Φ q)
            (Sum.elim (packHexBaseVar Φ f d p) (fun _ : Unit ↦ linfDist Φ f g)) := fun f ↦ by
    constructor
    · rintro ⟨hf_feas, hmin⟩
      obtain ⟨d, p, hdp⟩ := (isInverseHexagonFeasible_iff_exists_dp hΦ hH f).mp hf_feas
      refine ⟨d, p, LinearProgramming.isMixedLPPrimalOptimal_iff.mpr ⟨hfeas_of hdp, fun w hw ↦ ?_⟩⟩
      obtain ⟨f', d', p', t', rfl⟩ := hunpack w
      rw [isMixedLPPrimalFeasible_inverseHexLinf_iff hΦ.le hHsub] at hw
      have hf'_feas := (isInverseHexagonFeasible_iff_exists_dp hΦ hH f').mpr ⟨d', p', hw.1⟩
      rw [hobj, hobj]
      exact (hmin f' hf'_feas).trans hw.2
    · rintro ⟨d, p, hopt⟩
      rw [LinearProgramming.isMixedLPPrimalOptimal_iff] at hopt
      obtain ⟨hfeas, hmin⟩ := hopt
      rw [isMixedLPPrimalFeasible_inverseHexLinf_iff hΦ.le hHsub] at hfeas
      refine ⟨(isInverseHexagonFeasible_iff_exists_dp hΦ hH f).mpr ⟨d, p, hfeas.1⟩,
        fun f' hf'_feas ↦ ?_⟩
      obtain ⟨d', p', hdp'⟩ := (isInverseHexagonFeasible_iff_exists_dp hΦ hH f').mp hf'_feas
      have hle := hmin _ (hfeas_of hdp')
      rw [hobj, hobj] at hle; exact hle
  refine ⟨by rw [card_inverseHexLinfVar]; omega,
    by rw [card_hexEqIdx, card_inverseHexLPIneq]
       have := sum_card_hexagons_add_one_le hΦ hH.1; omega, hopt_iff, ?_⟩
  have hfeas0 : ∃ w : InverseHexLinfVar Φ q → ℝ,
      LinearProgramming.IsMixedLPPrimalFeasible
        (inverseHexLinfEqMatrix Φ H) 0
        (inverseHexLinfIneqMatrix Φ q) (inverseHexLPRhs Φ q g) w :=
    ⟨_, hfeas_of (zero_hexBase_constraints Φ H)⟩
  have hbdd : BddBelow ((inverseHexLinfObj Φ q ⬝ᵥ ·) ''
      {w | LinearProgramming.IsMixedLPPrimalFeasible
        (inverseHexLinfEqMatrix Φ H) 0
        (inverseHexLinfIneqMatrix Φ q) (inverseHexLPRhs Φ q g) w}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨f', d', p', t', rfl⟩ := hunpack w
    have hw' := (isMixedLPPrimalFeasible_inverseHexLinf_iff hΦ.le hHsub g f' d' p' t').mp hw
    dsimp only; rw [hobj]
    exact (linfDist_nonneg Φ f' g).trans hw'.2
  obtain ⟨w, _, _, hw_opt, _⟩ :=
    LinearProgramming.exists_isMixedLPPrimalOptimal_and_dualOptimal_of_bddBelow hfeas0 hbdd
  obtain ⟨f, d, p, t, hw_eq⟩ := hunpack w
  rw [hw_eq] at hw_opt
  have hw_feas := (isMixedLPPrimalFeasible_inverseHexLinf_iff hΦ.le hHsub g f d p t).mp
    hw_opt.isMixedLPPrimalFeasible
  refine ⟨f, (isInverseHexagonFeasible_iff_exists_dp hΦ hH f).mpr ⟨d, p, hw_feas.1⟩,
    fun f' hf'_feas ↦ ?_⟩
  obtain ⟨d', p', hdp'⟩ := (isInverseHexagonFeasible_iff_exists_dp hΦ hH f').mp hf'_feas
  have hle := hw_opt.le_dotProduct (hfeas_of hdp')
  rw [hobj, hobj] at hle
  exact hw_feas.2.trans hle

end Papers.arxiv_2406_06152
