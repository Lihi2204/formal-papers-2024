module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Frieden, Florian Schreier-Aigner,
   "$qt$RSK${}^*$: A probabilistic dual RSK correspondence for Macdonald polynomials",
   arXiv:2403.16243, https://arxiv.org/abs/2403.16243. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16243.MacdonaldWeights

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Cell-Type Weight Ratio Factorization

This module proves the cell-by-cell factorization of the ratio of local Macdonald weights
`ω_{λ,ρ}(μ) / ω̄_{λ,ρ}(ν)` into four products indexed by the skew shapes `(λ ∩ ρ) / μ`,
`λ / (λ ∩ ρ)`, `ρ / (λ ∩ ρ)`, and `ν / (λ ∪ ρ)`, assuming `λ / μ` and `ν / ρ` are horizontal
strips and `ρ / μ` and `ν / λ` are vertical strips.

Each cell `c ∈ ν` is classified by its row and column types: cells of row type `{ρ}` or column
type `{λ}` contribute `1`, while every remaining cell weight factors into four elementary
row/column contributions. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2403_16243

open scoped BigOperators

/-! ### Row-length, column-length, and strip-exclusivity lemmas -/

private theorem rowLen_inf (lam rho : YoungDiagram) (r : ℕ) :
    (lam ⊓ rho).rowLen r = min (lam.rowLen r) (rho.rowLen r) := by
  apply le_antisymm
  · rw [le_min_iff]
    exact ⟨YoungDiagram.rowLen_le_of_le inf_le_left r,
      YoungDiagram.rowLen_le_of_le inf_le_right r⟩
  · refine YoungDiagram.le_rowLen_of_forall_mem fun j hj ↦ ?_
    rw [lt_min_iff] at hj
    exact YoungDiagram.mem_inf.mpr
      ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hj.1, YoungDiagram.mem_iff_lt_rowLen.mpr hj.2⟩

private theorem rowLen_sup (lam rho : YoungDiagram) (r : ℕ) :
    (lam ⊔ rho).rowLen r = max (lam.rowLen r) (rho.rowLen r) := by
  apply le_antisymm
  · by_contra h
    push Not at h
    rcases YoungDiagram.mem_sup.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h) with hl | hr
    · have := YoungDiagram.mem_iff_lt_rowLen.mp hl; omega
    · have := YoungDiagram.mem_iff_lt_rowLen.mp hr; omega
  · rw [max_le_iff]
    exact ⟨YoungDiagram.rowLen_le_of_le le_sup_left r,
      YoungDiagram.rowLen_le_of_le le_sup_right r⟩

private theorem colLen_le_of_le {A B : YoungDiagram} (h : A ≤ B) (k : ℕ) :
    A.colLen k ≤ B.colLen k := by
  simpa only [← YoungDiagram.rowLen_transpose] using
    YoungDiagram.rowLen_le_of_le (YoungDiagram.transpose_mono h) k

private theorem colLen_inf (lam rho : YoungDiagram) (k : ℕ) :
    (lam ⊓ rho).colLen k = min (lam.colLen k) (rho.colLen k) := by
  apply le_antisymm
  · rw [le_min_iff]
    exact ⟨colLen_le_of_le inf_le_left k, colLen_le_of_le inf_le_right k⟩
  · by_contra h
    push Not at h
    rw [lt_min_iff] at h
    have hmem : ((lam ⊓ rho).colLen k, k) ∈ lam ⊓ rho := YoungDiagram.mem_inf.mpr
      ⟨YoungDiagram.mem_iff_lt_colLen.mpr h.1, YoungDiagram.mem_iff_lt_colLen.mpr h.2⟩
    have := YoungDiagram.mem_iff_lt_colLen.mp hmem; omega

private theorem colLen_sup (lam rho : YoungDiagram) (k : ℕ) :
    (lam ⊔ rho).colLen k = max (lam.colLen k) (rho.colLen k) := by
  apply le_antisymm
  · by_contra h
    push Not at h
    rcases YoungDiagram.mem_sup.mp (YoungDiagram.mem_iff_lt_colLen.mpr h) with hl | hr
    · have := YoungDiagram.mem_iff_lt_colLen.mp hl; omega
    · have := YoungDiagram.mem_iff_lt_colLen.mp hr; omega
  · rw [max_le_iff]
    exact ⟨colLen_le_of_le le_sup_left k, colLen_le_of_le le_sup_right k⟩

private theorem colLen_le_succ_of_interlacedBy {A B : YoungDiagram} (h : A.InterlacedBy B)
    (k : ℕ) : A.colLen k ≤ B.colLen k + 1 := by
  have hv : A.transpose.IsVerticalStrip B.transpose := by
    rw [YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose,
      YoungDiagram.transpose_transpose, YoungDiagram.transpose_transpose]
    exact h
  simpa only [YoungDiagram.rowLen_transpose] using hv.rowLen_le_succ k

private theorem bWeight_eq_of_rowLen_colLen_eq {K : Type*} [Field K] (q t : K)
    {A B : YoungDiagram} {c : ℕ × ℕ} (hrow : A.rowLen c.1 = B.rowLen c.1)
    (hcol : A.colLen c.2 = B.colLen c.2) : bWeight q t A c = bWeight q t B c := by
  have hmem : c ∈ A ↔ c ∈ B := by
    obtain ⟨i, j⟩ := c; simp only [YoungDiagram.mem_iff_lt_rowLen, hrow]
  have harm : A.armLength c = B.armLength c := by simp only [YoungDiagram.armLength_def, hrow]
  have hleg : A.legLength c = B.legLength c := by simp only [YoungDiagram.legLength_def, hcol]
  simp only [bWeight_def, hl_def, ha_def, hmem, harm, hleg]

private theorem row_exclusivity {lam rho mu nu : YoungDiagram}
    (hlam_mu : lam.InterlacedBy mu) (hrho_mu : rho.IsVerticalStrip mu)
    (hnu_lam : nu.IsVerticalStrip lam) (hnu_rho : nu.InterlacedBy rho)
    {r : ℕ} (h : lam.rowLen r < rho.rowLen r) :
    mu.rowLen r = lam.rowLen r ∧ nu.rowLen r = rho.rowLen r := by
  have h1 := hlam_mu.rowLen_le r
  have h2 := hrho_mu.rowLen_le_succ r
  have h3 := hnu_lam.rowLen_le_succ r
  have h4 := hnu_rho.rowLen_le r
  omega

private theorem col_exclusivity {lam rho mu nu : YoungDiagram}
    (hlam_mu : lam.InterlacedBy mu) (hrho_mu : rho.IsVerticalStrip mu)
    (hnu_lam : nu.IsVerticalStrip lam) (hnu_rho : nu.InterlacedBy rho)
    {k : ℕ} (h : rho.colLen k < lam.colLen k) :
    mu.colLen k = rho.colLen k ∧ nu.colLen k = lam.colLen k := by
  have h1 := colLen_le_of_le hrho_mu.le k
  have h2 := colLen_le_succ_of_interlacedBy hlam_mu k
  have h3 := colLen_le_succ_of_interlacedBy hnu_rho k
  have h4 := colLen_le_of_le hnu_lam.le k
  omega

private theorem ite_lt_and_eq_eq_mul_ite {K : Type*} [Field K] {a b x y : ℕ} {u v : K}
    (hab : a ≤ b) (hxy : x ≤ y) (hu : u ≠ 0) (hv : v ≠ 0) (heq : a = b → x = y → u = v) :
    (if a < b ∧ x = y then u / v else 1) = (u / v) * (if x < y then v / u else 1) := by
  by_cases h1 : x < y
  · have hne : ¬ (a < b ∧ x = y) := by omega
    simp only [hne, ↓reduceIte, h1]
    field_simp
  · have hxy_eq : x = y := by omega
    simp only [hxy_eq, and_true, lt_irrefl, ↓reduceIte, mul_one]
    by_cases h2 : a < b
    · simp [h2]
    · have hab_eq : a = b := by omega
      simp [h2, heq hab_eq hxy_eq, div_self hv]

/-! ### Per-cell weight definitions and product rewrites -/

section CellDefinitions

variable {K : Type*} [Field K]

/-- Contribution of a single cell `c` to the weight ratio `ω_{λ,ρ}(μ) / ω̄_{λ,ρ}(ν)`. -/
def cellWeight (q t : K) (lam rho mu nu : YoungDiagram) (c : ℕ × ℕ) : K :=
  (if c ∈ rowCells lam mu \ colCells lam mu then bWeight q t mu c / bWeight q t lam c else 1) *
  (if c ∈ colCells rho mu \ rowCells rho mu then bWeight q t rho c / bWeight q t mu c else 1) *
  (if c ∈ rowCells nu rho \ colCells nu rho then bWeight q t nu c / bWeight q t rho c else 1) *
  (if c ∈ colCells nu lam \ rowCells nu lam then bWeight q t lam c / bWeight q t nu c else 1)

/-- Contribution of a single cell `c` to the factored four-product weight ratio. -/
def rhsCellWeight (q t : K) (lam rho mu nu : YoungDiagram) (c : ℕ × ℕ) : K :=
  (if c ∈ rowCells (lam ⊓ rho) mu \ colCells lam (lam ⊓ rho) then
    bWeight q t mu c / bWeight q t rho c else 1) *
  (if c ∈ colCells (lam ⊓ rho) mu \ rowCells rho (lam ⊓ rho) then
    bWeight q t lam c / bWeight q t mu c else 1) *
  (if c ∈ rowCells nu (lam ⊔ rho) \ colCells (lam ⊔ rho) rho then
    bWeight q t nu c / bWeight q t lam c else 1) *
  (if c ∈ colCells nu (lam ⊔ rho) \ rowCells (lam ⊔ rho) lam then
    bWeight q t rho c / bWeight q t nu c else 1)

/-- Defining formula for `cellWeight`. -/
theorem cellWeight_def (q t : K) (lam rho mu nu : YoungDiagram) (c : ℕ × ℕ) :
    cellWeight q t lam rho mu nu c =
      (if c ∈ rowCells lam mu \ colCells lam mu then
        bWeight q t mu c / bWeight q t lam c else 1) *
      (if c ∈ colCells rho mu \ rowCells rho mu then
        bWeight q t rho c / bWeight q t mu c else 1) *
      (if c ∈ rowCells nu rho \ colCells nu rho then
        bWeight q t nu c / bWeight q t rho c else 1) *
      (if c ∈ colCells nu lam \ rowCells nu lam then
        bWeight q t lam c / bWeight q t nu c else 1) :=
  (rfl)

/-- Defining formula for `rhsCellWeight`. -/
theorem rhsCellWeight_def (q t : K) (lam rho mu nu : YoungDiagram) (c : ℕ × ℕ) :
    rhsCellWeight q t lam rho mu nu c =
      (if c ∈ rowCells (lam ⊓ rho) mu \ colCells lam (lam ⊓ rho) then
        bWeight q t mu c / bWeight q t rho c else 1) *
      (if c ∈ colCells (lam ⊓ rho) mu \ rowCells rho (lam ⊓ rho) then
        bWeight q t lam c / bWeight q t mu c else 1) *
      (if c ∈ rowCells nu (lam ⊔ rho) \ colCells (lam ⊔ rho) rho then
        bWeight q t nu c / bWeight q t lam c else 1) *
      (if c ∈ colCells nu (lam ⊔ rho) \ rowCells (lam ⊔ rho) lam then
        bWeight q t rho c / bWeight q t nu c else 1) :=
  (rfl)

private theorem prod_eq_prod_ite {S T : Finset (ℕ × ℕ)} (hST : S ⊆ T) (f : ℕ × ℕ → K) :
    ∏ c ∈ S, f c = ∏ c ∈ T, if c ∈ S then f c else 1 := by
  rw [← Finset.prod_filter]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext c
  simp only [Finset.mem_filter]
  exact ⟨fun hc ↦ ⟨hST hc, hc⟩, fun h ↦ h.2⟩

/-- The ratio `ω_{λ,ρ}(μ) / ω̄_{λ,ρ}(ν)` equals the product of `cellWeight` over `ν`. -/
theorem omegaLocal_div_omegaBarLocal_eq_prod_cellWeight (q t : K)
    {lam rho mu nu : YoungDiagram} (hlam : lam ≤ nu) (hrho : rho ≤ nu) :
    omegaLocal q t lam rho mu / omegaBarLocal q t lam rho nu =
      ∏ c ∈ nu.cells, cellWeight q t lam rho mu nu c := by
  have hs1 : rowCells lam mu \ colCells lam mu ⊆ nu.cells := fun c hc ↦
    YoungDiagram.cells_subset_iff.mpr hlam
      ((YoungDiagram.mem_cells _).mpr (mem_rowCells.mp (Finset.mem_sdiff.mp hc).1).1)
  have hs2 : colCells rho mu \ rowCells rho mu ⊆ nu.cells := fun c hc ↦
    YoungDiagram.cells_subset_iff.mpr hrho
      ((YoungDiagram.mem_cells _).mpr (mem_colCells.mp (Finset.mem_sdiff.mp hc).1).1)
  have hs3 : rowCells nu rho \ colCells nu rho ⊆ nu.cells := fun c hc ↦
    (YoungDiagram.mem_cells _).mpr (mem_rowCells.mp (Finset.mem_sdiff.mp hc).1).1
  have hs4 : colCells nu lam \ rowCells nu lam ⊆ nu.cells := fun c hc ↦
    (YoungDiagram.mem_cells _).mpr (mem_colCells.mp (Finset.mem_sdiff.mp hc).1).1
  have hinv3 : (psiSkew q t nu rho)⁻¹ =
      ∏ c ∈ rowCells nu rho \ colCells nu rho, bWeight q t nu c / bWeight q t rho c := by
    rw [psiSkew_def, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun c _ ↦ inv_div _ _
  have hinv4 : (phiStarSkew q t nu lam)⁻¹ =
      ∏ c ∈ colCells nu lam \ rowCells nu lam, bWeight q t lam c / bWeight q t nu c := by
    rw [phiStarSkew_def, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun c _ ↦ inv_div _ _
  calc omegaLocal q t lam rho mu / omegaBarLocal q t lam rho nu
      = psiSkew q t lam mu * phiStarSkew q t rho mu *
          (psiSkew q t nu rho)⁻¹ * (phiStarSkew q t nu lam)⁻¹ := by
        rw [omegaLocal_def, omegaBarLocal_def, div_eq_mul_inv, mul_inv, ← mul_assoc]
    _ = (∏ c ∈ nu.cells, if c ∈ rowCells lam mu \ colCells lam mu then
            bWeight q t mu c / bWeight q t lam c else 1) *
        (∏ c ∈ nu.cells, if c ∈ colCells rho mu \ rowCells rho mu then
            bWeight q t rho c / bWeight q t mu c else 1) *
        (∏ c ∈ nu.cells, if c ∈ rowCells nu rho \ colCells nu rho then
            bWeight q t nu c / bWeight q t rho c else 1) *
        (∏ c ∈ nu.cells, if c ∈ colCells nu lam \ rowCells nu lam then
            bWeight q t lam c / bWeight q t nu c else 1) := by
        rw [psiSkew_def, phiStarSkew_def, hinv3, hinv4, prod_eq_prod_ite hs1,
          prod_eq_prod_ite hs2, prod_eq_prod_ite hs3, prod_eq_prod_ite hs4]
    _ = ∏ c ∈ nu.cells, cellWeight q t lam rho mu nu c := by
        simp only [cellWeight_def, Finset.prod_mul_distrib]

/-- The product of `rhsCellWeight` over `ν` equals the four skew-shape products. -/
theorem prod_rhsCellWeight_eq (q t : K) {lam rho mu nu : YoungDiagram} (hlam : lam ≤ nu) :
    ∏ c ∈ nu.cells, rhsCellWeight q t lam rho mu nu c =
      (∏ c ∈ rowCells (lam ⊓ rho) mu \ colCells lam (lam ⊓ rho),
        bWeight q t mu c / bWeight q t rho c) *
      (∏ c ∈ colCells (lam ⊓ rho) mu \ rowCells rho (lam ⊓ rho),
        bWeight q t lam c / bWeight q t mu c) *
      (∏ c ∈ rowCells nu (lam ⊔ rho) \ colCells (lam ⊔ rho) rho,
        bWeight q t nu c / bWeight q t lam c) *
      (∏ c ∈ colCells nu (lam ⊔ rho) \ rowCells (lam ⊔ rho) lam,
        bWeight q t rho c / bWeight q t nu c) := by
  have hinf : lam ⊓ rho ≤ nu := le_trans inf_le_left hlam
  have hs1 : rowCells (lam ⊓ rho) mu \ colCells lam (lam ⊓ rho) ⊆ nu.cells := fun c hc ↦
    YoungDiagram.cells_subset_iff.mpr hinf
      ((YoungDiagram.mem_cells _).mpr (mem_rowCells.mp (Finset.mem_sdiff.mp hc).1).1)
  have hs2 : colCells (lam ⊓ rho) mu \ rowCells rho (lam ⊓ rho) ⊆ nu.cells := fun c hc ↦
    YoungDiagram.cells_subset_iff.mpr hinf
      ((YoungDiagram.mem_cells _).mpr (mem_colCells.mp (Finset.mem_sdiff.mp hc).1).1)
  have hs3 : rowCells nu (lam ⊔ rho) \ colCells (lam ⊔ rho) rho ⊆ nu.cells := fun c hc ↦
    (YoungDiagram.mem_cells _).mpr (mem_rowCells.mp (Finset.mem_sdiff.mp hc).1).1
  have hs4 : colCells nu (lam ⊔ rho) \ rowCells (lam ⊔ rho) lam ⊆ nu.cells := fun c hc ↦
    (YoungDiagram.mem_cells _).mpr (mem_colCells.mp (Finset.mem_sdiff.mp hc).1).1
  simp only [rhsCellWeight_def, Finset.prod_mul_distrib]
  rw [← prod_eq_prod_ite hs1, ← prod_eq_prod_ite hs2, ← prod_eq_prod_ite hs3,
    ← prod_eq_prod_ite hs4]

/-! ### Reduction of cell factors to row/column length comparisons -/

private theorem lhs_factor1_eq (q t : K) {lam mu : YoungDiagram} (hle : mu ≤ lam) (c : ℕ × ℕ) :
    (if c ∈ rowCells lam mu \ colCells lam mu then bWeight q t mu c / bWeight q t lam c else 1) =
      if mu.rowLen c.1 < lam.rowLen c.1 ∧ mu.colLen c.2 = lam.colLen c.2 then
        bWeight q t mu c / bWeight q t lam c else 1 := by
  have hcol_le := colLen_le_of_le hle c.2
  by_cases hmem : c ∈ lam
  · simp only [Finset.mem_sdiff, mem_rowCells_iff_rowLen_lt, mem_colCells_iff_colLen_lt, hmem,
      true_and]
    exact if_congr (by omega) rfl rfl
  · have hnot : c ∉ rowCells lam mu \ colCells lam mu := by simp [hmem]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      bWeight_of_notMem q t (fun hm ↦ hmem (hle hm)), bWeight_of_notMem q t hmem, div_one, ite_self]

private theorem lhs_factor2_eq (q t : K) {rho mu : YoungDiagram} (hle : mu ≤ rho) (c : ℕ × ℕ) :
    (if c ∈ colCells rho mu \ rowCells rho mu then bWeight q t rho c / bWeight q t mu c else 1) =
      if mu.colLen c.2 < rho.colLen c.2 ∧ mu.rowLen c.1 = rho.rowLen c.1 then
        bWeight q t rho c / bWeight q t mu c else 1 := by
  have hrow_le := YoungDiagram.rowLen_le_of_le hle c.1
  by_cases hmem : c ∈ rho
  · simp only [Finset.mem_sdiff, mem_colCells_iff_colLen_lt, mem_rowCells_iff_rowLen_lt, hmem,
      true_and]
    exact if_congr (by omega) rfl rfl
  · have hnot : c ∉ colCells rho mu \ rowCells rho mu := by simp [hmem]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      bWeight_of_notMem q t (fun hm ↦ hmem (hle hm)), bWeight_of_notMem q t hmem, div_one, ite_self]

private theorem lhs_factor3_eq (q t : K) {nu rho : YoungDiagram} (hle : rho ≤ nu) {c : ℕ × ℕ}
    (hc : c ∈ nu) :
    (if c ∈ rowCells nu rho \ colCells nu rho then bWeight q t nu c / bWeight q t rho c else 1) =
      if rho.rowLen c.1 < nu.rowLen c.1 ∧ rho.colLen c.2 = nu.colLen c.2 then
        bWeight q t nu c / bWeight q t rho c else 1 := by
  have hcol_le := colLen_le_of_le hle c.2
  simp only [Finset.mem_sdiff, mem_rowCells_iff_rowLen_lt, mem_colCells_iff_colLen_lt, hc, true_and]
  exact if_congr (by omega) rfl rfl

private theorem lhs_factor4_eq (q t : K) {nu lam : YoungDiagram} (hle : lam ≤ nu) {c : ℕ × ℕ}
    (hc : c ∈ nu) :
    (if c ∈ colCells nu lam \ rowCells nu lam then bWeight q t lam c / bWeight q t nu c else 1) =
      if lam.colLen c.2 < nu.colLen c.2 ∧ lam.rowLen c.1 = nu.rowLen c.1 then
        bWeight q t lam c / bWeight q t nu c else 1 := by
  have hrow_le := YoungDiagram.rowLen_le_of_le hle c.1
  simp only [Finset.mem_sdiff, mem_colCells_iff_colLen_lt, mem_rowCells_iff_rowLen_lt, hc, true_and]
  exact if_congr (by omega) rfl rfl

private theorem rhs_factor1_eq (q t : K) {lam rho mu nu : YoungDiagram}
    (hlam_mu : lam.InterlacedBy mu) (hrho_mu : rho.IsVerticalStrip mu)
    (hnu_lam : nu.IsVerticalStrip lam) (hnu_rho : nu.InterlacedBy rho) (c : ℕ × ℕ) :
    (if c ∈ rowCells (lam ⊓ rho) mu \ colCells lam (lam ⊓ rho) then
      bWeight q t mu c / bWeight q t rho c else 1) =
      if mu.rowLen c.1 < min (lam.rowLen c.1) (rho.rowLen c.1) ∧
          ¬ (rho.colLen c.2 < lam.colLen c.2) then
        bWeight q t mu c / bWeight q t rho c else 1 := by
  by_cases hmem : c ∈ lam ⊓ rho
  · have hlam : c ∈ lam := (YoungDiagram.mem_inf.mp hmem).1
    simp only [Finset.mem_sdiff, mem_rowCells_iff_rowLen_lt, mem_colCells_iff_colLen_lt, hmem,
      hlam, true_and, rowLen_inf, colLen_inf]
    exact if_congr (by omega) rfl rfl
  · have hnot : c ∉ rowCells (lam ⊓ rho) mu \ colCells lam (lam ⊓ rho) := by simp [hmem]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    by_cases hcond : mu.rowLen c.1 < min (lam.rowLen c.1) (rho.rowLen c.1) ∧
        ¬ (rho.colLen c.2 < lam.colLen c.2)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      have hrl : rho.rowLen c.1 ≤ lam.rowLen c.1 := by
        by_contra hlt; push Not at hlt
        have := row_exclusivity hlam_mu hrho_mu hnu_lam hnu_rho hlt; omega
      have hnot_rho : c ∉ rho := fun hr ↦ by
        obtain ⟨i, j⟩ := c
        exact hmem (YoungDiagram.mem_inf.mpr
          ⟨YoungDiagram.mem_iff_lt_rowLen.mpr
            (lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp hr) hrl), hr⟩)
      rw [bWeight_of_notMem q t (fun hm ↦ hnot_rho (hrho_mu.le hm)),
        bWeight_of_notMem q t hnot_rho, div_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]

private theorem rhs_factor2_eq (q t : K) {lam rho mu nu : YoungDiagram}
    (hlam_mu : lam.InterlacedBy mu) (hrho_mu : rho.IsVerticalStrip mu)
    (hnu_lam : nu.IsVerticalStrip lam) (hnu_rho : nu.InterlacedBy rho) (c : ℕ × ℕ) :
    (if c ∈ colCells (lam ⊓ rho) mu \ rowCells rho (lam ⊓ rho) then
      bWeight q t lam c / bWeight q t mu c else 1) =
      if mu.colLen c.2 < min (lam.colLen c.2) (rho.colLen c.2) ∧
          ¬ (lam.rowLen c.1 < rho.rowLen c.1) then
        bWeight q t lam c / bWeight q t mu c else 1 := by
  by_cases hmem : c ∈ lam ⊓ rho
  · have hrho : c ∈ rho := (YoungDiagram.mem_inf.mp hmem).2
    simp only [Finset.mem_sdiff, mem_colCells_iff_colLen_lt, mem_rowCells_iff_rowLen_lt, hmem,
      hrho, true_and, colLen_inf, rowLen_inf]
    exact if_congr (by omega) rfl rfl
  · have hnot : c ∉ colCells (lam ⊓ rho) mu \ rowCells rho (lam ⊓ rho) := by simp [hmem]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    by_cases hcond : mu.colLen c.2 < min (lam.colLen c.2) (rho.colLen c.2) ∧
        ¬ (lam.rowLen c.1 < rho.rowLen c.1)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      have hcl : lam.colLen c.2 ≤ rho.colLen c.2 := by
        by_contra hlt; push Not at hlt
        have := col_exclusivity hlam_mu hrho_mu hnu_lam hnu_rho hlt; omega
      have hnot_lam : c ∉ lam := fun hl ↦ by
        obtain ⟨i, j⟩ := c
        exact hmem (YoungDiagram.mem_inf.mpr
          ⟨hl, YoungDiagram.mem_iff_lt_colLen.mpr
            (lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp hl) hcl)⟩)
      rw [bWeight_of_notMem q t hnot_lam,
        bWeight_of_notMem q t (fun hm ↦ hnot_lam (hlam_mu.le hm)), div_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]

private theorem rhs_factor3_eq (q t : K) {lam rho mu nu : YoungDiagram}
    (hlam_mu : lam.InterlacedBy mu) (hrho_mu : rho.IsVerticalStrip mu)
    (hnu_lam : nu.IsVerticalStrip lam) (hnu_rho : nu.InterlacedBy rho)
    {c : ℕ × ℕ} (hc : c ∈ nu) :
    (if c ∈ rowCells nu (lam ⊔ rho) \ colCells (lam ⊔ rho) rho then
      bWeight q t nu c / bWeight q t lam c else 1) =
      if max (lam.rowLen c.1) (rho.rowLen c.1) < nu.rowLen c.1 ∧
          ¬ (rho.colLen c.2 < lam.colLen c.2) then
        bWeight q t nu c / bWeight q t lam c else 1 := by
  simp only [Finset.mem_sdiff, mem_rowCells_iff_rowLen_lt, mem_colCells_iff_colLen_lt, hc,
    true_and, rowLen_sup, colLen_sup]
  refine if_congr (and_congr_right fun _ ↦ not_congr ⟨fun ⟨_, hlt⟩ ↦ by omega, fun hlt ↦ ?_⟩)
    rfl rfl
  have hex := col_exclusivity hlam_mu hrho_mu hnu_lam hnu_rho hlt
  refine ⟨?_, by omega⟩
  obtain ⟨i, j⟩ := c
  dsimp only at hex
  have hi := YoungDiagram.mem_iff_lt_colLen.mp hc
  exact YoungDiagram.mem_sup.mpr (Or.inl (YoungDiagram.mem_iff_lt_colLen.mpr (by omega)))

private theorem rhs_factor4_eq (q t : K) {lam rho mu nu : YoungDiagram}
    (hlam_mu : lam.InterlacedBy mu) (hrho_mu : rho.IsVerticalStrip mu)
    (hnu_lam : nu.IsVerticalStrip lam) (hnu_rho : nu.InterlacedBy rho)
    {c : ℕ × ℕ} (hc : c ∈ nu) :
    (if c ∈ colCells nu (lam ⊔ rho) \ rowCells (lam ⊔ rho) lam then
      bWeight q t rho c / bWeight q t nu c else 1) =
      if max (lam.colLen c.2) (rho.colLen c.2) < nu.colLen c.2 ∧
          ¬ (lam.rowLen c.1 < rho.rowLen c.1) then
        bWeight q t rho c / bWeight q t nu c else 1 := by
  simp only [Finset.mem_sdiff, mem_colCells_iff_colLen_lt, mem_rowCells_iff_rowLen_lt, hc,
    true_and, colLen_sup, rowLen_sup]
  refine if_congr (and_congr_right fun _ ↦ not_congr ⟨fun ⟨_, hlt⟩ ↦ by omega, fun hlt ↦ ?_⟩)
    rfl rfl
  have hex := row_exclusivity hlam_mu hrho_mu hnu_lam hnu_rho hlt
  refine ⟨?_, by omega⟩
  obtain ⟨i, j⟩ := c
  dsimp only at hex
  have hj := YoungDiagram.mem_iff_lt_rowLen.mp hc
  exact YoungDiagram.mem_sup.mpr (Or.inr (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)))

/-! ### Cell-type analysis and main weight ratio theorem -/

/-- A cell of row type `{ρ}` (`λ.rowLen c.1 < ρ.rowLen c.1`) contributes `1` to `cellWeight`. -/
theorem cellWeight_eq_one_of_rowLen_lt (q t : K) {lam rho mu nu : YoungDiagram}
    (hlam_mu : lam.InterlacedBy mu) (hrho_mu : rho.IsVerticalStrip mu)
    (hnu_lam : nu.IsVerticalStrip lam) (hnu_rho : nu.InterlacedBy rho)
    {c : ℕ × ℕ} (hc : c ∈ nu) (hrow : lam.rowLen c.1 < rho.rowLen c.1) :
    cellWeight q t lam rho mu nu c = 1 := by
  obtain ⟨hmu_eq, hnu_eq⟩ := row_exclusivity hlam_mu hrho_mu hnu_lam hnu_rho hrow
  rw [cellWeight_def, lhs_factor1_eq q t hlam_mu.le, lhs_factor2_eq q t hrho_mu.le,
    lhs_factor3_eq q t hnu_rho.le hc, lhs_factor4_eq q t hnu_lam.le hc]
  have h1 : ¬ (mu.rowLen c.1 < lam.rowLen c.1 ∧ mu.colLen c.2 = lam.colLen c.2) := by omega
  have h2 : ¬ (mu.colLen c.2 < rho.colLen c.2 ∧ mu.rowLen c.1 = rho.rowLen c.1) := by omega
  have h3 : ¬ (rho.rowLen c.1 < nu.rowLen c.1 ∧ rho.colLen c.2 = nu.colLen c.2) := by omega
  have h4 : ¬ (lam.colLen c.2 < nu.colLen c.2 ∧ lam.rowLen c.1 = nu.rowLen c.1) := by omega
  simp [h1, h2, h3, h4]

/-- A cell of column type `{λ}` (`ρ.colLen c.2 < λ.colLen c.2`) contributes `1` to `cellWeight`. -/
theorem cellWeight_eq_one_of_colLen_lt (q t : K) {lam rho mu nu : YoungDiagram}
    (hlam_mu : lam.InterlacedBy mu) (hrho_mu : rho.IsVerticalStrip mu)
    (hnu_lam : nu.IsVerticalStrip lam) (hnu_rho : nu.InterlacedBy rho)
    {c : ℕ × ℕ} (hc : c ∈ nu) (hcol : rho.colLen c.2 < lam.colLen c.2) :
    cellWeight q t lam rho mu nu c = 1 := by
  obtain ⟨hmu_eq, hnu_eq⟩ := col_exclusivity hlam_mu hrho_mu hnu_lam hnu_rho hcol
  rw [cellWeight_def, lhs_factor1_eq q t hlam_mu.le, lhs_factor2_eq q t hrho_mu.le,
    lhs_factor3_eq q t hnu_rho.le hc, lhs_factor4_eq q t hnu_lam.le hc]
  have h1 : ¬ (mu.rowLen c.1 < lam.rowLen c.1 ∧ mu.colLen c.2 = lam.colLen c.2) := by omega
  have h2 : ¬ (mu.colLen c.2 < rho.colLen c.2 ∧ mu.rowLen c.1 = rho.rowLen c.1) := by omega
  have h3 : ¬ (rho.rowLen c.1 < nu.rowLen c.1 ∧ rho.colLen c.2 = nu.colLen c.2) := by omega
  have h4 : ¬ (lam.colLen c.2 < nu.colLen c.2 ∧ lam.rowLen c.1 = nu.rowLen c.1) := by omega
  simp [h1, h2, h3, h4]

/-- For every cell not of row type `{ρ}` or column type `{λ}`, `cellWeight` factors into the
four elementary row/column `-` and `+` weights, independent of `λ` in the row type and `ρ` in
the column type. -/
theorem cellWeight_eq_table_factorization {q t : K} (hqt : IsGenericQT q t)
    {lam rho mu nu : YoungDiagram}
    (hlam_mu : lam.InterlacedBy mu) (hrho_mu : rho.IsVerticalStrip mu)
    (hnu_lam : nu.IsVerticalStrip lam) (hnu_rho : nu.InterlacedBy rho)
    {c : ℕ × ℕ} (hc : c ∈ nu) :
    cellWeight q t lam rho mu nu c =
      (if mu.rowLen c.1 < rho.rowLen c.1 then bWeight q t mu c / bWeight q t rho c else 1) *
      (if mu.colLen c.2 < lam.colLen c.2 then bWeight q t lam c / bWeight q t mu c else 1) *
      (if lam.rowLen c.1 < nu.rowLen c.1 then bWeight q t nu c / bWeight q t lam c else 1) *
      (if rho.colLen c.2 < nu.colLen c.2 then bWeight q t rho c / bWeight q t nu c else 1) := by
  have hM : bWeight q t mu c ≠ 0 := bWeight_ne_zero hqt mu c
  have hL : bWeight q t lam c ≠ 0 := bWeight_ne_zero hqt lam c
  have hR : bWeight q t rho c ≠ 0 := bWeight_ne_zero hqt rho c
  have hN : bWeight q t nu c ≠ 0 := bWeight_ne_zero hqt nu c
  have hf1 := ite_lt_and_eq_eq_mul_ite (hlam_mu.rowLen_le c.1) (colLen_le_of_le hlam_mu.le c.2)
    hM hL (fun hr hcol ↦ bWeight_eq_of_rowLen_colLen_eq q t hr hcol)
  have hf2 := ite_lt_and_eq_eq_mul_ite (colLen_le_of_le hrho_mu.le c.2) (hrho_mu.rowLen_le c.1)
    hR hM (fun hcol hr ↦ (bWeight_eq_of_rowLen_colLen_eq q t hr hcol).symm)
  have hf3 := ite_lt_and_eq_eq_mul_ite (hnu_rho.rowLen_le c.1) (colLen_le_of_le hnu_rho.le c.2)
    hN hR (fun hr hcol ↦ (bWeight_eq_of_rowLen_colLen_eq q t hr hcol).symm)
  have hf4 := ite_lt_and_eq_eq_mul_ite (colLen_le_of_le hnu_lam.le c.2) (hnu_lam.rowLen_le c.1)
    hL hN (fun hcol hr ↦ bWeight_eq_of_rowLen_colLen_eq q t hr hcol)
  rw [cellWeight_def, lhs_factor1_eq q t hlam_mu.le, lhs_factor2_eq q t hrho_mu.le,
    lhs_factor3_eq q t hnu_rho.le hc, lhs_factor4_eq q t hnu_lam.le hc, hf1, hf2, hf3, hf4]
  field_simp

/-- Pointwise identity `cellWeight = rhsCellWeight` for every cell `c ∈ ν`. -/
theorem cellWeight_eq_rhsCellWeight {q t : K} (hqt : IsGenericQT q t)
    {lam rho mu nu : YoungDiagram}
    (hlam_mu : lam.InterlacedBy mu) (hrho_mu : rho.IsVerticalStrip mu)
    (hnu_lam : nu.IsVerticalStrip lam) (hnu_rho : nu.InterlacedBy rho)
    {c : ℕ × ℕ} (hc : c ∈ nu) :
    cellWeight q t lam rho mu nu c = rhsCellWeight q t lam rho mu nu c := by
  by_cases hrow : lam.rowLen c.1 < rho.rowLen c.1
  · rw [cellWeight_eq_one_of_rowLen_lt q t hlam_mu hrho_mu hnu_lam hnu_rho hc hrow,
      rhsCellWeight_def, rhs_factor1_eq q t hlam_mu hrho_mu hnu_lam hnu_rho,
      rhs_factor2_eq q t hlam_mu hrho_mu hnu_lam hnu_rho,
      rhs_factor3_eq q t hlam_mu hrho_mu hnu_lam hnu_rho hc,
      rhs_factor4_eq q t hlam_mu hrho_mu hnu_lam hnu_rho hc]
    obtain ⟨hmu_eq, hnu_eq⟩ := row_exclusivity hlam_mu hrho_mu hnu_lam hnu_rho hrow
    have h1 : ¬ (mu.rowLen c.1 < min (lam.rowLen c.1) (rho.rowLen c.1) ∧
        ¬ (rho.colLen c.2 < lam.colLen c.2)) := by omega
    have h2 : ¬ (mu.colLen c.2 < min (lam.colLen c.2) (rho.colLen c.2) ∧
        ¬ (lam.rowLen c.1 < rho.rowLen c.1)) := by omega
    have h3 : ¬ (max (lam.rowLen c.1) (rho.rowLen c.1) < nu.rowLen c.1 ∧
        ¬ (rho.colLen c.2 < lam.colLen c.2)) := by omega
    have h4 : ¬ (max (lam.colLen c.2) (rho.colLen c.2) < nu.colLen c.2 ∧
        ¬ (lam.rowLen c.1 < rho.rowLen c.1)) := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte, mul_one]
  · by_cases hcol : rho.colLen c.2 < lam.colLen c.2
    · rw [cellWeight_eq_one_of_colLen_lt q t hlam_mu hrho_mu hnu_lam hnu_rho hc hcol,
        rhsCellWeight_def, rhs_factor1_eq q t hlam_mu hrho_mu hnu_lam hnu_rho,
        rhs_factor2_eq q t hlam_mu hrho_mu hnu_lam hnu_rho,
        rhs_factor3_eq q t hlam_mu hrho_mu hnu_lam hnu_rho hc,
        rhs_factor4_eq q t hlam_mu hrho_mu hnu_lam hnu_rho hc]
      obtain ⟨hmu_eq, hnu_eq⟩ := col_exclusivity hlam_mu hrho_mu hnu_lam hnu_rho hcol
      have h1 : ¬ (mu.rowLen c.1 < min (lam.rowLen c.1) (rho.rowLen c.1) ∧
          ¬ (rho.colLen c.2 < lam.colLen c.2)) := by omega
      have h2 : ¬ (mu.colLen c.2 < min (lam.colLen c.2) (rho.colLen c.2) ∧
          ¬ (lam.rowLen c.1 < rho.rowLen c.1)) := by omega
      have h3 : ¬ (max (lam.rowLen c.1) (rho.rowLen c.1) < nu.rowLen c.1 ∧
          ¬ (rho.colLen c.2 < lam.colLen c.2)) := by omega
      have h4 : ¬ (max (lam.colLen c.2) (rho.colLen c.2) < nu.colLen c.2 ∧
          ¬ (lam.rowLen c.1 < rho.rowLen c.1)) := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte, mul_one]
    · have hrow' : rho.rowLen c.1 ≤ lam.rowLen c.1 := Nat.le_of_not_lt hrow
      have hcol' : lam.colLen c.2 ≤ rho.colLen c.2 := Nat.le_of_not_lt hcol
      rw [cellWeight_eq_table_factorization hqt hlam_mu hrho_mu hnu_lam hnu_rho hc,
        rhsCellWeight_def, rhs_factor1_eq q t hlam_mu hrho_mu hnu_lam hnu_rho,
        rhs_factor2_eq q t hlam_mu hrho_mu hnu_lam hnu_rho,
        rhs_factor3_eq q t hlam_mu hrho_mu hnu_lam hnu_rho hc,
        rhs_factor4_eq q t hlam_mu hrho_mu hnu_lam hnu_rho hc]
      simp [min_eq_right hrow', min_eq_left hcol', max_eq_left hrow', max_eq_right hcol',
        hrow, hcol]

/-- Cell-type factorization of the local Macdonald weight ratio `ω_{λ,ρ}(μ) / ω̄_{λ,ρ}(ν)` when
`λ / μ` and `ν / ρ` are horizontal strips and `ρ / μ` and `ν / λ` are vertical strips. -/
theorem omegaLocal_div_omegaBarLocal_eq {q t : K} (hqt : IsGenericQT q t)
    {lam rho mu nu : YoungDiagram}
    (hlam_mu : lam.InterlacedBy mu) (hrho_mu : rho.IsVerticalStrip mu)
    (hnu_lam : nu.IsVerticalStrip lam) (hnu_rho : nu.InterlacedBy rho) :
    omegaLocal q t lam rho mu / omegaBarLocal q t lam rho nu =
      (∏ c ∈ rowCells (lam ⊓ rho) mu \ colCells lam (lam ⊓ rho),
        bWeight q t mu c / bWeight q t rho c) *
      (∏ c ∈ colCells (lam ⊓ rho) mu \ rowCells rho (lam ⊓ rho),
        bWeight q t lam c / bWeight q t mu c) *
      (∏ c ∈ rowCells nu (lam ⊔ rho) \ colCells (lam ⊔ rho) rho,
        bWeight q t nu c / bWeight q t lam c) *
      (∏ c ∈ colCells nu (lam ⊔ rho) \ rowCells (lam ⊔ rho) lam,
        bWeight q t rho c / bWeight q t nu c) := by
  rw [omegaLocal_div_omegaBarLocal_eq_prod_cellWeight q t hnu_lam.le hnu_rho.le,
    ← prod_rhsCellWeight_eq q t hnu_lam.le]
  exact Finset.prod_congr rfl fun c hc ↦
    cellWeight_eq_rhsCellWeight hqt hlam_mu hrho_mu hnu_lam hnu_rho
      ((YoungDiagram.mem_cells _).mp hc)

end CellDefinitions

end Papers.arxiv_2403_16243
