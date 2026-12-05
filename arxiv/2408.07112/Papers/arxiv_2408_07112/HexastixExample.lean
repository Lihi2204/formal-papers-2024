module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kristian Haugland, "A generalization of
   the hexastix arrangement to higher dimensions", arXiv:2408.07112 (v1),
   https://arxiv.org/abs/2408.07112. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.VoronoiCovering
public import Papers.arxiv_2408_07112.LineArrangement

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Three-Dimensional Hexastix Arrangement and Central Hexagonal Prism

Formalization of the three-dimensional hexastix arrangement (`n = 3`) from Section 2
("Preliminaries") of Jan Kristian Haugland, *"A generalization of the hexastix arrangement to
higher dimensions"*, `arXiv:2408.07112v1`, verified under standard Lean axioms:

1. **Hexastix anchor vectors**: the four anchor vectors `hexastixAnchor` in $H_3$ given by
   $(0, \frac{1}{4}, -\frac{1}{4}, 0)$, $(-\frac{1}{4}, 0, \frac{1}{4}, 0)$,
   $(\frac{1}{4}, -\frac{1}{4}, 0, 0)$, and $(0, 0, 0, 0)$, with vanishing diagonal entries
   `hexastixAnchor_diag_eq_zero`.
2. **Central hexagonal prism**: the projected Voronoi competitor set
   `hexastixProjectedCompetitors` in $H_2$, the central infinite hexagonal prism
   `hexastixCentralPrism` around $\mathbb{R} v^{(4)}$, its coordinate inequality characterization
   `hexastixCentralPrism_eq_ineq` ($|x_0 - x_1| \le \frac{1}{4}$,
   $|x_0 - x_2| \le \frac{1}{4}$, $|x_1 - x_2| \le \frac{1}{4}$), and its projected hexagonal
   cross-section `image_hexastixCentralPrism_eq`.
3. **Hexastix inradius**: exact Euclidean inradius $\frac{\sqrt{2}}{8}$ both in $H_2$
   (`hexastixInradius_eq`) and in the orthogonal complement $(\mathbb{R} v^{(4)})^{\perp} \subset
   H_3$ (`hexastixInradius_orth_eq`).

## Main declarations

* `Papers.arxiv_2408_07112.hexastixAnchor`,
  `Papers.arxiv_2408_07112.coe_hexastixAnchor_apply`,
  `Papers.arxiv_2408_07112.hexastixAnchor_diag_eq_zero`
* `Papers.arxiv_2408_07112.hexastixProjectedCompetitors`,
  `Papers.arxiv_2408_07112.hexastixCentralPrism`,
  `Papers.arxiv_2408_07112.hexastixCentralPrism_eq_ineq`,
  `Papers.arxiv_2408_07112.image_hexastixCentralPrism_eq`
* `Papers.arxiv_2408_07112.hexastixInradius_eq`,
  `Papers.arxiv_2408_07112.hexastixInradius_orth_eq`

## Source correspondence

* `main.tex` (`arXiv:2408.07112v1`), Section 2 ("Preliminaries"),
  Example 2.1:
  - Anchor vectors for `n = 3`: `hexastixAnchor`, `hexastixAnchor_diag_eq_zero`.
  - Central hexagonal prism inequalities: `hexastixProjectedCompetitors`, `hexastixCentralPrism`,
    `hexastixCentralPrism_eq_ineq`, `image_hexastixCentralPrism_eq`.
  - Inradius `√2 / 8`: `hexastixInradius_eq`, `hexastixInradius_orth_eq`.
-/

public section

namespace Papers.arxiv_2408_07112

open Finset Module Submodule
open scoped EuclideanSpace RealInnerProductSpace

private lemma coe_coe_shortestVec3_apply (i j : Fin 4) :
    ((Euclidean.permutohedralLatticeShortestVec 3 i : Euclidean.zeroSumHyperplane 3) :
      EuclideanSpace ℝ (Fin 4)) j =
      (if j = i then 1 else 0) - 1 / (3 + 1 : ℝ) :=
  Euclidean.coe_permutohedralLatticeShortestVec_apply 3 i j

/-! ### 1. Anchor vectors and central prism definition -/

/-- The four anchor vectors `u^{(0)}, u^{(1)}, u^{(2)}, u^{(3)} ∈ H_3` defining the
three-dimensional hexastix arrangement: `(0, 1/4, -1/4, 0)`, `(-1/4, 0, 1/4, 0)`,
`(1/4, -1/4, 0, 0)`, and `(0, 0, 0, 0)`. -/
noncomputable def hexastixAnchor : Fin 4 → Euclidean.zeroSumHyperplane 3
  | 0 => ⟨WithLp.toLp 2 ![0, 1 / 4, -1 / 4, 0],
      by rw [Euclidean.mem_zeroSumHyperplane_iff, Fin.sum_univ_four]; norm_num⟩
  | 1 => ⟨WithLp.toLp 2 ![-1 / 4, 0, 1 / 4, 0],
      by rw [Euclidean.mem_zeroSumHyperplane_iff, Fin.sum_univ_four]; norm_num⟩
  | 2 => ⟨WithLp.toLp 2 ![1 / 4, -1 / 4, 0, 0],
      by rw [Euclidean.mem_zeroSumHyperplane_iff, Fin.sum_univ_four]; norm_num⟩
  | 3 => ⟨WithLp.toLp 2 ![0, 0, 0, 0],
      by rw [Euclidean.mem_zeroSumHyperplane_iff, Fin.sum_univ_four]; norm_num⟩

/-- Definitional unfolding of `hexastixAnchor`. -/
theorem hexastixAnchor_def (i : Fin 4) :
    hexastixAnchor i = match i with
      | 0 => ⟨WithLp.toLp 2 ![0, 1 / 4, -1 / 4, 0],
          by rw [Euclidean.mem_zeroSumHyperplane_iff, Fin.sum_univ_four]; norm_num⟩
      | 1 => ⟨WithLp.toLp 2 ![-1 / 4, 0, 1 / 4, 0],
          by rw [Euclidean.mem_zeroSumHyperplane_iff, Fin.sum_univ_four]; norm_num⟩
      | 2 => ⟨WithLp.toLp 2 ![1 / 4, -1 / 4, 0, 0],
          by rw [Euclidean.mem_zeroSumHyperplane_iff, Fin.sum_univ_four]; norm_num⟩
      | 3 => ⟨WithLp.toLp 2 ![0, 0, 0, 0],
          by rw [Euclidean.mem_zeroSumHyperplane_iff, Fin.sum_univ_four]; norm_num⟩ := by
  fin_cases i <;> rfl

/-- Coordinate evaluation of `hexastixAnchor`. -/
@[simp, grind =]
theorem coe_hexastixAnchor_apply (i j : Fin 4) :
    (hexastixAnchor i : EuclideanSpace ℝ (Fin 4)) j =
      match i, j with
      | 0, 1 => 1 / 4
      | 0, 2 => -1 / 4
      | 1, 0 => -1 / 4
      | 1, 2 => 1 / 4
      | 2, 0 => 1 / 4
      | 2, 1 => -1 / 4
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Each anchor vector `hexastixAnchor i` has `i`-th coordinate equal to `0`. -/
theorem hexastixAnchor_diag_eq_zero :
    ∀ i : Fin 4, (hexastixAnchor i : EuclideanSpace ℝ (Fin 4)) i = 0 := by
  intro i; fin_cases i <;> rfl

/-- The fourth hexastix anchor vector `hexastixAnchor 3` is `0`. -/
@[simp]
theorem hexastixAnchor_three_eq_zero : hexastixAnchor 3 = 0 := by
  ext k; fin_cases k <;> rfl

/-- Projected Voronoi competitors in `H_2` (orthogonal to `v^{(3)}`) for the central hexastix
prism: nonzero points of `A*_2` together with the projections of nearest points on all skew lines
in `L_0, L_1, L_2` to the central line `prismLine 3 (hexastixAnchor 3) 3 0 = ℝ v^{(3)}`. -/
noncomputable def hexastixProjectedCompetitors : Set (Euclidean.zeroSumHyperplane 2) :=
  {y : Euclidean.zeroSumHyperplane 2 |
    (y ∈ Euclidean.permutohedralLattice 2 ∧ y ≠ 0) ∨
    ∃ (i : Fin 3) (a : Euclidean.rootLatticeA 3) (p q : Euclidean.zeroSumHyperplane 3),
      p ∈ prismLine 3 (hexastixAnchor i.castSucc) i.castSucc a ∧
      q ∈ prismLine 3 (hexastixAnchor 3) 3 0 ∧
      (∀ p' ∈ prismLine 3 (hexastixAnchor i.castSucc) i.castSucc a,
        ∀ q' ∈ prismLine 3 (hexastixAnchor 3) 3 0, ‖p - q‖ ≤ ‖p' - q'‖) ∧
      y = Euclidean.projectAlongShortestVec 3 3 p}

/-- Definitional unfolding of `hexastixProjectedCompetitors`. -/
theorem hexastixProjectedCompetitors_def :
    hexastixProjectedCompetitors =
      {y : Euclidean.zeroSumHyperplane 2 |
        (y ∈ Euclidean.permutohedralLattice 2 ∧ y ≠ 0) ∨
        ∃ (i : Fin 3) (a : Euclidean.rootLatticeA 3) (p q : Euclidean.zeroSumHyperplane 3),
          p ∈ prismLine 3 (hexastixAnchor i.castSucc) i.castSucc a ∧
          q ∈ prismLine 3 (hexastixAnchor 3) 3 0 ∧
          (∀ p' ∈ prismLine 3 (hexastixAnchor i.castSucc) i.castSucc a,
            ∀ q' ∈ prismLine 3 (hexastixAnchor 3) 3 0, ‖p - q‖ ≤ ‖p' - q'‖) ∧
          y = Euclidean.projectAlongShortestVec 3 3 p} := by rfl

/-- Membership characterization for `hexastixProjectedCompetitors`. -/
@[simp, grind =]
theorem mem_hexastixProjectedCompetitors_iff {y : Euclidean.zeroSumHyperplane 2} :
    y ∈ hexastixProjectedCompetitors ↔
      (y ∈ Euclidean.permutohedralLattice 2 ∧ y ≠ 0) ∨
      ∃ (i : Fin 3) (a : Euclidean.rootLatticeA 3) (p q : Euclidean.zeroSumHyperplane 3),
        p ∈ prismLine 3 (hexastixAnchor i.castSucc) i.castSucc a ∧
        q ∈ prismLine 3 (hexastixAnchor 3) 3 0 ∧
        (∀ p' ∈ prismLine 3 (hexastixAnchor i.castSucc) i.castSucc a,
          ∀ q' ∈ prismLine 3 (hexastixAnchor 3) 3 0, ‖p - q‖ ≤ ‖p' - q'‖) ∧
        y = Euclidean.projectAlongShortestVec 3 3 p := by rfl

/-- The central infinite hexagonal prism in `H_3` surrounding `prismLine 3 (hexastixAnchor 3) 3 0`
(the line `ℝ v^{(3)}`), consisting of all points `x ∈ H_3` whose projection orthogonal to
`v^{(3)}` is at least as close to `0` as to every competitor in `hexastixProjectedCompetitors`. -/
noncomputable def hexastixCentralPrism : Set (Euclidean.zeroSumHyperplane 3) :=
  {x : Euclidean.zeroSumHyperplane 3 |
    ∀ y ∈ hexastixProjectedCompetitors,
      ‖Euclidean.projectAlongShortestVec 3 3 x‖ ≤
        ‖Euclidean.projectAlongShortestVec 3 3 x - y‖}

/-- Definitional unfolding of `hexastixCentralPrism`. -/
theorem hexastixCentralPrism_def :
    hexastixCentralPrism =
      {x : Euclidean.zeroSumHyperplane 3 |
        ∀ y ∈ hexastixProjectedCompetitors,
          ‖Euclidean.projectAlongShortestVec 3 3 x‖ ≤
            ‖Euclidean.projectAlongShortestVec 3 3 x - y‖} := by rfl

/-- Membership characterization for `hexastixCentralPrism`. -/
@[simp, grind =]
theorem mem_hexastixCentralPrism_iff {x : Euclidean.zeroSumHyperplane 3} :
    x ∈ hexastixCentralPrism ↔
      ∀ y ∈ hexastixProjectedCompetitors,
        ‖Euclidean.projectAlongShortestVec 3 3 x‖ ≤
          ‖Euclidean.projectAlongShortestVec 3 3 x - y‖ := by rfl

/-! ### 2. Inequality characterization of the central hexagonal prism -/

private theorem norm_le_norm_sub_iff_two_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z y : E) :
    ‖z‖ ≤ ‖z - y‖ ↔ 2 * ⟪z, y⟫ ≤ ‖y‖ ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg z) (norm_nonneg (z - y)), norm_sub_sq_real]
  constructor <;> intro h <;> linarith

private theorem combo3_zero_mem_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (h0 : (0 : E) ∈ s) {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    a • x + b • y ∈ s := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
  · simpa [show a = 0 by linarith, show b = 0 by linarith] using h0
  · have hmid : (a / (a + b)) • x + (b / (a + b)) • y ∈ s :=
      hs hx hy (div_nonneg ha hab_pos.le) (div_nonneg hb hab_pos.le) (by field_simp)
    have hfull := hs hmid h0 hab_pos.le (sub_nonneg.2 hab) (by ring)
    have heq : (a + b) • ((a / (a + b)) • x + (b / (a + b)) • y) +
        (1 - (a + b)) • (0 : E) = a • x + b • y := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hab_pos.ne',
        mul_div_cancel₀ _ hab_pos.ne', smul_zero, add_zero]
    exact heq ▸ hfull

private theorem proj_nearest_mem_hexastixProjectedCompetitors (i : Fin 3)
    (a : Euclidean.rootLatticeA 3) (t₀ s₀ : ℝ)
    (hi : ((hexastixAnchor i.castSucc + (a : Euclidean.zeroSumHyperplane 3) +
      t₀ • (Euclidean.permutohedralLatticeShortestVec 3 i.castSucc :
        Euclidean.zeroSumHyperplane 3) -
      s₀ • (Euclidean.permutohedralLatticeShortestVec 3 3 :
        Euclidean.zeroSumHyperplane 3) : Euclidean.zeroSumHyperplane 3) :
      EuclideanSpace ℝ (Fin 4)) i.castSucc = 0)
    (h3 : ((hexastixAnchor i.castSucc + (a : Euclidean.zeroSumHyperplane 3) +
      t₀ • (Euclidean.permutohedralLatticeShortestVec 3 i.castSucc :
        Euclidean.zeroSumHyperplane 3) -
      s₀ • (Euclidean.permutohedralLatticeShortestVec 3 3 :
        Euclidean.zeroSumHyperplane 3) : Euclidean.zeroSumHyperplane 3) :
      EuclideanSpace ℝ (Fin 4)) 3 = 0) :
    Euclidean.projectAlongShortestVec 3 3
      (hexastixAnchor i.castSucc + (a : Euclidean.zeroSumHyperplane 3) +
        t₀ • (Euclidean.permutohedralLatticeShortestVec 3 i.castSucc :
          Euclidean.zeroSumHyperplane 3)) ∈
      hexastixProjectedCompetitors := by
  let p₀ := hexastixAnchor i.castSucc + (a : Euclidean.zeroSumHyperplane 3) +
    t₀ • (Euclidean.permutohedralLatticeShortestVec 3 i.castSucc : Euclidean.zeroSumHyperplane 3)
  let q₀ := s₀ • (Euclidean.permutohedralLatticeShortestVec 3 3 : Euclidean.zeroSumHyperplane 3)
  have hp₀ : p₀ ∈ prismLine 3 (hexastixAnchor i.castSucc) i.castSucc a :=
    mem_prismLine_iff.2 ⟨t₀, rfl⟩
  have hq₀ : q₀ ∈ prismLine 3 (hexastixAnchor 3) 3 0 :=
    mem_prismLine_iff.2 ⟨s₀, by simp [q₀]⟩
  exact Or.inr ⟨i, a, p₀, q₀, hp₀, hq₀,
    (prismLine_skew_min_iff 3 (hexastixAnchor i.castSucc) (hexastixAnchor 3)
      i.castSucc 3 a 0 hp₀ hq₀).2 ⟨hi, h3⟩, rfl⟩

private theorem permutedThirdVertex_mem_voronoiCell (τ : Equiv.Perm (Fin 3)) :
    ∃ v : Euclidean.zeroSumHyperplane 2,
      v ∈ ZLattice.voronoiCell (Euclidean.permutohedralLattice 2) ∧
      ∀ r : Fin 3,
        (v : EuclideanSpace ℝ (Fin 3)) r = (((τ r : ℕ) : ℝ) - 1) / 3 := by
  let v : Euclidean.zeroSumHyperplane 2 :=
    ⟨WithLp.toLp 2 fun r : Fin 3 ↦ (((τ r : ℕ) : ℝ) - 1) / 3, by
      rw [Euclidean.mem_zeroSumHyperplane_iff]
      change ∑ r : Fin 3, (((τ r : ℕ) : ℝ) - 1) / 3 = 0
      rw [Equiv.sum_comp τ fun j : Fin 3 ↦ (((j : ℕ) : ℝ) - 1) / 3, Fin.sum_univ_three]
      norm_num⟩
  have hv_apply : ∀ r : Fin 3,
      (v : EuclideanSpace ℝ (Fin 3)) r = (((τ r : ℕ) : ℝ) - 1) / 3 := fun _ ↦ rfl
  refine ⟨v, ?_, hv_apply⟩
  rw [Euclidean.mem_voronoiCell_permutohedralLattice_iff_norm_eq_dist]
  have hunif : Euclidean.IsUniformModOne (v : EuclideanSpace ℝ (Fin 3)) := by
    rw [Euclidean.isUniformModOne_iff]
    refine ⟨-1 / 3, τ, fun r ↦ ⟨(0 : ℤ), ?_⟩⟩
    rw [hv_apply r]; simp only [Fintype.card_fin, Int.cast_zero]
    change ((((τ r : Fin 3) : ℕ) : ℝ) - 1) / 3 -
      (-1 / 3 + (((τ r : Fin 3) : ℕ) : ℝ) / ((2 + 1 : ℕ) : ℝ)) = 0
    push_cast; ring
  have hdist_sq : Euclidean.permutohedralLatticeDist 2 v ^ 2 = 2 / 9 := by
    have h := (Euclidean.permutohedralLatticeDist_sq_eq_iff 2 v).2 hunif
    norm_num at h ⊢; exact h
  have hnorm_sq : ‖v‖ ^ 2 = 2 / 9 := by
    change ‖(v : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 2 / 9
    rw [EuclideanSpace.real_norm_sq_eq]; simp_rw [hv_apply]
    rw [Equiv.sum_comp τ fun j : Fin 3 ↦ ((((j : ℕ) : ℝ) - 1) / 3) ^ 2, Fin.sum_univ_three]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg v) (Euclidean.permutohedralLatticeDist_nonneg 2 v)).1
    (hnorm_sq.trans hdist_sq.symm)

private theorem mem_voronoiCell_two_of_abs_le_one_third {z : Euclidean.zeroSumHyperplane 2}
    (hz : ∀ r : Fin 3, |(z : EuclideanSpace ℝ (Fin 3)) r| ≤ 1 / 3) :
    z ∈ ZLattice.voronoiCell (Euclidean.permutohedralLattice 2) := by
  let zFun : Fin 3 → ℝ := fun r ↦ (z : EuclideanSpace ℝ (Fin 3)) r
  let σ : Equiv.Perm (Fin 3) := Tuple.sort zFun
  have hmono : Monotone (zFun ∘ σ) := Tuple.monotone_sort zFun
  have h01 : zFun (σ 0) ≤ zFun (σ 1) := hmono (by decide)
  have h12 : zFun (σ 1) ≤ zFun (σ 2) := hmono (by decide)
  have hsum : zFun (σ 0) + zFun (σ 1) + zFun (σ 2) = 0 := by
    have h := Equiv.sum_comp σ zFun
    rw [Fin.sum_univ_three] at h; exact h.trans (Euclidean.sum_coe_zeroSumHyperplane z)
  have h0_ge : -(1 / 3 : ℝ) ≤ zFun (σ 0) := (abs_le.1 (hz (σ 0))).1
  have h2_le : zFun (σ 2) ≤ 1 / 3 := (abs_le.1 (hz (σ 2))).2
  let τA := σ.symm
  let τB := σ.symm.trans (Equiv.swap (1 : Fin 3) 2)
  let τC := σ.symm.trans (Equiv.swap (0 : Fin 3) 1)
  obtain ⟨vA, hvA_mem, hvA_eq⟩ := permutedThirdVertex_mem_voronoiCell τA
  obtain ⟨vB, hvB_mem, hvB_eq⟩ := permutedThirdVertex_mem_voronoiCell τB
  obtain ⟨vC, hvC_mem, hvC_eq⟩ := permutedThirdVertex_mem_voronoiCell τC
  have hv_eval : ∀ (v : Euclidean.zeroSumHyperplane 2) (τ : Equiv.Perm (Fin 3)),
      (∀ r, (v : EuclideanSpace ℝ (Fin 3)) r = (((τ r : ℕ) : ℝ) - 1) / 3) →
      ∀ k : Fin 3, (v : EuclideanSpace ℝ (Fin 3)) (σ k) = (((τ (σ k) : ℕ) : ℝ) - 1) / 3 :=
    fun _ _ hv k ↦ hv (σ k)
  have hconv := ZLattice.convex_voronoiCell (Euclidean.permutohedralLattice 2)
  have h0_mem := ZLattice.zero_mem_voronoiCell (Euclidean.permutohedralLattice 2)
  have hmem_vA : ∀ (v : Euclidean.zeroSumHyperplane 2) (τ : Equiv.Perm (Fin 3)),
      v ∈ ZLattice.voronoiCell (Euclidean.permutohedralLattice 2) →
      (∀ r, (v : EuclideanSpace ℝ (Fin 3)) r = (((τ r : ℕ) : ℝ) - 1) / 3) →
      ∀ w₁ w₂ : ℝ, 0 ≤ w₁ → 0 ≤ w₂ → w₁ + w₂ ≤ 1 →
      (∀ k : Fin 3, zFun (σ k) = w₁ * ((((τ (σ k) : ℕ) : ℝ) - 1) / 3) +
        w₂ * ((((τA (σ k) : ℕ) : ℝ) - 1) / 3)) →
      z ∈ ZLattice.voronoiCell (Euclidean.permutohedralLattice 2) := by
    intro v τ hv hv_eq w₁ w₂ hw1 hw2 hw12 hcoord
    have hz_eq : z = w₁ • v + w₂ • vA := by
      ext r; obtain ⟨k, rfl⟩ := σ.surjective r
      simp only [Submodule.coe_add, SetLike.val_smul, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      rw [hv_eval v τ hv_eq, hv_eval vA τA hvA_eq]
      exact hcoord k
    exact hz_eq ▸ combo3_zero_mem_convex hconv h0_mem hv hvA_mem hw1 hw2 hw12
  rcases le_total 0 (zFun (σ 1)) with h1_nonneg | h1_nonpos
  · refine hmem_vA vB τB hvB_mem hvB_eq (3 * zFun (σ 1))
      (-3 * zFun (σ 0) - 3 * zFun (σ 1)) (by linarith) (by linarith) (by linarith) fun k ↦ ?_
    have hs0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := rfl
    have hs1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := rfl
    have hs2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := rfl
    fin_cases k <;> simp [τA, τB, hs0, hs1, hs2] <;> norm_num <;> linarith
  · refine hmem_vA vC τC hvC_mem hvC_eq (-3 * zFun (σ 1))
      (3 * zFun (σ 2) + 3 * zFun (σ 1)) (by linarith) (by linarith) (by linarith) fun k ↦ ?_
    have hs0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := rfl
    have hs1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := rfl
    have hs2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := rfl
    fin_cases k <;> simp [τA, τC, hs0, hs1, hs2] <;> norm_num <;> linarith

private lemma one_half_add_int_sq_ge (m : ℤ) : (1 / 4 : ℝ) ≤ |1 / 2 + (m : ℝ)| ^ 2 := by
  rcases le_or_gt m (-1) with hm | hm
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast hm
    nlinarith [sq_abs (1 / 2 + (m : ℝ))]
  · have : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 0 ≤ m)
    nlinarith [sq_abs (1 / 2 + (m : ℝ))]

private theorem half_add_int_ineq (d : ℝ) (hd : |d| ≤ 1 / 4) (s : ℝ) (hs : s = 1 / 2 ∨ s = -1 / 2)
    (m : ℤ) :
    2 * (d * ((s + (m : ℝ)) / 2)) ≤ ((s + (m : ℝ)) / 2) ^ 2 + (-(s + (m : ℝ)) / 2) ^ 2 := by
  have hhalf : (1 / 4 : ℝ) ≤ |s + (m : ℝ)| ^ 2 := by
    rcases hs with rfl | rfl
    · exact one_half_add_int_sq_ge m
    · have heq : |-1 / 2 + (m : ℝ)| = |1 / 2 + ((-m : ℤ) : ℝ)| := by
        rw [← abs_neg]; congr 1; push_cast; ring
      rw [heq]; exact one_half_add_int_sq_ge (-m)
  have habs : d * (s + (m : ℝ)) ≤ (1 / 4) * |s + (m : ℝ)| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hd (abs_nonneg _))
  nlinarith [sq_abs (s + (m : ℝ))]

private theorem proj_nearest_mem_hexastixCentralPrism_of_ineq {z : Euclidean.zeroSumHyperplane 2}
    (hz01 : |(z : EuclideanSpace ℝ (Fin 3)) 0 - (z : EuclideanSpace ℝ (Fin 3)) 1| ≤ 1 / 4)
    (hz02 : |(z : EuclideanSpace ℝ (Fin 3)) 0 - (z : EuclideanSpace ℝ (Fin 3)) 2| ≤ 1 / 4)
    (hz12 : |(z : EuclideanSpace ℝ (Fin 3)) 1 - (z : EuclideanSpace ℝ (Fin 3)) 2| ≤ 1 / 4)
    (i : Fin 3) (a : Euclidean.rootLatticeA 3) (p q : Euclidean.zeroSumHyperplane 3)
    (hp : p ∈ prismLine 3 (hexastixAnchor i.castSucc) i.castSucc a)
    (hq : q ∈ prismLine 3 (hexastixAnchor 3) 3 0)
    (hmin : ∀ p' ∈ prismLine 3 (hexastixAnchor i.castSucc) i.castSucc a,
      ∀ q' ∈ prismLine 3 (hexastixAnchor 3) 3 0, ‖p - q‖ ≤ ‖p' - q'‖) :
    ‖z‖ ≤ ‖z - Euclidean.projectAlongShortestVec 3 3 p‖ := by
  obtain ⟨hi_zero, h3_zero⟩ :=
    (prismLine_skew_min_iff 3 (hexastixAnchor i.castSucc) (hexastixAnchor 3)
      i.castSucc 3 a 0 hp hq).1 hmin
  obtain ⟨t₀, rfl⟩ := mem_prismLine_iff.1 hp
  obtain ⟨s₀, hq_eq⟩ := mem_prismLine_iff.1 hq
  rw [hexastixAnchor_three_eq_zero, ZeroMemClass.coe_zero, zero_add, zero_add] at hq_eq
  subst hq_eq
  set p₀ := hexastixAnchor i.castSucc + (a : Euclidean.zeroSumHyperplane 3) +
    t₀ • (Euclidean.permutohedralLatticeShortestVec 3 i.castSucc : Euclidean.zeroSumHyperplane 3)
  set q₀ := s₀ • (Euclidean.permutohedralLatticeShortestVec 3 3 : Euclidean.zeroSumHyperplane 3)
  set y : Euclidean.zeroSumHyperplane 2 := Euclidean.projectAlongShortestVec 3 3 p₀
  have hy_eq : ∀ r : Fin 3, (y : EuclideanSpace ℝ (Fin 3)) r =
      ((p₀ - q₀ : Euclidean.zeroSumHyperplane 3) : EuclideanSpace ℝ (Fin 4)) r.castSucc := by
    intro r
    have hproj_q : Euclidean.projectAlongShortestVec 3 3 q₀ = 0 := by
      simp only [q₀, map_smul, Euclidean.projectAlongShortestVec_shortestVec, smul_zero]
    have hy_sub : y = Euclidean.projectAlongShortestVec 3 3 (p₀ - q₀) := by
      rw [map_sub, hproj_q, sub_zero]
    rw [hy_sub, Euclidean.coe_projectAlongShortestVec_apply, h3_zero, zero_div, add_zero]
    change ((p₀ - q₀ : Euclidean.zeroSumHyperplane 3) : EuclideanSpace ℝ (Fin 4))
      (Fin.succAbove (Fin.last 3) (Fin.cast (Nat.sub_add_cancel (NeZero.pos 3)) r)) = _
    rw [Fin.succAbove_last]; rfl
  choose m hm using (Euclidean.mem_rootLatticeA_iff).1 a.2
  have hy_diff : ∀ a' b' : Fin 3,
      (y : EuclideanSpace ℝ (Fin 3)) a' - (y : EuclideanSpace ℝ (Fin 3)) b' =
        ((hexastixAnchor i.castSucc : EuclideanSpace ℝ (Fin 4)) a'.castSucc -
          (hexastixAnchor i.castSucc : EuclideanSpace ℝ (Fin 4)) b'.castSucc) +
          ((m a'.castSucc - m b'.castSucc : ℤ) : ℝ) +
          t₀ * ((if a'.castSucc = i.castSucc then (1 : ℝ) else 0) -
            if b'.castSucc = i.castSucc then 1 else 0) := by
    intro a' b'
    have hcoord : ∀ r : Fin 3, (y : EuclideanSpace ℝ (Fin 3)) r =
        ((hexastixAnchor i.castSucc : EuclideanSpace ℝ (Fin 4)) r.castSucc +
          (m r.castSucc : ℝ) +
          t₀ * ((if r.castSucc = i.castSucc then (1 : ℝ) else 0) - 1 / 4)) -
          s₀ * (-1 / 4) := by
      intro r; rw [hy_eq r]
      have h1 : ((p₀ - q₀ : Euclidean.zeroSumHyperplane 3) :
          EuclideanSpace ℝ (Fin 4)) r.castSucc =
          ((hexastixAnchor i.castSucc : EuclideanSpace ℝ (Fin 4)) r.castSucc +
            ((a : Euclidean.zeroSumHyperplane 3) : EuclideanSpace ℝ (Fin 4)) r.castSucc +
            t₀ * (((Euclidean.permutohedralLatticeShortestVec 3 i.castSucc :
              Euclidean.zeroSumHyperplane 3) : EuclideanSpace ℝ (Fin 4)) r.castSucc)) -
            s₀ * (((Euclidean.permutohedralLatticeShortestVec 3 3 :
              Euclidean.zeroSumHyperplane 3) : EuclideanSpace ℝ (Fin 4)) r.castSucc) := rfl
      have hr3 : r.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last r).ne
      rw [h1, hm r.castSucc]
      simp only [coe_coe_shortestVec3_apply, hr3, ↓reduceIte]; norm_num
    rw [hcoord a', hcoord b']; push_cast; ring
  rw [norm_le_norm_sub_iff_two_inner_le]
  have hy_sum : (y : EuclideanSpace ℝ (Fin 3)) 0 + (y : EuclideanSpace ℝ (Fin 3)) 1 +
      (y : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
    have h := Euclidean.sum_coe_zeroSumHyperplane y; rwa [Fin.sum_univ_three] at h
  have hinner_eq : ⟪z, y⟫ = ∑ k : Fin 3,
      (z : EuclideanSpace ℝ (Fin 3)) k * (y : EuclideanSpace ℝ (Fin 3)) k := by
    change ⟪(z : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫ = _
    rw [PiLp.inner_apply]; simp [RCLike.inner_apply, mul_comm]
  have hnorm_y : ‖y‖ ^ 2 = ∑ k : Fin 3, (y : EuclideanSpace ℝ (Fin 3)) k ^ 2 := by
    change ‖(y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = _; exact EuclideanSpace.real_norm_sq_eq _
  rw [Fin.sum_univ_three] at hinner_eq hnorm_y
  have hbranch : ∀ (a' b' : Fin 3) (d s : ℝ) (hd : |d| ≤ 1 / 4)
      (hs : s = 1 / 2 ∨ s = -1 / 2) (m' : ℤ),
      (y : EuclideanSpace ℝ (Fin 3)) a' + (y : EuclideanSpace ℝ (Fin 3)) b' = 0 →
      (y : EuclideanSpace ℝ (Fin 3)) a' - (y : EuclideanSpace ℝ (Fin 3)) b' = s + (m' : ℝ) →
      2 * (d * (y : EuclideanSpace ℝ (Fin 3)) a') ≤
        (y : EuclideanSpace ℝ (Fin 3)) a' ^ 2 + (y : EuclideanSpace ℝ (Fin 3)) b' ^ 2 := by
    intro a' b' d s hd hs m' hab_sum hab_diff
    have ha : (y : EuclideanSpace ℝ (Fin 3)) a' = (s + (m' : ℝ)) / 2 := by linarith
    have hb : (y : EuclideanSpace ℝ (Fin 3)) b' = -(s + (m' : ℝ)) / 2 := by linarith
    rw [ha, hb]; exact half_add_int_ineq d hd s hs m'
  have hcs0 : (Fin.castSucc (0 : Fin 3) : Fin 4) = 0 := rfl
  have hcs1 : (Fin.castSucc (1 : Fin 3) : Fin 4) = 1 := rfl
  have hcs2 : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := rfl
  rw [hinner_eq, hnorm_y]
  rcases eq_or_ne i 0 with rfl | hi0
  · have hy0 : (y : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by simpa [hy_eq 0] using hi_zero
    have hb := hbranch 1 2 _ (1 / 2) hz12 (Or.inl rfl) (m 1 - m 2) (by linarith) (by
      rw [hy_diff 1 2, hcs0, hcs1, hcs2, coe_hexastixAnchor_apply, coe_hexastixAnchor_apply]
      norm_num)
    have hy2' : (y : EuclideanSpace ℝ (Fin 3)) 2 = -(y : EuclideanSpace ℝ (Fin 3)) 1 := by
      linarith
    rw [hy0]; rw [hy2'] at hb ⊢; ring_nf at hb ⊢; linarith
  · rcases eq_or_ne i 1 with rfl | hi1
    · have hy1 : (y : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by simpa [hy_eq 1] using hi_zero
      have hb := hbranch 0 2 _ (-1 / 2) hz02 (Or.inr rfl) (m 0 - m 2) (by linarith) (by
        rw [hy_diff 0 2, hcs0, hcs1, hcs2, coe_hexastixAnchor_apply, coe_hexastixAnchor_apply]
        norm_num)
      have hy2' : (y : EuclideanSpace ℝ (Fin 3)) 2 = -(y : EuclideanSpace ℝ (Fin 3)) 0 := by
        linarith
      rw [hy1]; rw [hy2'] at hb ⊢; ring_nf at hb ⊢; linarith
    · have hi2 : i = 2 := by omega
      subst hi2
      have hy2 : (y : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by simpa [hy_eq 2] using hi_zero
      have hb := hbranch 0 1 _ (1 / 2) hz01 (Or.inl rfl) (m 0 - m 1) (by linarith) (by
        rw [hy_diff 0 1, hcs0, hcs1, hcs2, coe_hexastixAnchor_apply, coe_hexastixAnchor_apply]
        norm_num)
      have hy1' : (y : EuclideanSpace ℝ (Fin 3)) 1 = -(y : EuclideanSpace ℝ (Fin 3)) 0 := by
        linarith
      rw [hy2]; rw [hy1'] at hb ⊢; ring_nf at hb ⊢; linarith

private noncomputable def mkRootA3 (f : Fin 4 → ℤ) (hf : f 0 + f 1 + f 2 + f 3 = 0) :
    Euclidean.rootLatticeA 3 :=
  ⟨⟨WithLp.toLp 2 fun k ↦ (f k : ℝ), by
    rw [Euclidean.mem_zeroSumHyperplane_iff, Fin.sum_univ_four]
    change (f 0 : ℝ) + (f 1 : ℝ) + (f 2 : ℝ) + (f 3 : ℝ) = 0
    exact_mod_cast hf⟩,
   (Euclidean.mem_rootLatticeA_iff).2 fun k ↦ ⟨f k, rfl⟩⟩

@[simp]
private theorem coe_mkRootA3_apply (f : Fin 4 → ℤ) (hf : f 0 + f 1 + f 2 + f 3 = 0) (k : Fin 4) :
    ((mkRootA3 f hf : Euclidean.zeroSumHyperplane 3) : EuclideanSpace ℝ (Fin 4)) k = (f k : ℝ) :=
  rfl

/-- Characterization of `hexastixCentralPrism` in terms of the projected coordinates in `H_2`. -/
theorem mem_hexastixCentralPrism_iff_proj (x : Euclidean.zeroSumHyperplane 3) :
    x ∈ hexastixCentralPrism ↔
      |(Euclidean.projectAlongShortestVec 3 3 x : EuclideanSpace ℝ (Fin 3)) 0 -
        (Euclidean.projectAlongShortestVec 3 3 x : EuclideanSpace ℝ (Fin 3)) 1| ≤ 1 / 4 ∧
      |(Euclidean.projectAlongShortestVec 3 3 x : EuclideanSpace ℝ (Fin 3)) 0 -
        (Euclidean.projectAlongShortestVec 3 3 x : EuclideanSpace ℝ (Fin 3)) 2| ≤ 1 / 4 ∧
      |(Euclidean.projectAlongShortestVec 3 3 x : EuclideanSpace ℝ (Fin 3)) 1 -
        (Euclidean.projectAlongShortestVec 3 3 x : EuclideanSpace ℝ (Fin 3)) 2| ≤ 1 / 4 := by
  set z : Euclidean.zeroSumHyperplane 2 := Euclidean.projectAlongShortestVec 3 3 x
  constructor
  · intro hx
    have hcomp_bound : ∀ y ∈ hexastixProjectedCompetitors,
        2 * ((z : EuclideanSpace ℝ (Fin 3)) 0 * (y : EuclideanSpace ℝ (Fin 3)) 0 +
          (z : EuclideanSpace ℝ (Fin 3)) 1 * (y : EuclideanSpace ℝ (Fin 3)) 1 +
          (z : EuclideanSpace ℝ (Fin 3)) 2 * (y : EuclideanSpace ℝ (Fin 3)) 2) ≤
        (y : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (y : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
          (y : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 := by
      intro y hy
      have h2 := (norm_le_norm_sub_iff_two_inner_le z y).1 (hx y hy)
      have hin : ⟪z, y⟫ = ∑ k : Fin 3,
          (z : EuclideanSpace ℝ (Fin 3)) k * (y : EuclideanSpace ℝ (Fin 3)) k := by
        change ⟪(z : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫ = _
        rw [PiLp.inner_apply]; simp [RCLike.inner_apply, mul_comm]
      have hn : ‖y‖ ^ 2 = ∑ k : Fin 3, (y : EuclideanSpace ℝ (Fin 3)) k ^ 2 := by
        change ‖(y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = _; exact EuclideanSpace.real_norm_sq_eq _
      rw [Fin.sum_univ_three] at hin hn; linarith
    have hzero_wit : ∀ i : Fin 3, Euclidean.projectAlongShortestVec 3 3
        (hexastixAnchor i.castSucc +
          ((0 : Euclidean.rootLatticeA 3) : Euclidean.zeroSumHyperplane 3) +
          (0 : ℝ) • (Euclidean.permutohedralLatticeShortestVec 3 i.castSucc :
            Euclidean.zeroSumHyperplane 3)) ∈ hexastixProjectedCompetitors := fun i ↦
      proj_nearest_mem_hexastixProjectedCompetitors i 0 0 0
        (by fin_cases i <;> simp) (by fin_cases i <;> simp)
    let a₂ := mkRootA3 ![0, 1, -1, 0] (by decide)
    let a₀ := mkRootA3 ![-1, 0, 1, 0] (by decide)
    let a₁ := mkRootA3 ![1, -1, 0, 0] (by decide)
    have b2p := hcomp_bound _ (hzero_wit 2)
    have b2n := hcomp_bound _ (proj_nearest_mem_hexastixProjectedCompetitors 2 a₂ (3 / 2) (-1 / 2)
      (by simp [a₂]; norm_num) (by simp [a₂]; norm_num))
    have b0p := hcomp_bound _ (hzero_wit 0)
    have b0n := hcomp_bound _ (proj_nearest_mem_hexastixProjectedCompetitors 0 a₀ (3 / 2) (-1 / 2)
      (by simp [a₀]; norm_num) (by simp [a₀]; norm_num))
    have b1p := hcomp_bound _ (hzero_wit 1)
    have b1n := hcomp_bound _ (proj_nearest_mem_hexastixProjectedCompetitors 1 a₁ (3 / 2) (-1 / 2)
      (by simp [a₁]; norm_num) (by simp [a₁]; norm_num))
    have hs : ∀ k : Fin 3, (3 : Fin 4).succAbove k = k.castSucc := fun k ↦
      Fin.succAbove_of_castSucc_lt 3 k (Fin.castSucc_lt_last k)
    simp only [Euclidean.coe_projectAlongShortestVec_apply, Submodule.coe_add,
      ZeroMemClass.coe_zero, SetLike.val_smul, PiLp.add_apply, PiLp.zero_apply, PiLp.smul_apply,
      smul_eq_mul, coe_hexastixAnchor_apply, coe_coe_shortestVec3_apply,
      a₂, a₀, a₁, coe_mkRootA3_apply, hs] at b2p b2n b0p b0n b1p b1n
    norm_num at b2p b2n b0p b0n b1p b1n
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩⟩
  · rintro ⟨hz01, hz02, hz12⟩ y (⟨hy_lat, _⟩ | ⟨i, a, p, q, hp, hq, hmin, rfl⟩)
    · have hz_abs : ∀ r : Fin 3, |(z : EuclideanSpace ℝ (Fin 3)) r| ≤ 1 / 3 := by
        have hsum : (z : EuclideanSpace ℝ (Fin 3)) 0 + (z : EuclideanSpace ℝ (Fin 3)) 1 +
            (z : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
          have h := Euclidean.sum_coe_zeroSumHyperplane z; rwa [Fin.sum_univ_three] at h
        have h01' := abs_le.1 hz01; have h02' := abs_le.1 hz02; have h12' := abs_le.1 hz12
        intro r; fin_cases r <;> dsimp <;> exact abs_le.2 ⟨by linarith, by linarith⟩
      exact (ZLattice.mem_voronoiCell_iff.1
        (mem_voronoiCell_two_of_abs_le_one_third hz_abs)) y hy_lat
    · exact proj_nearest_mem_hexastixCentralPrism_of_ineq hz01 hz02 hz12 i a p q hp hq hmin

/-- The central hexastix prism `hexastixCentralPrism` in `H_3` is defined by the three pairs of
parallel inequalities `|x_0 - x_1| ≤ 1/4`, `|x_0 - x_2| ≤ 1/4`, and `|x_1 - x_2| ≤ 1/4`. -/
theorem hexastixCentralPrism_eq_ineq (x : Euclidean.zeroSumHyperplane 3) :
    x ∈ hexastixCentralPrism ↔
      |(x : EuclideanSpace ℝ (Fin 4)) 0 - (x : EuclideanSpace ℝ (Fin 4)) 1| ≤ 1 / 4 ∧
      |(x : EuclideanSpace ℝ (Fin 4)) 0 - (x : EuclideanSpace ℝ (Fin 4)) 2| ≤ 1 / 4 ∧
      |(x : EuclideanSpace ℝ (Fin 4)) 1 - (x : EuclideanSpace ℝ (Fin 4)) 2| ≤ 1 / 4 := by
  rw [mem_hexastixCentralPrism_iff_proj]
  have hs : ∀ k : Fin 3, (3 : Fin 4).succAbove k = k.castSucc := fun k ↦
    Fin.succAbove_of_castSucc_lt 3 k (Fin.castSucc_lt_last k)
  have hdiff : ∀ a b : Fin 3,
      (Euclidean.projectAlongShortestVec 3 3 x : EuclideanSpace ℝ (Fin 3)) a -
        (Euclidean.projectAlongShortestVec 3 3 x : EuclideanSpace ℝ (Fin 3)) b =
      (x : EuclideanSpace ℝ (Fin 4)) a.castSucc - (x : EuclideanSpace ℝ (Fin 4)) b.castSucc := by
    intro a b; simp only [Euclidean.coe_projectAlongShortestVec_apply]
    change ((x : EuclideanSpace ℝ (Fin 4)) ((3 : Fin 4).succAbove a) + _) -
      ((x : EuclideanSpace ℝ (Fin 4)) ((3 : Fin 4).succAbove b) + _) = _
    rw [hs a, hs b]; ring
  rw [hdiff 0 1, hdiff 0 2, hdiff 1 2]; rfl

/-- The orthogonal projection `T_3 ∘ S^4_4` maps `hexastixCentralPrism` onto the regular hexagon
in `H_2` cut out by `|z_0 - z_1| ≤ 1/4`, `|z_0 - z_2| ≤ 1/4`, and `|z_1 - z_2| ≤ 1/4`. -/
theorem image_hexastixCentralPrism_eq :
    Euclidean.projectAlongShortestVec 3 3 '' hexastixCentralPrism =
      {z : Euclidean.zeroSumHyperplane 2 |
        |(z : EuclideanSpace ℝ (Fin 3)) 0 - (z : EuclideanSpace ℝ (Fin 3)) 1| ≤ 1 / 4 ∧
        |(z : EuclideanSpace ℝ (Fin 3)) 0 - (z : EuclideanSpace ℝ (Fin 3)) 2| ≤ 1 / 4 ∧
        |(z : EuclideanSpace ℝ (Fin 3)) 1 - (z : EuclideanSpace ℝ (Fin 3)) 2| ≤ 1 / 4} := by
  ext z
  simp only [Set.mem_image, mem_hexastixCentralPrism_iff_proj, Set.mem_ofPred_eq]
  refine ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hz ↦ ?_⟩
  obtain ⟨xOrth, hxOrth⟩ := (Euclidean.projectAlongShortestVecEquiv 3 3).surjective z
  have hx : Euclidean.projectAlongShortestVec 3 3 xOrth.1 = z :=
    (Euclidean.projectAlongShortestVecEquiv_apply 3 3 xOrth).symm.trans hxOrth
  exact ⟨xOrth.1, hx ▸ hz, hx⟩

/-- `hexastixCentralPrism` is the preimage under `Euclidean.projectAlongShortestVec 3 3` of its
projected hexagonal cross-section in `H_2`. -/
theorem hexastixCentralPrism_eq_preimage :
    hexastixCentralPrism =
      Euclidean.projectAlongShortestVec 3 3 ⁻¹'
        (Euclidean.projectAlongShortestVec 3 3 '' hexastixCentralPrism) :=
  Set.ext_iff.2 fun x ↦ by
    rw [mem_hexastixCentralPrism_iff_proj, Set.mem_preimage, image_hexastixCentralPrism_eq,
      Set.mem_ofPred_eq]

/-! ### 3. Hexastix prism inradius -/

/-- The Euclidean inradius of the central hexastix prism modulo `ℝ v^{(3)}` (in `H_2` via
`T_3 ∘ S^4_4`) equals `√2 / 8`. -/
theorem hexastixInradius_eq :
    sSup {r : ℝ | Metric.closedBall (0 : Euclidean.zeroSumHyperplane 2) r ⊆
      Euclidean.projectAlongShortestVec 3 3 '' hexastixCentralPrism} =
      Real.sqrt 2 / 8 := by
  let S : Set ℝ := {r : ℝ | Metric.closedBall (0 : Euclidean.zeroSumHyperplane 2) r ⊆
    Euclidean.projectAlongShortestVec 3 3 '' hexastixCentralPrism}
  have hmem : Real.sqrt 2 / 8 ∈ S := by
    intro z hz; rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [image_hexastixCentralPrism_eq, Set.mem_ofPred_eq]
    have hsq := (sq_le_sq₀ (norm_nonneg z) (by positivity)).2 hz
    have hval : (Real.sqrt 2 / 8) ^ 2 = 1 / 32 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsum_sq : (z : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (z : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
        (z : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 ≤ 1 / 32 := by
      have h := EuclideanSpace.real_norm_sq_eq (z : EuclideanSpace ℝ (Fin 3))
      change ‖z‖ ^ 2 = _ at h; rw [Fin.sum_univ_three] at h; linarith
    have hdiff_sq : ∀ a b : ℝ, (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b ↦ by
      nlinarith [sq_nonneg (a + b)]
    refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;>
      nlinarith [hdiff_sq ((z : EuclideanSpace ℝ (Fin 3)) 0) ((z : EuclideanSpace ℝ (Fin 3)) 1),
        hdiff_sq ((z : EuclideanSpace ℝ (Fin 3)) 0) ((z : EuclideanSpace ℝ (Fin 3)) 2),
        hdiff_sq ((z : EuclideanSpace ℝ (Fin 3)) 1) ((z : EuclideanSpace ℝ (Fin 3)) 2),
        sq_nonneg ((z : EuclideanSpace ℝ (Fin 3)) 0),
        sq_nonneg ((z : EuclideanSpace ℝ (Fin 3)) 1),
        sq_nonneg ((z : EuclideanSpace ℝ (Fin 3)) 2)]
  have hupper : ∀ r ∈ S, r ≤ Real.sqrt 2 / 8 := by
    intro r hr
    rcases lt_or_ge r 0 with hr_neg | hr_nonneg
    · exact hr_neg.le.trans (by positivity)
    · let w : Euclidean.zeroSumHyperplane 2 :=
        ⟨WithLp.toLp 2 ![r / Real.sqrt 2, -r / Real.sqrt 2, 0], by
          rw [Euclidean.mem_zeroSumHyperplane_iff, Fin.sum_univ_three]; simp; ring⟩
      have hw_ball : w ∈ Metric.closedBall (0 : Euclidean.zeroSumHyperplane 2) r := by
        rw [Metric.mem_closedBall, dist_zero_right]
        refine (sq_le_sq₀ (norm_nonneg w) hr_nonneg).1 ?_
        change ‖(w : EuclideanSpace ℝ (Fin 3))‖ ^ 2 ≤ r ^ 2
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        change (r / Real.sqrt 2) ^ 2 + (-r / Real.sqrt 2) ^ 2 + 0 ^ 2 ≤ r ^ 2
        rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; linarith
      have hw_im := hr hw_ball; rw [image_hexastixCentralPrism_eq, Set.mem_ofPred_eq] at hw_im
      have hw01 : |(w : EuclideanSpace ℝ (Fin 3)) 0 - (w : EuclideanSpace ℝ (Fin 3)) 1| ≤
          1 / 4 := hw_im.1
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hw_diff : (w : EuclideanSpace ℝ (Fin 3)) 0 - (w : EuclideanSpace ℝ (Fin 3)) 1 =
          Real.sqrt 2 * r := by
        change r / Real.sqrt 2 - (-r / Real.sqrt 2) = Real.sqrt 2 * r
        have hne2 : Real.sqrt 2 ≠ 0 := by positivity
        field_simp; nlinarith
      rw [hw_diff, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hr_nonneg)] at hw01
      nlinarith [mul_le_mul_of_nonneg_left hw01 (Real.sqrt_nonneg 2)]
  exact le_antisymm (csSup_le ⟨Real.sqrt 2 / 8, hmem⟩ hupper)
    (le_csSup ⟨Real.sqrt 2 / 8, hupper⟩ hmem)

/-- The Euclidean inradius of `hexastixCentralPrism` in the orthogonal complement
`(ℝ ∙ v^{(3)})ᗮ ⊆ H_3` equals `√2 / 8`. -/
theorem hexastixInradius_orth_eq :
    sSup {r : ℝ | Metric.closedBall (0 : (ℝ ∙ (Euclidean.permutohedralLatticeShortestVec 3 3 :
        Euclidean.zeroSumHyperplane 3))ᗮ) r ⊆ Subtype.val ⁻¹' hexastixCentralPrism} =
      Real.sqrt 2 / 8 := by
  have hset : {r : ℝ | Metric.closedBall
        (0 : (ℝ ∙ (Euclidean.permutohedralLatticeShortestVec 3 3 :
          Euclidean.zeroSumHyperplane 3))ᗮ) r ⊆ Subtype.val ⁻¹' hexastixCentralPrism} =
      {r : ℝ | Metric.closedBall (0 : Euclidean.zeroSumHyperplane 2) r ⊆
        Euclidean.projectAlongShortestVec 3 3 '' hexastixCentralPrism} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.subset_def, Metric.mem_closedBall, dist_zero_right,
      Set.mem_preimage]
    constructor
    · intro h z hz
      obtain ⟨x, rfl⟩ := (Euclidean.projectAlongShortestVecEquiv 3 3).surjective z
      rw [LinearIsometryEquiv.norm_map] at hz
      exact ⟨x.1, h x hz, (Euclidean.projectAlongShortestVecEquiv_apply 3 3 x).symm⟩
    · intro h x hx
      obtain ⟨y, hy, hy_eq⟩ := h (Euclidean.projectAlongShortestVecEquiv 3 3 x)
        (by simpa only [LinearIsometryEquiv.norm_map] using hx)
      rw [mem_hexastixCentralPrism_iff_proj] at hy ⊢
      rwa [(Euclidean.projectAlongShortestVecEquiv_apply 3 3 x).symm.trans hy_eq.symm]
  rw [hset, hexastixInradius_eq]

end Papers.arxiv_2408_07112

end
