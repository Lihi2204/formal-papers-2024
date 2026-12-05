module

/- Source paper attribution (adapted work):
Title: Linear minimum-variance approximants for noisy data
Authors: Sergio López-Ureña and Dionisio F. Yáñez
Copyright © 2024–2025 Sergio López-Ureña and Dionisio F. Yáñez (retained under CC BY 4.0)
Source: arXiv:2412.01287 (https://arxiv.org/abs/2412.01287); DOI 10.1016/j.apnum.2025.12.002
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ ; legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
Modifications: AI-generated Lean 4 formalization adapted from the source TeX manuscript.
Disclaimer: Provided without warranties (CC BY 4.0 Section 5); no endorsement is implied. -/

public import Papers.arxiv_2412_01287.Annihilation

/-!
# Numerical Experiments and Variance Ratio Analysis

This module formalizes Section 3 (`millorLPR.tex`, lines 388–439) of Sergio López-Ureña and
Dionisio F. Yáñez, *Linear minimum-variance approximants for noisy data* (`arXiv:2412.01287`).
It covers the 16-node experimental grid, the uniform baseline `a⁰ = (1/16, ..., 1/16)`, the
variance-reduction ratio `ρ`, sharp conditions for `ρ ≤ 1` together with an exact counterexample
when `a⁰` does not reproduce `Π_{d-1}`, the vanishing-variance limits in Experiments 1 and 2, and
the moving-stencil star-shaped curve approximants in Experiment 3.

## Main declarations

* Experimental grid, uniform baseline, and variance ratio:
  `Papers.arxiv_2412_01287.expGrid`, `Papers.arxiv_2412_01287.expGrid_def`,
  `Papers.arxiv_2412_01287.expGrid_apply`, `Papers.arxiv_2412_01287.strictMono_expGrid`,
  `Papers.arxiv_2412_01287.injective_expGrid`, `Papers.arxiv_2412_01287.uniformAvgCoeffs`,
  `Papers.arxiv_2412_01287.uniformAvgCoeffs_def`,
  `Papers.arxiv_2412_01287.uniformAvgCoeffs_apply`,
  `Papers.arxiv_2412_01287.uniformAvgCoeffs_ne_zero`,
  `Papers.arxiv_2412_01287.reproducesPoly_zero_uniformAvgCoeffs`,
  `Papers.arxiv_2412_01287.reproducesPoly_one_uniformAvgCoeffs_half`,
  `Papers.arxiv_2412_01287.varianceRatio`, `Papers.arxiv_2412_01287.varianceRatio_def`,
  `Papers.arxiv_2412_01287.varianceRatio_nonneg`, `Papers.arxiv_2412_01287.varianceRatio_smul`,
  `Papers.arxiv_2412_01287.varianceRatio_minVarCoeffs_le`,
  `Papers.arxiv_2412_01287.varianceRatio_le_one_of_reproducesPolyOrder`,
  `Papers.arxiv_2412_01287.varianceRatio_expGrid_one_le_one`,
  `Papers.arxiv_2412_01287.varianceRatio_expGrid_two_half_le_one`.
* Experiment 1 (uncorrelated varying-variance noise) and Equation (11) counterexample:
  `Papers.arxiv_2412_01287.exp1Cov`, `Papers.arxiv_2412_01287.exp1Cov_def`,
  `Papers.arxiv_2412_01287.exp1Cov_apply`, `Papers.arxiv_2412_01287.posDef_exp1Cov`,
  `Papers.arxiv_2412_01287.uniformAvg_quad_exp1Cov`,
  `Papers.arxiv_2412_01287.exp1_varianceRatio_witness_eq`,
  `Papers.arxiv_2412_01287.exp1_varianceRatio_gt_one_witness`,
  `Papers.arxiv_2412_01287.tendsto_exp1_varianceRatio_zero`.
* Experiment 2 (correlated block-diagonal noise):
  `Papers.arxiv_2412_01287.exp2Block`, `Papers.arxiv_2412_01287.exp2Block_def`,
  `Papers.arxiv_2412_01287.exp2Block_apply`, `Papers.arxiv_2412_01287.isSymm_exp2Block`,
  `Papers.arxiv_2412_01287.exp2Cov`, `Papers.arxiv_2412_01287.exp2Cov_def`,
  `Papers.arxiv_2412_01287.exp2Cov_apply`, `Papers.arxiv_2412_01287.isSymm_exp2Cov`,
  `Papers.arxiv_2412_01287.posDef_exp2Block`, `Papers.arxiv_2412_01287.posDef_exp2Cov`,
  `Papers.arxiv_2412_01287.uniformAvg_quad_exp2Cov`,
  `Papers.arxiv_2412_01287.tendsto_exp2_varianceRatio_zero`.
* Experiment 3 (noisy star-shaped curve):
  `Papers.arxiv_2412_01287.starCurve`, `Papers.arxiv_2412_01287.starCurve_def`,
  `Papers.arxiv_2412_01287.starCurve_periodic`, `Papers.arxiv_2412_01287.starSamplePoint`,
  `Papers.arxiv_2412_01287.starSamplePoint_def`,
  `Papers.arxiv_2412_01287.starSamplePoint_add_320`,
  `Papers.arxiv_2412_01287.starCurve_starSamplePoint_periodic`,
  `Papers.arxiv_2412_01287.starStencil`, `Papers.arxiv_2412_01287.starStencil_def`,
  `Papers.arxiv_2412_01287.starStencil_apply`, `Papers.arxiv_2412_01287.starStencil_eq_affine`,
  `Papers.arxiv_2412_01287.strictMono_starStencil`,
  `Papers.arxiv_2412_01287.injective_starStencil`,
  `Papers.arxiv_2412_01287.starExp1Cov`, `Papers.arxiv_2412_01287.starExp1Cov_def`,
  `Papers.arxiv_2412_01287.posDef_starExp1Cov`,
  `Papers.arxiv_2412_01287.starExp2Cov`, `Papers.arxiv_2412_01287.starExp2Cov_def`,
  `Papers.arxiv_2412_01287.posDef_starExp2Cov`,
  `Papers.arxiv_2412_01287.isMinVarCoeffs_starExp1`,
  `Papers.arxiv_2412_01287.isMinVarCoeffs_starExp2`,
  `Papers.arxiv_2412_01287.reproducesPoly_one_starExp1`,
  `Papers.arxiv_2412_01287.reproducesPoly_one_starExp2`,
  `Papers.arxiv_2412_01287.starExp1_varianceRatio_lt_one`,
  `Papers.arxiv_2412_01287.starExp2_varianceRatio_lt_one`.

## Source correspondence

`millorLPR.tex` (Section 3, lines 388–439):
* Grid, baseline, and Equation (11) (`millorLPR.tex:392-399`):
  `Papers.arxiv_2412_01287.expGrid`, `Papers.arxiv_2412_01287.uniformAvgCoeffs`,
  `Papers.arxiv_2412_01287.reproducesPoly_zero_uniformAvgCoeffs`,
  `Papers.arxiv_2412_01287.reproducesPoly_one_uniformAvgCoeffs_half`,
  `Papers.arxiv_2412_01287.varianceRatio`,
  `Papers.arxiv_2412_01287.varianceRatio_le_one_of_reproducesPolyOrder`.
* First Experiment (`millorLPR.tex:401-404`): `Papers.arxiv_2412_01287.exp1Cov`,
  `Papers.arxiv_2412_01287.posDef_exp1Cov`, `Papers.arxiv_2412_01287.uniformAvg_quad_exp1Cov`,
  `Papers.arxiv_2412_01287.exp1_varianceRatio_gt_one_witness`,
  `Papers.arxiv_2412_01287.tendsto_exp1_varianceRatio_zero`.
* Second Experiment (`millorLPR.tex:406-410`): `Papers.arxiv_2412_01287.exp2Block`,
  `Papers.arxiv_2412_01287.exp2Cov`, `Papers.arxiv_2412_01287.posDef_exp2Block`,
  `Papers.arxiv_2412_01287.posDef_exp2Cov`, `Papers.arxiv_2412_01287.uniformAvg_quad_exp2Cov`,
  `Papers.arxiv_2412_01287.tendsto_exp2_varianceRatio_zero`.
* Third Experiment (`millorLPR.tex:421-423`): `Papers.arxiv_2412_01287.starCurve`,
  `Papers.arxiv_2412_01287.starSamplePoint`, `Papers.arxiv_2412_01287.starStencil`,
  `Papers.arxiv_2412_01287.starExp1Cov`, `Papers.arxiv_2412_01287.starExp2Cov`,
  `Papers.arxiv_2412_01287.isMinVarCoeffs_starExp1`,
  `Papers.arxiv_2412_01287.isMinVarCoeffs_starExp2`,
  `Papers.arxiv_2412_01287.reproducesPoly_one_starExp1`,
  `Papers.arxiv_2412_01287.reproducesPoly_one_starExp2`,
  `Papers.arxiv_2412_01287.starExp1_varianceRatio_lt_one`,
  `Papers.arxiv_2412_01287.starExp2_varianceRatio_lt_one`.

## Formalization notes

* `millorLPR.tex:397` (Equation (11)) writes `ρ ≤ 1` comparing
  `minVarCoeffs` against the uniform baseline `a⁰ = (1/16, ..., 1/16)`. Because `a⁰` reproduces
  `Π_0` in general and `Π_1` at `t₀ = 1/2`, `ρ ≤ 1` holds whenever `a⁰` itself reproduces
  `Π_{d-1}` at `(x, t₀)` (`Papers.arxiv_2412_01287.varianceRatio_le_one_of_reproducesPolyOrder`,
  specialized in `Papers.arxiv_2412_01287.varianceRatio_expGrid_one_le_one` and
  `Papers.arxiv_2412_01287.varianceRatio_expGrid_two_half_le_one`). When `a⁰` fails to reproduce
  `Π_{d-1}`, `ρ ≤ 1` can fail: for `exp1Cov (1 / 2)` at `t₀ = 0` and `d = 3` (`Π_2`),
  `Papers.arxiv_2412_01287.exp1_varianceRatio_gt_one_witness` proves `1 < ρ = 69032 / 34743`.
-/

@[expose] public section

open scoped Matrix Polynomial Topology

namespace Papers.arxiv_2412_01287

/-! ### Experimental Grid, Uniform Baseline, and Variance Ratio -/

section GridAndRatio

/-- Equispaced 16-node grid `(-7, -6, ..., 7, 8)`. -/
def expGrid : Fin 16 → ℝ := fun i ↦ (i : ℝ) - 7

/-- Definitional equation for `Papers.arxiv_2412_01287.expGrid`. -/
theorem expGrid_def : expGrid = fun i : Fin 16 ↦ (i : ℝ) - 7 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2412_01287.expGrid`. -/
@[simp, grind =]
theorem expGrid_apply (i : Fin 16) : expGrid i = (i : ℝ) - 7 := rfl

/-- The experimental grid `expGrid` is strictly increasing. -/
theorem strictMono_expGrid : StrictMono expGrid := by
  intro i j hij
  simp only [expGrid_apply, sub_lt_sub_iff_right]
  exact Nat.cast_lt.mpr hij

/-- The experimental grid `expGrid` is injective. -/
theorem injective_expGrid : Function.Injective expGrid :=
  strictMono_expGrid.injective

/-- Uniform baseline coefficient vector `a⁰ = (1/16, ..., 1/16)`. -/
noncomputable def uniformAvgCoeffs : Fin 16 → ℝ := fun _ ↦ (1 / 16 : ℝ)

/-- Definitional equation for `Papers.arxiv_2412_01287.uniformAvgCoeffs`. -/
theorem uniformAvgCoeffs_def : uniformAvgCoeffs = fun _ : Fin 16 ↦ (1 / 16 : ℝ) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2412_01287.uniformAvgCoeffs`. -/
@[simp, grind =]
theorem uniformAvgCoeffs_apply (i : Fin 16) : uniformAvgCoeffs i = (1 / 16 : ℝ) := rfl

/-- The uniform baseline coefficient vector `uniformAvgCoeffs` is nonzero. -/
theorem uniformAvgCoeffs_ne_zero : uniformAvgCoeffs ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num [uniformAvgCoeffs_apply] at h0

private lemma sum_fin16 (f : Fin 16 → ℝ) :
    ∑ i : Fin 16, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
        f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  ring

private lemma reproducesPolyOrder_mono {N : ℕ} {Ψ : (Fin N → ℝ) →ₗ[ℝ] ℝ} {d₁ d₂ : ℕ}
    {x : Fin N → ℝ} {t₀ : ℝ} (hd : d₁ ≤ d₂) (hΨ : ReproducesPolyOrder Ψ d₂ x t₀) :
    ReproducesPolyOrder Ψ d₁ x t₀ := by
  intro P hP
  exact hΨ P (Polynomial.mem_degreeLT.mpr
    (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hP) (WithBot.coe_le_coe.mpr hd)))

/-- The uniform baseline `uniformAvgCoeffs` reproduces constant polynomials `Π_0` on `expGrid`
for every evaluation point `t₀`. -/
theorem reproducesPoly_zero_uniformAvgCoeffs (t₀ : ℝ) :
    ReproducesPoly (dotProductLin uniformAvgCoeffs) 0 expGrid t₀ := by
  rw [reproducesPoly_iff_reproducesPolyOrder_succ, reproducesPolyOrder_iff_vandermonde]
  ext s
  fin_cases s
  simp [Matrix.mulVec, dotProduct, vandermondeRect_apply, uniformAvgCoeffs_apply]

/-- The uniform baseline `uniformAvgCoeffs` reproduces affine polynomials `Π_1` on `expGrid`
at the midpoint `t₀ = 1 / 2`. -/
theorem reproducesPoly_one_uniformAvgCoeffs_half :
    ReproducesPoly (dotProductLin uniformAvgCoeffs) 1 expGrid (1 / 2) := by
  rw [reproducesPoly_iff_reproducesPolyOrder_succ, reproducesPolyOrder_iff_vandermonde]
  ext s
  fin_cases s
  · simp [Matrix.mulVec, dotProduct, vandermondeRect_apply, uniformAvgCoeffs_apply]
  · simp only [Matrix.mulVec, dotProduct, vandermondeRect_apply, pow_one,
      uniformAvgCoeffs_apply, expGrid_apply]
    rw [sum_fin16]
    norm_num

/-- Variance reduction ratio `(a ⬝ᵥ (Ωhat *ᵥ a)) / (a0 ⬝ᵥ (Ωhat *ᵥ a0))`. -/
noncomputable def varianceRatio {N : ℕ} (Ωhat : Matrix (Fin N) (Fin N) ℝ)
    (a a0 : Fin N → ℝ) : ℝ :=
  (a ⬝ᵥ (Ωhat *ᵥ a)) / (a0 ⬝ᵥ (Ωhat *ᵥ a0))

/-- Definitional equation for `Papers.arxiv_2412_01287.varianceRatio`. -/
theorem varianceRatio_def {N : ℕ} (Ωhat : Matrix (Fin N) (Fin N) ℝ) (a a0 : Fin N → ℝ) :
    varianceRatio Ωhat a a0 = (a ⬝ᵥ (Ωhat *ᵥ a)) / (a0 ⬝ᵥ (Ωhat *ᵥ a0)) := rfl

/-- The variance ratio is nonnegative whenever the covariance matrix `Ωhat` is positive
semidefinite. -/
theorem varianceRatio_nonneg {N : ℕ} {Ωhat : Matrix (Fin N) (Fin N) ℝ}
    (hΩhat : Ωhat.PosSemidef) (a a0 : Fin N → ℝ) :
    0 ≤ varianceRatio Ωhat a a0 := by
  rw [varianceRatio_def]
  exact div_nonneg (by simpa using hΩhat.dotProduct_mulVec_nonneg a)
    (by simpa using hΩhat.dotProduct_mulVec_nonneg a0)

/-- Nonzero scalar rescaling of the covariance matrix preserves `varianceRatio`. -/
theorem varianceRatio_smul {N : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (Ωhat : Matrix (Fin N) (Fin N) ℝ) (a a0 : Fin N → ℝ) :
    varianceRatio (lam • Ωhat) a a0 = varianceRatio Ωhat a a0 := by
  simp only [varianceRatio_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_div_mul_left _ _ hlam

/-- For any test vector `b` reproducing `Π_{d-1}` at `(x, t₀)`, the variance ratio of
`minVarCoeffs Ωhat x t₀ d` relative to a nonzero baseline `a0` is bounded above by the variance
ratio of `b`. -/
theorem varianceRatio_minVarCoeffs_le {N d : ℕ} {Ωhat : Matrix (Fin N) (Fin N) ℝ}
    {x : Fin N → ℝ} {t₀ : ℝ} {a0 b : Fin N → ℝ}
    (hΩhat : Ωhat.PosDef) (hd : d ≤ N) (hx : Function.Injective x) (ha0_ne : a0 ≠ 0)
    (hb : ReproducesPolyOrder (dotProductLin b) d x t₀) :
    varianceRatio Ωhat (minVarCoeffs Ωhat x t₀ d) a0 ≤ varianceRatio Ωhat b a0 := by
  have hmin : IsMinVarCoeffs Ωhat x t₀ d (minVarCoeffs Ωhat x t₀ d) :=
    isMinVarCoeffs_minVarCoeffs hΩhat hd hx t₀
  have hle :
      minVarCoeffs Ωhat x t₀ d ⬝ᵥ (Ωhat *ᵥ minVarCoeffs Ωhat x t₀ d) ≤ b ⬝ᵥ (Ωhat *ᵥ b) :=
    ((isMinVarCoeffs_iff Ωhat x t₀ d _).mp hmin).2 b hb
  have hpos : 0 < a0 ⬝ᵥ (Ωhat *ᵥ a0) := by
    simpa using hΩhat.dotProduct_mulVec_pos ha0_ne
  rw [varianceRatio_def, varianceRatio_def]
  exact div_le_div_of_nonneg_right hle hpos.le

/-- Sharp bound `ρ ≤ 1`: whenever `Ωhat` is positive definite, `d ≤ N`, `x` is injective,
`a0 ≠ 0`, and `a0` reproduces `Π_{d-1}` at `(x, t₀)`, the minimum-variance coefficients achieve
variance ratio at most `1` relative to `a0`. -/
theorem varianceRatio_le_one_of_reproducesPolyOrder {N d : ℕ} {Ωhat : Matrix (Fin N) (Fin N) ℝ}
    {x : Fin N → ℝ} {t₀ : ℝ} {a0 : Fin N → ℝ}
    (hΩhat : Ωhat.PosDef) (hd : d ≤ N) (hx : Function.Injective x) (ha0_ne : a0 ≠ 0)
    (ha0 : ReproducesPolyOrder (dotProductLin a0) d x t₀) :
    varianceRatio Ωhat (minVarCoeffs Ωhat x t₀ d) a0 ≤ 1 := by
  have hpos : 0 < a0 ⬝ᵥ (Ωhat *ᵥ a0) := by
    simpa using hΩhat.dotProduct_mulVec_pos ha0_ne
  have hle := varianceRatio_minVarCoeffs_le hΩhat hd hx ha0_ne ha0
  have hrhs : varianceRatio Ωhat a0 a0 = 1 := by
    rw [varianceRatio_def, div_self hpos.ne']
  exact hle.trans_eq hrhs

/-- Upper bound `ρ ≤ 1` on `expGrid` relative to `uniformAvgCoeffs` for `d = 1` (`Π_0`) and any
`t₀ : ℝ`. -/
theorem varianceRatio_expGrid_one_le_one {Ωhat : Matrix (Fin 16) (Fin 16) ℝ}
    (hΩhat : Ωhat.PosDef) (t₀ : ℝ) :
    varianceRatio Ωhat (minVarCoeffs Ωhat expGrid t₀ 1) uniformAvgCoeffs ≤ 1 := by
  refine varianceRatio_le_one_of_reproducesPolyOrder hΩhat (by decide) injective_expGrid
    uniformAvgCoeffs_ne_zero ?_
  rw [← reproducesPoly_iff_reproducesPolyOrder_succ]
  exact reproducesPoly_zero_uniformAvgCoeffs t₀

/-- Upper bound `ρ ≤ 1` on `expGrid` relative to `uniformAvgCoeffs` for `d = 2` (`Π_1`) at
`t₀ = 1 / 2`. -/
theorem varianceRatio_expGrid_two_half_le_one {Ωhat : Matrix (Fin 16) (Fin 16) ℝ}
    (hΩhat : Ωhat.PosDef) :
    varianceRatio Ωhat (minVarCoeffs Ωhat expGrid (1 / 2) 2) uniformAvgCoeffs ≤ 1 := by
  refine varianceRatio_le_one_of_reproducesPolyOrder hΩhat (by decide) injective_expGrid
    uniformAvgCoeffs_ne_zero ?_
  rw [← reproducesPoly_iff_reproducesPolyOrder_succ]
  exact reproducesPoly_one_uniformAvgCoeffs_half

private lemma tendsto_expGrid_varianceRatio_zero_of_bound
    {Ωcov : ℝ → Matrix (Fin 16) (Fin 16) ℝ} {d : ℕ} (hd : d ≤ 4) {t₀ u : ℝ} (C : ℝ)
    (hu : 0 < u) (hpos : ∀ ε ∈ Set.Ioo 0 u, (Ωcov ε).PosDef)
    {aTest : Fin 16 → ℝ} (haTest : ReproducesPolyOrder (dotProductLin aTest) 4 expGrid t₀)
    (hbound : ∀ ε ∈ Set.Ioo 0 u, varianceRatio (Ωcov ε) aTest uniformAvgCoeffs ≤ C * ε) :
    Filter.Tendsto
      (fun ε ↦ varianceRatio (Ωcov ε) (minVarCoeffs (Ωcov ε) expGrid t₀ d) uniformAvgCoeffs)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h0 : Filter.Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_const_nhds
  have h1 : Filter.Tendsto (fun ε : ℝ ↦ C * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hid : Filter.Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      Filter.tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using (tendsto_const_nhds.mul hid :
      Filter.Tendsto (fun ε : ℝ ↦ C * ε) (𝓝[>] (0 : ℝ)) (𝓝 (C * 0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 h1 ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hu] with ε hε
    exact varianceRatio_nonneg (hpos ε hε).posSemidef _ _
  · filter_upwards [Ioo_mem_nhdsGT hu] with ε hε
    have hle := varianceRatio_minVarCoeffs_le (hpos ε hε) (hd.trans (by decide))
      injective_expGrid uniformAvgCoeffs_ne_zero (reproducesPolyOrder_mono hd haTest)
    exact hle.trans (hbound ε hε)

end GridAndRatio

/-! ### First Experiment: Uncorrelated Varying-Variance Noise and `ρ > 1` Witness -/

section Experiment1

/-- Diagonal `16 × 16` covariance matrix with entries `ε` on nodes `expGrid i ≤ 0` and `1` on
nodes `expGrid i > 0`. -/
noncomputable def exp1Cov (ε : ℝ) : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.diagonal fun i ↦ if expGrid i ≤ 0 then ε else 1

/-- Definitional equation for `Papers.arxiv_2412_01287.exp1Cov`. -/
theorem exp1Cov_def (ε : ℝ) :
    exp1Cov ε = Matrix.diagonal fun i ↦ if expGrid i ≤ 0 then ε else 1 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2412_01287.exp1Cov`. -/
@[simp, grind =]
theorem exp1Cov_apply (ε : ℝ) (i j : Fin 16) :
    exp1Cov ε i j = if i = j then (if (i : ℝ) ≤ 7 then ε else 1) else 0 := by
  rw [exp1Cov_def, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, expGrid_apply, sub_nonpos]
  · simp [hij]

/-- For `0 < ε`, the first-experiment covariance matrix `exp1Cov ε` is positive definite. -/
theorem posDef_exp1Cov {ε : ℝ} (hε : 0 < ε) : (exp1Cov ε).PosDef := by
  rw [exp1Cov_def, Matrix.posDef_diagonal_iff]
  intro i
  split_ifs <;> linarith

private lemma dotProduct_exp1Cov_mulVec (ε : ℝ) (a : Fin 16 → ℝ) :
    a ⬝ᵥ (exp1Cov ε *ᵥ a) = ∑ i : Fin 16, (if (i : ℝ) ≤ 7 then ε else 1) * a i ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, exp1Cov_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]; ring
  · intro j _ hj; simp [hj.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Exact quadratic-form variance of the uniform baseline `uniformAvgCoeffs` under `exp1Cov ε`. -/
theorem uniformAvg_quad_exp1Cov (ε : ℝ) :
    uniformAvgCoeffs ⬝ᵥ (exp1Cov ε *ᵥ uniformAvgCoeffs) = (ε + 1) / 32 := by
  rw [dotProduct_exp1Cov_mulVec, sum_fin16]
  simp only [uniformAvgCoeffs_apply]
  norm_num
  ring

private noncomputable def exp1CounterexamplePoly : ℝ[X] :=
  Polynomial.C (8629 / 92648) + Polynomial.C (229 / 92648) * Polynomial.X +
    Polynomial.C (-227 / 92648) * Polynomial.X ^ 2

private noncomputable def exp1CounterexampleVec : Fin 16 → ℝ :=
  fun i ↦ (if (i : ℝ) ≤ 7 then (2 : ℝ) else 1) * exp1CounterexamplePoly.eval (expGrid i)

private lemma exp1CounterexamplePoly_mem_degreeLT :
    exp1CounterexamplePoly ∈ Polynomial.degreeLT ℝ 3 := by
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Polynomial.mem_degreeLT.mpr (lt_of_le_of_lt Polynomial.degree_C_le (by decide))
  · refine Polynomial.mem_degreeLT.mpr ?_
    calc (Polynomial.C (229 / 92648 : ℝ) * Polynomial.X).degree
        ≤ (Polynomial.C (229 / 92648 : ℝ)).degree + (Polynomial.X : ℝ[X]).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le Polynomial.degree_X_le
      _ < ((3 : ℕ) : WithBot ℕ) := by decide
  · refine Polynomial.mem_degreeLT.mpr ?_
    calc (Polynomial.C (-227 / 92648 : ℝ) * Polynomial.X ^ 2).degree
        ≤ (Polynomial.C (-227 / 92648 : ℝ)).degree + (Polynomial.X ^ 2 : ℝ[X]).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (by simp)
      _ < ((3 : ℕ) : WithBot ℕ) := by decide

private lemma exp1CounterexampleVec_eq_minVarCoeffs :
    exp1CounterexampleVec = minVarCoeffs (exp1Cov (1 / 2)) expGrid 0 3 := by
  have hpos : (exp1Cov (1 / 2)).PosDef := posDef_exp1Cov (by norm_num)
  have hmul : exp1Cov (1 / 2) *ᵥ exp1CounterexampleVec =
      polyEvalVec expGrid exp1CounterexamplePoly := by
    ext i
    simp only [Matrix.mulVec, dotProduct, exp1Cov_apply, polyEvalVec_apply]
    rw [Finset.sum_eq_single i]
    · simp only [ite_true, exp1CounterexampleVec]
      split_ifs <;> ring
    · intro j _ hj; simp [hj.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hdet : IsUnit (exp1Cov (1 / 2)).det := (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  have haStar : exp1CounterexampleVec =
      (exp1Cov (1 / 2))⁻¹ *ᵥ polyEvalVec expGrid exp1CounterexamplePoly := by
    calc exp1CounterexampleVec = 1 *ᵥ exp1CounterexampleVec := (Matrix.one_mulVec _).symm
      _ = ((exp1Cov (1 / 2))⁻¹ * exp1Cov (1 / 2)) *ᵥ exp1CounterexampleVec := by
          rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (exp1Cov (1 / 2))⁻¹ *ᵥ (exp1Cov (1 / 2) *ᵥ exp1CounterexampleVec) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = (exp1Cov (1 / 2))⁻¹ *ᵥ polyEvalVec expGrid exp1CounterexamplePoly := by rw [hmul]
  have hrepro : ReproducesPolyOrder (dotProductLin exp1CounterexampleVec) 3 expGrid 0 := by
    rw [reproducesPolyOrder_iff_vandermonde]
    ext s
    fin_cases s
    · simp only [Matrix.mulVec, dotProduct, vandermondeRect_apply, pow_zero, one_mul,
        exp1CounterexampleVec, exp1CounterexamplePoly, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow, expGrid_apply]
      rw [sum_fin16]
      norm_num
    · simp only [Matrix.mulVec, dotProduct, vandermondeRect_apply, pow_one,
        exp1CounterexampleVec, exp1CounterexamplePoly, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow, expGrid_apply,
        zero_pow (by decide : 1 ≠ 0)]
      rw [sum_fin16]
      norm_num
    · simp only [Matrix.mulVec, dotProduct, vandermondeRect_apply,
        exp1CounterexampleVec, exp1CounterexamplePoly, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow, expGrid_apply,
        zero_pow (by decide : 2 ≠ 0)]
      rw [sum_fin16]
      norm_num
  have hmin : IsMinVarCoeffs (exp1Cov (1 / 2)) expGrid 0 3 exp1CounterexampleVec :=
    (isMinVarCoeffs_iff_exists_degreeLT hpos injective_expGrid hrepro).mpr
      ⟨exp1CounterexamplePoly, exp1CounterexamplePoly_mem_degreeLT, haStar⟩
  exact eq_of_isMinVarCoeffs hpos hmin
    (isMinVarCoeffs_minVarCoeffs hpos (by decide) injective_expGrid 0)

/-- Exact variance ratio value `69032 / 34743` at `ε = 1 / 2`, `t₀ = 0`, and `d = 3` (`Π_2`) under
`exp1Cov`. -/
theorem exp1_varianceRatio_witness_eq :
    varianceRatio (exp1Cov (1 / 2)) (minVarCoeffs (exp1Cov (1 / 2)) expGrid 0 3)
      uniformAvgCoeffs = 69032 / 34743 := by
  rw [← exp1CounterexampleVec_eq_minVarCoeffs, varianceRatio_def, uniformAvg_quad_exp1Cov,
    dotProduct_exp1Cov_mulVec, sum_fin16]
  simp only [exp1CounterexampleVec, exp1CounterexamplePoly, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow,
    expGrid_apply]
  norm_num

/-- Witness showing the variance ratio relative to `uniformAvgCoeffs` strictly exceeds `1` for
`exp1Cov (1 / 2)` on `expGrid` at `t₀ = 0` and `d = 3` (`Π_2`). -/
theorem exp1_varianceRatio_gt_one_witness :
    1 < varianceRatio (exp1Cov (1 / 2)) (minVarCoeffs (exp1Cov (1 / 2)) expGrid 0 3)
      uniformAvgCoeffs := by
  rw [exp1_varianceRatio_witness_eq]
  norm_num

private noncomputable def exp1InvRow (k : Fin 4) : Fin 4 → ℝ :=
  match k with
  | 0 => ![-20, -37 / 3, -5 / 2, -1 / 6]
  | 1 => ![70, 83 / 2, 8, 1 / 2]
  | 2 => ![-84, -47, -17 / 2, -1 / 2]
  | 3 => ![35, 107 / 6, 3, 1 / 6]

private noncomputable def exp1TestVec (t₀ : ℝ) : Fin 16 → ℝ :=
  fun i ↦ if hi : (i : ℕ) < 4 then
    ∑ s : Fin 4, exp1InvRow ⟨i, hi⟩ s * t₀ ^ (s : ℕ)
  else 0

private lemma reproducesPolyOrder_exp1TestVec (t₀ : ℝ) :
    ReproducesPolyOrder (dotProductLin (exp1TestVec t₀)) 4 expGrid t₀ := by
  rw [reproducesPolyOrder_iff_vandermonde]
  ext s
  simp only [Matrix.mulVec, dotProduct, vandermondeRect_apply]
  rw [sum_fin16]
  fin_cases s <;>
    simp [exp1TestVec, exp1InvRow, expGrid_apply, Fin.sum_univ_four] <;> ring

private lemma quad_exp1TestVec (ε t₀ : ℝ) :
    exp1TestVec t₀ ⬝ᵥ (exp1Cov ε *ᵥ exp1TestVec t₀) =
      ε * ∑ i : Fin 16, (exp1TestVec t₀ i) ^ 2 := by
  rw [dotProduct_exp1Cov_mulVec, Finset.mul_sum, sum_fin16, sum_fin16]
  simp only [exp1TestVec]
  norm_num

/-- For every polynomial order `d ≤ 4` and every target point `t₀ : ℝ`, the variance ratio under
`exp1Cov ε` relative to `uniformAvgCoeffs` tends to `0` as `ε → 0⁺`. -/
theorem tendsto_exp1_varianceRatio_zero {d : ℕ} (hd : d ≤ 4) (t₀ : ℝ) :
    Filter.Tendsto
      (fun ε ↦ varianceRatio (exp1Cov ε) (minVarCoeffs (exp1Cov ε) expGrid t₀ d)
        uniformAvgCoeffs)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine tendsto_expGrid_varianceRatio_zero_of_bound hd
    (32 * ∑ i : Fin 16, (exp1TestVec t₀ i) ^ 2) zero_lt_one
    (fun ε hε ↦ posDef_exp1Cov hε.1) (reproducesPolyOrder_exp1TestVec t₀) ?_
  intro ε hε
  rw [varianceRatio_def, quad_exp1TestVec, uniformAvg_quad_exp1Cov]
  have hden : (1 / 32 : ℝ) ≤ (ε + 1) / 32 := by linarith [hε.1]
  have hnum : 0 ≤ ε * ∑ i : Fin 16, (exp1TestVec t₀ i) ^ 2 :=
    mul_nonneg hε.1.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  calc (ε * ∑ i : Fin 16, (exp1TestVec t₀ i) ^ 2) / ((ε + 1) / 32)
      ≤ (ε * ∑ i : Fin 16, (exp1TestVec t₀ i) ^ 2) / (1 / 32) :=
        div_le_div_of_nonneg_left hnum (by norm_num) hden
    _ = (32 * ∑ i : Fin 16, (exp1TestVec t₀ i) ^ 2) * ε := by ring

end Experiment1

/-! ### Second Experiment: Correlated Block-Diagonal Noise -/

section Experiment2

/-- Elementary `4 × 4` symmetric tridiagonal correlation block parameterized by `ε`. -/
def exp2Block (ε : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -1 + ε
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -ε
    else 0

/-- Definitional equation for `Papers.arxiv_2412_01287.exp2Block`. -/
theorem exp2Block_def (ε : ℝ) :
    exp2Block ε =
      Matrix.of fun i j : Fin 4 ↦
        if i = j then 1
        else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -1 + ε
        else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -ε
        else 0 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2412_01287.exp2Block`. -/
@[simp, grind =]
theorem exp2Block_apply (ε : ℝ) (i j : Fin 4) :
    exp2Block ε i j =
      if i = j then 1
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -1 + ε
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -ε
      else 0 := rfl

/-- Symmetry of the `4 × 4` correlation block `exp2Block ε`. -/
theorem isSymm_exp2Block (ε : ℝ) : (exp2Block ε).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exp2Block_apply]

private lemma quad_exp2Block (ε : ℝ) (v : Fin 4 → ℝ) :
    v ⬝ᵥ (exp2Block ε *ᵥ v) =
      (v 0 - (1 - ε) * v 1) ^ 2 + ε * (1 - ε) * v 1 ^ 2 + ε * (v 1 - v 2) ^ 2 +
        ε * (v 2 - v 3) ^ 2 + (1 - 2 * ε) * v 2 ^ 2 + (1 - ε) * v 3 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, exp2Block_apply]
  norm_num
  ring

/-- For `0 < ε` and `ε < 1 / 10`, the `4 × 4` block `exp2Block ε` is positive definite. -/
theorem posDef_exp2Block {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10) : (exp2Block ε).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_exp2Block ε)) fun v hv ↦ ?_
  have hstar : star v ⬝ᵥ (exp2Block ε *ᵥ v) = v ⬝ᵥ (exp2Block ε *ᵥ v) := rfl
  rw [hstar, quad_exp2Block]
  have h1m : 0 < 1 - ε := by linarith
  have t0 : 0 ≤ (v 0 - (1 - ε) * v 1) ^ 2 := sq_nonneg _
  have t1 : 0 ≤ ε * (1 - ε) * v 1 ^ 2 := by positivity
  have t2 : 0 ≤ ε * (v 1 - v 2) ^ 2 := by positivity
  have t3 : 0 ≤ ε * (v 2 - v 3) ^ 2 := by positivity
  have t4 : 0 ≤ (1 - 2 * ε) * v 2 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have t5 : 0 ≤ (1 - ε) * v 3 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  by_contra hle
  push Not at hle
  have ht0 : (v 0 - (1 - ε) * v 1) ^ 2 = 0 := by linarith
  have ht1 : ε * (1 - ε) * v 1 ^ 2 = 0 := by linarith
  have ht4 : (1 - 2 * ε) * v 2 ^ 2 = 0 := by linarith
  have ht5 : (1 - ε) * v 3 ^ 2 = 0 := by linarith
  have hv3 : v 3 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht5).resolve_left (by linarith))
  have hv2 : v 2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht4).resolve_left (by linarith))
  have hv1 : v 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp ht1).resolve_left (by positivity))
  have hv0 : v 0 = 0 := by
    have hsub : v 0 - (1 - ε) * v 1 = 0 := sq_eq_zero_iff.mp ht0
    rw [hv1, mul_zero, sub_zero] at hsub
    exact hsub
  apply hv
  ext i
  fin_cases i <;> assumption

/-- Block-diagonal `16 × 16` covariance matrix composed of four diagonal copies of
`exp2Block ε`. -/
def exp2Cov (ε : ℝ) : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) / 4 = (j : ℕ) / 4 then
      exp2Block ε ⟨(i : ℕ) % 4, Nat.mod_lt _ (by decide)⟩
        ⟨(j : ℕ) % 4, Nat.mod_lt _ (by decide)⟩
    else 0

/-- Definitional equation for `Papers.arxiv_2412_01287.exp2Cov`. -/
theorem exp2Cov_def (ε : ℝ) :
    exp2Cov ε =
      Matrix.of fun i j : Fin 16 ↦
        if (i : ℕ) / 4 = (j : ℕ) / 4 then
          exp2Block ε ⟨(i : ℕ) % 4, Nat.mod_lt _ (by decide)⟩
            ⟨(j : ℕ) % 4, Nat.mod_lt _ (by decide)⟩
        else 0 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2412_01287.exp2Cov`. -/
@[simp, grind =]
theorem exp2Cov_apply (ε : ℝ) (i j : Fin 16) :
    exp2Cov ε i j =
      if (i : ℕ) / 4 = (j : ℕ) / 4 then
        exp2Block ε ⟨(i : ℕ) % 4, Nat.mod_lt _ (by decide)⟩
          ⟨(j : ℕ) % 4, Nat.mod_lt _ (by decide)⟩
      else 0 := rfl

/-- Symmetry of the `16 × 16` block-diagonal covariance matrix `exp2Cov ε`. -/
theorem isSymm_exp2Cov (ε : ℝ) : (exp2Cov ε).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, exp2Cov_apply]
  split_ifs with h1 h2 h2
  · exact congrFun (congrFun (isSymm_exp2Block ε) _) _
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

private def blockSlice (a : Fin 16 → ℝ) (k : Fin 4) : Fin 4 → ℝ :=
  fun r ↦ a ⟨4 * (k : ℕ) + (r : ℕ), by omega⟩

private lemma quad_exp2Cov (ε : ℝ) (a : Fin 16 → ℝ) :
    a ⬝ᵥ (exp2Cov ε *ᵥ a) =
      ∑ k : Fin 4, blockSlice a k ⬝ᵥ (exp2Block ε *ᵥ blockSlice a k) := by
  simp only [dotProduct, Matrix.mulVec]
  rw [sum_fin16]
  simp only [sum_fin16, Fin.sum_univ_four, exp2Cov_apply, blockSlice, exp2Block_apply]
  norm_num
  ring

/-- For `0 < ε` and `ε < 1 / 10`, the second-experiment covariance matrix `exp2Cov ε` is positive
definite. -/
theorem posDef_exp2Cov {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10) : (exp2Cov ε).PosDef := by
  have hB : (exp2Block ε).PosDef := posDef_exp2Block hε0 hε1
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_exp2Cov ε)) fun a ha ↦ ?_
  have hstar : star a ⬝ᵥ (exp2Cov ε *ᵥ a) = a ⬝ᵥ (exp2Cov ε *ᵥ a) := rfl
  rw [hstar, quad_exp2Cov]
  have hne : ∃ i : Fin 16, a i ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  obtain ⟨i, hi⟩ := hne
  let k0 : Fin 4 := ⟨(i : ℕ) / 4, by omega⟩
  let r0 : Fin 4 := ⟨(i : ℕ) % 4, Nat.mod_lt _ (by decide)⟩
  have hk0 : blockSlice a k0 ≠ 0 := by
    intro h0
    have hr := congrFun h0 r0
    have hidx : (⟨4 * (k0 : ℕ) + (r0 : ℕ), by omega⟩ : Fin 16) = i := by
      ext; dsimp [k0, r0]; omega
    rw [blockSlice, hidx] at hr
    exact hi hr
  have hpos_k0 : 0 < blockSlice a k0 ⬝ᵥ (exp2Block ε *ᵥ blockSlice a k0) := by
    simpa using hB.dotProduct_mulVec_pos hk0
  exact Finset.sum_pos' (fun k _ ↦ by simpa using hB.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨k0, Finset.mem_univ k0, hpos_k0⟩

/-- Exact quadratic-form variance of the uniform baseline `uniformAvgCoeffs` under `exp2Cov ε`. -/
theorem uniformAvg_quad_exp2Cov (ε : ℝ) :
    uniformAvgCoeffs ⬝ᵥ (exp2Cov ε *ᵥ uniformAvgCoeffs) = (1 - ε) / 32 := by
  rw [quad_exp2Cov]
  simp only [Fin.sum_univ_four, blockSlice, uniformAvgCoeffs_apply, quad_exp2Block]
  ring

private noncomputable def exp2InvRow (k : Fin 4) : Fin 4 → ℝ :=
  match k with
  | 0 => ![-29 / 1024, 5 / 384, 3 / 512, -1 / 768]
  | 1 => ![215 / 1024, -19 / 128, -1 / 512, 1 / 256]
  | 2 => ![361 / 1024, 17 / 128, -7 / 512, -1 / 256]
  | 3 => ![-35 / 1024, 1 / 384, 5 / 512, 1 / 768]

private noncomputable def exp2BlockCoeff (t₀ : ℝ) (k : Fin 4) : ℝ :=
  ∑ s : Fin 4, exp2InvRow k s * t₀ ^ (s : ℕ)

private noncomputable def exp2TestVec (t₀ : ℝ) : Fin 16 → ℝ :=
  fun i ↦ if (i : ℕ) % 4 < 2 then exp2BlockCoeff t₀ ⟨(i : ℕ) / 4, by omega⟩ else 0

private lemma reproducesPolyOrder_exp2TestVec (t₀ : ℝ) :
    ReproducesPolyOrder (dotProductLin (exp2TestVec t₀)) 4 expGrid t₀ := by
  rw [reproducesPolyOrder_iff_vandermonde]
  ext s
  simp only [Matrix.mulVec, dotProduct, vandermondeRect_apply]
  rw [sum_fin16]
  fin_cases s <;>
    simp [exp2TestVec, exp2BlockCoeff, exp2InvRow, expGrid_apply, Fin.sum_univ_four] <;> ring

private lemma quad_exp2TestVec (ε t₀ : ℝ) :
    exp2TestVec t₀ ⬝ᵥ (exp2Cov ε *ᵥ exp2TestVec t₀) =
      2 * ε * ∑ k : Fin 4, exp2BlockCoeff t₀ k ^ 2 := by
  rw [quad_exp2Cov]
  simp only [Fin.sum_univ_four, blockSlice, exp2TestVec, quad_exp2Block]
  norm_num
  ring

/-- For every polynomial order `d ≤ 4` and every target point `t₀ : ℝ`, the variance ratio under
`exp2Cov ε` relative to `uniformAvgCoeffs` tends to `0` as `ε → 0⁺`. -/
theorem tendsto_exp2_varianceRatio_zero {d : ℕ} (hd : d ≤ 4) (t₀ : ℝ) :
    Filter.Tendsto
      (fun ε ↦ varianceRatio (exp2Cov ε) (minVarCoeffs (exp2Cov ε) expGrid t₀ d)
        uniformAvgCoeffs)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine tendsto_expGrid_varianceRatio_zero_of_bound hd
    (640 / 9 * ∑ k : Fin 4, exp2BlockCoeff t₀ k ^ 2) (by norm_num : (0 : ℝ) < 1 / 10)
    (fun ε hε ↦ posDef_exp2Cov hε.1 hε.2) (reproducesPolyOrder_exp2TestVec t₀) ?_
  intro ε hε
  rw [varianceRatio_def, quad_exp2TestVec, uniformAvg_quad_exp2Cov]
  have hden : (9 / 320 : ℝ) ≤ (1 - ε) / 32 := by linarith [hε.2]
  have hnum : 0 ≤ 2 * ε * ∑ k : Fin 4, exp2BlockCoeff t₀ k ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hε.1.le) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
  calc (2 * ε * ∑ k : Fin 4, exp2BlockCoeff t₀ k ^ 2) / ((1 - ε) / 32)
      ≤ (2 * ε * ∑ k : Fin 4, exp2BlockCoeff t₀ k ^ 2) / (9 / 320) :=
        div_le_div_of_nonneg_left hnum (by norm_num) hden
    _ = (640 / 9 * ∑ k : Fin 4, exp2BlockCoeff t₀ k ^ 2) * ε := by ring

end Experiment2

/-! ### Third Experiment: Noisy Star-Shaped Curve -/

section Experiment3

/-- Parametric star-shaped curve `F(t) = (4 cos t + cos(4t), 4 sin t - sin(4t))`. -/
noncomputable def starCurve (t : ℝ) : ℝ × ℝ :=
  (4 * Real.cos t + Real.cos (4 * t), 4 * Real.sin t - Real.sin (4 * t))

/-- Definitional equation for `Papers.arxiv_2412_01287.starCurve`. -/
theorem starCurve_def (t : ℝ) :
    starCurve t = (4 * Real.cos t + Real.cos (4 * t), 4 * Real.sin t - Real.sin (4 * t)) := rfl

/-- The star-shaped curve `starCurve` is `2π`-periodic. -/
theorem starCurve_periodic : Function.Periodic starCurve (2 * Real.pi) := by
  intro t
  simp only [starCurve_def, mul_add]
  have hcos4 : Real.cos (4 * t + 4 * (2 * Real.pi)) = Real.cos (4 * t) :=
    Real.cos_periodic.nat_mul 4 (4 * t)
  have hsin4 : Real.sin (4 * t + 4 * (2 * Real.pi)) = Real.sin (4 * t) :=
    Real.sin_periodic.nat_mul 4 (4 * t)
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi, hcos4, hsin4]

/-- Equispaced sample point `t_i = 2π i / 320` on the star-shaped curve. -/
noncomputable def starSamplePoint (i : ℤ) : ℝ := 2 * Real.pi * (i : ℝ) / 320

/-- Definitional equation for `Papers.arxiv_2412_01287.starSamplePoint`. -/
theorem starSamplePoint_def (i : ℤ) :
    starSamplePoint i = 2 * Real.pi * (i : ℝ) / 320 := rfl

/-- Shifting the integer sample index by `320` advances `starSamplePoint` by one period `2π`. -/
theorem starSamplePoint_add_320 (i : ℤ) :
    starSamplePoint (i + 320) = starSamplePoint i + 2 * Real.pi := by
  simp only [starSamplePoint_def, Int.cast_add, Int.cast_ofNat]
  ring

/-- Periodicity of `starCurve` on the discrete sample points `starSamplePoint`. -/
theorem starCurve_starSamplePoint_periodic (i : ℤ) :
    starCurve (starSamplePoint (i + 320)) = starCurve (starSamplePoint i) := by
  rw [starSamplePoint_add_320]
  exact starCurve_periodic _

/-- Moving 16-point stencil `(t_{i + j - 7})_{j=0}^{15}` centered at sample index `i`. -/
noncomputable def starStencil (i : ℤ) : Fin 16 → ℝ :=
  fun j ↦ starSamplePoint (i + (j : ℤ) - 7)

/-- Definitional equation for `Papers.arxiv_2412_01287.starStencil`. -/
theorem starStencil_def (i : ℤ) :
    starStencil i = fun j : Fin 16 ↦ starSamplePoint (i + (j : ℤ) - 7) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2412_01287.starStencil`. -/
@[simp, grind =]
theorem starStencil_apply (i : ℤ) (j : Fin 16) :
    starStencil i j = starSamplePoint (i + (j : ℤ) - 7) := rfl

/-- Affine relation expressing `starStencil i j` via `starSamplePoint i` and `expGrid j`. -/
theorem starStencil_eq_affine (i : ℤ) (j : Fin 16) :
    starStencil i j = starSamplePoint i + (2 * Real.pi / 320) * expGrid j := by
  simp only [starStencil_apply, starSamplePoint_def, expGrid_apply, Int.cast_sub, Int.cast_add,
    Int.cast_natCast, Int.cast_ofNat]
  ring

/-- For every integer index `i`, the moving stencil `starStencil i` is strictly increasing. -/
theorem strictMono_starStencil (i : ℤ) : StrictMono (starStencil i) := by
  intro j₁ j₂ hj
  simp only [starStencil_eq_affine]
  have hpi : 0 < 2 * Real.pi / 320 := by positivity
  linarith [mul_lt_mul_of_pos_left (strictMono_expGrid hj) hpi]

/-- For every integer index `i`, the moving stencil `starStencil i` is injective. -/
theorem injective_starStencil (i : ℤ) : Function.Injective (starStencil i) :=
  (strictMono_starStencil i).injective

/-- Coordinate-block covariance matrix `(1 / 2) • exp1Cov (10⁻¹ ^ 10)` for the diagonal
varying-variance star-curve noise model. -/
noncomputable def starExp1Cov : Matrix (Fin 16) (Fin 16) ℝ :=
  (1 / 2 : ℝ) • exp1Cov ((10 : ℝ)⁻¹ ^ 10)

/-- Definitional equation for `Papers.arxiv_2412_01287.starExp1Cov`. -/
theorem starExp1Cov_def : starExp1Cov = (1 / 2 : ℝ) • exp1Cov ((10 : ℝ)⁻¹ ^ 10) := rfl

/-- Coordinate-block covariance matrix `(1 / 2) • exp2Cov (10⁻¹ ^ 10)` for the correlated
block-diagonal star-curve noise model. -/
noncomputable def starExp2Cov : Matrix (Fin 16) (Fin 16) ℝ :=
  (1 / 2 : ℝ) • exp2Cov ((10 : ℝ)⁻¹ ^ 10)

/-- Definitional equation for `Papers.arxiv_2412_01287.starExp2Cov`. -/
theorem starExp2Cov_def : starExp2Cov = (1 / 2 : ℝ) • exp2Cov ((10 : ℝ)⁻¹ ^ 10) := rfl

/-- The coordinate covariance matrix `starExp1Cov` is positive definite. -/
theorem posDef_starExp1Cov : starExp1Cov.PosDef := by
  rw [starExp1Cov_def]
  exact (posDef_exp1Cov (by positivity)).smul (by norm_num)

/-- The coordinate covariance matrix `starExp2Cov` is positive definite. -/
theorem posDef_starExp2Cov : starExp2Cov.PosDef := by
  rw [starExp2Cov_def]
  exact (posDef_exp2Cov (by positivity) (by norm_num)).smul (by norm_num)

/-- Minimum-variance optimality for the moving-stencil `d = 2` (`Π_1`) approximant under
`starExp1Cov`. -/
theorem isMinVarCoeffs_starExp1 (i : ℤ) :
    IsMinVarCoeffs starExp1Cov (starStencil i) (starSamplePoint i) 2
      (minVarCoeffs starExp1Cov (starStencil i) (starSamplePoint i) 2) :=
  isMinVarCoeffs_minVarCoeffs posDef_starExp1Cov (by decide) (injective_starStencil i)
    (starSamplePoint i)

/-- Minimum-variance optimality for the moving-stencil `d = 2` (`Π_1`) approximant under
`starExp2Cov`. -/
theorem isMinVarCoeffs_starExp2 (i : ℤ) :
    IsMinVarCoeffs starExp2Cov (starStencil i) (starSamplePoint i) 2
      (minVarCoeffs starExp2Cov (starStencil i) (starSamplePoint i) 2) :=
  isMinVarCoeffs_minVarCoeffs posDef_starExp2Cov (by decide) (injective_starStencil i)
    (starSamplePoint i)

/-- Linear polynomial reproduction (`Π_1`) for the moving-stencil minimum-variance approximant
under `starExp1Cov`. -/
theorem reproducesPoly_one_starExp1 (i : ℤ) :
    ReproducesPoly
      (dotProductLin (minVarCoeffs starExp1Cov (starStencil i) (starSamplePoint i) 2))
      1 (starStencil i) (starSamplePoint i) := by
  rw [reproducesPoly_iff_reproducesPolyOrder_succ]
  exact ((isMinVarCoeffs_iff _ _ _ _ _).mp (isMinVarCoeffs_starExp1 i)).1

/-- Linear polynomial reproduction (`Π_1`) for the moving-stencil minimum-variance approximant
under `starExp2Cov`. -/
theorem reproducesPoly_one_starExp2 (i : ℤ) :
    ReproducesPoly
      (dotProductLin (minVarCoeffs starExp2Cov (starStencil i) (starSamplePoint i) 2))
      1 (starStencil i) (starSamplePoint i) := by
  rw [reproducesPoly_iff_reproducesPolyOrder_succ]
  exact ((isMinVarCoeffs_iff _ _ _ _ _).mp (isMinVarCoeffs_starExp2 i)).1

private lemma reproducesPolyOrder_starStencil_of_expGrid {d : ℕ} {b : Fin 16 → ℝ}
    (hb : ReproducesPolyOrder (dotProductLin b) d expGrid 0) (i : ℤ) :
    ReproducesPolyOrder (dotProductLin b) d (starStencil i) (starSamplePoint i) := by
  intro P hP
  let h : ℝ := 2 * Real.pi / 320
  let c : ℝ := starSamplePoint i
  let L : ℝ[X] := Polynomial.C h * Polynomial.X + Polynomial.C c
  let Q : ℝ[X] := P.comp L
  have hQ_mem : Q ∈ Polynomial.degreeLT ℝ d := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    have hP0 : P ≠ 0 := fun h0 ↦ by simp [Q, h0] at hQ0
    have hL : L.natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_mul_le).trans (by simp)) (by simp))
    have hdeg : Q.degree ≤ P.degree := by
      rw [Polynomial.degree_eq_natDegree hQ0, Polynomial.degree_eq_natDegree hP0]
      exact_mod_cast Polynomial.natDegree_comp_le.trans
        ((Nat.mul_le_mul_left _ hL).trans (mul_one _).le)
    exact Polynomial.mem_degreeLT.mpr (lt_of_le_of_lt hdeg (Polynomial.mem_degreeLT.mp hP))
  have hev : polyEvalVec (starStencil i) P = polyEvalVec expGrid Q := by
    ext j
    rw [polyEvalVec_apply, polyEvalVec_apply, starStencil_eq_affine]
    simp [Q, L, h, c, add_comm]
  have hQ0 : Q.eval 0 = P.eval (starSamplePoint i) := by
    simp [Q, L, c]
  rw [hev, hb Q hQ_mem, hQ0]

/-- In the first star-curve experiment, the `d = 2` (`Π_1`) minimum-variance approximant
strictly reduces variance relative to the uniform baseline `uniformAvgCoeffs` at every stencil
index `i : ℤ`. -/
theorem starExp1_varianceRatio_lt_one (i : ℤ) :
    varianceRatio starExp1Cov
      (minVarCoeffs starExp1Cov (starStencil i) (starSamplePoint i) 2)
      uniformAvgCoeffs < 1 := by
  have hrepro :
      ReproducesPolyOrder (dotProductLin (exp1TestVec 0)) 2
        (starStencil i) (starSamplePoint i) :=
    reproducesPolyOrder_starStencil_of_expGrid
      (reproducesPolyOrder_mono (by decide) (reproducesPolyOrder_exp1TestVec 0)) i
  have hle := varianceRatio_minVarCoeffs_le posDef_starExp1Cov (by decide)
    (injective_starStencil i) uniformAvgCoeffs_ne_zero hrepro
  have hrhs : varianceRatio starExp1Cov (exp1TestVec 0) uniformAvgCoeffs < 1 := by
    rw [starExp1Cov_def, varianceRatio_smul (by norm_num : (1 / 2 : ℝ) ≠ 0),
      varianceRatio_def, quad_exp1TestVec, uniformAvg_quad_exp1Cov, sum_fin16]
    simp only [exp1TestVec, exp1InvRow, Fin.sum_univ_four]
    norm_num
  exact hle.trans_lt hrhs

/-- In the second star-curve experiment, the `d = 2` (`Π_1`) minimum-variance approximant
strictly reduces variance relative to the uniform baseline `uniformAvgCoeffs` at every stencil
index `i : ℤ`. -/
theorem starExp2_varianceRatio_lt_one (i : ℤ) :
    varianceRatio starExp2Cov
      (minVarCoeffs starExp2Cov (starStencil i) (starSamplePoint i) 2)
      uniformAvgCoeffs < 1 := by
  have hrepro :
      ReproducesPolyOrder (dotProductLin (exp2TestVec 0)) 2
        (starStencil i) (starSamplePoint i) :=
    reproducesPolyOrder_starStencil_of_expGrid
      (reproducesPolyOrder_mono (by decide) (reproducesPolyOrder_exp2TestVec 0)) i
  have hle := varianceRatio_minVarCoeffs_le posDef_starExp2Cov (by decide)
    (injective_starStencil i) uniformAvgCoeffs_ne_zero hrepro
  have hrhs : varianceRatio starExp2Cov (exp2TestVec 0) uniformAvgCoeffs < 1 := by
    rw [starExp2Cov_def, varianceRatio_smul (by norm_num : (1 / 2 : ℝ) ≠ 0),
      varianceRatio_def, quad_exp2TestVec, uniformAvg_quad_exp2Cov]
    simp only [Fin.sum_univ_four, exp2BlockCoeff, exp2InvRow]
    norm_num
  exact hle.trans_lt hrhs

end Experiment3

end Papers.arxiv_2412_01287
