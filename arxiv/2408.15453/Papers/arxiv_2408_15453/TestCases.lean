module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Novikau, I. Joseph, "Estimating QSVT
   angles for matrix inversion with large condition numbers", arXiv:2408.15453,
   https://arxiv.org/abs/2408.15453, DOI: https://doi.org/10.1016/j.jcp.2025.113767. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15453.Algorithm
public import Papers.arxiv_2408_15453.Defs
public import Papers.arxiv_2408_15453.QSVTCircuit

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2408_15453.QSP
import Papers.arxiv_2408_15453.RegInv
import TauCeti.Analysis.Normed.Ring.StableSequence

/-!
# Numerical-Test Matrix Spectral Analysis, EM Wave BVP, and Non-Vacuity (`arXiv:2408.15453`, Sec. 4)

Formalizes the analytical properties of the three test cases in Section 4 (Eqs. (31)–(38)) of
`arXiv:2408.15453`, together with Formalization Note 3 and unconditional non-degenerate
joint-hypothesis witnesses for the main theorems.

## Main results

* **Real diagonal spectral helper:**
  `diagonal_spectral_extrema` — exact `det ≠ 0`, `spectralOpNorm`, `minSingVal`, and
  `matrixConditionNumber` for any real diagonal matrix.
* **Test Case 1 (`A_ℱ`, Sec. 4.1, Eqs. (31)–(33)):**
  `testMatrixF_det_ne_zero`, `testMatrixF_spectralOpNorm_le`, `testMatrixF_spectral_extrema`,
  `testMatrixF_conditionNumber_eq_of_pos`, `testMatrixF_cond_and_norm_strict_lt` (Formalization
  Note 3), and `testMatrixF_inv_mulVec_uniform` (Eq. (33)).
* **Test Case 2 (`A_sin`, Sec. 4.1, Eqs. (34)–(35)):**
  `sinGrid_abs_bounds`, `testMatrixSin_spectral_extrema`,
  `testMatrixSin_spectralOpNorm_pi_div_two`, `testMatrixSin_spectralOpNorm_lt_one`,
  `testMatrixSin_conditionNumber_strictMono`, and `testMatrixSin_conditionNumber_ge_exp`.
* **Test Case 3 (1D stationary EM wave BVP, Sec. 4.2, Eqs. (36)–(38)):**
  `emWave_implies_helmholtz_left`, `emWave_implies_helmholtz_right`,
  `emWave_uniform_planeWave_solution`, and `emWave_kappa_threshold`.
* **Joint non-vacuity witnesses:**
  `nonvacuity_qsvt_matrix_inversion` and `nonvacuity_stationary_em_wave`.
-/

public section

namespace Papers.arxiv_2408_15453

open scoped Matrix

/-! ### Real Diagonal Spectral Helper -/

/-- For a real diagonal matrix `D = diag(d)` of positive dimension `N > 0` whose entries satisfy
`0 < m ≤ |d_k| ≤ M` with both bounds attained, `D` is invertible with spectral norm `M`, smallest
singular value `m`, and condition number `M / m`. -/
theorem diagonal_spectral_extrema {N : ℕ} (hN : 0 < N) (d : Fin N → ℝ)
    {m M : ℝ} (hm : 0 < m)
    (hbounds : ∀ k : Fin N, m ≤ |d k| ∧ |d k| ≤ M)
    (hmax : ∃ i₀ : Fin N, |d i₀| = M)
    (hmin : ∃ i₁ : Fin N, |d i₁| = m) :
    let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun k ↦ (d k : ℂ)
    D.det ≠ 0 ∧
      Matrix.OrderedSVD.spectralOpNorm D = M ∧
      minSingVal hN D = m ∧
      matrixConditionNumber D = M / m := by
  intro D
  have hM_ge : m ≤ M := by
    obtain ⟨i₀, hi₀⟩ := hmax
    rw [← hi₀]
    exact (hbounds i₀).1
  have hM_pos : 0 < M := lt_of_lt_of_le hm hM_ge
  have hd_ne : ∀ k : Fin N, d k ≠ 0 := fun k ↦
    abs_pos.mp (lt_of_lt_of_le hm (hbounds k).1)
  have hdet : D.det ≠ 0 := by
    simp only [D, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ Complex.ofReal_ne_zero.mpr (hd_ne k)
  let _ : NormedRing (Matrix (Fin N) (Fin N) ℂ) := Matrix.instL2OpNormedRing
  have hnorm : Matrix.OrderedSVD.spectralOpNorm D = M := by
    rw [Matrix.OrderedSVD.spectralOpNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg hM_pos.le]
      intro k
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (hbounds k).2
    · obtain ⟨i₀, hi₀⟩ := hmax
      have hle := norm_le_pi_norm (fun k : Fin N ↦ (d k : ℂ)) i₀
      rw [Complex.norm_real, Real.norm_eq_abs, hi₀] at hle
      exact hle
  have hDinv : D⁻¹ = Matrix.diagonal fun k ↦ (d k : ℂ)⁻¹ := by
    have hmul : D * Matrix.diagonal (fun k ↦ (d k : ℂ)⁻¹) = 1 := by
      simp only [D, Matrix.diagonal_mul_diagonal]
      have hfun : (fun k : Fin N ↦ (d k : ℂ) * (d k : ℂ)⁻¹) = fun _ ↦ (1 : ℂ) := by
        funext k
        exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hd_ne k))
      rw [hfun, Matrix.diagonal_one]
    exact Matrix.inv_eq_right_inv hmul
  have hinv_norm : Matrix.OrderedSVD.spectralOpNorm D⁻¹ = m⁻¹ := by
    rw [hDinv, Matrix.OrderedSVD.spectralOpNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hm.le)]
      intro k
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
      exact inv_anti₀ hm (hbounds k).1
    · obtain ⟨i₁, hi₁⟩ := hmin
      have hle := norm_le_pi_norm (fun k : Fin N ↦ (d k : ℂ)⁻¹) i₁
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, hi₁] at hle
      exact hle
  have hcond : matrixConditionNumber D = M / m := by
    rw [matrixConditionNumber_eq_tauCeti hN hdet, TauCeti.conditionNumber_def]
    have hunit : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hringInv : Ring.inverse D = D⁻¹ := by
      rcases hunit with ⟨u, hu⟩
      rw [← hu, Ring.inverse_unit]
      exact (Matrix.inv_eq_right_inv u.mul_inv).symm
    rw [hringInv, ← Matrix.OrderedSVD.spectralOpNorm_eq_l2OpNorm D,
      ← Matrix.OrderedSVD.spectralOpNorm_eq_l2OpNorm D⁻¹, hnorm, hinv_norm, div_eq_mul_inv]
  have hmin_sv : minSingVal hN D = m := by
    rw [minSingVal_eq_spectralOpNorm_div_cond hN hdet, hnorm, hcond]
    field_simp [hM_pos.ne', hm.ne']
  exact ⟨hdet, hnorm, hmin_sv, hcond⟩

/-! ### Test Case 1: Regularized-Inverse Diagonal Matrix `A_ℱ` (Sec. 4.1, Eqs. (31)–(33)) -/

/-- Helper: for `κ > 0` and `s ∈ invDomain κ`, `|ℱ(s)| = ℱ(|s|)` lies in `[ℱ(1), ℱ(κ⁻¹)]`. -/
private lemma abs_regInv_bounds_on_invDomain {κ s : ℝ} (hκ : 1 ≤ κ) (hs : s ∈ invDomain κ) :
    1 - Real.exp (-25 * κ ^ 2) ≤ |regInv κ s| ∧
      |regInv κ s| ≤ κ * (1 - Real.exp (-25)) := by
  have hκ_pos : 0 < κ := by linarith
  have hdom := inv_le_abs_of_mem_invDomain hκ_pos.le hs
  have hs_abs_pos : 0 < |s| := lt_of_lt_of_le (inv_pos.mpr hκ_pos) hdom.1
  have habs_eq : |regInv κ s| = regInv κ |s| := by
    rcases le_total 0 s with h0 | h0
    · have hs_pos : 0 < s := by rwa [abs_of_nonneg h0] at hs_abs_pos
      rw [abs_of_nonneg h0, abs_of_pos (regInv_pos_of_pos hκ_pos hs_pos)]
    · rw [abs_of_nonpos h0]
      have hpos : 0 < -s := by rwa [abs_of_nonpos h0] at hs_abs_pos
      have hneg : regInv κ s = -regInv κ (-s) := by rw [regInv_neg, neg_neg]
      rw [hneg, abs_neg, abs_of_pos (regInv_pos_of_pos hκ_pos hpos)]
  rw [habs_eq]
  have hanti := strictAntiOn_regInv hκ_pos
  have h1_mem : (1 : ℝ) ∈ Set.Ici κ⁻¹ := inv_le_one_of_one_le₀ hκ
  have hinv_mem : κ⁻¹ ∈ Set.Ici κ⁻¹ := le_rfl
  have hs_mem : |s| ∈ Set.Ici κ⁻¹ := hdom.1
  have hlo : regInv κ 1 ≤ regInv κ |s| := hanti.antitoneOn hs_mem h1_mem hdom.2
  have hhi : regInv κ |s| ≤ regInv κ κ⁻¹ := hanti.antitoneOn hinv_mem hs_mem hdom.1
  have hF1 : regInv κ 1 = 1 - Real.exp (-25 * κ ^ 2) := by
    rw [regInv_eq, div_one]
    congr 2; ring
  have hFinv : regInv κ κ⁻¹ = κ * (1 - Real.exp (-25)) := by
    rw [regInv_eq, div_inv_eq_mul, mul_comm]
    congr 3
    have hmul : 5 * κ⁻¹ * κ = 5 := by field_simp [hκ_pos.ne']
    rw [hmul]; norm_num
  rw [hF1] at hlo
  rw [hFinv] at hhi
  exact ⟨hlo, hhi⟩

/-- `A_ℱ` is invertible for every `η_A ≠ 0`, `κ > 0`, and grid `x_k ∈ invDomain κ`. -/
theorem testMatrixF_det_ne_zero {N_x : ℕ} {η_A κ : ℝ} (hη : η_A ≠ 0) (hκ : 0 < κ)
    {x : Fin N_x → ℝ} (hx : ∀ k, x k ∈ invDomain κ) :
    (testMatrixF η_A κ x).det ≠ 0 := by
  rw [testMatrixF_eq, Matrix.det_diagonal]
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ Complex.ofReal_ne_zero.mpr ?_
  have hdom := inv_le_abs_of_mem_invDomain hκ.le (hx k)
  have hx_ne : x k ≠ 0 := abs_pos.mp (lt_of_lt_of_le (inv_pos.mpr hκ) hdom.1)
  have hF_ne : regInv κ (x k) ≠ 0 := by
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · have hpos : 0 < regInv κ (-x k) := regInv_pos_of_pos hκ (neg_pos.mpr hlt)
      rw [regInv_neg] at hpos
      linarith
    · exact (regInv_pos_of_pos hκ hgt).ne'
  exact mul_ne_zero (div_ne_zero hη hκ.ne') hF_ne

/-- Spectral norm upper bound for `A_ℱ` (Sec. 4.1, `main.tex:530-531`): for `0 < η_A`, `1 ≤ κ`,
and `x_k ∈ invDomain κ`, `‖A_ℱ‖ ≤ η_A · (1 - exp(-25)) < η_A`. In particular `‖A_ℱ‖ ≤ 1` whenever
`η_A ≤ 1`, confirming block-encoding feasibility. -/
theorem testMatrixF_spectralOpNorm_le {N_x : ℕ} {η_A κ : ℝ} (hη : 0 < η_A) (hκ : 1 ≤ κ)
    {x : Fin N_x → ℝ} (hx : ∀ k, x k ∈ invDomain κ) :
    Matrix.OrderedSVD.spectralOpNorm (testMatrixF η_A κ x) ≤ η_A * (1 - Real.exp (-25)) ∧
      Matrix.OrderedSVD.spectralOpNorm (testMatrixF η_A κ x) < η_A := by
  have hκ_pos : 0 < κ := by linarith
  have hexp_pos : 0 < Real.exp (-25) := Real.exp_pos (-25)
  have hexp_lt : Real.exp (-25) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let _ : NormedRing (Matrix (Fin N_x) (Fin N_x) ℂ) := Matrix.instL2OpNormedRing
  have hle : Matrix.OrderedSVD.spectralOpNorm (testMatrixF η_A κ x) ≤
      η_A * (1 - Real.exp (-25)) := by
    rw [testMatrixF_eq, Matrix.OrderedSVD.spectralOpNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
    rw [pi_norm_le_iff_of_nonneg (by nlinarith)]
    intro k
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hη hκ_pos)]
    have hb := (abs_regInv_bounds_on_invDomain hκ (hx k)).2
    calc η_A / κ * |regInv κ (x k)|
        ≤ η_A / κ * (κ * (1 - Real.exp (-25))) := by gcongr
      _ = η_A * (1 - Real.exp (-25)) := by field_simp [hκ_pos.ne']
  exact ⟨hle, lt_of_le_of_lt hle (by nlinarith)⟩

/-- **Exact Spectral Extrema and Condition Number of `A_ℱ` (Sec. 4.1, Eqs. (31)–(32)):**
When `x_k ∈ invDomain κ` (`1 ≤ κ`, `0 < η_A`) hits both endpoints `|x_{i₀}| = κ⁻¹` and
`|x_{i₁}| = 1`:
* `‖A_ℱ‖ = η_A · (1 - exp(-25))`,
* `s_min(A_ℱ) = (η_A / κ) · (1 - exp(-25 κ²))`,
* `ρ(A_ℱ) = κ · (1 - exp(-25)) / (1 - exp(-25 κ²))` (independent of `η_A > 0`). -/
theorem testMatrixF_spectral_extrema {N_x : ℕ} (hN : 0 < N_x) {η_A κ : ℝ}
    (hη : 0 < η_A) (hκ : 1 ≤ κ)
    {x : Fin N_x → ℝ} (hx : ∀ k, x k ∈ invDomain κ)
    (h_inv : ∃ i₀ : Fin N_x, |x i₀| = κ⁻¹)
    (h_one : ∃ i₁ : Fin N_x, |x i₁| = 1) :
    Matrix.OrderedSVD.spectralOpNorm (testMatrixF η_A κ x) = η_A * (1 - Real.exp (-25)) ∧
      minSingVal hN (testMatrixF η_A κ x) = (η_A / κ) * (1 - Real.exp (-25 * κ ^ 2)) ∧
      matrixConditionNumber (testMatrixF η_A κ x) =
        κ * ((1 - Real.exp (-25)) / (1 - Real.exp (-25 * κ ^ 2))) := by
  have hκ_pos : 0 < κ := by linarith
  have hexp_k_lt : Real.exp (-25 * κ ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  have hm_pos : 0 < (η_A / κ) * (1 - Real.exp (-25 * κ ^ 2)) :=
    mul_pos (div_pos hη hκ_pos) (sub_pos.mpr hexp_k_lt)
  let d : Fin N_x → ℝ := fun k ↦ η_A / κ * regInv κ (x k)
  have hD : testMatrixF η_A κ x = Matrix.diagonal fun k ↦ (d k : ℂ) := testMatrixF_eq η_A κ x
  have hbounds : ∀ k : Fin N_x,
      (η_A / κ) * (1 - Real.exp (-25 * κ ^ 2)) ≤ |d k| ∧
      |d k| ≤ η_A * (1 - Real.exp (-25)) := by
    intro k
    have hb := abs_regInv_bounds_on_invDomain hκ (hx k)
    have hdk : |d k| = (η_A / κ) * |regInv κ (x k)| := by
      simp only [d, abs_mul, abs_of_pos (div_pos hη hκ_pos)]
    rw [hdk]
    constructor
    · exact mul_le_mul_of_nonneg_left hb.1 (div_pos hη hκ_pos).le
    · calc η_A / κ * |regInv κ (x k)|
          ≤ η_A / κ * (κ * (1 - Real.exp (-25))) := by gcongr; exact hb.2
        _ = η_A * (1 - Real.exp (-25)) := by field_simp [hκ_pos.ne']
  have hmax : ∃ i₀ : Fin N_x, |d i₀| = η_A * (1 - Real.exp (-25)) := by
    obtain ⟨i₀, hi₀⟩ := h_inv
    refine ⟨i₀, ?_⟩
    have hdk : |d i₀| = (η_A / κ) * |regInv κ (x i₀)| := by
      simp only [d, abs_mul, abs_of_pos (div_pos hη hκ_pos)]
    rw [hdk]
    have habs : |regInv κ (x i₀)| = regInv κ κ⁻¹ := by
      rw [← hi₀]
      rcases le_total 0 (x i₀) with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_pos (regInv_pos_of_pos hκ_pos
          (by rw [← abs_of_nonneg h0, hi₀]; exact inv_pos.mpr hκ_pos))]
      · rw [abs_of_nonpos h0]
        have hpos : 0 < -x i₀ := by rw [← abs_of_nonpos h0, hi₀]; exact inv_pos.mpr hκ_pos
        have hneg : regInv κ (x i₀) = -regInv κ (-x i₀) := by rw [regInv_neg, neg_neg]
        rw [hneg, abs_neg, abs_of_pos (regInv_pos_of_pos hκ_pos hpos)]
    rw [habs, regInv_eq, div_inv_eq_mul]
    have hmul : 5 * κ⁻¹ * κ = 5 := by field_simp [hκ_pos.ne']
    rw [hmul]
    have h25 : -((5 : ℝ) ^ 2) = -25 := by norm_num
    rw [h25]
    field_simp [hκ_pos.ne']
  have hmin : ∃ i₁ : Fin N_x, |d i₁| = (η_A / κ) * (1 - Real.exp (-25 * κ ^ 2)) := by
    obtain ⟨i₁, hi₁⟩ := h_one
    refine ⟨i₁, ?_⟩
    have hdk : |d i₁| = (η_A / κ) * |regInv κ (x i₁)| := by
      simp only [d, abs_mul, abs_of_pos (div_pos hη hκ_pos)]
    rw [hdk]
    have habs : |regInv κ (x i₁)| = regInv κ 1 := by
      rw [← hi₁]
      rcases le_total 0 (x i₁) with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_pos (regInv_pos_of_pos hκ_pos
          (by rw [← abs_of_nonneg h0, hi₁]; norm_num))]
      · rw [abs_of_nonpos h0]
        have hpos : 0 < -x i₁ := by rw [← abs_of_nonpos h0, hi₁]; norm_num
        have hneg : regInv κ (x i₁) = -regInv κ (-x i₁) := by rw [regInv_neg, neg_neg]
        rw [hneg, abs_neg, abs_of_pos (regInv_pos_of_pos hκ_pos hpos)]
    rw [habs, regInv_eq, div_one]
    congr 3; ring
  have hspec := diagonal_spectral_extrema hN d hm_pos hbounds hmax hmin
  rw [← hD] at hspec
  refine ⟨hspec.2.1, hspec.2.2.1, ?_⟩
  rw [hspec.2.2.2]
  have hden_ne : 1 - Real.exp (-25 * κ ^ 2) ≠ 0 := (sub_pos.mpr hexp_k_lt).ne'
  field_simp [hη.ne', hκ_pos.ne', hden_ne]

/-- The condition number of `A_ℱ` is invariant under every positive rescaling `η_A > 0`
(for any positive dimension `N_x > 0`, parameter `κ`, and grid `x`). -/
theorem testMatrixF_conditionNumber_eq_of_pos {N_x : ℕ} (hN : 0 < N_x) {η₁ η₂ : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (κ : ℝ) (x : Fin N_x → ℝ) :
    matrixConditionNumber (testMatrixF η₁ κ x) = matrixConditionNumber (testMatrixF η₂ κ x) := by
  have hscale : ∀ η : ℝ, 0 < η →
      matrixConditionNumber (testMatrixF η κ x) = matrixConditionNumber (testMatrixF 1 κ x) := by
    intro η hη
    have hsmul : testMatrixF η κ x = (η : ℂ) • testMatrixF 1 κ x := by
      rw [testMatrixF_eq, testMatrixF_eq]
      ext i j
      simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs with hij
      · subst hij; push_cast; ring
      · simp
    rw [matrixConditionNumber_of_pos hN, matrixConditionNumber_of_pos hN, hsmul,
      Matrix.OrderedSVD.spectralOpNorm_smul, minSingVal_eq, minSingVal_eq,
      Matrix.OrderedSVD.singVal_smul, Complex.norm_real, Real.norm_of_nonneg hη.le]
    exact mul_div_mul_left _ _ hη.ne'
  rw [hscale η₁ hη₁, hscale η₂ hη₂]

/-- **Formalization Note 3 (counterexample to exact `ρ(A_ℱ) = κ_qsvt` and `‖A_ℱ‖ = η_A`,
`main.tex:529-530`):**
For `κ = 2`, `η_A = 1`, and the 2-point endpoint grid `x = ![1/2, 1] ⊆ invDomain 2`:
* `‖A_ℱ‖ = 1 - exp(-25) < 1 = η_A` (strictly smaller than `η_A`),
* `ρ(A_ℱ) = 2 · (1 - exp(-25)) / (1 - exp(-100)) < 2 = κ` (strictly smaller than `κ`),
* `ρ(A_ℱ(η_A = 1/2)) = ρ(A_ℱ(η_A = 1))` (`ρ_A` is independent of `η_A > 0`),
* yet `|ρ(A_ℱ) - 2| < 2 · exp(-25)` (explaining why the paper's statements hold to `O(e⁻²⁵)`). -/
theorem testMatrixF_cond_and_norm_strict_lt :
    let x : Fin 2 → ℝ := ![1 / 2, 1]
    (∀ k, x k ∈ invDomain 2) ∧
      Matrix.OrderedSVD.spectralOpNorm (testMatrixF 1 2 x) < 1 ∧
      matrixConditionNumber (testMatrixF 1 2 x) < 2 ∧
      matrixConditionNumber (testMatrixF (1 / 2) 2 x) =
        matrixConditionNumber (testMatrixF 1 2 x) ∧
      |matrixConditionNumber (testMatrixF 1 2 x) - 2| < 2 * Real.exp (-25) := by
  intro x
  have hx : ∀ k : Fin 2, x k ∈ invDomain 2 := by
    intro k
    fin_cases k
    · rw [mem_invDomain_iff]; right; norm_num [x]
    · rw [mem_invDomain_iff]; right; norm_num [x]
  have hinv : ∃ i₀ : Fin 2, |x i₀| = (2 : ℝ)⁻¹ := ⟨0, by norm_num [x]⟩
  have hone : ∃ i₁ : Fin 2, |x i₁| = 1 := ⟨1, by norm_num [x]⟩
  have hspec := testMatrixF_spectral_extrema (by norm_num : 0 < 2) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) ≤ 2) hx hinv hone
  have hexp25_pos : 0 < Real.exp (-25) := Real.exp_pos _
  have hexp100_pos : 0 < Real.exp (-100) := Real.exp_pos _
  have hexp100_lt_25 : Real.exp (-100) < Real.exp (-25) :=
    Real.exp_lt_exp.mpr (by norm_num)
  have hexp100_lt_1 : Real.exp (-100) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hden_pos : 0 < 1 - Real.exp (-100) := sub_pos.mpr hexp100_lt_1
  have hcond_eq : matrixConditionNumber (testMatrixF 1 2 x) =
      2 * ((1 - Real.exp (-25)) / (1 - Real.exp (-100))) := by
    have h4 : (-25 : ℝ) * 2 ^ 2 = -100 := by norm_num
    rw [hspec.2.2, h4]
  have hcond_lt : matrixConditionNumber (testMatrixF 1 2 x) < 2 := by
    rw [hcond_eq]
    have hfrac : (1 - Real.exp (-25)) / (1 - Real.exp (-100)) < 1 :=
      (div_lt_one hden_pos).mpr (by linarith)
    linarith
  have hdiff : |matrixConditionNumber (testMatrixF 1 2 x) - 2| < 2 * Real.exp (-25) := by
    rw [abs_of_neg (sub_neg.mpr hcond_lt), neg_sub, hcond_eq]
    have hrew : 2 - 2 * ((1 - Real.exp (-25)) / (1 - Real.exp (-100))) =
        2 * (Real.exp (-25) - Real.exp (-100)) / (1 - Real.exp (-100)) := by
      field_simp [hden_pos.ne']; ring
    rw [hrew, div_lt_iff₀ hden_pos]
    have hprod_lt : Real.exp (-25) * Real.exp (-100) < Real.exp (-100) := by
      have hexp25_lt : Real.exp (-25) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      nlinarith
    nlinarith
  refine ⟨hx, ?_, hcond_lt, ?_, hdiff⟩
  · rw [hspec.1]; linarith
  · exact testMatrixF_conditionNumber_eq_of_pos (by norm_num) (by norm_num) (by norm_num) 2 x

/-- **Output-State Formula for `A_ℱ` Inversion (Sec. 4.1, Eq. (33), `main.tex:537`):**
Applying `(η_qsvt / κ) • A_ℱ⁻¹` to the uniform superposition `2^{-n_x/2} · 1` cancels `κ`
identically and produces entries
`η_qsvt · x_k / (η_A · (1 - exp(-(5 x_k κ)²)) · √(2^{n_x}))`, which match Eq. (33)
`η_qsvt · x_k / (η_A · 2^{n_x/2})` up to the `O(e⁻²⁵)` regularization factor. -/
theorem testMatrixF_inv_mulVec_uniform {n_x : ℕ} {η_A η_qsvt κ : ℝ}
    (hη : η_A ≠ 0) (hκ : 0 < κ)
    {x : Fin (2 ^ n_x) → ℝ} (hx : ∀ k, x k ∈ invDomain κ) (k : Fin (2 ^ n_x)) :
    let init : Fin (2 ^ n_x) → ℂ := fun _ ↦ ((Real.sqrt (2 ^ n_x) : ℝ) : ℂ)⁻¹
    ((((η_qsvt / κ : ℝ) : ℂ) • (testMatrixF η_A κ x)⁻¹) *ᵥ init) k =
      ((η_qsvt * x k /
        (η_A * (1 - Real.exp (-(5 * x k * κ) ^ 2)) * Real.sqrt (2 ^ n_x)) : ℝ) : ℂ) := by
  intro init
  have hF_ne : ∀ j : Fin (2 ^ n_x), regInv κ (x j) ≠ 0 := by
    intro j
    have hdom := inv_le_abs_of_mem_invDomain hκ.le (hx j)
    have hx_ne : x j ≠ 0 := abs_pos.mp (lt_of_lt_of_le (inv_pos.mpr hκ) hdom.1)
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · have hpos : 0 < regInv κ (-x j) := regInv_pos_of_pos hκ (neg_pos.mpr hlt)
      rw [regInv_neg] at hpos; linarith
    · exact (regInv_pos_of_pos hκ hgt).ne'
  have hinv : (testMatrixF η_A κ x)⁻¹ =
      Matrix.diagonal fun j ↦ ((η_A / κ * regInv κ (x j) : ℝ) : ℂ)⁻¹ := by
    have hmul : testMatrixF η_A κ x *
        Matrix.diagonal (fun j ↦ ((η_A / κ * regInv κ (x j) : ℝ) : ℂ)⁻¹) = 1 := by
      rw [testMatrixF_eq, Matrix.diagonal_mul_diagonal]
      have hfun : (fun j : Fin (2 ^ n_x) ↦
          ((η_A / κ * regInv κ (x j) : ℝ) : ℂ) * ((η_A / κ * regInv κ (x j) : ℝ) : ℂ)⁻¹) =
          fun _ ↦ (1 : ℂ) := by
        funext j
        exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_ne_zero (div_ne_zero hη hκ.ne')
          (hF_ne j)))
      rw [hfun, Matrix.diagonal_one]
    exact Matrix.inv_eq_right_inv hmul
  rw [hinv, Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul]
  dsimp only [init]
  have hxk_ne : x k ≠ 0 := by
    have hdom := inv_le_abs_of_mem_invDomain hκ.le (hx k)
    exact abs_pos.mp (lt_of_lt_of_le (inv_pos.mpr hκ) hdom.1)
  have hexp_ne : 1 - Real.exp (-(5 * x k * κ) ^ 2) ≠ 0 := by
    have hpos : 0 < (5 * x k * κ) ^ 2 := sq_pos_of_ne_zero (by positivity)
    have hlt : Real.exp (-(5 * x k * κ) ^ 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hsqrt_ne : Real.sqrt (2 ^ n_x) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 ^ n_x)).ne'
  rw [regInv_eq]
  push_cast
  have hηc : (η_A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hxc : (x k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxk_ne
  have hexpc : (1 - (Real.exp (-(5 * x k * κ) ^ 2) : ℂ)) ≠ 0 := by
    exact_mod_cast hexp_ne
  have hsqrtc : (Real.sqrt (2 ^ n_x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_ne
  field_simp [hηc, hκc, hxc, hexpc, hsqrtc]

/-! ### Test Case 2: Sine Diagonal Matrix `A_sin` (Sec. 4.1, Eqs. (34)–(35)) -/

/-- For `1 ≤ n_x` and `0 < ξ_max`, every sine-grid node `ξ_k` satisfies
`ξ_max / (2^{n_x} - 1) ≤ |ξ_k| ≤ ξ_max`, attaining the upper bound at `k = 0` and the lower
bound at `k = 2^{n_x - 1}` (Sec. 4.1, Eq. (34b)). -/
theorem sinGrid_abs_bounds {n_x : ℕ} (hn : 1 ≤ n_x) {ξ_max : ℝ} (hξ : 0 < ξ_max) :
    (∀ k : Fin (2 ^ n_x),
      ξ_max / ((2 ^ n_x - 1 : ℕ) : ℝ) ≤ |sinGrid n_x ξ_max k| ∧
      |sinGrid n_x ξ_max k| ≤ ξ_max) ∧
    |sinGrid n_x ξ_max ⟨0, by positivity⟩| = ξ_max ∧
    |sinGrid n_x ξ_max ⟨2 ^ (n_x - 1), Nat.pow_lt_pow_right (by norm_num) (by omega)⟩| =
      ξ_max / ((2 ^ n_x - 1 : ℕ) : ℝ) := by
  have h2ge : 2 ≤ 2 ^ n_x := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n_x := Nat.pow_le_pow_right (by norm_num) hn
  have hM_pos : (0 : ℝ) < ((2 ^ n_x - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrew : ∀ k : Fin (2 ^ n_x),
      sinGrid n_x ξ_max k =
        ξ_max * (((2 * (k.1 : ℤ) - ((2 ^ n_x - 1 : ℕ) : ℤ) : ℤ) : ℝ) /
          ((2 ^ n_x - 1 : ℕ) : ℝ)) := by
    intro k
    rw [sinGrid_eq]
    push_cast
    field_simp [hM_pos.ne']
    ring
  have hpow_even : 2 * 2 ^ (n_x - 1) = 2 ^ n_x := by
    have h1 : n_x = (n_x - 1) + 1 := by omega
    conv_rhs => rw [h1, pow_succ, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rw [hrew k, abs_mul, abs_of_pos hξ, abs_div, abs_of_pos hM_pos]
    set z : ℤ := 2 * (k.1 : ℤ) - ((2 ^ n_x - 1 : ℕ) : ℤ)
    have hz_ne : z ≠ 0 := by
      intro hz
      have : 2 * (k.1 : ℤ) = ((2 ^ n_x - 1 : ℕ) : ℤ) := by omega
      have : 2 * k.1 = 2 ^ n_x - 1 := by omega
      omega
    have hz_ge : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
    have hz_le : |z| ≤ ((2 ^ n_x - 1 : ℕ) : ℤ) := by
      have hk_lt : k.1 < 2 ^ n_x := k.2
      rw [abs_le]
      omega
    have hz_ge_r : (1 : ℝ) ≤ |(z : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast hz_ge
    have hz_le_r : |(z : ℝ)| ≤ ((2 ^ n_x - 1 : ℕ) : ℝ) := by
      rw [← Int.cast_abs]; exact_mod_cast hz_le
    constructor
    · calc ξ_max / ((2 ^ n_x - 1 : ℕ) : ℝ)
          = ξ_max * (1 / ((2 ^ n_x - 1 : ℕ) : ℝ)) := by ring
        _ ≤ ξ_max * (|(z : ℝ)| / ((2 ^ n_x - 1 : ℕ) : ℝ)) := by gcongr
    · calc ξ_max * (|(z : ℝ)| / ((2 ^ n_x - 1 : ℕ) : ℝ))
          ≤ ξ_max * (((2 ^ n_x - 1 : ℕ) : ℝ) / ((2 ^ n_x - 1 : ℕ) : ℝ)) := by gcongr
        _ = ξ_max := by field_simp [hM_pos.ne']
  · rw [sinGrid_eq]
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero, abs_neg, abs_of_pos hξ]
  · rw [hrew]
    have hz1 : (2 * ((2 ^ (n_x - 1) : ℕ) : ℤ) - ((2 ^ n_x - 1 : ℕ) : ℤ)) = 1 := by omega
    rw [hz1]
    simp only [Int.cast_one, one_div]
    rw [abs_mul, abs_of_pos hξ, abs_inv, abs_of_pos hM_pos, div_eq_mul_inv]

/-- **Exact Spectral Extrema and Condition Number of `A_sin` (Sec. 4.1, Eqs. (34)–(35)):**
For `1 ≤ n_x` and `0 < ξ_max ≤ π / 2`:
* `A_sin` is invertible,
* `‖A_sin‖ = sin(ξ_max)`,
* `s_min(A_sin) = sin(ξ_max / (2^{n_x} - 1))`,
* `ρ(A_sin) = sin(ξ_max) / sin(ξ_max / (2^{n_x} - 1))`. -/
theorem testMatrixSin_spectral_extrema {n_x : ℕ} (hn : 1 ≤ n_x)
    {ξ_max : ℝ} (hξ_pos : 0 < ξ_max) (hξ_le : ξ_max ≤ Real.pi / 2) :
    have hN : 0 < 2 ^ n_x := by positivity
    (testMatrixSin n_x ξ_max).det ≠ 0 ∧
      Matrix.OrderedSVD.spectralOpNorm (testMatrixSin n_x ξ_max) = Real.sin ξ_max ∧
      minSingVal hN (testMatrixSin n_x ξ_max) =
        Real.sin (ξ_max / ((2 ^ n_x - 1 : ℕ) : ℝ)) ∧
      matrixConditionNumber (testMatrixSin n_x ξ_max) =
        Real.sin ξ_max / Real.sin (ξ_max / ((2 ^ n_x - 1 : ℕ) : ℝ)) := by
  intro hN
  have h2ge : 2 ≤ 2 ^ n_x := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n_x := Nat.pow_le_pow_right (by norm_num) hn
  have hM_ge : (1 : ℝ) ≤ ((2 ^ n_x - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 ^ n_x - 1)
  have hM_pos : (0 : ℝ) < ((2 ^ n_x - 1 : ℕ) : ℝ) := by linarith
  have hgrid := sinGrid_abs_bounds hn hξ_pos
  have habs_sin : ∀ θ : ℝ, |θ| ≤ Real.pi / 2 → |Real.sin θ| = Real.sin |θ| := by
    intro θ hθ
    rcases le_total 0 θ with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0
        (by linarith [Real.pi_pos, abs_of_nonneg h0 ▸ hθ]))]
    · rw [abs_of_nonpos h0]
      have hneg_le : -θ ≤ Real.pi / 2 := by rwa [abs_of_nonpos h0] at hθ
      have hsin_nonneg : 0 ≤ Real.sin (-θ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0) (by linarith [Real.pi_pos])
      rw [← abs_neg, ← Real.sin_neg, abs_of_nonneg hsin_nonneg]
  have hm_pos : 0 < Real.sin (ξ_max / ((2 ^ n_x - 1 : ℕ) : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (div_pos hξ_pos hM_pos)
    have hle : ξ_max / ((2 ^ n_x - 1 : ℕ) : ℝ) ≤ ξ_max := div_le_self hξ_pos.le hM_ge
    linarith [Real.pi_pos]
  let d : Fin (2 ^ n_x) → ℝ := fun k ↦ Real.sin (sinGrid n_x ξ_max k)
  have hbounds : ∀ k : Fin (2 ^ n_x),
      Real.sin (ξ_max / ((2 ^ n_x - 1 : ℕ) : ℝ)) ≤ |d k| ∧ |d k| ≤ Real.sin ξ_max := by
    intro k
    have hk := hgrid.1 k
    have hdk : |d k| = Real.sin |sinGrid n_x ξ_max k| :=
      habs_sin _ (le_trans hk.2 hξ_le)
    rw [hdk]
    have hmem_lo : ξ_max / ((2 ^ n_x - 1 : ℕ) : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos, div_pos hξ_pos hM_pos],
       le_trans (div_le_self hξ_pos.le hM_ge) hξ_le⟩
    have hmem_k : |sinGrid n_x ξ_max k| ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos, abs_nonneg (sinGrid n_x ξ_max k)], le_trans hk.2 hξ_le⟩
    have hmem_hi : ξ_max ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], hξ_le⟩
    exact ⟨Real.strictMonoOn_sin.monotoneOn hmem_lo hmem_k hk.1,
      Real.strictMonoOn_sin.monotoneOn hmem_k hmem_hi hk.2⟩
  have hmax : ∃ i₀ : Fin (2 ^ n_x), |d i₀| = Real.sin ξ_max := by
    refine ⟨⟨0, hN⟩, ?_⟩
    dsimp only [d]
    rw [habs_sin _ (by rw [hgrid.2.1]; exact hξ_le), hgrid.2.1]
  have hmin : ∃ i₁ : Fin (2 ^ n_x), |d i₁| = Real.sin (ξ_max / ((2 ^ n_x - 1 : ℕ) : ℝ)) := by
    refine ⟨⟨2 ^ (n_x - 1), Nat.pow_lt_pow_right (by norm_num) (by omega)⟩, ?_⟩
    dsimp only [d]
    rw [habs_sin _ (by rw [hgrid.2.2]; exact le_trans (div_le_self hξ_pos.le hM_ge) hξ_le),
      hgrid.2.2]
  have hspec := diagonal_spectral_extrema hN d hm_pos hbounds hmax hmin
  rwa [← testMatrixSin_eq n_x ξ_max] at hspec

/-- At `ξ_max = π / 2`, `‖A_sin‖ = 1` (Sec. 4.1, `main.tex:562`). -/
theorem testMatrixSin_spectralOpNorm_pi_div_two {n_x : ℕ} (hn : 1 ≤ n_x) :
    Matrix.OrderedSVD.spectralOpNorm (testMatrixSin n_x (Real.pi / 2)) = 1 := by
  have h := (testMatrixSin_spectral_extrema hn (by positivity) le_rfl).2.1
  rwa [Real.sin_pi_div_two] at h

/-- For `0 < ξ_max < π / 2`, `‖A_sin‖ < 1` (Sec. 4.1, `main.tex:565`). -/
theorem testMatrixSin_spectralOpNorm_lt_one {n_x : ℕ} (hn : 1 ≤ n_x)
    {ξ_max : ℝ} (hξ_pos : 0 < ξ_max) (hξ_lt : ξ_max < Real.pi / 2) :
    Matrix.OrderedSVD.spectralOpNorm (testMatrixSin n_x ξ_max) < 1 := by
  have h := (testMatrixSin_spectral_extrema hn hξ_pos hξ_lt.le).2.1
  rw [h, ← Real.sin_pi_div_two]
  exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hξ_lt.le⟩
    ⟨by linarith [Real.pi_pos], le_rfl⟩ hξ_lt

/-- The condition number `ρ(A_sin)` is strictly increasing in `n_x ≥ 1`
(Sec. 4.1, `main.tex:557`, Fig. 4d). -/
theorem testMatrixSin_conditionNumber_strictMono {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (h12 : n₁ < n₂)
    {ξ_max : ℝ} (hξ_pos : 0 < ξ_max) (hξ_le : ξ_max ≤ Real.pi / 2) :
    matrixConditionNumber (testMatrixSin n₁ ξ_max) <
      matrixConditionNumber (testMatrixSin n₂ ξ_max) := by
  have hn₂ : 1 ≤ n₂ := le_trans hn₁ h12.le
  rw [(testMatrixSin_spectral_extrema hn₁ hξ_pos hξ_le).2.2.2,
    (testMatrixSin_spectral_extrema hn₂ hξ_pos hξ_le).2.2.2]
  have hpow : 2 ^ n₁ < 2 ^ n₂ := Nat.pow_lt_pow_right (by norm_num) h12
  have h2ge : 2 ≤ 2 ^ n₁ := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n₁ := Nat.pow_le_pow_right (by norm_num) hn₁
  have hM₁_pos : (0 : ℝ) < ((2 ^ n₁ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM₂_pos : (0 : ℝ) < ((2 ^ n₂ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_lt : ((2 ^ n₁ - 1 : ℕ) : ℝ) < ((2 ^ n₂ - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 ^ n₁ - 1 < 2 ^ n₂ - 1)
  have harg_lt : ξ_max / ((2 ^ n₂ - 1 : ℕ) : ℝ) < ξ_max / ((2 ^ n₁ - 1 : ℕ) : ℝ) :=
    div_lt_div_of_pos_left hξ_pos hM₁_pos hM_lt
  have hM₁_ge : (1 : ℝ) ≤ ((2 ^ n₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 ^ n₁ - 1)
  have hM₂_ge : (1 : ℝ) ≤ ((2 ^ n₂ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 ^ n₂ - 1)
  have hsin_lt :
      Real.sin (ξ_max / ((2 ^ n₂ - 1 : ℕ) : ℝ)) < Real.sin (ξ_max / ((2 ^ n₁ - 1 : ℕ) : ℝ)) :=
    Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos, div_pos hξ_pos hM₂_pos],
       le_trans (div_le_self hξ_pos.le hM₂_ge) hξ_le⟩
      ⟨by linarith [Real.pi_pos, div_pos hξ_pos hM₁_pos],
       le_trans (div_le_self hξ_pos.le hM₁_ge) hξ_le⟩
      harg_lt
  have hsin_num_pos : 0 < Real.sin ξ_max :=
    Real.sin_pos_of_pos_of_lt_pi hξ_pos (by linarith [Real.pi_pos])
  have hsin_den_pos : 0 < Real.sin (ξ_max / ((2 ^ n₂ - 1 : ℕ) : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos hξ_pos hM₂_pos)
      (lt_of_le_of_lt (le_trans (div_le_self hξ_pos.le hM₂_ge) hξ_le) (by linarith [Real.pi_pos]))
  exact div_lt_div_of_pos_left hsin_num_pos hsin_den_pos hsin_lt

/-- Exponential lower bound `ρ(A_sin) ≥ (2^{n_x} - 1) · sin(ξ_max) / ξ_max` for `n_x ≥ 1`
(Sec. 4.1, Fig. 4d). -/
theorem testMatrixSin_conditionNumber_ge_exp {n_x : ℕ} (hn : 1 ≤ n_x)
    {ξ_max : ℝ} (hξ_pos : 0 < ξ_max) (hξ_le : ξ_max ≤ Real.pi / 2) :
    ((2 ^ n_x - 1 : ℕ) : ℝ) * (Real.sin ξ_max / ξ_max) ≤
      matrixConditionNumber (testMatrixSin n_x ξ_max) := by
  rw [(testMatrixSin_spectral_extrema hn hξ_pos hξ_le).2.2.2]
  have h2ge : 2 ≤ 2 ^ n_x := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n_x := Nat.pow_le_pow_right (by norm_num) hn
  have hM_ge : (1 : ℝ) ≤ ((2 ^ n_x - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 ^ n_x - 1)
  have hM_pos : (0 : ℝ) < ((2 ^ n_x - 1 : ℕ) : ℝ) := by linarith
  have hsin_le : Real.sin (ξ_max / ((2 ^ n_x - 1 : ℕ) : ℝ)) ≤ ξ_max / ((2 ^ n_x - 1 : ℕ) : ℝ) :=
    Real.sin_le (div_pos hξ_pos hM_pos).le
  have hsin_den_pos : 0 < Real.sin (ξ_max / ((2 ^ n_x - 1 : ℕ) : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos hξ_pos hM_pos)
      (lt_of_le_of_lt (le_trans (div_le_self hξ_pos.le hM_ge) hξ_le) (by linarith [Real.pi_pos]))
  have hsin_num_pos : 0 < Real.sin ξ_max :=
    Real.sin_pos_of_pos_of_lt_pi hξ_pos (by linarith [Real.pi_pos])
  calc ((2 ^ n_x - 1 : ℕ) : ℝ) * (Real.sin ξ_max / ξ_max)
      = Real.sin ξ_max / (ξ_max / ((2 ^ n_x - 1 : ℕ) : ℝ)) := by
          field_simp [hξ_pos.ne', hM_pos.ne']
    _ ≤ Real.sin ξ_max / Real.sin (ξ_max / ((2 ^ n_x - 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left hsin_num_pos.le hsin_den_pos hsin_le

/-! ### Test Case 3: 1D Stationary EM Wave BVP (Sec. 4.2, Eqs. (36)–(38)) -/

/-- **Helmholtz Reduction on the Left Dielectric Region `(0, 1/2)` (Sec. 4.2, Eqs. (36), (38)):**
Any solution `(E, B)` to the first-order stationary EM wave system satisfies the 1D Helmholtz
second-order equations `E'' + ω² ε₀ E = 0` and `B'' + ω² ε₀ B = 0` on `(0, 1/2)`. -/
theorem emWave_implies_helmholtz_left {ω ε₀ ε₁ : ℝ} {Q₀ : ℂ} {E B : ℝ → ℂ}
    (hsol : IsStationaryEMWave ω ε₀ ε₁ Q₀ E B) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt (deriv E) (-((ω ^ 2 * ε₀ : ℝ) : ℂ) * E x) x ∧
      HasDerivAt (deriv B) (-((ω ^ 2 * ε₀ : ℝ) : ℂ) * B x) x := by
  have hsys := (isStationaryEMWave_iff ω ε₀ ε₁ Q₀ E B).mp hsol
  have hIoo_mem : Set.Ioo (0 : ℝ) (1 / 2) ∈ nhds x := Ioo_mem_nhds hx.1 hx.2
  have hEqE : deriv E =ᶠ[nhds x] fun y ↦ -(Complex.I * (ω : ℂ)) * B y := by
    filter_upwards [hIoo_mem] with y hy
    exact (hsys.1 y (Or.inl hy)).2.deriv
  have hEqB : deriv B =ᶠ[nhds x] fun y ↦ -(Complex.I * (ω : ℂ) * (ε₀ : ℂ)) * E y := by
    filter_upwards [hIoo_mem] with y hy
    have hd := (hsys.1 y (Or.inl hy)).1
    rw [dielectricPermittivity_of_lt hy.2] at hd
    exact hd.deriv
  have hB_at := (hsys.1 x (Or.inl hx)).1
  rw [dielectricPermittivity_of_lt hx.2] at hB_at
  have hE_at := (hsys.1 x (Or.inl hx)).2
  constructor
  · have h1 := hB_at.const_mul (-(Complex.I * (ω : ℂ)))
    have hcoeff :
        -(Complex.I * (ω : ℂ)) * (-(Complex.I * (ω : ℂ) * (ε₀ : ℂ)) * E x) =
          -((ω ^ 2 * ε₀ : ℝ) : ℂ) * E x := by
      push_cast
      calc -(Complex.I * (ω : ℂ)) * (-(Complex.I * (ω : ℂ) * (ε₀ : ℂ)) * E x)
          = Complex.I ^ 2 * ((ω : ℂ) ^ 2 * (ε₀ : ℂ)) * E x := by ring
        _ = -1 * ((ω : ℂ) ^ 2 * (ε₀ : ℂ)) * E x := by rw [Complex.I_sq]
        _ = -((ω : ℂ) ^ 2 * (ε₀ : ℂ)) * E x := by ring
    rw [hcoeff] at h1
    exact h1.congr_of_eventuallyEq hEqE
  · have h2 := hE_at.const_mul (-(Complex.I * (ω : ℂ) * (ε₀ : ℂ)))
    have hcoeff :
        -(Complex.I * (ω : ℂ) * (ε₀ : ℂ)) * (-(Complex.I * (ω : ℂ)) * B x) =
          -((ω ^ 2 * ε₀ : ℝ) : ℂ) * B x := by
      push_cast
      calc -(Complex.I * (ω : ℂ) * (ε₀ : ℂ)) * (-(Complex.I * (ω : ℂ)) * B x)
          = Complex.I ^ 2 * ((ω : ℂ) ^ 2 * (ε₀ : ℂ)) * B x := by ring
        _ = -1 * ((ω : ℂ) ^ 2 * (ε₀ : ℂ)) * B x := by rw [Complex.I_sq]
        _ = -((ω : ℂ) ^ 2 * (ε₀ : ℂ)) * B x := by ring
    rw [hcoeff] at h2
    exact h2.congr_of_eventuallyEq hEqB

/-- **Helmholtz Reduction on the Right Dielectric Region `(1/2, 1)` (Sec. 4.2, Eqs. (36), (38)):**
Any solution `(E, B)` to the first-order stationary EM wave system satisfies the 1D Helmholtz
second-order equations `E'' + ω² ε₁ E = 0` and `B'' + ω² ε₁ B = 0` on `(1/2, 1)`. -/
theorem emWave_implies_helmholtz_right {ω ε₀ ε₁ : ℝ} {Q₀ : ℂ} {E B : ℝ → ℂ}
    (hsol : IsStationaryEMWave ω ε₀ ε₁ Q₀ E B) {x : ℝ} (hx : x ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    HasDerivAt (deriv E) (-((ω ^ 2 * ε₁ : ℝ) : ℂ) * E x) x ∧
      HasDerivAt (deriv B) (-((ω ^ 2 * ε₁ : ℝ) : ℂ) * B x) x := by
  have hsys := (isStationaryEMWave_iff ω ε₀ ε₁ Q₀ E B).mp hsol
  have hIoo_mem : Set.Ioo (1 / 2 : ℝ) 1 ∈ nhds x := Ioo_mem_nhds hx.1 hx.2
  have hEqE : deriv E =ᶠ[nhds x] fun y ↦ -(Complex.I * (ω : ℂ)) * B y := by
    filter_upwards [hIoo_mem] with y hy
    exact (hsys.1 y (Or.inr hy)).2.deriv
  have hEqB : deriv B =ᶠ[nhds x] fun y ↦ -(Complex.I * (ω : ℂ) * (ε₁ : ℂ)) * E y := by
    filter_upwards [hIoo_mem] with y hy
    have hd := (hsys.1 y (Or.inr hy)).1
    rw [dielectricPermittivity_of_gt hy.1] at hd
    exact hd.deriv
  have hB_at := (hsys.1 x (Or.inr hx)).1
  rw [dielectricPermittivity_of_gt hx.1] at hB_at
  have hE_at := (hsys.1 x (Or.inr hx)).2
  constructor
  · have h1 := hB_at.const_mul (-(Complex.I * (ω : ℂ)))
    have hcoeff :
        -(Complex.I * (ω : ℂ)) * (-(Complex.I * (ω : ℂ) * (ε₁ : ℂ)) * E x) =
          -((ω ^ 2 * ε₁ : ℝ) : ℂ) * E x := by
      push_cast
      calc -(Complex.I * (ω : ℂ)) * (-(Complex.I * (ω : ℂ) * (ε₁ : ℂ)) * E x)
          = Complex.I ^ 2 * ((ω : ℂ) ^ 2 * (ε₁ : ℂ)) * E x := by ring
        _ = -1 * ((ω : ℂ) ^ 2 * (ε₁ : ℂ)) * E x := by rw [Complex.I_sq]
        _ = -((ω : ℂ) ^ 2 * (ε₁ : ℂ)) * E x := by ring
    rw [hcoeff] at h1
    exact h1.congr_of_eventuallyEq hEqE
  · have h2 := hE_at.const_mul (-(Complex.I * (ω : ℂ) * (ε₁ : ℂ)))
    have hcoeff :
        -(Complex.I * (ω : ℂ) * (ε₁ : ℂ)) * (-(Complex.I * (ω : ℂ)) * B x) =
          -((ω ^ 2 * ε₁ : ℝ) : ℂ) * B x := by
      push_cast
      calc -(Complex.I * (ω : ℂ) * (ε₁ : ℂ)) * (-(Complex.I * (ω : ℂ)) * B x)
          = Complex.I ^ 2 * ((ω : ℂ) ^ 2 * (ε₁ : ℂ)) * B x := by ring
        _ = -1 * ((ω : ℂ) ^ 2 * (ε₁ : ℂ)) * B x := by rw [Complex.I_sq]
        _ = -((ω : ℂ) ^ 2 * (ε₁ : ℂ)) * B x := by ring
    rw [hcoeff] at h2
    exact h2.congr_of_eventuallyEq hEqB

/-- **Exact Closed-Form Plane-Wave Solution in a Uniform Dielectric (Sec. 4.2, Eqs. (36)–(38)):**
For any nonzero frequency `ω ≠ 0` and arbitrary complex source amplitude `Q₀ : ℂ`, the outgoing
plane wave `E(x) = (i Q₀ / (2 ω)) exp(i ω (x - 1))`, `B(x) = -E(x)` solves the stationary EM
wave BVP for uniform permittivity `ε₀ = ε₁ = 1`. -/
theorem emWave_uniform_planeWave_solution {ω : ℝ} (hω : ω ≠ 0) (Q₀ : ℂ) :
    let E : ℝ → ℂ := fun x ↦
      (Complex.I * Q₀ / (2 * (ω : ℂ))) * Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - 1))
    let B : ℝ → ℂ := fun x ↦ -E x
    IsStationaryEMWave ω 1 1 Q₀ E B := by
  intro E B
  have hderivE : ∀ x : ℝ, HasDerivAt E (Complex.I * (ω : ℂ) * E x) x := by
    intro x
    have hofReal : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have harg : HasDerivAt (fun y : ℝ ↦ Complex.I * (ω : ℂ) * ((y : ℂ) - 1))
        (Complex.I * (ω : ℂ)) x := by
      have hsub := hofReal.sub (hasDerivAt_const x (1 : ℂ))
      have hmul := hsub.const_mul (Complex.I * (ω : ℂ))
      simpa using hmul
    have hexp := harg.cexp
    have hE := hexp.const_mul (Complex.I * Q₀ / (2 * (ω : ℂ)))
    have hrew : (Complex.I * Q₀ / (2 * (ω : ℂ))) *
        (Complex.exp (Complex.I * (ω : ℂ) * ((x : ℂ) - 1)) * (Complex.I * (ω : ℂ))) =
        Complex.I * (ω : ℂ) * E x := by
      dsimp only [E]; ring
    rwa [hrew] at hE
  rw [isStationaryEMWave_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have heps : dielectricPermittivity 1 1 x = 1 := by
      rcases hx with hlt | hgt
      · exact dielectricPermittivity_of_lt hlt.2
      · exact dielectricPermittivity_of_gt hgt.1
    rw [heps]
    constructor
    · have hB := (hderivE x).neg
      have hrew : -(Complex.I * (ω : ℂ) * E x) =
          -(Complex.I * (ω : ℂ) * ((1 : ℝ) : ℂ)) * E x := by simp [mul_assoc]
      rwa [hrew] at hB
    · have hE := hderivE x
      have hrew : Complex.I * (ω : ℂ) * E x = -(Complex.I * (ω : ℂ)) * B x := by
        dsimp only [B]; ring
      rwa [hrew] at hE
  · exact hderivE 0
  · have hB1 := (hderivE 1).neg
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    have hrew : -(Complex.I * (ω : ℂ) * E 1) = Q₀ - Complex.I * (ω : ℂ) * B 1 := by
      dsimp only [B, E]
      simp only [Complex.ofReal_one, sub_self, mul_zero, Complex.exp_zero, mul_one]
      have hterm : Complex.I * (ω : ℂ) * (Complex.I * Q₀ / (2 * (ω : ℂ))) = -Q₀ / 2 := by
        calc Complex.I * (ω : ℂ) * (Complex.I * Q₀ / (2 * (ω : ℂ)))
            = (Complex.I ^ 2 * Q₀) / 2 * ((ω : ℂ) / (ω : ℂ)) := by ring
          _ = ((-1 : ℂ) * Q₀) / 2 * 1 := by rw [Complex.I_sq, div_self hωc]
          _ = -Q₀ / 2 := by ring
      calc -(Complex.I * (ω : ℂ) * (Complex.I * Q₀ / (2 * (ω : ℂ))))
          = -(-Q₀ / 2) := by rw [hterm]
        _ = Q₀ + (-Q₀ / 2) := by ring
        _ = Q₀ + Complex.I * (ω : ℂ) * (Complex.I * Q₀ / (2 * (ω : ℂ))) := by rw [hterm]
        _ = Q₀ - Complex.I * (ω : ℂ) * -(Complex.I * Q₀ / (2 * (ω : ℂ))) := by ring
    rwa [hrew] at hB1

/-- **EM Wave Condition-Number Scaling Rule (Sec. 4.2, `main.tex:618-619`, Fig. 5c):**
When the block-encoded EM matrix has spectral norm `‖A_EM‖ = 1/5` (`0.2`), the Eq. (9) condition
`‖A_EM‖⁻¹ · ρ_A ≤ κ_0` simplifies exactly to `5 · ρ_A ≤ κ_0`. -/
theorem emWave_kappa_threshold {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hnorm : Matrix.OrderedSVD.spectralOpNorm A = 1 / 5) (κ_0 : ℝ) :
    (Matrix.OrderedSVD.spectralOpNorm A)⁻¹ * matrixConditionNumber A ≤ κ_0 ↔
      5 * matrixConditionNumber A ≤ κ_0 := by
  rw [hnorm]
  norm_num

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- **Unconditional Non-Degenerate Joint-Hypothesis Witness for QSVT Matrix Inversion:**
Exhibits a concrete non-trivial `2 × 2` invertible contraction `A = diag(1, 1/2)` (with distinct
positive singular values `1` and `1/2`, condition number `2`), concrete non-degenerate
metaparameters `p : QSVTMetaParams`, estimated symmetric QSP angles `α = estimateAlpha p 2 h`,
concrete error bound `ε = 2`, and concrete normalized vector `init = (3/5, 4/5)` with both entries
nonzero, simultaneously satisfying all hypotheses of `svdBlockEncoding_isBlockEncoding`,
`estimateAlpha_qsp_valid`, `qsvt_oddCircuit_inversion_error_bound`,
`qsvt_hermitian_inversion_error_bound`, and `qsvt_output_state_error_bound`. -/
theorem nonvacuity_qsvt_matrix_inversion :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (U_l U_r : Matrix.unitaryGroup (Fin 2) ℂ)
      (p : QSVTMetaParams) (h : estNumAngles p.nAnglesRef 2 p.kappaRef = 2 * 0 + 2)
      (ε : ℝ) (init : EuclideanSpace ℂ (Fin 2)),
      A.det ≠ 0 ∧
      A.IsHermitian ∧
      Matrix.OrderedSVD.spectralOpNorm A = 1 ∧
      matrixConditionNumber A = 2 ∧
      A = qsvtTransform U_l U_r
        (fun k : Fin 2 ↦ Matrix.OrderedSVD.singVal A ⟨k.1, by simp [k.2]⟩)
        (fun x ↦ (x : ℂ)) ∧
      (Matrix.OrderedSVD.spectralOpNorm A)⁻¹ * matrixConditionNumber A ≤ 2 ∧
      0 ≤ ε ∧
      (∀ x ∈ invDomain 2,
        |qspPoly (estimateAlpha p 2 h) x - normalizedTarget etaQSVTDefault 2 x| ≤ ε) ∧
      ‖init‖ = 1 ∧
      init 0 ≠ 0 ∧ init 1 ≠ 0 := by
  let d : Fin 2 → ℝ := ![1, 1 / 2]
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun k ↦ (d k : ℂ)
  have hbounds : ∀ k : Fin 2, (1 / 2 : ℝ) ≤ |d k| ∧ |d k| ≤ 1 := by
    intro k; fin_cases k <;> norm_num [d]
  have hspec := diagonal_spectral_extrema (by norm_num : 0 < 2) d (by norm_num : (0 : ℝ) < 1 / 2)
    hbounds ⟨0, by norm_num [d]⟩ ⟨1, by norm_num [d]⟩
  have hrect : A = Matrix.OrderedSVD.rectDiag 2 2 fun i ↦ (d i : ℂ) := by
    ext i j
    dsimp only [A]
    rw [Matrix.diagonal_apply, Matrix.OrderedSVD.rectDiag_apply]
    fin_cases i <;> fin_cases j <;> simp [d]
  have hsing : ∀ k : Fin 2, Matrix.OrderedSVD.singVal A ⟨k.1, by simp [k.2]⟩ = d k := by
    intro k
    rw [hrect]
    have hd_nonneg : ∀ i : Fin 2, 0 ≤ d i := by intro i; fin_cases i <;> norm_num [d]
    have hd_anti : Antitone d := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [d]
    exact Matrix.OrderedSVD.singVal_rectDiag 2 2 d hd_nonneg hd_anti k
  have hSVD : A = qsvtTransform (1 : Matrix.unitaryGroup (Fin 2) ℂ) 1
      (fun k : Fin 2 ↦ Matrix.OrderedSVD.singVal A ⟨k.1, by simp [k.2]⟩) (fun x ↦ (x : ℂ)) := by
    rw [qsvtTransform_eq]
    simp only [OneMemClass.coe_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hsing]
    rfl
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    simp only [A, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  let p : QSVTMetaParams :=
    { nAmpl := 2
      nSh := 2
      kappaRef := 2
      nAnglesRef := 2
      cAmpl := fun _ ↦ 1 / 4
      cShPos := fun _ ↦ 1 / 2
      cShNeg := fun _ ↦ -1 / 2 }
  have hNa : estNumAngles p.nAnglesRef 2 p.kappaRef = 2 * 0 + 2 := by
    change estNumAngles 2 2 2 = 2
    exact estNumAngles_self ⟨1, rfl⟩ (by norm_num)
  have happrox : ∀ x ∈ invDomain 2,
      |qspPoly (estimateAlpha p 2 hNa) x - normalizedTarget etaQSVTDefault 2 x| ≤ (2 : ℝ) := by
    intro x hx
    have hdom := inv_le_abs_of_mem_invDomain (by norm_num : (0 : ℝ) ≤ 2) hx
    have hqsp : |qspPoly (estimateAlpha p 2 hNa) x| ≤ 1 :=
      abs_qspPoly_le_one (estimateAlpha p 2 hNa) hdom.2
    have htar : |normalizedTarget etaQSVTDefault 2 x| ≤ 5 / 8 := by
      rw [normalizedTarget_eq, etaQSVTDefault_eq, abs_div, abs_mul]
      have hF : |regInv 2 x| ≤ 5 * 2 := abs_regInv_le (by norm_num) x
      have h18 : |(1 / 8 : ℝ)| = 1 / 8 := by norm_num
      have h2 : |(2 : ℝ)| = 2 := by norm_num
      rw [h18, h2]
      linarith
    calc |qspPoly (estimateAlpha p 2 hNa) x - normalizedTarget etaQSVTDefault 2 x|
        ≤ |qspPoly (estimateAlpha p 2 hNa) x| + |normalizedTarget etaQSVTDefault 2 x| :=
            abs_sub _ _
      _ ≤ 1 + 5 / 8 := add_le_add hqsp htar
      _ ≤ 2 := by norm_num
  let init : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(3 / 5 : ℂ), (4 / 5 : ℂ)]
  have hinit_norm : ‖init‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [init, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have h3 : ‖(3 / 5 : ℂ)‖ = 3 / 5 := by
      have : (3 / 5 : ℂ) = ((3 / 5 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real]; norm_num
    have h4 : ‖(4 / 5 : ℂ)‖ = 4 / 5 := by
      have : (4 / 5 : ℂ) = ((4 / 5 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real]; norm_num
    rw [h3, h4]
    norm_num
  have hcond2 : matrixConditionNumber A = 2 := by
    dsimp only [A]
    rw [hspec.2.2.2]
    norm_num
  refine ⟨A, 1, 1, p, hNa, 2, init, hspec.1, hH, hspec.2.1, hcond2, hSVD, ?_, by norm_num,
    happrox, hinit_norm, ?_, ?_⟩
  · rw [hspec.2.1, hcond2]; norm_num
  · simp [init]
  · simp [init]

/-- **Unconditional Non-Degenerate Witness for the 1D Stationary EM Wave BVP (Sec. 4.2):**
Concrete nonzero frequency `ω = 1`, uniform permittivity `ε₀ = ε₁ = 1`, nonzero source
`Q₀ = 2`, and non-identically-zero fields `E, B` satisfying `IsStationaryEMWave 1 1 1 2 E B`. -/
theorem nonvacuity_stationary_em_wave :
    ∃ (E B : ℝ → ℂ),
      IsStationaryEMWave 1 1 1 (2 : ℂ) E B ∧ E 1 ≠ 0 ∧ B 1 ≠ 0 := by
  let E : ℝ → ℂ := fun x ↦
    (Complex.I * (2 : ℂ) / (2 * ((1 : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * ((x : ℂ) - 1))
  let B : ℝ → ℂ := fun x ↦ -E x
  refine ⟨E, B, emWave_uniform_planeWave_solution one_ne_zero (2 : ℂ), ?_, ?_⟩
  · simp [E, Complex.I_ne_zero]
  · simp [B, E, Complex.I_ne_zero]

end Papers.arxiv_2408_15453
